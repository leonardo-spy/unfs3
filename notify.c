/*
 * UNFS3 change notifications
 * see file LICENSE for license details
 *
 * inotify on an NFS client only reports what that client changes. For the
 * rest, a helper on the client asks here what was changed by others, and
 * repeats that through the mount: it creates what is new, removes what is gone
 * and touches what was edited. That makes the client's own kernel report it.
 *
 * All of it has happened already, so those requests change nothing here. They
 * are only told that it worked, and only for what the helper was told. They are
 * known by a supplementary group, which is made up for each helper.
 *
 * Only the directories that clients have looked at are watched. Nobody can wait
 * for changes in one that he has never opened.
 */

#include "config.h"

#include <sys/types.h>
#include <sys/stat.h>
#include <sys/inotify.h>
#include <rpc/rpc.h>
#include <errno.h>
#include <limits.h>
#include <search.h>
#include <stdlib.h>
#include <string.h>
#include <syslog.h>
#include <time.h>
#include <unistd.h>

#include "backend.h"
#include "nfs.h"
#include "mount.h"
#include "fh.h"
#include "fh_cache.h"
#include "daemon.h"
#include "user.h"
#include "password.h"
#include "notify.h"

/* Not registered with anybody: from the range for private use. */
#define NOTIFY_PROGRAM 0x20554e46
#define NOTIFY_V3 3                     /* has to be 3 for the MOUNT check */
#define NOTIFYPROC_NULL 0
#define NOTIFYPROC_NEXT 1

#define SETTLE_MS 100           /* a save is several changes */
#define MAX_TOLD 500            /* changes in one reply */
#define MAX_PENDING 20000
#define PROBE ".unfsd-notify"   /* names that a helper checks the mount with */

#define WATCH_MASK (IN_MODIFY | IN_ATTRIB | IN_CREATE | IN_DELETE | \
                    IN_MOVED_FROM | IN_MOVED_TO | IN_ONLYDIR | IN_DONT_FOLLOW)

typedef struct {
    char *path;
    int is_new, is_dir, gone;
} change_t;

typedef struct watch {
    struct watch *next;
    int wd;
    char *path;
} watch_t;

typedef struct helper {
    struct helper *next;
    SVCXPRT *xprt;
    struct in6_addr addr;
    int port;                   /* of the mount it works through, once known */
    uint32 group;
    char *root;
    int waiting;                /* its call has no reply yet */
    void *pending;              /* tree of change_t */
    int n_pending;
    struct timespec since;      /* age of the oldest pending change */
    change_t *told[MAX_TOLD];   /* sorted by path */
    int n_told;
} helper_t;

typedef struct {
    char *path;
    struct {
        u_int len;
        char *val;
    } handles;
} next_args;

typedef struct {
    int status;
    uint32 group;
    struct {
        u_int len;
        char *val;
    } changes;
} next_res;

int opt_notify = FALSE;

static int ifd = -1;
static helper_t *helpers = NULL;
static watch_t *watches[1024];

static bool_t xdr_next_args(XDR * xdrs, next_args * args)
{
    return xdr_string(xdrs, &args->path, NFS_MAXPATHLEN) &&
           xdr_bytes(xdrs, &args->handles.val, &args->handles.len, 65536);
}

static bool_t xdr_next_res(XDR * xdrs, next_res * res)
{
    return xdr_int(xdrs, &res->status) && xdr_u_int(xdrs, &res->group) &&
           xdr_bytes(xdrs, &res->changes.val, &res->changes.len, ~0);
}

/*
 * pending changes
 */
static int compare(const void *a, const void *b)
{
    return strcmp(((const change_t *) a)->path, ((const change_t *) b)->path);
}

static int compare_told(const void *a, const void *b)
{
    return compare(*(change_t * const *) a, *(change_t * const *) b);
}

static void free_change(void *p)
{
    free(((change_t *) p)->path);
    free(p);
}

static void add_change(helper_t * h, const char *path, uint32_t mask)
{
    change_t *new, **found;

    if (h->n_pending >= MAX_PENDING)
        path = h->root;         /* have at least that one looked at again */
    if (h->n_pending == 0)
        clock_gettime(CLOCK_MONOTONIC, &h->since);

    new = calloc(1, sizeof(change_t));
    if (!new || !(new->path = strdup(path)) ||
        !(found = tsearch(new, &h->pending, compare))) {
        logmsg(LOG_CRIT, "Out of memory, change to %s not reported", path);
        return;
    }
    if (*found == new)
        h->n_pending++;
    else
        free_change(new);
    if (path == h->root)
        return;
    if (mask & (IN_CREATE | IN_MOVED_TO))
        (*found)->is_new = TRUE;
    (*found)->is_dir = (mask & IN_ISDIR) != 0;
}

static change_t *find_told(helper_t * h, const char *path)
{
    change_t key, *k = &key, **found;

    key.path = (char *) path;
    found = bsearch(&k, h->told, h->n_told, sizeof(k), compare_told);
    return found ? *found : NULL;
}

static void forget_told(helper_t * h)
{
    while (h->n_told > 0)
        free_change(h->told[--h->n_told]);
}

static int age_ms(const struct timespec *since)
{
    struct timespec now;

    clock_gettime(CLOCK_MONOTONIC, &now);
    return (now.tv_sec - since->tv_sec) * 1000 +
           (now.tv_nsec - since->tv_nsec) / 1000000;
}

/*
 * watched directories
 */
static void drop_watch(watch_t ** w)
{
    watch_t *gone = *w;

    *w = gone->next;
    free(gone->path);
    free(gone);
}

static void watch_dir(const char *path)
{
    static int warned = FALSE;
    watch_t **w;
    int wd = inotify_add_watch(ifd, path, WATCH_MASK);

    if (wd == -1) {
        if (errno == ENOSPC && !warned) {
            logmsg(LOG_WARNING,
                   "fs.inotify.max_user_watches is reached, not all changes are reported");
            warned = TRUE;
        }
        return;
    }
    for (w = &watches[wd % 1024]; *w && (*w)->wd != wd; w = &(*w)->next);
    if (*w && strcmp((*w)->path, path) == 0)
        return;
    if (*w)
        drop_watch(w);
    w = &watches[wd % 1024];
    watch_t *new = malloc(sizeof(watch_t));
    if (!new || !(new->path = strdup(path))) {
        free(new);
        return;
    }
    new->wd = wd;
    new->next = *w;
    *w = new;
}

/* A directory that was moved is watched again when a client looks at it. */
static void unwatch_tree(const char *path)
{
    size_t len = strlen(path);
    watch_t **w;
    int i;

    for (i = 0; i < 1024; i++)
        for (w = &watches[i]; *w;)
            if (strncmp((*w)->path, path, len) == 0 &&
                ((*w)->path[len] == '/' || (*w)->path[len] == 0)) {
                inotify_rm_watch(ifd, (*w)->wd);
                drop_watch(w);
            } else
                w = &(*w)->next;
}

/*
 * take in what inotify has; what happened to the paths in own is news to
 * everybody but the client that req is from
 */
static int same_client(helper_t * h, struct svc_req *req)
{
    struct in6_addr addr;

    /* The address isn't enough, there can be several behind one. */
    return !get_remote(req, &addr) && IN6_ARE_ADDR_EQUAL(&addr, &h->addr) &&
           (!h->port || h->port == get_port(req));
}

static void read_events(struct svc_req *req, char own[2][NFS_MAXPATHLEN])
{
    static char buf[65536]
    __attribute__ ((aligned(__alignof__(struct inotify_event))));
    char path[NFS_MAXPATHLEN + NAME_MAX + 2], *p;
    const struct inotify_event *ev;
    ssize_t len;
    watch_t **w;
    helper_t *h;
    size_t root;

    while ((len = read(ifd, buf, sizeof(buf))) > 0)
        for (p = buf; p < buf + len; p += sizeof(*ev) + ev->len) {
            ev = (const struct inotify_event *) p;
            if (ev->mask & IN_Q_OVERFLOW)
                for (h = helpers; h; h = h->next)
                    add_change(h, h->root, 0);
            for (w = &watches[ev->wd % 1024]; ev->wd > 0 && *w; w = &(*w)->next)
                if ((*w)->wd == ev->wd)
                    break;
            if (ev->wd <= 0 || !*w)
                continue;
            if (ev->mask & IN_IGNORED) {
                drop_watch(w);
                continue;
            }
            if (ev->len == 0)
                continue;
            snprintf(path, sizeof(path), "%s/%s", (*w)->path, ev->name);
            if ((ev->mask & IN_MOVED_FROM) && (ev->mask & IN_ISDIR))
                unwatch_tree(path);
            for (h = helpers; h; h = h->next) {
                root = strlen(h->root);
                if (strncmp(path, h->root, root) != 0 || path[root] != '/')
                    continue;
                if (req && (strcmp(path, own[0]) == 0 ||
                            strcmp(path, own[1]) == 0) && same_client(h, req))
                    continue;
                add_change(h, path, ev->mask);
            }
        }
}

/*
 * the paths that a request is about
 */
static void targets(struct svc_req *req, char *args,
                    char path[2][NFS_MAXPATHLEN])
{
    diropargs3 *what[2] = { NULL, NULL };
    nfs_fh3 *file = NULL;
    char *found;
    int i;

    path[0][0] = path[1][0] = 0;
    switch (req->rq_proc) {
        case NFSPROC3_SETATTR:
            file = &((SETATTR3args *) args)->object;
            break;
        case NFSPROC3_WRITE:
            file = &((WRITE3args *) args)->file;
            break;
        case NFSPROC3_LINK:
            file = &((LINK3args *) args)->file;
            what[1] = &((LINK3args *) args)->link;
            break;
        case NFSPROC3_RENAME:
            what[0] = &((RENAME3args *) args)->from;
            what[1] = &((RENAME3args *) args)->to;
            break;
        case NFSPROC3_LOOKUP:
        case NFSPROC3_CREATE:
        case NFSPROC3_MKDIR:
        case NFSPROC3_SYMLINK:
        case NFSPROC3_MKNOD:
        case NFSPROC3_REMOVE:
        case NFSPROC3_RMDIR:
            what[0] = (diropargs3 *) args;     /* the first of all of them */
            break;
        default:
            return;
    }
    switch_to_root();
    if (file && (found = fh_decomp(*file)))
        strcpy(path[0], found);
    for (i = 0; i < 2; i++)
        if (what[i] && (found = fh_decomp(what[i]->dir)) &&
            strlen(found) + strlen(what[i]->name) + 2 <= NFS_MAXPATHLEN)
            sprintf(path[i], "%s/%s", found, what[i]->name);
}

/*
 * the helper that a request comes from
 */
static helper_t *is_helper(struct svc_req *req)
{
    struct authunix_parms *auth = (struct authunix_parms *) req->rq_clntcred;
    helper_t *h;
    unsigned int i;

    if (req->rq_cred.oa_flavor == AUTH_UNIX)
        for (h = helpers; h; h = h->next)
            for (i = 0; i < auth->aup_len; i++)
                if (auth->aup_gids[i] == h->group)
                    return h;
    return NULL;
}

/*
 * a request from a helper: confirm what it was told, change nothing
 */
static char *confirm(helper_t * h, nfs_proc local, char *args,
                     struct svc_req *req)
{
    static union {
        nfsstat3 status;
        MKNOD3res mknod;        /* MKDIR3res is the same */
        RENAME3res rename;
    } done;
    static uint64 phantoms = 0;
    char path[2][NFS_MAXPATHLEN];
    LOOKUP3res *found;
    change_t *told;
    fattr3 *attr;
    int probe;

    targets(req, args, path);
    told = find_told(h, path[0]);
    memset(&done, 0, sizeof(done));
    done.status = NFS3ERR_ACCES;

    switch (req->rq_proc) {
        case NFSPROC3_SETATTR:
            if (told || strcmp(path[0], h->root) == 0)
                done.status = NFS3_OK;
            return (char *) &done;

        case NFSPROC3_MKNOD:
        case NFSPROC3_MKDIR:
            /* What is there now is what was created. */
            found = nfsproc3_lookup_3_svc((LOOKUP3args *) args, req);
            done.status = told ? found->status : NFS3ERR_ACCES;
            if (done.status == NFS3_OK) {
                done.mknod.MKNOD3res_u.resok.obj.handle_follows = TRUE;
                done.mknod.MKNOD3res_u.resok.obj.post_op_fh3_u.handle =
                    found->LOOKUP3res_u.resok.object;
                done.mknod.MKNOD3res_u.resok.obj_attributes =
                    found->LOOKUP3res_u.resok.obj_attributes;
            }
            return (char *) &done;

        case NFSPROC3_REMOVE:
        case NFSPROC3_RMDIR:
        case NFSPROC3_RENAME:  /* how a client removes a file it has open */
            found = nfsproc3_lookup_3_svc((LOOKUP3args *) args, req);
            if (told && told->gone && found->status == NFS3ERR_NOENT)
                done.status = NFS3_OK;
            return (char *) &done;

        case NFSPROC3_LOOKUP:
            /* A client only removes what exists. */
            found = nfsproc3_lookup_3_svc((LOOKUP3args *) args, req);
            probe = strncmp(((LOOKUP3args *) args)->what.name, PROBE,
                            sizeof(PROBE) - 1) == 0;
            if (found->status == NFS3ERR_NOENT && (probe || (told && told->gone))
                && found->LOOKUP3res_u.resok.dir_attributes.attributes_follow) {
                found->status = NFS3_OK;
                found->LOOKUP3res_u.resok.object =
                    ((LOOKUP3args *) args)->what.dir;
                found->LOOKUP3res_u.resok.obj_attributes =
                    found->LOOKUP3res_u.resok.dir_attributes;
                attr = &found->LOOKUP3res_u.resok.obj_attributes.
                       post_op_attr_u.attributes;
                if (probe || !told->is_dir) {
                    attr->type = NF3REG;
                    attr->nlink = 1;
                    attr->size = 0;
                }
                attr->fileid ^= ++phantoms << 40;
            }
            return (char *) found;

        case NFSPROC3_WRITE:
        case NFSPROC3_CREATE:
        case NFSPROC3_SYMLINK:
        case NFSPROC3_LINK:
            return (char *) &done;

        default:
            return local(args, req);
    }
}

/*
 * carry out an NFS request
 */
char *notify_call(nfs_proc local, char *args, struct svc_req *req)
{
    static uid_t uid = 0;
    static gid_t gid = 0;
    struct authunix_parms *auth = (struct authunix_parms *) req->rq_clntcred;
    char own[2][NFS_MAXPATHLEN], *result, *path;
    ACCESS3res *access;
    helper_t *h;

    if (ifd == -1)
        return local(args, req);

    h = is_helper(req);
    if (h) {
        h->port = get_port(req);
        /* With -s, files belong to whoever asks. Stay the last client. */
        auth->aup_uid = uid;
        auth->aup_gid = gid;
        return confirm(h, local, args, req);
    }
    if (req->rq_cred.oa_flavor == AUTH_UNIX) {
        uid = auth->aup_uid;
        gid = auth->aup_gid;
    }

    switch (req->rq_proc) {
        case NFSPROC3_ACCESS:
            /* Comes before anything that a client does with a directory. */
            result = local(args, req);
            access = (ACCESS3res *) result;
            if (access->status == NFS3_OK && access->ACCESS3res_u.resok.
                obj_attributes.post_op_attr_u.attributes.type == NF3DIR &&
                (path = fh_decomp(((ACCESS3args *) args)->object)))
                watch_dir(path);
            return result;

        case NFSPROC3_SETATTR:
        case NFSPROC3_WRITE:
        case NFSPROC3_CREATE:
        case NFSPROC3_MKDIR:
        case NFSPROC3_SYMLINK:
        case NFSPROC3_MKNOD:
        case NFSPROC3_REMOVE:
        case NFSPROC3_RMDIR:
        case NFSPROC3_RENAME:
        case NFSPROC3_LINK:
            if (!helpers)
                return local(args, req);
            targets(req, args, own);
            read_events(NULL, own);
            result = local(args, req);
            read_events(req, own);
            return result;

        default:
            return local(args, req);
    }
}

/*
 * tell a helper what is pending
 */
static void tell(helper_t * h)
{
    static char buf[32768];
    size_t len = 0, root = strlen(h->root) + 1;
    struct stat st;
    change_t *c;
    next_res res;
    int i, pass;

    switch_to_root();
    forget_told(h);
    while (h->pending && h->n_told < MAX_TOLD) {
        c = *(change_t **) h->pending;
        if (len + strlen(c->path) * 2 + 4 > sizeof(buf))
            break;
        len += strlen(c->path) * 2 + 4;
        tdelete(c, &h->pending, compare);
        h->n_pending--;
        h->told[h->n_told++] = c;
    }
    qsort(h->told, h->n_told, sizeof(c), compare_told);

    /* What is gone, from the bottom up, and then the rest, from the top down. */
    len = 0;
#define RECORD(what, c) \
    (len += 1 + sprintf(buf + len, "%c%s", what, \
                        strlen(c->path) < root ? "" : c->path + root))
    for (i = h->n_told - 1; i >= 0; i--) {
        c = h->told[i];
        c->gone = lstat(c->path, &st) == -1;
        if (c->gone)
            RECORD(c->is_dir ? '=' : '-', c);
    }
    for (pass = 0; pass < 2; pass++)
        for (i = 0; i < h->n_told; i++) {
            c = h->told[i];
            if (c->gone || lstat(c->path, &st) == -1)
                continue;
            if (pass == 0 && c->is_new)
                RECORD(S_ISDIR(st.st_mode) ? '/' : '+', c);
            /* not through a symlink, nor a FIFO, which would wait */
            if (pass == 1 && (S_ISREG(st.st_mode) ||
                              (S_ISDIR(st.st_mode) && !c->is_new)))
                RECORD('~', c);
        }

    res.status = MNT3_OK;
    res.group = h->group;
    res.changes.len = len;
    res.changes.val = buf;
    h->waiting = FALSE;
    if (!svc_sendreply(h->xprt, (xdrproc_t) xdr_next_res, (caddr_t) & res))
        logmsg(LOG_WARNING, "Unable to send changes");
}

int notify_fd(void)
{
    return ifd;
}

int notify_timeout(int ms)
{
    helper_t *h;
    int left;

    for (h = helpers; h; h = h->next)
        if (h->waiting && h->pending) {
            left = SETTLE_MS - age_ms(&h->since);
            if (left < ms)
                ms = left > 0 ? left : 0;
        }
    return ms;
}

void notify_run(void)
{
    char none[2][NFS_MAXPATHLEN] = { "", "" };
    helper_t *h;

    if (ifd == -1)
        return;
    read_events(NULL, none);
    for (h = helpers; h; h = h->next)
        if (h->waiting && h->pending && age_ms(&h->since) >= SETTLE_MS)
            tell(h);
}

/*
 * helpers come and go with their connection
 */
static struct xp_ops notify_ops;
static void (*real_destroy) (SVCXPRT *);

static void notify_destroy(SVCXPRT * xprt)
{
    helper_t **h, *gone;

    for (h = &helpers; *h; h = &(*h)->next)
        if ((*h)->xprt == xprt) {
            gone = *h;
            *h = gone->next;
            forget_told(gone);
            tdestroy(gone->pending, free_change);
            free(gone->root);
            free(gone);
            break;
        }
    real_destroy(xprt);
}

/* What a client watched before this server was started. */
static void watch_handles(const char *p, u_int len)
{
    const char *end = p + len;
    char dir[NFS_MAXPATHLEN], *path, *slash;
    nfs_fh3 fh;

    switch_to_root();
    while (p < end) {
        fh.data.data_len = (unsigned char) *p++;
        fh.data.data_val = (char *) p;
        if (fh.data.data_len > end - p)
            return;
        p += fh.data.data_len;
        /* fh_decode aborts on one that isn't valid, even within nfh_valid */
        if (fh.data.data_len < FH_MINLEN || fh.data.data_len > FH_MAXBUF ||
            (unsigned char) fh.data.data_val[FH_MINLEN - 1] !=
            fh.data.data_len - FH_MINLEN || !(path = fh_decomp(fh)))
            continue;
        strcpy(dir, path);
        if (!S_ISDIR(st_cache.st_mode) && (slash = strrchr(dir, '/')))
            *slash = 0;
        watch_dir(dir);
    }
}

static void notify_next(struct svc_req *req, SVCXPRT * transp,
                        next_args * args)
{
    helper_t *h;
    mountres3 *mnt;
    nfs_fh3 fh;
    char *root, nonce[32];
    next_res res;

    for (h = helpers; h; h = h->next)
        if (h->xprt == transp) {
            h->waiting = TRUE;
            return;
        }

    /* The first call on a connection. Who may mount may know. */
    memset(&res, 0, sizeof(res));
    switch_to_root();
    mnt = mountproc_mnt_3_svc(&args->path, req);
    res.status = mnt->fhs_status;
    if (res.status == MNT3_OK) {
        fh.data.data_len = mnt->mountres3_u.mountinfo.fhandle.fhandle3_len;
        fh.data.data_val = mnt->mountres3_u.mountinfo.fhandle.fhandle3_val;
        root = fh_decomp(fh);
        h = calloc(1, sizeof(helper_t));
        if (!root || !h || !(h->root = strdup(root)) ||
            get_remote(req, &h->addr) || backend_gen_nonce(nonce) < 0) {
            free(h);
            res.status = MNT3ERR_SERVERFAULT;
        } else {
            /* not one that anybody has, nor -1 */
            memcpy(&h->group, nonce, sizeof(h->group));
            h->group = (h->group | 0x80000000) & 0xfffffffe;
            h->xprt = transp;
            h->next = helpers;
            helpers = h;
            notify_ops = *transp->xp_ops;
            real_destroy = notify_ops.xp_destroy;
            notify_ops.xp_destroy = notify_destroy;
            transp->xp_ops = &notify_ops;
            watch_handles(args->handles.val, args->handles.len);
            res.group = h->group;
        }
    }
    svc_sendreply(transp, (xdrproc_t) xdr_next_res, (caddr_t) & res);
}

static void notify_program(struct svc_req *req, SVCXPRT * transp)
{
    next_args args;

    if (req->rq_proc == NOTIFYPROC_NULL) {
        svc_sendreply(transp, (xdrproc_t) xdr_void, NULL);
        return;
    }
    if (req->rq_proc != NOTIFYPROC_NEXT) {
        svcerr_noproc(transp);
        return;
    }
    memset(&args, 0, sizeof(args));
    if (!svc_getargs(transp, (xdrproc_t) xdr_next_args, (caddr_t) & args)) {
        svcerr_decode(transp);
        return;
    }
    notify_next(req, transp, &args);
    svc_freeargs(transp, (xdrproc_t) xdr_next_args, (caddr_t) & args);
}

void notify_init(SVCXPRT * transp)
{
    ifd = inotify_init1(IN_NONBLOCK | IN_CLOEXEC);
    if (ifd == -1 ||
        !svc_reg(transp, NOTIFY_PROGRAM, NOTIFY_V3, notify_program, NULL)) {
        perror("change notifications");
        daemon_exit(0);
    }
}
