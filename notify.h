/*
 * UNFS3 change notifications
 * see file LICENSE for license details
 */

#ifndef UNFS3_NOTIFY_H
#define UNFS3_NOTIFY_H

typedef char *(*nfs_proc)(char *, struct svc_req *);

extern int opt_notify;

void notify_init(SVCXPRT * transp);

/* carry out an NFS request */
char *notify_call(nfs_proc local, char *args, struct svc_req *req);

/* for the main loop */
int notify_fd(void);
int notify_timeout(int ms);
void notify_run(void);

#endif
