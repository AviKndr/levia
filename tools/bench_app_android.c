// SPDX-License-Identifier: Apache-2.0
// Tier 3 App C: 64-bit Android-style multi-threaded service/client workload:
// memfd shared buffer transfer + epoll event loop + Binder or Unix SCM_RIGHTS + ext4 state checkpoints.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

struct worker_arg {
    int efd_req;
    int efd_rsp;
    int stop;
    void *shm;
    size_t shm_len;
};

static void *render_worker(void *arg) {
    struct worker_arg *w = (struct worker_arg *)arg;
    int ep = epoll_create1(0);
    struct epoll_event ev = { .events = EPOLLIN, .data.fd = w->efd_req };
    epoll_ctl(ep, EPOLL_CTL_ADD, w->efd_req, &ev);
    for (;;) {
        struct epoll_event out[4];
        int n = epoll_wait(ep, out, 4, 1000);
        if (n <= 0) break;
        uint64_t v = 0;
        if (read(w->efd_req, &v, 8) != 8) break;
        if (w->stop || v == 0xffffffffULL) break;
        /* Touch first & middle 4K pages of shared frame buffer */
        volatile uint32_t *p = (volatile uint32_t *)w->shm;
        p[1] = p[0] ^ 0xa5a55a5aU;
        uint64_t ack = 1;
        if (write(w->efd_rsp, &ack, 8) != 8) break;
    }
    close(ep);
    return NULL;
}

int main(int argc, char **argv) {
    const char *state_dir = (argc > 1) ? argv[1] : "/tmp";
    int frames = (argc > 2) ? atoi(argv[2]) : 400;
    if (frames < 20) frames = 20;

    int mfd = memfd_create("android_gralloc_buf", MFD_CLOEXEC);
    if (mfd < 0) { perror("memfd_create"); return 1; }
    size_t bufsz = 65536;
    if (ftruncate(mfd, (off_t)bufsz) != 0) { perror("ftruncate"); return 1; }

    /* Pass buffer FD across AF_UNIX SCM_RIGHTS like SurfaceFlinger BufferQueue handoff */
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) { perror("socketpair"); return 1; }
    char ctrl[CMSG_SPACE(sizeof(int))];
    char dummy = 'B';
    struct iovec iov = { .iov_base = &dummy, .iov_len = 1 };
    struct msghdr msg;
    memset(&msg, 0, sizeof(msg));
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = ctrl;
    msg.msg_controllen = sizeof(ctrl);
    struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
    cmsg->cmsg_level = SOL_SOCKET;
    cmsg->cmsg_type = SCM_RIGHTS;
    cmsg->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(cmsg), &mfd, sizeof(int));
    if (sendmsg(sv[0], &msg, 0) != 1) { perror("sendmsg"); return 1; }

    char rdummy = 0;
    struct iovec riov = { .iov_base = &rdummy, .iov_len = 1 };
    char rctrl[CMSG_SPACE(sizeof(int))];
    struct msghdr rmsg;
    memset(&rmsg, 0, sizeof(rmsg));
    rmsg.msg_iov = &riov;
    rmsg.msg_iovlen = 1;
    rmsg.msg_control = rctrl;
    rmsg.msg_controllen = sizeof(rctrl);
    if (recvmsg(sv[1], &rmsg, 0) != 1) { perror("recvmsg"); return 1; }
    int rx_mfd = -1;
    struct cmsghdr *rcmsg = CMSG_FIRSTHDR(&rmsg);
    if (rcmsg && rcmsg->cmsg_type == SCM_RIGHTS) memcpy(&rx_mfd, CMSG_DATA(rcmsg), sizeof(int));
    if (rx_mfd < 0) { fprintf(stderr, "missing SCM_RIGHTS fd\n"); return 1; }
    close(sv[0]);
    close(sv[1]);

    void *tx_map = mmap(NULL, bufsz, PROT_READ | PROT_WRITE, MAP_SHARED, mfd, 0);
    void *rx_map = mmap(NULL, bufsz, PROT_READ | PROT_WRITE, MAP_SHARED, rx_mfd, 0);
    if (tx_map == MAP_FAILED || rx_map == MAP_FAILED) { perror("mmap"); return 1; }

    struct worker_arg wa = {
        .efd_req = eventfd(0, EFD_CLOEXEC),
        .efd_rsp = eventfd(0, EFD_CLOEXEC),
        .stop = 0,
        .shm = rx_map,
        .shm_len = bufsz,
    };
    pthread_t th;
    if (pthread_create(&th, NULL, render_worker, &wa) != 0) { perror("pthread_create"); return 1; }

    int rep = epoll_create1(0);
    struct epoll_event ev = { .events = EPOLLIN, .data.fd = wa.efd_rsp };
    epoll_ctl(rep, EPOLL_CTL_ADD, wa.efd_rsp, &ev);

    char ckpt_path[256];
    snprintf(ckpt_path, sizeof(ckpt_path), "%s/app_c_state.bin", state_dir);

    uint64_t *rtts = calloc((size_t)frames, sizeof(uint64_t));
    uint64_t t_all0 = now_ns();
    for (int f = -20; f < frames; f++) {
        uint64_t t0 = now_ns();
        volatile uint32_t *tp = (volatile uint32_t *)tx_map;
        tp[0] = (uint32_t)(f + 100);
        uint64_t go = 1;
        if (write(wa.efd_req, &go, 8) != 8) { fprintf(stderr, "req write err\n"); return 1; }
        struct epoll_event out[2];
        if (epoll_wait(rep, out, 2, 1000) != 1) { fprintf(stderr, "rsp epoll err\n"); return 1; }
        uint64_t ack = 0;
        if (read(wa.efd_rsp, &ack, 8) != 8) { fprintf(stderr, "rsp read err\n"); return 1; }
        if (tp[1] != ((uint32_t)(f + 100) ^ 0xa5a55a5aU)) { fprintf(stderr, "shm mismatch\n"); return 1; }
        if (f >= 0 && (f % 40) == 39) {
            int cfd = open(ckpt_path, O_CREAT | O_RDWR | O_TRUNC, 0644);
            if (cfd >= 0) {
                uint64_t st[4] = { (uint64_t)f, tp[0], tp[1], ack };
                (void)write(cfd, st, sizeof(st));
                (void)fdatasync(cfd);
                close(cfd);
            }
        }
        uint64_t t1 = now_ns();
        if (f >= 0) rtts[f] = t1 - t0;
    }
    uint64_t t_all1 = now_ns();

    wa.stop = 1;
    uint64_t stop_v = 0xffffffffULL;
    (void)write(wa.efd_req, &stop_v, 8);
    pthread_join(th, NULL);
    close(rep);
    close(wa.efd_req);
    close(wa.efd_rsp);
    munmap(tx_map, bufsz);
    munmap(rx_map, bufsz);
    close(rx_mfd);
    close(mfd);
    unlink(ckpt_path);

    qsort(rtts, (size_t)frames, sizeof(uint64_t), cmp_u64);
    double total_ms = (double)(t_all1 - t_all0) / 1e6;
    double ops_s = (double)frames * 1e9 / (double)(t_all1 - t_all0);
    double p50_us = (double)rtts[frames / 2] / 1e3;
    double p95_us = (double)rtts[(frames * 95) / 100] / 1e3;
    double p99_us = (double)rtts[(frames * 99) / 100] / 1e3;
    printf("APP_C_RESULT frames=%d ops_s=%.1f p50_us=%.2f p95_us=%.2f p99_us=%.2f total_ms=%.2f ok=1\n",
           frames, ops_s, p50_us, p95_us, p99_us, total_ms);
    free(rtts);
    return 0;
}
