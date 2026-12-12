#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void fail_bench(const char *name) {
    fprintf(stderr, "BENCH_ERR %s errno=%d (%s)\n", name, errno, strerror(errno));
    fflush(stderr);
    _exit(1);
}

static void report(const char *name, uint64_t iters, uint64_t t0, uint64_t t1) {
    uint64_t total = t1 - t0;
    double ns_op = (double)total / (double)iters;
    printf("BENCH %s %llu %llu %.2f\n",
           name, (unsigned long long)iters, (unsigned long long)total, ns_op);
    fflush(stdout);
}

static void bring_up_loopback(void) {
    int ctl = socket(AF_INET, SOCK_DGRAM, 0);
    if (ctl < 0) return;
    struct ifreq ifr;
    memset(&ifr, 0, sizeof(ifr));
    strncpy(ifr.ifr_name, "lo", IFNAMSIZ - 1);
    struct sockaddr_in *sin = (struct sockaddr_in *)&ifr.ifr_addr;
    sin->sin_family = AF_INET;
    sin->sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    (void)ioctl(ctl, SIOCSIFADDR, &ifr);
    memset(&ifr, 0, sizeof(ifr));
    strncpy(ifr.ifr_name, "lo", IFNAMSIZ - 1);
    if (ioctl(ctl, SIOCGIFFLAGS, &ifr) == 0) {
        ifr.ifr_flags |= IFF_UP | IFF_RUNNING;
        (void)ioctl(ctl, SIOCSIFFLAGS, &ifr);
    }
    close(ctl);
}

static void setup_env(void) {
    mkdir("/proc", 0755);
    mkdir("/sys", 0755);
    mkdir("/tmp", 01777);
    (void)mount("proc", "/proc", "proc", 0, NULL);
    (void)mount("sysfs", "/sys", "sysfs", 0, NULL);
    (void)mount("tmpfs", "/tmp", "tmpfs", 0, NULL);
    bring_up_loopback();
}

static void write_all(int fd, const void *buf, size_t len, const char *name) {
    const unsigned char *p = (const unsigned char *)buf;
    size_t done = 0;
    while (done < len) {
        ssize_t n = write(fd, p + done, len - done);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            fail_bench(name);
        }
        done += (size_t)n;
    }
}

static void read_all(int fd, void *buf, size_t len, const char *name) {
    unsigned char *p = (unsigned char *)buf;
    size_t done = 0;
    while (done < len) {
        ssize_t n = read(fd, p + done, len - done);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            fail_bench(name);
        }
        done += (size_t)n;
    }
}

static void *noop_thread(void *arg) {
    (void)arg;
    return NULL;
}

/* Per-side futex outcome counters. Both kernels must be shown to run the
 * benchmark in the same regime: a wait that returns 0 really slept and was
 * woken; EAGAIN means the value had already changed (no sleep); a wake returns
 * how many waiters it woke. Any other errno fails the benchmark. */
struct futex_pp_stats {
    uint64_t wait_slept, wait_eagain, wait_eintr, wake_calls, wake_woke;
};

struct futex_pp_ctx {
    _Atomic uint32_t turn;
    uint64_t iters;
    struct futex_pp_stats worker;
    int worker_err;
};

static int futex_wait_counted(_Atomic uint32_t *addr, uint32_t val, struct futex_pp_stats *st) {
    long r = syscall(SYS_futex, (uint32_t *)addr, FUTEX_WAIT | FUTEX_PRIVATE_FLAG, val, NULL, NULL, 0);
    if (r == 0) { st->wait_slept++; return 0; }
    if (errno == EAGAIN) { st->wait_eagain++; return 0; }
    if (errno == EINTR) { st->wait_eintr++; return 0; }
    return errno;
}

static int futex_wake_counted(_Atomic uint32_t *addr, struct futex_pp_stats *st) {
    long r = syscall(SYS_futex, (uint32_t *)addr, FUTEX_WAKE | FUTEX_PRIVATE_FLAG, 1, NULL, NULL, 0);
    if (r < 0) return errno;
    st->wake_calls++;
    st->wake_woke += (uint64_t)r;
    return 0;
}

static void *futex_pp_worker(void *arg) {
    struct futex_pp_ctx *ctx = (struct futex_pp_ctx *)arg;
    for (uint64_t i = 0; i < ctx->iters; i++) {
        while (atomic_load_explicit(&ctx->turn, memory_order_acquire) != 1) {
            int e = futex_wait_counted(&ctx->turn, 0, &ctx->worker);
            if (e) { ctx->worker_err = e; return NULL; }
        }
        atomic_store_explicit(&ctx->turn, 0, memory_order_release);
        int e = futex_wake_counted(&ctx->turn, &ctx->worker);
        if (e) { ctx->worker_err = e; return NULL; }
    }
    return NULL;
}

int main(void) {
    setup_env();

    /* 1. tmpfs_rw_64k: 64KB pwrite + 64KB pread on /tmp file */
    {
        const uint64_t iters = 2000;
        static unsigned char wbuf[65536];
        static unsigned char rbuf[65536];
        memset(wbuf, 0x3c, sizeof(wbuf));
        int fd = open("/tmp/bench_rw64k", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd < 0) fail_bench("tmpfs_rw_64k");
        if (pwrite(fd, wbuf, sizeof(wbuf), 0) != (ssize_t)sizeof(wbuf))
            fail_bench("tmpfs_rw_64k");
        for (int w = 0; w < 20; w++) {
            if (pwrite(fd, wbuf, sizeof(wbuf), 0) != (ssize_t)sizeof(wbuf))
                fail_bench("tmpfs_rw_64k");
            if (pread(fd, rbuf, sizeof(rbuf), 0) != (ssize_t)sizeof(rbuf))
                fail_bench("tmpfs_rw_64k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (pwrite(fd, wbuf, sizeof(wbuf), 0) != (ssize_t)sizeof(wbuf))
                fail_bench("tmpfs_rw_64k");
            if (pread(fd, rbuf, sizeof(rbuf), 0) != (ssize_t)sizeof(rbuf))
                fail_bench("tmpfs_rw_64k");
        }
        uint64_t t1 = now_ns();
        close(fd);
        unlink("/tmp/bench_rw64k");
        report("tmpfs_rw_64k", iters, t0, t1);
    }

    /* 2. fork_cow_fault: fork with 1MB resident anon mem + child CoW-writes 64 pages */
    {
        const uint64_t iters = 80;
        const size_t sz = 1024 * 1024;
        unsigned char *buf = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (buf == MAP_FAILED) fail_bench("fork_cow_fault");
        for (size_t off = 0; off < sz; off += 4096) buf[off] = 0x55;
        for (int w = 0; w < 3; w++) {
            pid_t pid = fork();
            if (pid < 0) fail_bench("fork_cow_fault");
            if (pid == 0) {
                for (size_t p = 0; p < 64; p++) buf[p * 4096] = 0xaa;
                _exit(0);
            }
            int st = 0;
            if (waitpid(pid, &st, 0) != pid) fail_bench("fork_cow_fault");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            pid_t pid = fork();
            if (pid < 0) fail_bench("fork_cow_fault");
            if (pid == 0) {
                for (size_t p = 0; p < 64; p++) buf[p * 4096] = (unsigned char)i;
                _exit(0);
            }
            int st = 0;
            if (waitpid(pid, &st, 0) != pid) fail_bench("fork_cow_fault");
        }
        uint64_t t1 = now_ns();
        munmap(buf, sz);
        report("fork_cow_fault", iters, t0, t1);
    }

    /* 3. futex_pingpong: 2-thread FUTEX_WAIT / FUTEX_WAKE roundtrip */
    {
        const uint64_t warmup = 100;
        const uint64_t iters = 3000;
        struct futex_pp_ctx ctx;
        memset(&ctx, 0, sizeof(ctx));
        atomic_init(&ctx.turn, 0);
        ctx.iters = warmup + iters;
        struct futex_pp_stats main_st;
        memset(&main_st, 0, sizeof(main_st));
        pthread_t th;
        if (pthread_create(&th, NULL, futex_pp_worker, &ctx) != 0)
            fail_bench("futex_pingpong");
        for (uint64_t w = 0; w < warmup; w++) {
            atomic_store_explicit(&ctx.turn, 1, memory_order_release);
            if (futex_wake_counted(&ctx.turn, &main_st)) fail_bench("futex_pingpong");
            while (atomic_load_explicit(&ctx.turn, memory_order_acquire) != 0) {
                if (futex_wait_counted(&ctx.turn, 1, &main_st)) fail_bench("futex_pingpong");
            }
        }
        memset(&main_st, 0, sizeof(main_st));
        struct futex_pp_stats worker_before = ctx.worker;
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            atomic_store_explicit(&ctx.turn, 1, memory_order_release);
            if (futex_wake_counted(&ctx.turn, &main_st)) fail_bench("futex_pingpong");
            while (atomic_load_explicit(&ctx.turn, memory_order_acquire) != 0) {
                if (futex_wait_counted(&ctx.turn, 1, &main_st)) fail_bench("futex_pingpong");
            }
        }
        uint64_t t1 = now_ns();
        if (pthread_join(th, NULL) != 0 || ctx.worker_err != 0) fail_bench("futex_pingpong");
        report("futex_pingpong", iters, t0, t1);
        /* Worker counters include the warmup; subtract the snapshot taken at t0
         * (racy by at most one iteration, which is noise at 3000). */
        printf("BENCH_STAT futex_pingpong main_wait_slept=%llu main_wait_eagain=%llu main_wait_eintr=%llu "
               "main_wake_calls=%llu main_wake_woke=%llu worker_wait_slept=%llu worker_wait_eagain=%llu "
               "worker_wake_woke=%llu\n",
               (unsigned long long)main_st.wait_slept, (unsigned long long)main_st.wait_eagain,
               (unsigned long long)main_st.wait_eintr, (unsigned long long)main_st.wake_calls,
               (unsigned long long)main_st.wake_woke,
               (unsigned long long)(ctx.worker.wait_slept - worker_before.wait_slept),
               (unsigned long long)(ctx.worker.wait_eagain - worker_before.wait_eagain),
               (unsigned long long)(ctx.worker.wake_woke - worker_before.wake_woke));
        fflush(stdout);
    }

    /* 4. clone_thread_join: pthread_create + pthread_join */
    {
        const uint64_t iters = 400;
        for (int w = 0; w < 10; w++) {
            pthread_t th;
            if (pthread_create(&th, NULL, noop_thread, NULL) != 0)
                fail_bench("clone_thread_join");
            if (pthread_join(th, NULL) != 0)
                fail_bench("clone_thread_join");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            pthread_t th;
            if (pthread_create(&th, NULL, noop_thread, NULL) != 0)
                fail_bench("clone_thread_join");
            if (pthread_join(th, NULL) != 0)
                fail_bench("clone_thread_join");
        }
        uint64_t t1 = now_ns();
        report("clone_thread_join", iters, t0, t1);
    }

    /* 5. tcp_connect_close: loopback TCP connect + accept + close */
    {
        const uint64_t iters = 800;
        int lfd = socket(AF_INET, SOCK_STREAM, 0);
        if (lfd < 0) fail_bench("tcp_connect_close");
        int one = 1;
        setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        addr.sin_port = 0;
        if (bind(lfd, (struct sockaddr *)&addr, sizeof(addr)) != 0)
            fail_bench("tcp_connect_close");
        socklen_t alen = sizeof(addr);
        if (getsockname(lfd, (struct sockaddr *)&addr, &alen) != 0)
            fail_bench("tcp_connect_close");
        if (listen(lfd, 64) != 0) fail_bench("tcp_connect_close");
        for (int w = 0; w < 20; w++) {
            int cfd = socket(AF_INET, SOCK_STREAM, 0);
            if (cfd < 0) fail_bench("tcp_connect_close");
            if (connect(cfd, (struct sockaddr *)&addr, sizeof(addr)) != 0)
                fail_bench("tcp_connect_close");
            int sfd = accept(lfd, NULL, NULL);
            if (sfd < 0) fail_bench("tcp_connect_close");
            close(cfd);
            close(sfd);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            int cfd = socket(AF_INET, SOCK_STREAM, 0);
            if (cfd < 0) fail_bench("tcp_connect_close");
            if (connect(cfd, (struct sockaddr *)&addr, sizeof(addr)) != 0)
                fail_bench("tcp_connect_close");
            int sfd = accept(lfd, NULL, NULL);
            if (sfd < 0) fail_bench("tcp_connect_close");
            close(cfd);
            close(sfd);
        }
        uint64_t t1 = now_ns();
        close(lfd);
        report("tcp_connect_close", iters, t0, t1);
    }

    /* 6. epoll_ctl_churn: epoll_ctl ADD + MOD + DEL on pipe fd */
    {
        const uint64_t iters = 10000;
        int ep = epoll_create1(0);
        int pfd[2];
        if (ep < 0 || pipe(pfd) != 0) fail_bench("epoll_ctl_churn");
        struct epoll_event ev;
        ev.events = EPOLLIN;
        ev.data.fd = pfd[0];
        for (int w = 0; w < 100; w++) {
            ev.events = EPOLLIN;
            if (epoll_ctl(ep, EPOLL_CTL_ADD, pfd[0], &ev) != 0) fail_bench("epoll_ctl_churn");
            ev.events = EPOLLIN | EPOLLET;
            if (epoll_ctl(ep, EPOLL_CTL_MOD, pfd[0], &ev) != 0) fail_bench("epoll_ctl_churn");
            if (epoll_ctl(ep, EPOLL_CTL_DEL, pfd[0], NULL) != 0) fail_bench("epoll_ctl_churn");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            ev.events = EPOLLIN;
            if (epoll_ctl(ep, EPOLL_CTL_ADD, pfd[0], &ev) != 0) fail_bench("epoll_ctl_churn");
            ev.events = EPOLLIN | EPOLLET;
            if (epoll_ctl(ep, EPOLL_CTL_MOD, pfd[0], &ev) != 0) fail_bench("epoll_ctl_churn");
            if (epoll_ctl(ep, EPOLL_CTL_DEL, pfd[0], NULL) != 0) fail_bench("epoll_ctl_churn");
        }
        uint64_t t1 = now_ns();
        close(pfd[0]);
        close(pfd[1]);
        close(ep);
        report("epoll_ctl_churn", iters, t0, t1);
    }

    /* 7. deep_path_stat: 6-component path walk + relative symlink stat */
    {
        const uint64_t iters = 10000;
        mkdir("/tmp/d1", 0755);
        mkdir("/tmp/d1/d2", 0755);
        mkdir("/tmp/d1/d2/d3", 0755);
        mkdir("/tmp/d1/d2/d3/d4", 0755);
        mkdir("/tmp/d1/d2/d3/d4/d5", 0755);
        int fd = open("/tmp/d1/d2/d3/d4/d5/target", O_CREAT | O_RDWR, 0644);
        if (fd < 0) fail_bench("deep_path_stat");
        close(fd);
        if (symlink("target", "/tmp/d1/d2/d3/d4/d5/link") != 0)
            fail_bench("deep_path_stat");
        struct stat st;
        for (int w = 0; w < 100; w++) {
            if (stat("/tmp/d1/d2/d3/d4/d5/link", &st) != 0) fail_bench("deep_path_stat");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (stat("/tmp/d1/d2/d3/d4/d5/link", &st) != 0) fail_bench("deep_path_stat");
        }
        uint64_t t1 = now_ns();
        unlink("/tmp/d1/d2/d3/d4/d5/link");
        unlink("/tmp/d1/d2/d3/d4/d5/target");
        rmdir("/tmp/d1/d2/d3/d4/d5");
        rmdir("/tmp/d1/d2/d3/d4");
        rmdir("/tmp/d1/d2/d3");
        rmdir("/tmp/d1/d2");
        rmdir("/tmp/d1");
        report("deep_path_stat", iters, t0, t1);
    }

    /* 8. sigprocmask_rr: rt_sigprocmask BLOCK + UNBLOCK roundtrip */
    {
        const uint64_t iters = 30000;
        sigset_t set, old;
        sigemptyset(&set);
        sigaddset(&set, SIGUSR1);
        for (int w = 0; w < 200; w++) {
            if (sigprocmask(SIG_BLOCK, &set, &old) != 0) fail_bench("sigprocmask_rr");
            if (sigprocmask(SIG_SETMASK, &old, NULL) != 0) fail_bench("sigprocmask_rr");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (sigprocmask(SIG_BLOCK, &set, &old) != 0) fail_bench("sigprocmask_rr");
            if (sigprocmask(SIG_SETMASK, &old, NULL) != 0) fail_bench("sigprocmask_rr");
        }
        uint64_t t1 = now_ns();
        report("sigprocmask_rr", iters, t0, t1);
    }

    /* 9. dup_fcntl_close: F_DUPFD_CLOEXEC + F_GETFL + F_SETFL + close */
    {
        const uint64_t iters = 15000;
        int pfd[2];
        if (pipe(pfd) != 0) fail_bench("dup_fcntl_close");
        for (int w = 0; w < 100; w++) {
            int nfd = fcntl(pfd[0], F_DUPFD_CLOEXEC, 10);
            if (nfd < 0) fail_bench("dup_fcntl_close");
            int fl = fcntl(nfd, F_GETFL);
            if (fl < 0) fail_bench("dup_fcntl_close");
            if (fcntl(nfd, F_SETFL, fl | O_NONBLOCK) != 0) fail_bench("dup_fcntl_close");
            close(nfd);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            int nfd = fcntl(pfd[0], F_DUPFD_CLOEXEC, 10);
            if (nfd < 0) fail_bench("dup_fcntl_close");
            int fl = fcntl(nfd, F_GETFL);
            if (fl < 0) fail_bench("dup_fcntl_close");
            if (fcntl(nfd, F_SETFL, fl | O_NONBLOCK) != 0) fail_bench("dup_fcntl_close");
            close(nfd);
        }
        uint64_t t1 = now_ns();
        close(pfd[0]);
        close(pfd[1]);
        report("dup_fcntl_close", iters, t0, t1);
    }

    /* 10. sendmsg_scm_rights: Unix SCM_RIGHTS FD passing roundtrip */
    {
        const uint64_t iters = 5000;
        int sv[2], pfd[2];
        if (socketpair(AF_UNIX, SOCK_DGRAM, 0, sv) != 0) fail_bench("sendmsg_scm_rights");
        if (pipe(pfd) != 0) fail_bench("sendmsg_scm_rights");
        char data = 'x';
        struct iovec iov = { .iov_base = &data, .iov_len = 1 };
        union {
            struct cmsghdr cm;
            char buf[CMSG_SPACE(sizeof(int))];
        } sctrl, rctrl;
        for (int w = 0; w < 50; w++) {
            memset(&sctrl, 0, sizeof(sctrl));
            struct msghdr smsg = {0};
            smsg.msg_iov = &iov;
            smsg.msg_iovlen = 1;
            smsg.msg_control = sctrl.buf;
            smsg.msg_controllen = sizeof(sctrl.buf);
            struct cmsghdr *cm = CMSG_FIRSTHDR(&smsg);
            cm->cmsg_level = SOL_SOCKET;
            cm->cmsg_type = SCM_RIGHTS;
            cm->cmsg_len = CMSG_LEN(sizeof(int));
            memcpy(CMSG_DATA(cm), &pfd[0], sizeof(int));
            if (sendmsg(sv[0], &smsg, 0) != 1) fail_bench("sendmsg_scm_rights");
            struct msghdr rmsg = {0};
            rmsg.msg_iov = &iov;
            rmsg.msg_iovlen = 1;
            rmsg.msg_control = rctrl.buf;
            rmsg.msg_controllen = sizeof(rctrl.buf);
            if (recvmsg(sv[1], &rmsg, 0) != 1) fail_bench("sendmsg_scm_rights");
            struct cmsghdr *rcm = CMSG_FIRSTHDR(&rmsg);
            if (!rcm || rcm->cmsg_type != SCM_RIGHTS) fail_bench("sendmsg_scm_rights");
            int rfd = -1;
            memcpy(&rfd, CMSG_DATA(rcm), sizeof(int));
            if (rfd < 0) fail_bench("sendmsg_scm_rights");
            close(rfd);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            memset(&sctrl, 0, sizeof(sctrl));
            struct msghdr smsg = {0};
            smsg.msg_iov = &iov;
            smsg.msg_iovlen = 1;
            smsg.msg_control = sctrl.buf;
            smsg.msg_controllen = sizeof(sctrl.buf);
            struct cmsghdr *cm = CMSG_FIRSTHDR(&smsg);
            cm->cmsg_level = SOL_SOCKET;
            cm->cmsg_type = SCM_RIGHTS;
            cm->cmsg_len = CMSG_LEN(sizeof(int));
            memcpy(CMSG_DATA(cm), &pfd[0], sizeof(int));
            if (sendmsg(sv[0], &smsg, 0) != 1) fail_bench("sendmsg_scm_rights");
            struct msghdr rmsg = {0};
            rmsg.msg_iov = &iov;
            rmsg.msg_iovlen = 1;
            rmsg.msg_control = rctrl.buf;
            rmsg.msg_controllen = sizeof(rctrl.buf);
            if (recvmsg(sv[1], &rmsg, 0) != 1) fail_bench("sendmsg_scm_rights");
            struct cmsghdr *rcm = CMSG_FIRSTHDR(&rmsg);
            if (!rcm || rcm->cmsg_type != SCM_RIGHTS) fail_bench("sendmsg_scm_rights");
            int rfd = -1;
            memcpy(&rfd, CMSG_DATA(rcm), sizeof(int));
            if (rfd < 0) fail_bench("sendmsg_scm_rights");
            close(rfd);
        }
        uint64_t t1 = now_ns();
        close(pfd[0]);
        close(pfd[1]);
        close(sv[0]);
        close(sv[1]);
        report("sendmsg_scm_rights", iters, t0, t1);
    }

    /* 11. select_16fd: select() over 16 pipe FDs (1 ready, timeout 0) */
    {
        const uint64_t iters = 15000;
        int pfds[16][2];
        int maxfd = 0;
        fd_set base;
        FD_ZERO(&base);
        for (int k = 0; k < 16; k++) {
            if (pipe(pfds[k]) != 0) fail_bench("select_16fd");
            FD_SET(pfds[k][0], &base);
            if (pfds[k][0] > maxfd) maxfd = pfds[k][0];
        }
        char b = 1;
        write_all(pfds[7][1], &b, 1, "select_16fd");
        for (int w = 0; w < 100; w++) {
            fd_set rfds = base;
            struct timeval tv = {0, 0};
            if (select(maxfd + 1, &rfds, NULL, NULL, &tv) != 1)
                fail_bench("select_16fd");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            fd_set rfds = base;
            struct timeval tv = {0, 0};
            if (select(maxfd + 1, &rfds, NULL, NULL, &tv) != 1)
                fail_bench("select_16fd");
        }
        uint64_t t1 = now_ns();
        for (int k = 0; k < 16; k++) {
            close(pfds[k][0]);
            close(pfds[k][1]);
        }
        report("select_16fd", iters, t0, t1);
    }

    /* 12. mmap_file_read: MAP_SHARED mmap(64KB) on tmpfs + fault 16 pages + munmap */
    {
        const uint64_t iters = 1000;
        const size_t sz = 65536;
        static unsigned char initbuf[65536];
        memset(initbuf, 0x7a, sizeof(initbuf));
        int fd = open("/tmp/bench_mmap_file", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd < 0) fail_bench("mmap_file_read");
        if (pwrite(fd, initbuf, sz, 0) != (ssize_t)sz) fail_bench("mmap_file_read");
        volatile uint64_t sink = 0;
        for (int w = 0; w < 20; w++) {
            unsigned char *p = mmap(NULL, sz, PROT_READ, MAP_SHARED, fd, 0);
            if (p == MAP_FAILED) fail_bench("mmap_file_read");
            for (size_t off = 0; off < sz; off += 4096) sink += p[off];
            if (munmap(p, sz) != 0) fail_bench("mmap_file_read");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            unsigned char *p = mmap(NULL, sz, PROT_READ, MAP_SHARED, fd, 0);
            if (p == MAP_FAILED) fail_bench("mmap_file_read");
            for (size_t off = 0; off < sz; off += 4096) sink += p[off];
            if (munmap(p, sz) != 0) fail_bench("mmap_file_read");
        }
        uint64_t t1 = now_ns();
        (void)sink;
        close(fd);
        unlink("/tmp/bench_mmap_file");
        report("mmap_file_read", iters, t0, t1);
    }

    printf("BENCH_DONE\n");
    fflush(stdout);
    (void)read_all;
    return 0;
}
