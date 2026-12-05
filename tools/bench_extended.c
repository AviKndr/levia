#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <linux/reboot.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void fail_bench(const char *name) {
    printf("BENCH_ERR %s %d\n", name, errno);
    fflush(stdout);
    if (!getenv("LEVIA_NO_REBOOT")) {
        syscall(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_POWER_OFF, 0);
    }
    _exit(1);
}

static void report(const char *name, uint64_t iters, uint64_t t0, uint64_t t1) {
    uint64_t total = t1 >= t0 ? (t1 - t0) : 0;
    double per_op = iters ? ((double)total / (double)iters) : 0.0;
    printf("BENCH %s %llu %llu %.2f\n",
           name,
           (unsigned long long)iters,
           (unsigned long long)total,
           per_op);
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

static volatile sig_atomic_t g_sig_hits = 0;
static void usr1_handler(int sig) {
    (void)sig;
    g_sig_hits++;
}

static void write_all(int fd, const void *buf, size_t len, const char *name) {
    const char *p = (const char *)buf;
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, p + off, len - off);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            fail_bench(name);
        }
        off += (size_t)n;
    }
}

static void read_all(int fd, void *buf, size_t len, const char *name) {
    char *p = (char *)buf;
    size_t off = 0;
    while (off < len) {
        ssize_t n = read(fd, p + off, len - off);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            fail_bench(name);
        }
        off += (size_t)n;
    }
}

static void setup_tcp_pair(int *srv_fd, int *cli_fd, const char *name) {
    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    if (lfd < 0) fail_bench(name);
    int one = 1;
    setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = 0;
    if (bind(lfd, (struct sockaddr *)&addr, sizeof(addr)) != 0) fail_bench(name);
    if (listen(lfd, 8) != 0) fail_bench(name);
    socklen_t alen = sizeof(addr);
    if (getsockname(lfd, (struct sockaddr *)&addr, &alen) != 0) fail_bench(name);

    int cfd = socket(AF_INET, SOCK_STREAM, 0);
    if (cfd < 0) fail_bench(name);
    if (connect(cfd, (struct sockaddr *)&addr, alen) != 0) fail_bench(name);
    int afd = accept(lfd, NULL, NULL);
    if (afd < 0) fail_bench(name);
    close(lfd);

    setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    setsockopt(afd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    int bufsize = 262144;
    setsockopt(cfd, SOL_SOCKET, SO_SNDBUF, &bufsize, sizeof(bufsize));
    setsockopt(cfd, SOL_SOCKET, SO_RCVBUF, &bufsize, sizeof(bufsize));
    setsockopt(afd, SOL_SOCKET, SO_SNDBUF, &bufsize, sizeof(bufsize));
    setsockopt(afd, SOL_SOCKET, SO_RCVBUF, &bufsize, sizeof(bufsize));
    *srv_fd = afd;
    *cli_fd = cfd;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    bring_up_loopback();
    (void)mount("tmpfs", "/tmp", "tmpfs", 0, NULL);

    /* 1. tcp_loopback_rr: 64-byte TCP loopback ping-pong (1-way send+recv) */
    {
        const uint64_t iters = 3000;
        int a = -1, b = -1;
        setup_tcp_pair(&a, &b, "tcp_loopback_rr");
        char pkt[64];
        memset(pkt, 0x5a, sizeof(pkt));
        for (int w = 0; w < 50; w++) {
            write_all(a, pkt, sizeof(pkt), "tcp_loopback_rr");
            read_all(b, pkt, sizeof(pkt), "tcp_loopback_rr");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            write_all(a, pkt, sizeof(pkt), "tcp_loopback_rr");
            read_all(b, pkt, sizeof(pkt), "tcp_loopback_rr");
        }
        uint64_t t1 = now_ns();
        close(a);
        close(b);
        report("tcp_loopback_rr", iters, t0, t1);
    }

    /* 2. tcp_loopback_16k: 16KB TCP loopback bulk chunk send+recv */
    {
        const uint64_t iters = 1000;
        int a = -1, b = -1;
        setup_tcp_pair(&a, &b, "tcp_loopback_16k");
        static char buf[16384];
        memset(buf, 0x3c, sizeof(buf));
        for (int w = 0; w < 20; w++) {
            write_all(a, buf, sizeof(buf), "tcp_loopback_16k");
            read_all(b, buf, sizeof(buf), "tcp_loopback_16k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            write_all(a, buf, sizeof(buf), "tcp_loopback_16k");
            read_all(b, buf, sizeof(buf), "tcp_loopback_16k");
        }
        uint64_t t1 = now_ns();
        close(a);
        close(b);
        report("tcp_loopback_16k", iters, t0, t1);
    }

    /* 3. unix_stream_64: AF_UNIX SOCK_STREAM 64-byte ping-pong */
    {
        const uint64_t iters = 10000;
        int sv[2];
        if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) fail_bench("unix_stream_64");
        char pkt[64];
        memset(pkt, 0x77, sizeof(pkt));
        for (int w = 0; w < 100; w++) {
            write_all(sv[0], pkt, sizeof(pkt), "unix_stream_64");
            read_all(sv[1], pkt, sizeof(pkt), "unix_stream_64");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            write_all(sv[0], pkt, sizeof(pkt), "unix_stream_64");
            read_all(sv[1], pkt, sizeof(pkt), "unix_stream_64");
        }
        uint64_t t1 = now_ns();
        close(sv[0]);
        close(sv[1]);
        report("unix_stream_64", iters, t0, t1);
    }

    /* 4. unix_dgram_64: AF_UNIX SOCK_DGRAM 64-byte ping-pong */
    {
        const uint64_t iters = 10000;
        int sv[2];
        if (socketpair(AF_UNIX, SOCK_DGRAM, 0, sv) != 0) fail_bench("unix_dgram_64");
        char pkt[64];
        memset(pkt, 0x88, sizeof(pkt));
        for (int w = 0; w < 100; w++) {
            if (send(sv[0], pkt, sizeof(pkt), 0) != (ssize_t)sizeof(pkt)) fail_bench("unix_dgram_64");
            if (recv(sv[1], pkt, sizeof(pkt), 0) != (ssize_t)sizeof(pkt)) fail_bench("unix_dgram_64");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (send(sv[0], pkt, sizeof(pkt), 0) != (ssize_t)sizeof(pkt)) fail_bench("unix_dgram_64");
            if (recv(sv[1], pkt, sizeof(pkt), 0) != (ssize_t)sizeof(pkt)) fail_bench("unix_dgram_64");
        }
        uint64_t t1 = now_ns();
        close(sv[0]);
        close(sv[1]);
        report("unix_dgram_64", iters, t0, t1);
    }

    /* 5. epoll_wait_16fd: epoll_wait with 16 registered pipes (1 active) */
    {
        const uint64_t iters = 5000;
        int ep = epoll_create1(0);
        if (ep < 0) fail_bench("epoll_wait_16fd");
        int pipes[16][2];
        for (int k = 0; k < 16; k++) {
            if (pipe(pipes[k]) != 0) fail_bench("epoll_wait_16fd");
            struct epoll_event ev;
            memset(&ev, 0, sizeof(ev));
            ev.events = EPOLLIN;
            ev.data.u32 = (uint32_t)k;
            if (epoll_ctl(ep, EPOLL_CTL_ADD, pipes[k][0], &ev) != 0) fail_bench("epoll_wait_16fd");
        }
        struct epoll_event out[4];
        char b = 1;
        for (int w = 0; w < 100; w++) {
            if (write(pipes[0][1], &b, 1) != 1) fail_bench("epoll_wait_16fd");
            if (epoll_wait(ep, out, 4, 0) != 1) fail_bench("epoll_wait_16fd");
            if (read(pipes[0][0], &b, 1) != 1) fail_bench("epoll_wait_16fd");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (write(pipes[0][1], &b, 1) != 1) fail_bench("epoll_wait_16fd");
            if (epoll_wait(ep, out, 4, 0) != 1) fail_bench("epoll_wait_16fd");
            if (read(pipes[0][0], &b, 1) != 1) fail_bench("epoll_wait_16fd");
        }
        uint64_t t1 = now_ns();
        for (int k = 0; k < 16; k++) {
            close(pipes[k][0]);
            close(pipes[k][1]);
        }
        close(ep);
        report("epoll_wait_16fd", iters, t0, t1);
    }

    /* 6. poll_16fd: poll() on 16 pipes (1 ready) */
    {
        const uint64_t iters = 5000;
        int pipes[16][2];
        struct pollfd pfds[16];
        for (int k = 0; k < 16; k++) {
            if (pipe(pipes[k]) != 0) fail_bench("poll_16fd");
            pfds[k].fd = pipes[k][0];
            pfds[k].events = POLLIN;
            pfds[k].revents = 0;
        }
        char b = 1;
        if (write(pipes[0][1], &b, 1) != 1) fail_bench("poll_16fd");
        for (int w = 0; w < 100; w++) {
            if (poll(pfds, 16, 0) != 1) fail_bench("poll_16fd");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (poll(pfds, 16, 0) != 1) fail_bench("poll_16fd");
        }
        uint64_t t1 = now_ns();
        for (int k = 0; k < 16; k++) {
            close(pipes[k][0]);
            close(pipes[k][1]);
        }
        report("poll_16fd", iters, t0, t1);
    }

    /* 7. futex_wake_empty: FUTEX_WAKE_PRIVATE on uncontended futex word */
    {
        const uint64_t iters = 30000;
        uint32_t fword = 0;
        for (int w = 0; w < 200; w++) {
            if (syscall(SYS_futex, &fword, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0) < 0) {
                fail_bench("futex_wake_empty");
            }
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (syscall(SYS_futex, &fword, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0) < 0) {
                fail_bench("futex_wake_empty");
            }
        }
        uint64_t t1 = now_ns();
        report("futex_wake_empty", iters, t0, t1);
    }

    /* 8. ctx_switch_pipe: 2-process blocking pipe roundtrip (2 context switches/iter) */
    {
        const uint64_t iters = 2000;
        int p2c[2], c2p[2];
        if (pipe(p2c) != 0 || pipe(c2p) != 0) fail_bench("ctx_switch_pipe");
        pid_t pid = fork();
        if (pid < 0) fail_bench("ctx_switch_pipe");
        if (pid == 0) {
            close(p2c[1]);
            close(c2p[0]);
            char b = 0;
            for (uint64_t i = 0; i < iters + 50; i++) {
                if (read(p2c[0], &b, 1) != 1) _exit(1);
                if (write(c2p[1], &b, 1) != 1) _exit(1);
            }
            _exit(0);
        }
        close(p2c[0]);
        close(c2p[1]);
        char b = 0x55;
        for (int w = 0; w < 50; w++) {
            if (write(p2c[1], &b, 1) != 1) fail_bench("ctx_switch_pipe");
            if (read(c2p[0], &b, 1) != 1) fail_bench("ctx_switch_pipe");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (write(p2c[1], &b, 1) != 1) fail_bench("ctx_switch_pipe");
            if (read(c2p[0], &b, 1) != 1) fail_bench("ctx_switch_pipe");
        }
        uint64_t t1 = now_ns();
        int st = 0;
        waitpid(pid, &st, 0);
        close(p2c[1]);
        close(c2p[0]);
        report("ctx_switch_pipe", iters, t0, t1);
    }

    /* 9. tmpfs_rw_4k: 4KB pwrite + pread on /tmp regular file */
    {
        const uint64_t iters = 10000;
        int fd = open("/tmp/rw4k", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd < 0) fail_bench("tmpfs_rw_4k");
        static char buf[4096];
        memset(buf, 0xaa, sizeof(buf));
        for (int w = 0; w < 100; w++) {
            if (pwrite(fd, buf, 4096, 0) != 4096) fail_bench("tmpfs_rw_4k");
            if (pread(fd, buf, 4096, 0) != 4096) fail_bench("tmpfs_rw_4k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (pwrite(fd, buf, 4096, 0) != 4096) fail_bench("tmpfs_rw_4k");
            if (pread(fd, buf, 4096, 0) != 4096) fail_bench("tmpfs_rw_4k");
        }
        uint64_t t1 = now_ns();
        close(fd);
        unlink("/tmp/rw4k");
        report("tmpfs_rw_4k", iters, t0, t1);
    }

    /* 10. pipe_bw_16k: 16KB pipe write + read */
    {
        const uint64_t iters = 5000;
        int p[2];
        if (pipe(p) != 0) fail_bench("pipe_bw_16k");
        static char buf[16384];
        memset(buf, 0x11, sizeof(buf));
        for (int w = 0; w < 50; w++) {
            write_all(p[1], buf, sizeof(buf), "pipe_bw_16k");
            read_all(p[0], buf, sizeof(buf), "pipe_bw_16k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            write_all(p[1], buf, sizeof(buf), "pipe_bw_16k");
            read_all(p[0], buf, sizeof(buf), "pipe_bw_16k");
        }
        uint64_t t1 = now_ns();
        close(p[0]);
        close(p[1]);
        report("pipe_bw_16k", iters, t0, t1);
    }

    /* 11. create_unlink: open(O_CREAT|O_EXCL) + close + unlink in /tmp */
    {
        const uint64_t iters = 3000;
        for (int w = 0; w < 50; w++) {
            int fd = open("/tmp/cu_file", O_CREAT | O_EXCL | O_RDWR, 0644);
            if (fd < 0) fail_bench("create_unlink");
            close(fd);
            if (unlink("/tmp/cu_file") != 0) fail_bench("create_unlink");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            int fd = open("/tmp/cu_file", O_CREAT | O_EXCL | O_RDWR, 0644);
            if (fd < 0) fail_bench("create_unlink");
            close(fd);
            if (unlink("/tmp/cu_file") != 0) fail_bench("create_unlink");
        }
        uint64_t t1 = now_ns();
        report("create_unlink", iters, t0, t1);
    }

    /* 12. getdents_64: open + getdents64 + close on 64-file /tmp dir */
    {
        const uint64_t iters = 1500;
        if (mkdir("/tmp/d64", 0755) != 0) fail_bench("getdents_64");
        char path[64];
        for (int k = 0; k < 64; k++) {
            snprintf(path, sizeof(path), "/tmp/d64/f_%02d", k);
            int fd = open(path, O_CREAT | O_RDWR, 0644);
            if (fd < 0) fail_bench("getdents_64");
            close(fd);
        }
        static char dbuf[4096];
        for (int w = 0; w < 30; w++) {
            int dfd = open("/tmp/d64", O_RDONLY | O_DIRECTORY);
            if (dfd < 0) fail_bench("getdents_64");
            while (syscall(SYS_getdents64, dfd, dbuf, sizeof(dbuf)) > 0) {}
            close(dfd);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            int dfd = open("/tmp/d64", O_RDONLY | O_DIRECTORY);
            if (dfd < 0) fail_bench("getdents_64");
            while (syscall(SYS_getdents64, dfd, dbuf, sizeof(dbuf)) > 0) {}
            close(dfd);
        }
        uint64_t t1 = now_ns();
        for (int k = 0; k < 64; k++) {
            snprintf(path, sizeof(path), "/tmp/d64/f_%02d", k);
            unlink(path);
        }
        rmdir("/tmp/d64");
        report("getdents_64", iters, t0, t1);
    }

    /* 13. page_fault_1mb: mmap(1MB) + write-fault all 256 pages + munmap(1MB) */
    {
        const uint64_t iters = 100;
        const size_t sz = 1024 * 1024;
        for (int w = 0; w < 5; w++) {
            unsigned char *p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) fail_bench("page_fault_1mb");
            for (size_t off = 0; off < sz; off += 4096) p[off] = 1;
            if (munmap(p, sz) != 0) fail_bench("page_fault_1mb");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            unsigned char *p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) fail_bench("page_fault_1mb");
            for (size_t off = 0; off < sz; off += 4096) p[off] = 1;
            if (munmap(p, sz) != 0) fail_bench("page_fault_1mb");
        }
        uint64_t t1 = now_ns();
        report("page_fault_1mb", iters, t0, t1);
    }

    /* 14. signal_roundtrip: kill(self, SIGUSR1) + handler + rt_sigreturn */
    {
        const uint64_t iters = 5000;
        struct sigaction sa;
        memset(&sa, 0, sizeof(sa));
        sa.sa_handler = usr1_handler;
        if (sigaction(SIGUSR1, &sa, NULL) != 0) fail_bench("signal_roundtrip");
        pid_t me = getpid();
        for (int w = 0; w < 50; w++) {
            if (kill(me, SIGUSR1) != 0) fail_bench("signal_roundtrip");
        }
        g_sig_hits = 0;
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (kill(me, SIGUSR1) != 0) fail_bench("signal_roundtrip");
        }
        uint64_t t1 = now_ns();
        if ((uint64_t)g_sig_hits != iters) fail_bench("signal_roundtrip");
        report("signal_roundtrip", iters, t0, t1);
    }

    /* 15. mprotect_4k: toggle PROT_READ <-> PROT_READ|PROT_WRITE on resident page */
    {
        const uint64_t iters = 3000;
        unsigned char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED) fail_bench("mprotect_4k");
        *p = 1;
        for (int w = 0; w < 50; w++) {
            if (mprotect(p, 4096, PROT_READ) != 0) fail_bench("mprotect_4k");
            if (mprotect(p, 4096, PROT_READ | PROT_WRITE) != 0) fail_bench("mprotect_4k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (mprotect(p, 4096, PROT_READ) != 0) fail_bench("mprotect_4k");
            if (mprotect(p, 4096, PROT_READ | PROT_WRITE) != 0) fail_bench("mprotect_4k");
        }
        uint64_t t1 = now_ns();
        munmap(p, 4096);
        report("mprotect_4k", iters, t0, t1);
    }

    /* 16. eventfd_pingpong: 8-byte eventfd write + read */
    {
        const uint64_t iters = 15000;
        int efd = eventfd(0, 0);
        if (efd < 0) fail_bench("eventfd_pingpong");
        uint64_t val = 1;
        for (int w = 0; w < 100; w++) {
            if (write(efd, &val, 8) != 8) fail_bench("eventfd_pingpong");
            if (read(efd, &val, 8) != 8) fail_bench("eventfd_pingpong");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            val = 1;
            if (write(efd, &val, 8) != 8) fail_bench("eventfd_pingpong");
            if (read(efd, &val, 8) != 8) fail_bench("eventfd_pingpong");
        }
        uint64_t t1 = now_ns();
        close(efd);
        report("eventfd_pingpong", iters, t0, t1);
    }

    printf("BENCH_DONE\n");
    fflush(stdout);
    if (!getenv("LEVIA_NO_REBOOT")) {
        syscall(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2, LINUX_REBOOT_CMD_POWER_OFF, 0);
    }
    return 0;
}
