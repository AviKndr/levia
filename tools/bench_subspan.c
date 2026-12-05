#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/resource.h>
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

static void report_ns(const char *name, uint64_t iters, uint64_t total_ns) {
    double ns_op = (double)total_ns / (double)iters;
    printf("BENCH %s %llu %llu %.2f\n",
           name, (unsigned long long)iters, (unsigned long long)total_ns, ns_op);
    fflush(stdout);
}

static void report(const char *name, uint64_t iters, uint64_t t0, uint64_t t1) {
    report_ns(name, iters, t1 - t0);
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
    struct rlimit rl = {4096, 4096};
    (void)setrlimit(RLIMIT_NOFILE, &rl);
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

static void run_fork_subspans(const char *prefix, size_t rss_bytes, uint64_t iters) {
    unsigned char *buf = mmap(NULL, rss_bytes, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED) fail_bench(prefix);
    for (size_t off = 0; off < rss_bytes; off += 4096) buf[off] = 0x55;

    volatile uint64_t *sh = mmap(NULL, 4096, PROT_READ | PROT_WRITE,
                                 MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (sh == MAP_FAILED) fail_bench(prefix);

    /* Warmup */
    for (int w = 0; w < 3; w++) {
        pid_t pid = fork();
        if (pid < 0) fail_bench(prefix);
        if (pid == 0) {
            for (size_t pg = 0; pg < 64; pg++) buf[pg * 4096] ^= 1;
            _exit(0);
        }
        int st = 0;
        if (waitpid(pid, &st, 0) != pid) fail_bench(prefix);
    }

    uint64_t sum_total = 0;
    uint64_t sum_fork = 0;
    uint64_t sum_cow = 0;
    for (uint64_t i = 0; i < iters; i++) {
        sh[0] = 0;
        uint64_t t0 = now_ns();
        pid_t pid = fork();
        if (pid < 0) fail_bench(prefix);
        if (pid == 0) {
            uint64_t tc0 = now_ns();
            for (size_t pg = 0; pg < 64; pg++) buf[pg * 4096] ^= 1;
            uint64_t tc1 = now_ns();
            sh[0] = tc1 - tc0;
            _exit(0);
        }
        uint64_t t_fork_ret = now_ns();
        int st = 0;
        if (waitpid(pid, &st, 0) != pid) fail_bench(prefix);
        uint64_t t_done = now_ns();
        sum_fork += (t_fork_ret - t0);
        sum_cow += sh[0];
        sum_total += (t_done - t0);
    }

    char name[64];
    snprintf(name, sizeof(name), "%s_total", prefix);
    report_ns(name, iters, sum_total);
    snprintf(name, sizeof(name), "%s_fork_call", prefix);
    report_ns(name, iters, sum_fork);
    snprintf(name, sizeof(name), "%s_cow_1pg", prefix);
    report_ns(name, iters * 64, sum_cow);

    munmap((void *)sh, 4096);
    munmap(buf, rss_bytes);
}

static void run_epoll_pipe_bench(const char *name, int nfds, uint64_t iters) {
    int (*pfds)[2] = calloc((size_t)nfds, sizeof(int[2]));
    if (!pfds) fail_bench(name);
    int ep = epoll_create1(0);
    if (ep < 0) fail_bench(name);
    for (int i = 0; i < nfds; i++) {
        if (pipe(pfds[i]) != 0) fail_bench(name);
        struct epoll_event ev;
        ev.events = EPOLLIN;
        ev.data.u64 = (uint64_t)i;
        if (epoll_ctl(ep, EPOLL_CTL_ADD, pfds[i][0], &ev) != 0) fail_bench(name);
    }
    char b = 1;
    write_all(pfds[nfds / 2][1], &b, 1, name);
    struct epoll_event out[16];
    for (int w = 0; w < 50; w++) {
        if (epoll_wait(ep, out, 16, 0) != 1) fail_bench(name);
    }
    uint64_t t0 = now_ns();
    for (uint64_t i = 0; i < iters; i++) {
        if (epoll_wait(ep, out, 16, 0) != 1) fail_bench(name);
    }
    uint64_t t1 = now_ns();
    report(name, iters, t0, t1);

    close(ep);
    for (int i = 0; i < nfds; i++) {
        close(pfds[i][0]);
        close(pfds[i][1]);
    }
    free(pfds);
}

static void run_epoll_tcp_bench(const char *name, int nfds, uint64_t iters) {
    int srv = socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0) fail_bench(name);
    int one = 1;
    setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = 0;
    if (bind(srv, (struct sockaddr *)&addr, sizeof(addr)) != 0) fail_bench(name);
    socklen_t alen = sizeof(addr);
    if (getsockname(srv, (struct sockaddr *)&addr, &alen) != 0) fail_bench(name);
    if (listen(srv, nfds + 16) != 0) fail_bench(name);

    int *cli = calloc((size_t)nfds, sizeof(int));
    int *acc = calloc((size_t)nfds, sizeof(int));
    if (!cli || !acc) fail_bench(name);
    int ep = epoll_create1(0);
    if (ep < 0) fail_bench(name);

    for (int i = 0; i < nfds; i++) {
        cli[i] = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0);
        if (cli[i] < 0) fail_bench(name);
        int rc = connect(cli[i], (struct sockaddr *)&addr, sizeof(addr));
        if (rc != 0 && errno != EINPROGRESS) fail_bench(name);
        acc[i] = accept(srv, NULL, NULL);
        if (acc[i] < 0) fail_bench(name);
        setsockopt(cli[i], IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        setsockopt(acc[i], IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        struct epoll_event ev;
        ev.events = EPOLLIN;
        ev.data.u64 = (uint64_t)i;
        if (epoll_ctl(ep, EPOLL_CTL_ADD, acc[i], &ev) != 0) fail_bench(name);
    }

    char b = 'x';
    /* Wait briefly for handshake completion on the chosen pair before sending */
    int mid = nfds / 2;
    for (;;) {
        ssize_t n = send(cli[mid], &b, 1, 0);
        if (n == 1) break;
        if (n < 0 && (errno == EAGAIN || errno == EINPROGRESS)) {
            struct timespec ts = {0, 100000};
            nanosleep(&ts, NULL);
            continue;
        }
        fail_bench(name);
    }
    struct epoll_event out[16];
    for (int retry = 0; retry < 1000; retry++) {
        int n = epoll_wait(ep, out, 16, 10);
        if (n == 1) break;
    }

    for (int w = 0; w < 50; w++) {
        if (epoll_wait(ep, out, 16, 0) != 1) fail_bench(name);
    }
    uint64_t t0 = now_ns();
    for (uint64_t i = 0; i < iters; i++) {
        if (epoll_wait(ep, out, 16, 0) != 1) fail_bench(name);
    }
    uint64_t t1 = now_ns();
    report(name, iters, t0, t1);

    close(ep);
    for (int i = 0; i < nfds; i++) {
        close(cli[i]);
        close(acc[i]);
    }
    close(srv);
    free(cli);
    free(acc);
}

int main(void) {
    setup_env();

    /* 1. Syscall floor reference in this run */
    {
        const uint64_t iters = 200000;
        for (int w = 0; w < 2000; w++) (void)syscall(SYS_getpid);
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) (void)syscall(SYS_getpid);
        uint64_t t1 = now_ns();
        report("getpid_floor", iters, t0, t1);
    }

    /* 2. eventfd sub-spans: pure write vs write+read */
    {
        const uint64_t iters = 50000;
        int efd = eventfd(0, EFD_NONBLOCK);
        if (efd < 0) fail_bench("eventfd_sub");
        uint64_t one = 1, val = 0;
        for (int w = 0; w < 500; w++) {
            if (write(efd, &one, 8) != 8) fail_bench("eventfd_write_only");
        }
        if (read(efd, &val, 8) != 8) fail_bench("eventfd_write_only");

        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (write(efd, &one, 8) != 8) fail_bench("eventfd_write_only");
        }
        uint64_t t1 = now_ns();
        report("eventfd_write_only", iters, t0, t1);
        if (read(efd, &val, 8) != 8) fail_bench("eventfd_write_only");

        for (int w = 0; w < 500; w++) {
            if (write(efd, &one, 8) != 8) fail_bench("eventfd_pingpong");
            if (read(efd, &val, 8) != 8) fail_bench("eventfd_pingpong");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (write(efd, &one, 8) != 8) fail_bench("eventfd_pingpong");
            if (read(efd, &val, 8) != 8) fail_bench("eventfd_pingpong");
        }
        t1 = now_ns();
        report("eventfd_pingpong", iters, t0, t1);
        close(efd);
    }

    /* 3. fork_cow sub-spans at 1MB RSS and 8MB RSS */
    run_fork_subspans("fork_1mb", 1024 * 1024, 60);
    run_fork_subspans("fork_8mb", 8 * 1024 * 1024, 25);

    /* 4. mmap_file_read sub-spans: warm RO (mmap / fault / munmap), cold fault, MAP_SHARED|PROT_WRITE clean munmap */
    {
        const size_t sz = 65536;
        static unsigned char initbuf[65536];
        memset(initbuf, 0x6b, sz);
        int fd = open("/tmp/sub_mmap_ro", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd < 0) fail_bench("mmap_ro_sub");
        if (pwrite(fd, initbuf, sz, 0) != (ssize_t)sz) fail_bench("mmap_ro_sub");

        volatile uint64_t sink = 0;
        const uint64_t iters = 1000;
        for (int w = 0; w < 20; w++) {
            unsigned char *p = mmap(NULL, sz, PROT_READ, MAP_SHARED, fd, 0);
            if (p == MAP_FAILED) fail_bench("mmap_ro_sub");
            for (size_t off = 0; off < sz; off += 4096) sink += p[off];
            if (munmap(p, sz) != 0) fail_bench("mmap_ro_sub");
        }

        uint64_t sum_mmap = 0, sum_fault = 0, sum_munmap = 0;
        for (uint64_t i = 0; i < iters; i++) {
            uint64_t t0 = now_ns();
            unsigned char *p = mmap(NULL, sz, PROT_READ, MAP_SHARED, fd, 0);
            uint64_t t1 = now_ns();
            if (p == MAP_FAILED) fail_bench("mmap_ro_sub");
            for (size_t off = 0; off < sz; off += 4096) sink += p[off];
            uint64_t t2 = now_ns();
            if (munmap(p, sz) != 0) fail_bench("mmap_ro_sub");
            uint64_t t3 = now_ns();
            sum_mmap += (t1 - t0);
            sum_fault += (t2 - t1);
            sum_munmap += (t3 - t2);
        }
        report_ns("mmap_ro_mmap_only", iters, sum_mmap);
        report_ns("mmap_ro_warm_fault_64k", iters, sum_fault);
        report_ns("mmap_ro_munmap_only", iters, sum_munmap);
        close(fd);
        unlink("/tmp/sub_mmap_ro");

        /* Cold fault on fresh uncached tmpfs files */
        const int ncold = 64;
        int cfds[64];
        char cpath[64];
        for (int i = 0; i < ncold; i++) {
            snprintf(cpath, sizeof(cpath), "/tmp/sub_cold_%d", i);
            cfds[i] = open(cpath, O_CREAT | O_RDWR | O_TRUNC, 0644);
            if (cfds[i] < 0) fail_bench("mmap_ro_cold_fault_64k");
            if (pwrite(cfds[i], initbuf, sz, 0) != (ssize_t)sz)
                fail_bench("mmap_ro_cold_fault_64k");
        }
        uint64_t sum_cold = 0;
        for (int i = 0; i < ncold; i++) {
            unsigned char *p = mmap(NULL, sz, PROT_READ, MAP_SHARED, cfds[i], 0);
            if (p == MAP_FAILED) fail_bench("mmap_ro_cold_fault_64k");
            uint64_t t0 = now_ns();
            for (size_t off = 0; off < sz; off += 4096) sink += p[off];
            uint64_t t1 = now_ns();
            sum_cold += (t1 - t0);
            munmap(p, sz);
        }
        report_ns("mmap_ro_cold_fault_64k", (uint64_t)ncold, sum_cold);
        for (int i = 0; i < ncold; i++) {
            close(cfds[i]);
            snprintf(cpath, sizeof(cpath), "/tmp/sub_cold_%d", i);
            unlink(cpath);
        }

        /* MAP_SHARED | PROT_WRITE clean munmap trap */
        int wfd = open("/tmp/sub_mmap_shwr", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (wfd < 0) fail_bench("mmap_shwr_clean_munmap");
        if (pwrite(wfd, initbuf, sz, 0) != (ssize_t)sz) fail_bench("mmap_shwr_clean_munmap");
        {
            /* Warmup & touch PROT_WRITE once */
            unsigned char *p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_SHARED, wfd, 0);
            if (p == MAP_FAILED) fail_bench("mmap_shwr_clean_munmap");
            p[0] = 0x11;
            munmap(p, sz);
        }
        uint64_t sum_shwr_munmap = 0, sum_shwr_total = 0;
        const uint64_t witers = 400;
        for (uint64_t i = 0; i < witers; i++) {
            uint64_t t0 = now_ns();
            unsigned char *p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_SHARED, wfd, 0);
            if (p == MAP_FAILED) fail_bench("mmap_shwr_clean_munmap");
            /* Read-only touch of all 16 pages (ZERO writes — pages are clean!) */
            for (size_t off = 0; off < sz; off += 4096) sink += p[off];
            uint64_t t1 = now_ns();
            if (munmap(p, sz) != 0) fail_bench("mmap_shwr_clean_munmap");
            uint64_t t2 = now_ns();
            sum_shwr_munmap += (t2 - t1);
            sum_shwr_total += (t2 - t0);
        }
        report_ns("mmap_shwr_clean_munmap", witers, sum_shwr_munmap);
        report_ns("mmap_shwr_clean_total", witers, sum_shwr_total);
        close(wfd);
        unlink("/tmp/sub_mmap_shwr");
        (void)sink;
    }

    /* 5. VMA scaling cliffs: exact vs split mprotect, and 512 active VMAs */
    {
        const uint64_t iters = 5000;
        unsigned char *p4 = mmap(NULL, 4096, PROT_READ | PROT_WRITE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p4 == MAP_FAILED) fail_bench("mprotect_exact_4k");
        p4[0] = 1;
        for (int w = 0; w < 100; w++) {
            if (mprotect(p4, 4096, PROT_READ) != 0) fail_bench("mprotect_exact_4k");
            if (mprotect(p4, 4096, PROT_READ | PROT_WRITE) != 0) fail_bench("mprotect_exact_4k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (mprotect(p4, 4096, PROT_READ) != 0) fail_bench("mprotect_exact_4k");
            if (mprotect(p4, 4096, PROT_READ | PROT_WRITE) != 0) fail_bench("mprotect_exact_4k");
        }
        uint64_t t1 = now_ns();
        report("mprotect_exact_4k", iters, t0, t1);
        munmap(p4, 4096);

        /* VMA split+merge mprotect in middle of 64KB VMA */
        unsigned char *p64 = mmap(NULL, 65536, PROT_READ | PROT_WRITE,
                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p64 == MAP_FAILED) fail_bench("mprotect_split_4k");
        p64[32768] = 1;
        for (int w = 0; w < 50; w++) {
            if (mprotect(p64 + 32768, 4096, PROT_READ) != 0) fail_bench("mprotect_split_4k");
            if (mprotect(p64 + 32768, 4096, PROT_READ | PROT_WRITE) != 0) fail_bench("mprotect_split_4k");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (mprotect(p64 + 32768, 4096, PROT_READ) != 0) fail_bench("mprotect_split_4k");
            if (mprotect(p64 + 32768, 4096, PROT_READ | PROT_WRITE) != 0) fail_bench("mprotect_split_4k");
        }
        t1 = now_ns();
        report("mprotect_split_4k", iters, t0, t1);

        /* Create 512 distinct non-mergeable VMAs (alternating prot) */
        const int nvmas = 512;
        void **vmas = calloc((size_t)nvmas, sizeof(void *));
        if (!vmas) fail_bench("mmap_512vma");
        for (int k = 0; k < nvmas; k++) {
            int prot = (k & 1) ? PROT_READ : (PROT_READ | PROT_WRITE);
            vmas[k] = mmap(NULL, 4096, prot, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (vmas[k] == MAP_FAILED) fail_bench("mmap_512vma");
        }

        const uint64_t v_iters = 2000;
        for (int w = 0; w < 50; w++) {
            unsigned char *q = mmap(NULL, 4096, PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (q == MAP_FAILED) fail_bench("mmap_munmap_512vma");
            q[0] = 1;
            if (munmap(q, 4096) != 0) fail_bench("mmap_munmap_512vma");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < v_iters; i++) {
            unsigned char *q = mmap(NULL, 4096, PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (q == MAP_FAILED) fail_bench("mmap_munmap_512vma");
            q[0] = (unsigned char)i;
            if (munmap(q, 4096) != 0) fail_bench("mmap_munmap_512vma");
        }
        t1 = now_ns();
        report("mmap_munmap_512vma", v_iters, t0, t1);

        t0 = now_ns();
        for (uint64_t i = 0; i < v_iters; i++) {
            if (mprotect(p64 + 32768, 4096, PROT_READ) != 0) fail_bench("mprotect_512vma_split");
            if (mprotect(p64 + 32768, 4096, PROT_READ | PROT_WRITE) != 0) fail_bench("mprotect_512vma_split");
        }
        t1 = now_ns();
        report("mprotect_512vma_split", v_iters, t0, t1);

        for (int k = 0; k < nvmas; k++) munmap(vmas[k], 4096);
        free(vmas);
        munmap(p64, 65536);
    }

    /* 6. epoll scaling cliffs: pipe 16 / 64 / 256 and TCP 16 / 128 */
    run_epoll_pipe_bench("epoll_16_pipe", 16, 20000);
    run_epoll_pipe_bench("epoll_64_pipe", 64, 10000);
    run_epoll_pipe_bench("epoll_256_pipe", 256, 4000);
    run_epoll_tcp_bench("epoll_16_tcp", 16, 10000);
    run_epoll_tcp_bench("epoll_128_tcp", 128, 3000);

    /* 7. tmpfs read/write split & unaligned/partial cliffs */
    {
        static unsigned char wbuf[65536];
        static unsigned char rbuf[65536];
        memset(wbuf, 0x42, sizeof(wbuf));
        int fd = open("/tmp/sub_tmpfs_rw", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd < 0) fail_bench("tmpfs_sub");
        if (pwrite(fd, wbuf, sizeof(wbuf), 0) != (ssize_t)sizeof(wbuf)) fail_bench("tmpfs_sub");

        const uint64_t iters4k = 20000;
        for (int w = 0; w < 200; w++) {
            if (pwrite(fd, wbuf, 4096, 0) != 4096) fail_bench("tmpfs_pwrite_4k");
            if (pread(fd, rbuf, 4096, 0) != 4096) fail_bench("tmpfs_pread_4k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters4k; i++) {
            if (pwrite(fd, wbuf, 4096, 0) != 4096) fail_bench("tmpfs_pwrite_4k");
        }
        uint64_t t1 = now_ns();
        report("tmpfs_pwrite_4k_align", iters4k, t0, t1);

        t0 = now_ns();
        for (uint64_t i = 0; i < iters4k; i++) {
            if (pread(fd, rbuf, 4096, 0) != 4096) fail_bench("tmpfs_pread_4k");
        }
        t1 = now_ns();
        report("tmpfs_pread_4k_align", iters4k, t0, t1);

        t0 = now_ns();
        for (uint64_t i = 0; i < iters4k; i++) {
            if (pwrite(fd, wbuf, 1024, 0) != 1024) fail_bench("tmpfs_pwrite_1k");
        }
        t1 = now_ns();
        report("tmpfs_pwrite_1k_part", iters4k, t0, t1);

        t0 = now_ns();
        for (uint64_t i = 0; i < iters4k; i++) {
            if (pwrite(fd, wbuf, 3072, 512) != 3072) fail_bench("tmpfs_pwrite_3k_unalign");
        }
        t1 = now_ns();
        report("tmpfs_pwrite_3k_unalign", iters4k, t0, t1);

        const uint64_t iters64k = 4000;
        t0 = now_ns();
        for (uint64_t i = 0; i < iters64k; i++) {
            if (pwrite(fd, wbuf, 65536, 0) != 65536) fail_bench("tmpfs_pwrite_64k");
        }
        t1 = now_ns();
        report("tmpfs_pwrite_64k_only", iters64k, t0, t1);

        t0 = now_ns();
        for (uint64_t i = 0; i < iters64k; i++) {
            if (pread(fd, rbuf, 65536, 0) != 65536) fail_bench("tmpfs_pread_64k");
        }
        t1 = now_ns();
        report("tmpfs_pread_64k_only", iters64k, t0, t1);

        close(fd);
        unlink("/tmp/sub_tmpfs_rw");
    }

    /* 8. TCP 64KB loopback & AF_UNIX 4KB stream */
    {
        static unsigned char sbuf[65536];
        static unsigned char rbuf[65536];
        memset(sbuf, 0x99, sizeof(sbuf));

        int srv = socket(AF_INET, SOCK_STREAM, 0);
        if (srv < 0) fail_bench("tcp_loopback_64k");
        int one = 1;
        setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        if (bind(srv, (struct sockaddr *)&addr, sizeof(addr)) != 0) fail_bench("tcp_loopback_64k");
        socklen_t alen = sizeof(addr);
        if (getsockname(srv, (struct sockaddr *)&addr, &alen) != 0) fail_bench("tcp_loopback_64k");
        if (listen(srv, 4) != 0) fail_bench("tcp_loopback_64k");

        int cli = socket(AF_INET, SOCK_STREAM, 0);
        if (cli < 0) fail_bench("tcp_loopback_64k");
        int bufsz = 262144;
        setsockopt(cli, SOL_SOCKET, SO_SNDBUF, &bufsz, sizeof(bufsz));
        setsockopt(cli, SOL_SOCKET, SO_RCVBUF, &bufsz, sizeof(bufsz));
        if (connect(cli, (struct sockaddr *)&addr, sizeof(addr)) != 0) fail_bench("tcp_loopback_64k");
        int acc = accept(srv, NULL, NULL);
        if (acc < 0) fail_bench("tcp_loopback_64k");
        setsockopt(acc, SOL_SOCKET, SO_SNDBUF, &bufsz, sizeof(bufsz));
        setsockopt(acc, SOL_SOCKET, SO_RCVBUF, &bufsz, sizeof(bufsz));
        setsockopt(cli, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        setsockopt(acc, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

        const uint64_t iters = 1500;
        for (int w = 0; w < 20; w++) {
            write_all(cli, sbuf, 65536, "tcp_loopback_64k");
            read_all(acc, rbuf, 65536, "tcp_loopback_64k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            write_all(cli, sbuf, 65536, "tcp_loopback_64k");
            read_all(acc, rbuf, 65536, "tcp_loopback_64k");
        }
        uint64_t t1 = now_ns();
        report("tcp_loopback_64k", iters, t0, t1);
        close(cli);
        close(acc);
        close(srv);

        int sv[2];
        if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) fail_bench("unix_stream_4k");
        const uint64_t uiters = 10000;
        for (int w = 0; w < 100; w++) {
            write_all(sv[0], sbuf, 4096, "unix_stream_4k");
            read_all(sv[1], rbuf, 4096, "unix_stream_4k");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < uiters; i++) {
            write_all(sv[0], sbuf, 4096, "unix_stream_4k");
            read_all(sv[1], rbuf, 4096, "unix_stream_4k");
        }
        t1 = now_ns();
        report("unix_stream_4k", uiters, t0, t1);
        close(sv[0]);
        close(sv[1]);
    }

    /* 9. Path/symlink cliffs: absolute symlink & relative cwd stat */
    {
        mkdir("/tmp/subd", 0755);
        mkdir("/tmp/subd/a", 0755);
        mkdir("/tmp/subd/a/b", 0755);
        int fd = open("/tmp/subd/a/b/target", O_CREAT | O_RDWR, 0644);
        if (fd < 0) fail_bench("stat_symlink");
        close(fd);
        if (symlink("/tmp/subd/a/b/target", "/tmp/subd/abs_link") != 0)
            fail_bench("stat_abs_symlink");

        struct stat st;
        const uint64_t iters = 30000;
        for (int w = 0; w < 200; w++) {
            if (stat("/tmp/subd/abs_link", &st) != 0) fail_bench("stat_abs_symlink");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (stat("/tmp/subd/abs_link", &st) != 0) fail_bench("stat_abs_symlink");
        }
        uint64_t t1 = now_ns();
        report("stat_abs_symlink", iters, t0, t1);

        if (chdir("/tmp/subd/a/b") != 0) fail_bench("stat_rel_cwd");
        for (int w = 0; w < 200; w++) {
            if (stat("target", &st) != 0) fail_bench("stat_rel_cwd");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            if (stat("target", &st) != 0) fail_bench("stat_rel_cwd");
        }
        t1 = now_ns();
        report("stat_rel_cwd", iters, t0, t1);
        (void)chdir("/");
    }

    printf("BENCH_DONE\n");
    fflush(stdout);
    return 0;
}
