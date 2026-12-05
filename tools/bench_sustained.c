// SPDX-License-Identifier: Apache-2.0
// Sustained multi-window throughput & p50/p95/p99 tail-latency benchmark suite
// comparing Rust kernel vs C Linux under continuous -smp 4 load.
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static long read_mem_free_kb(void) {
    FILE *f = fopen("/proc/meminfo", "r");
    if (!f) return -1;
    char line[128];
    long val = -1;
    while (fgets(line, sizeof(line), f)) {
        if (strncmp(line, "MemFree:", 8) == 0) {
            sscanf(line + 8, "%ld", &val);
            break;
        }
    }
    fclose(f);
    return val;
}

static void fail_sust(const char *name) {
    fprintf(stderr, "SUST_ERR %s errno=%d (%s)\n", name, errno, strerror(errno));
    fflush(stderr);
    if (!getenv("LEVIA_NO_REBOOT")) {
        reboot(RB_POWER_OFF);
    }
    _exit(1);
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

static int g_ext4_ready = 0;

static void setup_env(void) {
    mkdir("/dev", 0755);
    mkdir("/proc", 0755);
    mkdir("/sys", 0755);
    mkdir("/tmp", 01777);
    mkdir("/mnt", 0755);
    mkdir("/mnt/ext4", 0755);
    (void)mount("devtmpfs", "/dev", "devtmpfs", 0, NULL);
    (void)mount("proc", "/proc", "proc", 0, NULL);
    (void)mount("sysfs", "/sys", "sysfs", 0, NULL);
    (void)mount("tmpfs", "/tmp", "tmpfs", 0, NULL);
    if (mount("/dev/vda", "/mnt/ext4", "ext4", 0, NULL) == 0 || errno == EBUSY) {
        g_ext4_ready = 1;
    }
    bring_up_loopback();
    struct rlimit rl = { 4096, 4096 };
    (void)setrlimit(RLIMIT_NOFILE, &rl);
}

// Reservoir sampler for exact p50/p95/p99 across early & late halves.
#define MAX_SAMPLES 65536
typedef struct {
    uint64_t *buf;
    size_t count;
    uint64_t seen;
    uint64_t sum_ns;
    uint32_t rng;
} LatRec;

static void lat_init(LatRec *r, uint32_t seed) {
    r->buf = (uint64_t *)malloc(MAX_SAMPLES * sizeof(uint64_t));
    r->count = 0;
    r->seen = 0;
    r->sum_ns = 0;
    r->rng = seed;
}

static void lat_free(LatRec *r) {
    free(r->buf);
    r->buf = NULL;
}

static inline void lat_add(LatRec *r, uint64_t ns) {
    r->seen++;
    r->sum_ns += ns;
    if (r->count < MAX_SAMPLES) {
        r->buf[r->count++] = ns;
    } else {
        r->rng = r->rng * 1664525u + 1013904223u;
        uint64_t j = ((uint64_t)r->rng * r->seen) >> 32;
        if (j < MAX_SAMPLES) r->buf[j] = ns;
    }
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void lat_quantiles(LatRec *r, uint64_t *p50, uint64_t *p95, uint64_t *p99) {
    if (r->count == 0) { *p50 = *p95 = *p99 = 0; return; }
    qsort(r->buf, r->count, sizeof(uint64_t), cmp_u64);
    *p50 = r->buf[(r->count * 50) / 100];
    *p95 = r->buf[(r->count * 95) / 100];
    size_t idx99 = (r->count * 99) / 100;
    if (idx99 >= r->count) idx99 = r->count - 1;
    *p99 = r->buf[idx99];
}

static void report_sust(const char *name, uint64_t dur_ns,
                        LatRec *early, LatRec *late,
                        long mem_start_kb, long mem_end_kb) {
    uint64_t ep50, ep95, ep99, lp50, lp95, lp99;
    lat_quantiles(early, &ep50, &ep95, &ep99);
    lat_quantiles(late, &lp50, &lp95, &lp99);

    // Combine samples for overall p50/p95/p99
    LatRec all;
    size_t tot_c = early->count + late->count;
    all.buf = (uint64_t *)malloc((tot_c ? tot_c : 1) * sizeof(uint64_t));
    memcpy(all.buf, early->buf, early->count * sizeof(uint64_t));
    memcpy(all.buf + early->count, late->buf, late->count * sizeof(uint64_t));
    all.count = tot_c;
    uint64_t p50, p95, p99;
    lat_quantiles(&all, &p50, &p95, &p99);
    free(all.buf);

    uint64_t total_ops = early->seen + late->seen;
    double ops_s = (dur_ns > 0) ? ((double)total_ops * 1e9 / (double)dur_ns) : 0.0;
    double mean_ns = total_ops ? ((double)(early->sum_ns + late->sum_ns) / (double)total_ops) : 0.0;
    double early_ops_s = (dur_ns > 0) ? ((double)early->seen * 2e9 / (double)dur_ns) : 0.0;
    double late_ops_s = (dur_ns > 0) ? ((double)late->seen * 2e9 / (double)dur_ns) : 0.0;
    double drift_tput = early_ops_s > 0.0 ? ((late_ops_s - early_ops_s) / early_ops_s * 100.0) : 0.0;
    double drift_p99 = ep99 > 0 ? (((double)lp99 - (double)ep99) / (double)ep99 * 100.0) : 0.0;
    long mem_drop_kb = (mem_start_kb > mem_end_kb) ? (mem_start_kb - mem_end_kb) : 0;

    printf("SUST %s ops=%llu ops_s=%.1f mean_ns=%.1f p50=%llu p95=%llu p99=%llu "
           "early_p99=%llu late_p99=%llu drift_tput=%.1f drift_p99=%.1f mem_drop_kb=%ld\n",
           name, (unsigned long long)total_ops, ops_s, mean_ns,
           (unsigned long long)p50, (unsigned long long)p95, (unsigned long long)p99,
           (unsigned long long)ep99, (unsigned long long)lp99,
           drift_tput, drift_p99, mem_drop_kb);
    fflush(stdout);
}

// ---- Workload 1: Sustained ext4 mixed read/write/fsync/rename/unlink ----
static void bench_sust_ext4_mix(int secs) {
    if (!g_ext4_ready) { printf("SUST_SKIP sust_ext4_mix no_ext4\n"); return; }
    mkdir("/mnt/ext4/smix", 0755);
    char *wbuf = (char *)malloc(32768);
    char *rbuf = (char *)malloc(32768);
    memset(wbuf, 0x5A, 32768);

    long mem0 = read_mem_free_kb();
    LatRec early, late;
    lat_init(&early, 0x1111u);
    lat_init(&late, 0x2222u);

    uint64_t t_start = now_ns();
    uint64_t t_mid = t_start + (uint64_t)secs * 500000000ULL;
    uint64_t t_end = t_start + (uint64_t)secs * 1000000000ULL;
    uint32_t rng = 0x1234ABCDu;
    uint64_t iter = 0;

    while (1) {
        uint64_t op0 = now_ns();
        if (op0 >= t_end) break;
        rng = rng * 1664525u + 1013904223u;
        int slot = (int)(rng & 63u);
        size_t sz = 4096u * (1u + ((rng >> 8) & 7u)); // 4K..32K
        char p1[96], p2[96];
        snprintf(p1, sizeof(p1), "/mnt/ext4/smix/f%d", slot);
        snprintf(p2, sizeof(p2), "/mnt/ext4/smix/r%d", slot);
        wbuf[0] = (char)(iter & 0xff);

        int fd = open(p1, O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd < 0) fail_sust("sust_ext4_mix_open");
        if (write(fd, wbuf, sz) != (ssize_t)sz) fail_sust("sust_ext4_mix_write");
        if ((iter & 7u) == 0) (void)fsync(fd);
        else if ((iter & 3u) == 0) (void)fdatasync(fd);
        if ((iter & 3u) == 1) {
            if (pread(fd, rbuf, sz, 0) != (ssize_t)sz) fail_sust("sust_ext4_mix_pread");
        }
        close(fd);
        if ((iter & 3u) == 0) {
            if (rename(p1, p2) == 0) unlink(p2);
            else unlink(p1);
        } else if ((iter & 3u) == 2) {
            unlink(p1);
        }

        uint64_t op1 = now_ns();
        lat_add(op0 < t_mid ? &early : &late, op1 - op0);
        iter++;
    }
    uint64_t dur = now_ns() - t_start;
    for (int i = 0; i < 64; i++) {
        char p[96];
        snprintf(p, sizeof(p), "/mnt/ext4/smix/f%d", i); unlink(p);
        snprintf(p, sizeof(p), "/mnt/ext4/smix/r%d", i); unlink(p);
    }
    rmdir("/mnt/ext4/smix");
    sync();
    long mem1 = read_mem_free_kb();
    report_sust("sust_ext4_mix", dur, &early, &late, mem0, mem1);
    lat_free(&early); lat_free(&late);
    free(wbuf); free(rbuf);
}

// ---- Workload 2: Sustained 4-vCPU SMP worker pool (pipe + epoll + futex + fork) ----
typedef struct {
    int req_r, req_w;
    int rsp_r, rsp_w;
} WorkerChan;

static WorkerChan g_ch[3];
static volatile int g_smp_stop = 0;
static uint32_t g_smp_futex = 0;

static void *smp_pool_worker(void *arg) {
    int id = (int)(intptr_t)arg;
    int ep = epoll_create1(EPOLL_CLOEXEC);
    struct epoll_event ev = { .events = EPOLLIN, .data.fd = g_ch[id].req_r };
    epoll_ctl(ep, EPOLL_CTL_ADD, g_ch[id].req_r, &ev);
    struct epoll_event out[2];
    char buf[64];
    while (!g_smp_stop) {
        int n = epoll_wait(ep, out, 2, 50);
        if (n > 0) {
            ssize_t r = read(g_ch[id].req_r, buf, sizeof(buf));
            if (r > 0) {
                uint32_t v = __atomic_fetch_add(&g_smp_futex, 1, __ATOMIC_ACQ_REL);
                if ((v & 7u) == 0) {
                    syscall(SYS_futex, &g_smp_futex, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
                }
                buf[0] ^= 0x55;
                (void)write(g_ch[id].rsp_w, buf, (size_t)r);
            }
        }
    }
    close(ep);
    return NULL;
}

static void bench_sust_smp4_server(int secs) {
    long mem0 = read_mem_free_kb();
    g_smp_stop = 0;
    g_smp_futex = 0;
    pthread_t th[3];
    for (int i = 0; i < 3; i++) {
        int p1[2], p2[2];
        if (pipe2(p1, O_CLOEXEC) != 0 || pipe2(p2, O_CLOEXEC) != 0) fail_sust("smp_pipe");
        g_ch[i].req_r = p1[0]; g_ch[i].req_w = p1[1];
        g_ch[i].rsp_r = p2[0]; g_ch[i].rsp_w = p2[1];
        pthread_create(&th[i], NULL, smp_pool_worker, (void *)(intptr_t)i);
    }

    LatRec early, late;
    lat_init(&early, 0x3333u);
    lat_init(&late, 0x4444u);

    uint64_t t_start = now_ns();
    uint64_t t_mid = t_start + (uint64_t)secs * 500000000ULL;
    uint64_t t_end = t_start + (uint64_t)secs * 1000000000ULL;
    char msg[64], rsp[64];
    memset(msg, 0x42, sizeof(msg));
    uint64_t iter = 0;

    while (1) {
        uint64_t op0 = now_ns();
        if (op0 >= t_end) break;
        int w = (int)(iter % 3u);
        if (write(g_ch[w].req_w, msg, sizeof(msg)) != sizeof(msg)) fail_sust("smp_req_w");
        if (read(g_ch[w].rsp_r, rsp, sizeof(rsp)) != sizeof(rsp)) fail_sust("smp_rsp_r");
        // Periodic fork+wait worker lifecycle churn every 128 RPCs
        if ((iter & 127u) == 127u) {
            pid_t p = fork();
            if (p == 0) _exit(0);
            if (p > 0) waitpid(p, NULL, 0);
        }
        uint64_t op1 = now_ns();
        lat_add(op0 < t_mid ? &early : &late, op1 - op0);
        iter++;
    }
    uint64_t dur = now_ns() - t_start;
    g_smp_stop = 1;
    for (int i = 0; i < 3; i++) {
        (void)write(g_ch[i].req_w, msg, 1);
    }
    for (int i = 0; i < 3; i++) {
        pthread_join(th[i], NULL);
        close(g_ch[i].req_r); close(g_ch[i].req_w);
        close(g_ch[i].rsp_r); close(g_ch[i].rsp_w);
    }
    usleep(50000);
    long mem1 = read_mem_free_kb();
    report_sust("sust_smp4_server", dur, &early, &late, mem0, mem1);
    lat_free(&early); lat_free(&late);
}

// ---- Workload 3: Sustained TCPv4/v6 churn + 4K echo + background UDP burst ----
static volatile int g_net_stop = 0;

static void *net_accept_srv(void *arg) {
    int srv = (int)(intptr_t)arg;
    struct pollfd pfd = { .fd = srv, .events = POLLIN, .revents = 0 };
    char buf[4096];
    while (!g_net_stop) {
        int c = accept(srv, NULL, NULL);
        if (c < 0) {
            if (errno == EAGAIN || errno == EINTR) { (void)poll(&pfd, 1, 20); continue; }
            break;
        }
        int one = 1;
        setsockopt(c, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        size_t got = 0;
        while (got < sizeof(buf)) {
            ssize_t n = recv(c, buf + got, sizeof(buf) - got, 0);
            if (n <= 0) break;
            got += (size_t)n;
        }
        size_t sent = 0;
        while (sent < got) {
            ssize_t n = send(c, buf + sent, got - sent, 0);
            if (n <= 0) break;
            sent += (size_t)n;
        }
        close(c);
    }
    return NULL;
}

static void *net_udp_bg(void *arg) {
    (void)arg;
    int s1 = socket(AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    int s2 = socket(AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    if (s1 < 0 || s2 < 0) return NULL;
    struct sockaddr_in a = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = 0 };
    bind(s1, (struct sockaddr *)&a, sizeof(a));
    socklen_t al = sizeof(a);
    getsockname(s1, (struct sockaddr *)&a, &al);
    char buf[256];
    memset(buf, 0x33, sizeof(buf));
    while (!g_net_stop) {
        if (sendto(s2, buf, sizeof(buf), 0, (struct sockaddr *)&a, sizeof(a)) == sizeof(buf)) {
            (void)recv(s1, buf, sizeof(buf), 0);
        }
    }
    close(s1); close(s2);
    return NULL;
}

static void bench_sust_net_churn(int secs) {
    long mem0 = read_mem_free_kb();
    g_net_stop = 0;
    int one = 1;
    int srv4 = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    setsockopt(srv4, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in a4 = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = 0 };
    bind(srv4, (struct sockaddr *)&a4, sizeof(a4));
    socklen_t a4l = sizeof(a4); getsockname(srv4, (struct sockaddr *)&a4, &a4l);
    listen(srv4, 128);

    int srv6 = socket(AF_INET6, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    setsockopt(srv6, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in6 a6 = { .sin6_family = AF_INET6, .sin6_addr = IN6ADDR_LOOPBACK_INIT, .sin6_port = 0 };
    bind(srv6, (struct sockaddr *)&a6, sizeof(a6));
    socklen_t a6l = sizeof(a6); getsockname(srv6, (struct sockaddr *)&a6, &a6l);
    listen(srv6, 128);

    pthread_t t4, t6, tu;
    pthread_create(&t4, NULL, net_accept_srv, (void *)(intptr_t)srv4);
    pthread_create(&t6, NULL, net_accept_srv, (void *)(intptr_t)srv6);
    pthread_create(&tu, NULL, net_udp_bg, NULL);

    LatRec early, late;
    lat_init(&early, 0x5555u);
    lat_init(&late, 0x6666u);

    uint64_t t_start = now_ns();
    uint64_t t_mid = t_start + (uint64_t)secs * 500000000ULL;
    uint64_t t_end = t_start + (uint64_t)secs * 1000000000ULL;
    char wbuf[4096], rbuf[4096];
    memset(wbuf, 0x77, sizeof(wbuf));
    uint64_t iter = 0;

    while (1) {
        uint64_t op0 = now_ns();
        if (op0 >= t_end) break;
        int is_v6 = (int)(iter & 1u);
        int c = socket(is_v6 ? AF_INET6 : AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (c < 0) fail_sust("net_socket");
        struct linger lg = { 1, 0 };
        setsockopt(c, SOL_SOCKET, SO_LINGER, &lg, sizeof(lg));
        setsockopt(c, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        int rc = is_v6
            ? connect(c, (struct sockaddr *)&a6, sizeof(a6))
            : connect(c, (struct sockaddr *)&a4, sizeof(a4));
        if (rc == 0) {
            size_t sent = 0;
            while (sent < sizeof(wbuf)) {
                ssize_t n = send(c, wbuf + sent, sizeof(wbuf) - sent, 0);
                if (n <= 0) break;
                sent += (size_t)n;
            }
            size_t got = 0;
            while (got < sizeof(rbuf)) {
                ssize_t n = recv(c, rbuf + got, sizeof(rbuf) - got, 0);
                if (n <= 0) break;
                got += (size_t)n;
            }
        }
        close(c);
        uint64_t op1 = now_ns();
        lat_add(op0 < t_mid ? &early : &late, op1 - op0);
        iter++;
    }
    uint64_t dur = now_ns() - t_start;
    g_net_stop = 1;
    pthread_join(t4, NULL); pthread_join(t6, NULL); pthread_join(tu, NULL);
    close(srv4); close(srv6);
    usleep(50000);
    long mem1 = read_mem_free_kb();
    report_sust("sust_net_churn", dur, &early, &late, mem0, mem1);
    lat_free(&early); lat_free(&late);
}

// ---- Workload 4: Sustained MM working-set rotation + CoW + mprotect + madvise ----
static volatile int g_mm_stop = 0;

static void *mm_bg_rotator(void *arg) {
    int id = (int)(intptr_t)arg;
    const size_t sz = 256 * 1024;
    void *ring[16];
    memset(ring, 0, sizeof(ring));
    int idx = 0;
    while (!g_mm_stop) {
        if (ring[idx]) { munmap(ring[idx], sz); ring[idx] = NULL; }
        char *p = (char *)mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p != MAP_FAILED) {
            for (size_t o = 0; o < sz; o += 4096) p[o] = (char)(id + (o >> 12));
            ring[idx] = p;
        }
        idx = (idx + 1) & 15;
    }
    for (int i = 0; i < 16; i++) if (ring[i]) munmap(ring[i], sz);
    return NULL;
}

static void bench_sust_mm_workset(int secs) {
    long mem0 = read_mem_free_kb();
    g_mm_stop = 0;
    pthread_t bg[2];
    pthread_create(&bg[0], NULL, mm_bg_rotator, (void *)0);
    pthread_create(&bg[1], NULL, mm_bg_rotator, (void *)1);

    LatRec early, late;
    lat_init(&early, 0x7777u);
    lat_init(&late, 0x8888u);

    uint64_t t_start = now_ns();
    uint64_t t_mid = t_start + (uint64_t)secs * 500000000ULL;
    uint64_t t_end = t_start + (uint64_t)secs * 1000000000ULL;
    const size_t sz = 64 * 1024;
    uint64_t iter = 0;

    while (1) {
        uint64_t op0 = now_ns();
        if (op0 >= t_end) break;
        char *p = (char *)mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED) fail_sust("mm_mmap");
        for (size_t o = 0; o < sz; o += 4096) p[o] = (char)(iter + (o >> 12));
        mprotect(p + 8192, 16384, PROT_READ);
        mprotect(p + 8192, 16384, PROT_READ | PROT_WRITE);
        madvise(p + 32768, 16384, MADV_DONTNEED);
        p[32768] = 0x55;
        p[40960] = 0x66;
        munmap(p, sz);
        uint64_t op1 = now_ns();
        lat_add(op0 < t_mid ? &early : &late, op1 - op0);
        iter++;
    }
    uint64_t dur = now_ns() - t_start;
    g_mm_stop = 1;
    pthread_join(bg[0], NULL); pthread_join(bg[1], NULL);
    usleep(50000);
    long mem1 = read_mem_free_kb();
    report_sust("sust_mm_workset", dur, &early, &late, mem0, mem1);
    lat_free(&early); lat_free(&late);
}

// ---- Workload 5: EEVDF interactive wakeup latency under 100% 4-vCPU saturation ----
static volatile int g_eevdf_stop = 0;
static volatile uint64_t g_spin_sink = 0;

static void *eevdf_batch_spinner(void *arg) {
    uint64_t acc = (uint64_t)(uintptr_t)arg + 1;
    while (!g_eevdf_stop) {
        for (int i = 0; i < 4096; i++) {
            acc = acc * 6364136223846793005ULL + 1442695040888963407ULL;
        }
    }
    __atomic_fetch_xor(&g_spin_sink, acc, __ATOMIC_RELAXED);
    return NULL;
}

typedef struct { int rfd, wfd; } EchoPair;
static void *eevdf_interactive_peer(void *arg) {
    EchoPair *ep = (EchoPair *)arg;
    char c;
    while (read(ep->rfd, &c, 1) == 1) {
        if (c == 'Q') break;
        if (write(ep->wfd, &c, 1) != 1) break;
    }
    return NULL;
}

static void bench_sust_eevdf_interactive(int secs) {
    long mem0 = read_mem_free_kb();
    g_eevdf_stop = 0;
    pthread_t spin[4];
    for (int i = 0; i < 4; i++) {
        pthread_create(&spin[i], NULL, eevdf_batch_spinner, (void *)(uintptr_t)i);
    }

    int p_req[2], p_rsp[2];
    if (pipe2(p_req, O_CLOEXEC) != 0 || pipe2(p_rsp, O_CLOEXEC) != 0) fail_sust("eevdf_pipe");
    EchoPair ep = { p_req[0], p_rsp[1] };
    pthread_t peer;
    pthread_create(&peer, NULL, eevdf_interactive_peer, &ep);

    // Let spinners ramp up to full 4-vCPU saturation
    usleep(50000);

    LatRec early, late;
    lat_init(&early, 0x9999u);
    lat_init(&late, 0xAAAAu);

    uint64_t t_start = now_ns();
    uint64_t t_mid = t_start + (uint64_t)secs * 500000000ULL;
    uint64_t t_end = t_start + (uint64_t)secs * 1000000000ULL;
    struct timespec slp = { 0, 500000 }; // 500 us sleep between interactive wakeups

    while (1) {
        clock_nanosleep(CLOCK_MONOTONIC, 0, &slp, NULL);
        uint64_t op0 = now_ns();
        if (op0 >= t_end) break;
        char c = 'P';
        if (write(p_req[1], &c, 1) != 1) fail_sust("eevdf_w");
        if (read(p_rsp[0], &c, 1) != 1) fail_sust("eevdf_r");
        uint64_t op1 = now_ns();
        lat_add(op0 < t_mid ? &early : &late, op1 - op0);
    }
    uint64_t dur = now_ns() - t_start;
    char q = 'Q';
    (void)write(p_req[1], &q, 1);
    g_eevdf_stop = 1;
    pthread_join(peer, NULL);
    for (int i = 0; i < 4; i++) pthread_join(spin[i], NULL);
    close(p_req[0]); close(p_req[1]);
    close(p_rsp[0]); close(p_rsp[1]);
    usleep(50000);
    long mem1 = read_mem_free_kb();
    report_sust("sust_eevdf_interactive", dur, &early, &late, mem0, mem1);
    lat_free(&early); lat_free(&late);
}

static int parse_secs_from_cmdline(void) {
    FILE *f = fopen("/proc/cmdline", "r");
    if (!f) return 20;
    char buf[512];
    int secs = 20;
    if (fgets(buf, sizeof(buf), f)) {
        char *p = strstr(buf, "sust_secs=");
        if (p) {
            int v = atoi(p + 10);
            if (v >= 4 && v <= 300) secs = v;
        }
    }
    fclose(f);
    return secs;
}

int main(void) {
    setup_env();
    int secs = parse_secs_from_cmdline();
    printf("SUST_START secs_per_workload=%d ext4=%d\n", secs, g_ext4_ready);
    fflush(stdout);

    bench_sust_ext4_mix(secs);
    bench_sust_smp4_server(secs);
    bench_sust_net_churn(secs);
    bench_sust_mm_workset(secs);
    bench_sust_eevdf_interactive(secs);

    printf("SUST_DONE\n");
    fflush(stdout);
    sync();
    if (!getenv("LEVIA_NO_REBOOT")) {
        reboot(RB_POWER_OFF);
    }
    return 0;
}
