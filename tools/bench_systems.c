#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/futex.h>
#include <linux/seccomp.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/file.h>
#include <sys/inotify.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/sendfile.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/timerfd.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <stdatomic.h>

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

static void skip_bench(const char *name, const char *reason) {
    printf("BENCH_SKIP %s %s\n", name, reason);
    fflush(stdout);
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
static int g_cg2_ready = 0;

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
    mkdir("/sys/fs", 0755);
    mkdir("/sys/fs/cgroup", 0755);
    if (mount("none", "/sys/fs/cgroup", "cgroup2", 0, NULL) == 0 || errno == EBUSY) {
        g_cg2_ready = 1;
    }
    if (mount("/dev/vda", "/mnt/ext4", "ext4", 0, NULL) == 0 || errno == EBUSY) {
        g_ext4_ready = 1;
    }
    bring_up_loopback();
    struct rlimit rl = {4096, 4096};
    (void)setrlimit(RLIMIT_NOFILE, &rl);
}

/* ---- Domain 2: SMP 4-thread contention helpers ---- */

#define SMP_N 4

struct smp_ctx {
    pthread_barrier_t bar_start;
    uint64_t t_start[SMP_N];
    uint64_t t_end[SMP_N];
    uint64_t iters;
    int kind;
    int pfds[SMP_N][2];
    int tcp_cli[SMP_N];
    int tcp_acc[SMP_N];
    _Atomic uint32_t futex_words[SMP_N * 16]; /* separate cache lines */
};

static void *smp_worker(void *arg) {
    struct smp_ctx *ctx = (struct smp_ctx *)((uintptr_t)arg & ~(uintptr_t)7);
    int tid = (int)((uintptr_t)arg & 7);
    uint64_t iters = ctx->iters;

    pthread_barrier_wait(&ctx->bar_start);
    ctx->t_start[tid] = now_ns();
    if (ctx->kind == 0) {
        /* smp4_tmpfs_stat */
        struct stat st;
        for (uint64_t i = 0; i < iters; i++) {
            if (stat("/tmp/smp_stat_file", &st) != 0) fail_bench("smp4_tmpfs_stat");
        }
    } else if (ctx->kind == 1) {
        /* smp4_mmap_fault_4k */
        for (uint64_t i = 0; i < iters; i++) {
            unsigned char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) fail_bench("smp4_mmap_fault_4k");
            p[0] = (unsigned char)i;
            if (munmap(p, 4096) != 0) fail_bench("smp4_mmap_fault_4k");
        }
    } else if (ctx->kind == 2) {
        /* smp4_futex_uncontended */
        uint32_t *w = (uint32_t *)&ctx->futex_words[tid * 16];
        for (uint64_t i = 0; i < iters; i++) {
            syscall(SYS_futex, w, FUTEX_WAKE | FUTEX_PRIVATE_FLAG, 1, NULL, NULL, 0);
        }
    } else if (ctx->kind == 3) {
        /* smp4_pipe_pingpong */
        char buf[64];
        memset(buf, 0x33, sizeof(buf));
        int rfd = ctx->pfds[tid][0];
        int wfd = ctx->pfds[tid][1];
        for (uint64_t i = 0; i < iters; i++) {
            write_all(wfd, buf, 64, "smp4_pipe_pingpong");
            read_all(rfd, buf, 64, "smp4_pipe_pingpong");
        }
    } else if (ctx->kind == 4) {
        /* smp4_tcp_loopback */
        char sbuf[64], rbuf[64];
        memset(sbuf, 0x44, sizeof(sbuf));
        int cfd = ctx->tcp_cli[tid];
        int afd = ctx->tcp_acc[tid];
        for (uint64_t i = 0; i < iters; i++) {
            write_all(cfd, sbuf, 64, "smp4_tcp_loopback");
            read_all(afd, rbuf, 64, "smp4_tcp_loopback");
        }
    }
    ctx->t_end[tid] = now_ns();
    return NULL;
}

static void run_smp_bench(const char *name, struct smp_ctx *ctx, int kind, uint64_t iters) {
    ctx->kind = kind;
    ctx->iters = iters;
    pthread_barrier_init(&ctx->bar_start, NULL, SMP_N);
    pthread_t th[SMP_N];
    for (int t = 0; t < SMP_N; t++) {
        void *a = (void *)((uintptr_t)ctx | (uintptr_t)t);
        if (pthread_create(&th[t], NULL, smp_worker, a) != 0) fail_bench(name);
    }
    for (int t = 0; t < SMP_N; t++) pthread_join(th[t], NULL);
    pthread_barrier_destroy(&ctx->bar_start);
    uint64_t min_t0 = ctx->t_start[0], max_t1 = ctx->t_end[0];
    for (int t = 1; t < SMP_N; t++) {
        if (ctx->t_start[t] < min_t0) min_t0 = ctx->t_start[t];
        if (ctx->t_end[t] > max_t1) max_t1 = ctx->t_end[t];
    }
    /* Report wall_ns / total_ops (aggregate inverse throughput across 4 cores) */
    report_ns(name, (uint64_t)SMP_N * iters, max_t1 - min_t0);
}

/* ---- Domain 4: io_uring minimal ABI definitions ---- */

#ifndef SYS_io_uring_setup
#define SYS_io_uring_setup 425
#endif
#ifndef SYS_io_uring_enter
#define SYS_io_uring_enter 426
#endif

#define IORING_OFF_SQ_RING 0ULL
#define IORING_OFF_CQ_RING 0x8000000ULL
#define IORING_OFF_SQES    0x10000000ULL
#define IORING_ENTER_GETEVENTS 1U
#define IORING_OP_NOP  0
#define IORING_OP_READ 22

struct my_io_sqring_offsets {
    uint32_t head;
    uint32_t tail;
    uint32_t ring_mask;
    uint32_t ring_entries;
    uint32_t flags;
    uint32_t dropped;
    uint32_t array;
    uint32_t resv1;
    uint64_t user_addr;
};

struct my_io_cqring_offsets {
    uint32_t head;
    uint32_t tail;
    uint32_t ring_mask;
    uint32_t ring_entries;
    uint32_t overflow;
    uint32_t cqes;
    uint32_t flags;
    uint32_t resv1;
    uint64_t user_addr;
};

struct my_io_uring_params {
    uint32_t sq_entries;
    uint32_t cq_entries;
    uint32_t flags;
    uint32_t sq_thread_cpu;
    uint32_t sq_thread_idle;
    uint32_t features;
    uint32_t wq_fd;
    uint32_t resv[3];
    struct my_io_sqring_offsets sq_off;
    struct my_io_cqring_offsets cq_off;
};

struct my_io_uring_sqe {
    uint8_t  opcode;
    uint8_t  flags;
    uint16_t ioprio;
    int32_t  fd;
    uint64_t off;
    uint64_t addr;
    uint32_t len;
    uint32_t op_flags;
    uint64_t user_data;
    uint16_t buf_index;
    uint16_t personality;
    int32_t  splice_fd_in;
    uint64_t pad2[2];
};

struct my_io_uring_cqe {
    uint64_t user_data;
    int32_t  res;
    uint32_t flags;
};

static void run_io_uring_benches(void) {
    struct my_io_uring_params p;
    memset(&p, 0, sizeof(p));
    int rfd = (int)syscall(SYS_io_uring_setup, 64U, &p);
    if (rfd < 0) {
        skip_bench("iouring_nop_batch32", strerror(errno));
        skip_bench("iouring_read_4k_b8", strerror(errno));
        return;
    }
    size_t sq_sz = p.sq_off.array + p.sq_entries * sizeof(uint32_t);
    size_t cq_sz = p.cq_off.cqes + p.cq_entries * sizeof(struct my_io_uring_cqe);
    if (cq_sz > sq_sz) sq_sz = cq_sz;
    unsigned char *ring = mmap(NULL, sq_sz, PROT_READ | PROT_WRITE,
                               MAP_SHARED | MAP_POPULATE, rfd, IORING_OFF_SQ_RING);
    struct my_io_uring_sqe *sqes = mmap(NULL, p.sq_entries * sizeof(struct my_io_uring_sqe),
                                        PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE,
                                        rfd, IORING_OFF_SQES);
    if (ring == MAP_FAILED || sqes == MAP_FAILED) fail_bench("iouring_mmap");

    _Atomic uint32_t *sq_tail = (_Atomic uint32_t *)(ring + p.sq_off.tail);
    uint32_t sq_mask = *(uint32_t *)(ring + p.sq_off.ring_mask);
    uint32_t *sq_array = (uint32_t *)(ring + p.sq_off.array);
    _Atomic uint32_t *cq_head = (_Atomic uint32_t *)(ring + p.cq_off.head);
    _Atomic uint32_t *cq_tail = (_Atomic uint32_t *)(ring + p.cq_off.tail);
    uint32_t cq_mask = *(uint32_t *)(ring + p.cq_off.ring_mask);
    struct my_io_uring_cqe *cqes = (struct my_io_uring_cqe *)(ring + p.cq_off.cqes);

    /* 1. iouring_nop_batch32: 32 NOPs per io_uring_enter */
    {
        const uint64_t batches = 2000;
        const uint32_t B = 32;
        for (int w = 0; w < 20; w++) {
            uint32_t tail = atomic_load_explicit(sq_tail, memory_order_relaxed);
            for (uint32_t k = 0; k < B; k++) {
                uint32_t idx = (tail + k) & sq_mask;
                memset(&sqes[idx], 0, sizeof(sqes[idx]));
                sqes[idx].opcode = IORING_OP_NOP;
                sqes[idx].user_data = k;
                sq_array[idx] = idx;
            }
            atomic_store_explicit(sq_tail, tail + B, memory_order_release);
            long rc = syscall(SYS_io_uring_enter, rfd, B, B, IORING_ENTER_GETEVENTS, NULL, 0);
            if (rc < (long)B) fail_bench("iouring_nop_batch32");
            uint32_t ch = atomic_load_explicit(cq_head, memory_order_relaxed);
            uint32_t ct = atomic_load_explicit(cq_tail, memory_order_acquire);
            if (ct - ch < B) fail_bench("iouring_nop_batch32");
            atomic_store_explicit(cq_head, ch + B, memory_order_release);
        }
        uint64_t t0 = now_ns();
        for (uint64_t b = 0; b < batches; b++) {
            uint32_t tail = atomic_load_explicit(sq_tail, memory_order_relaxed);
            for (uint32_t k = 0; k < B; k++) {
                uint32_t idx = (tail + k) & sq_mask;
                memset(&sqes[idx], 0, sizeof(sqes[idx]));
                sqes[idx].opcode = IORING_OP_NOP;
                sqes[idx].user_data = k;
                sq_array[idx] = idx;
            }
            atomic_store_explicit(sq_tail, tail + B, memory_order_release);
            long rc = syscall(SYS_io_uring_enter, rfd, B, B, IORING_ENTER_GETEVENTS, NULL, 0);
            if (rc < (long)B) fail_bench("iouring_nop_batch32");
            uint32_t ch = atomic_load_explicit(cq_head, memory_order_relaxed);
            uint32_t ct = atomic_load_explicit(cq_tail, memory_order_acquire);
            if (ct - ch < B) fail_bench("iouring_nop_batch32");
            atomic_store_explicit(cq_head, ch + B, memory_order_release);
        }
        uint64_t t1 = now_ns();
        report_ns("iouring_nop_batch32", batches, t1 - t0);
    }

    /* 2. iouring_read_4k_b8: 8 x 4KB IORING_OP_READ from tmpfs per enter */
    {
        static unsigned char bufs[8][4096];
        static unsigned char initf[32768];
        memset(initf, 0x5c, sizeof(initf));
        int fd = open("/tmp/iouring_rd", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd < 0) fail_bench("iouring_read_4k_b8");
        if (pwrite(fd, initf, sizeof(initf), 0) != (ssize_t)sizeof(initf))
            fail_bench("iouring_read_4k_b8");

        const uint64_t batches = 1500;
        const uint32_t B = 8;
        for (int w = 0; w < 20; w++) {
            uint32_t tail = atomic_load_explicit(sq_tail, memory_order_relaxed);
            for (uint32_t k = 0; k < B; k++) {
                uint32_t idx = (tail + k) & sq_mask;
                memset(&sqes[idx], 0, sizeof(sqes[idx]));
                sqes[idx].opcode = IORING_OP_READ;
                sqes[idx].fd = fd;
                sqes[idx].off = (uint64_t)k * 4096ULL;
                sqes[idx].addr = (uint64_t)(uintptr_t)bufs[k];
                sqes[idx].len = 4096;
                sqes[idx].user_data = k;
                sq_array[idx] = idx;
            }
            atomic_store_explicit(sq_tail, tail + B, memory_order_release);
            long rc = syscall(SYS_io_uring_enter, rfd, B, B, IORING_ENTER_GETEVENTS, NULL, 0);
            if (rc < (long)B) fail_bench("iouring_read_4k_b8");
            uint32_t ch = atomic_load_explicit(cq_head, memory_order_relaxed);
            uint32_t ct = atomic_load_explicit(cq_tail, memory_order_acquire);
            if (ct - ch < B) fail_bench("iouring_read_4k_b8");
            for (uint32_t k = 0; k < B; k++) {
                if (cqes[(ch + k) & cq_mask].res != 4096) fail_bench("iouring_read_4k_b8");
            }
            atomic_store_explicit(cq_head, ch + B, memory_order_release);
        }
        uint64_t t0 = now_ns();
        for (uint64_t b = 0; b < batches; b++) {
            uint32_t tail = atomic_load_explicit(sq_tail, memory_order_relaxed);
            for (uint32_t k = 0; k < B; k++) {
                uint32_t idx = (tail + k) & sq_mask;
                memset(&sqes[idx], 0, sizeof(sqes[idx]));
                sqes[idx].opcode = IORING_OP_READ;
                sqes[idx].fd = fd;
                sqes[idx].off = (uint64_t)k * 4096ULL;
                sqes[idx].addr = (uint64_t)(uintptr_t)bufs[k];
                sqes[idx].len = 4096;
                sqes[idx].user_data = k;
                sq_array[idx] = idx;
            }
            atomic_store_explicit(sq_tail, tail + B, memory_order_release);
            long rc = syscall(SYS_io_uring_enter, rfd, B, B, IORING_ENTER_GETEVENTS, NULL, 0);
            if (rc < (long)B) fail_bench("iouring_read_4k_b8");
            uint32_t ch = atomic_load_explicit(cq_head, memory_order_relaxed);
            uint32_t ct = atomic_load_explicit(cq_tail, memory_order_acquire);
            if (ct - ch < B) fail_bench("iouring_read_4k_b8");
            atomic_store_explicit(cq_head, ch + B, memory_order_release);
        }
        uint64_t t1 = now_ns();
        report_ns("iouring_read_4k_b8", batches, t1 - t0);
        close(fd);
        unlink("/tmp/iouring_rd");
    }

    munmap(sqes, p.sq_entries * sizeof(struct my_io_uring_sqe));
    munmap(ring, sq_sz);
    close(rfd);
}

int main(void) {
    setup_env();

    /* ==== DOMAIN 1: Persistent Storage (ext4 + virtio-blk) ==== */
    if (!g_ext4_ready) {
        skip_bench("ext4_seq_write_4k", "no_ext4");
        skip_bench("ext4_seq_read_4k", "no_ext4");
        skip_bench("ext4_rand_pread_4k", "no_ext4");
        skip_bench("ext4_write_fsync_4k", "no_ext4");
        skip_bench("ext4_create_stat_unlink", "no_ext4");
        skip_bench("ext4_dir_readdir_64", "no_ext4");
    } else {
        static unsigned char blk[4096];
        memset(blk, 0xa5, sizeof(blk));

        /* 1. ext4_seq_write_4k: 512 x 4KB (2MB) buffered sequential write */
        {
            const uint64_t nblks = 512;
            int fd = open("/mnt/ext4/seqfile", O_CREAT | O_RDWR | O_TRUNC, 0644);
            if (fd < 0) fail_bench("ext4_seq_write_4k");
            uint64_t t0 = now_ns();
            for (uint64_t i = 0; i < nblks; i++) {
                if (pwrite(fd, blk, 4096, (off_t)(i * 4096)) != 4096)
                    fail_bench("ext4_seq_write_4k");
            }
            uint64_t t1 = now_ns();
            report("ext4_seq_write_4k", nblks, t0, t1);

            /* 2. ext4_seq_read_4k: 4 passes x 512 x 4KB warm sequential read */
            const uint64_t rpasses = 4;
            t0 = now_ns();
            for (uint64_t p = 0; p < rpasses; p++) {
                for (uint64_t i = 0; i < nblks; i++) {
                    if (pread(fd, blk, 4096, (off_t)(i * 4096)) != 4096)
                        fail_bench("ext4_seq_read_4k");
                }
            }
            t1 = now_ns();
            report("ext4_seq_read_4k", rpasses * nblks, t0, t1);

            /* 3. ext4_rand_pread_4k: 2000 random 4KB preads across 2MB file */
            const uint64_t riters = 2000;
            uint32_t rng = 0x12345678u;
            t0 = now_ns();
            for (uint64_t i = 0; i < riters; i++) {
                rng = rng * 1664525u + 1013904223u;
                uint64_t idx = (rng >> 16) % nblks;
                if (pread(fd, blk, 4096, (off_t)(idx * 4096)) != 4096)
                    fail_bench("ext4_rand_pread_4k");
            }
            t1 = now_ns();
            report("ext4_rand_pread_4k", riters, t0, t1);

            /* 4. ext4_write_fsync_4k: 64 x (4KB pwrite + fdatasync) */
            const uint64_t fiters = 64;
            for (int w = 0; w < 4; w++) {
                if (pwrite(fd, blk, 4096, 0) != 4096) fail_bench("ext4_write_fsync_4k");
                if (fdatasync(fd) != 0) fail_bench("ext4_write_fsync_4k");
            }
            t0 = now_ns();
            for (uint64_t i = 0; i < fiters; i++) {
                blk[0] = (unsigned char)i;
                if (pwrite(fd, blk, 4096, (off_t)((i & 63) * 4096)) != 4096)
                    fail_bench("ext4_write_fsync_4k");
                if (fdatasync(fd) != 0) fail_bench("ext4_write_fsync_4k");
            }
            t1 = now_ns();
            report("ext4_write_fsync_4k", fiters, t0, t1);
            close(fd);
            unlink("/mnt/ext4/seqfile");
        }

        /* 5. ext4_create_stat_unlink: 200 x (create+write+close+stat+unlink) */
        {
            const uint64_t iters = 200;
            char path[64];
            struct stat st;
            uint64_t t0 = now_ns();
            for (uint64_t i = 0; i < iters; i++) {
                snprintf(path, sizeof(path), "/mnt/ext4/cu_%llu", (unsigned long long)i);
                int fd = open(path, O_CREAT | O_RDWR | O_TRUNC, 0644);
                if (fd < 0) fail_bench("ext4_create_stat_unlink");
                if (write(fd, blk, 64) != 64) fail_bench("ext4_create_stat_unlink");
                close(fd);
                if (stat(path, &st) != 0) fail_bench("ext4_create_stat_unlink");
                if (unlink(path) != 0) fail_bench("ext4_create_stat_unlink");
            }
            uint64_t t1 = now_ns();
            report("ext4_create_stat_unlink", iters, t0, t1);
        }

        /* 6. ext4_dir_readdir_64: getdents64 over 64-file ext4 directory */
        {
            mkdir("/mnt/ext4/d64", 0755);
            char path[64];
            for (int k = 0; k < 64; k++) {
                snprintf(path, sizeof(path), "/mnt/ext4/d64/f_%02d", k);
                int fd = open(path, O_CREAT | O_WRONLY, 0644);
                if (fd < 0) fail_bench("ext4_dir_readdir_64");
                close(fd);
            }
            int dfd = open("/mnt/ext4/d64", O_RDONLY | O_DIRECTORY);
            if (dfd < 0) fail_bench("ext4_dir_readdir_64");
            char dbuf[4096];
            const uint64_t iters = 2000;
            for (int w = 0; w < 20; w++) {
                lseek(dfd, 0, SEEK_SET);
                while (syscall(SYS_getdents64, dfd, dbuf, sizeof(dbuf)) > 0) {}
            }
            uint64_t t0 = now_ns();
            for (uint64_t i = 0; i < iters; i++) {
                lseek(dfd, 0, SEEK_SET);
                while (syscall(SYS_getdents64, dfd, dbuf, sizeof(dbuf)) > 0) {}
            }
            uint64_t t1 = now_ns();
            report("ext4_dir_readdir_64", iters, t0, t1);
            close(dfd);
        }
    }

    /* ==== DOMAIN 2: 4-Core SMP Contention ==== */
    {
        static struct smp_ctx sctx;
        memset(&sctx, 0, sizeof(sctx));
        int sfd = open("/tmp/smp_stat_file", O_CREAT | O_RDWR, 0644);
        if (sfd < 0) fail_bench("smp4_tmpfs_stat");
        close(sfd);

        run_smp_bench("smp4_tmpfs_stat", &sctx, 0, 15000);
        run_smp_bench("smp4_mmap_fault_4k", &sctx, 1, 2000);
        run_smp_bench("smp4_futex_uncontended", &sctx, 2, 20000);

        for (int t = 0; t < SMP_N; t++) {
            if (pipe(sctx.pfds[t]) != 0) fail_bench("smp4_pipe_pingpong");
        }
        run_smp_bench("smp4_pipe_pingpong", &sctx, 3, 10000);
        for (int t = 0; t < SMP_N; t++) {
            close(sctx.pfds[t][0]);
            close(sctx.pfds[t][1]);
        }

        int srv = socket(AF_INET, SOCK_STREAM, 0);
        if (srv < 0) fail_bench("smp4_tcp_loopback");
        int one = 1;
        setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        if (bind(srv, (struct sockaddr *)&addr, sizeof(addr)) != 0) fail_bench("smp4_tcp_loopback");
        socklen_t alen = sizeof(addr);
        if (getsockname(srv, (struct sockaddr *)&addr, &alen) != 0) fail_bench("smp4_tcp_loopback");
        if (listen(srv, 16) != 0) fail_bench("smp4_tcp_loopback");
        for (int t = 0; t < SMP_N; t++) {
            sctx.tcp_cli[t] = socket(AF_INET, SOCK_STREAM, 0);
            if (sctx.tcp_cli[t] < 0) fail_bench("smp4_tcp_loopback");
            if (connect(sctx.tcp_cli[t], (struct sockaddr *)&addr, sizeof(addr)) != 0)
                fail_bench("smp4_tcp_loopback");
            sctx.tcp_acc[t] = accept(srv, NULL, NULL);
            if (sctx.tcp_acc[t] < 0) fail_bench("smp4_tcp_loopback");
            setsockopt(sctx.tcp_cli[t], IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
            setsockopt(sctx.tcp_acc[t], IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        }
        run_smp_bench("smp4_tcp_loopback", &sctx, 4, 3000);
        for (int t = 0; t < SMP_N; t++) {
            close(sctx.tcp_cli[t]);
            close(sctx.tcp_acc[t]);
        }
        close(srv);
        unlink("/tmp/smp_stat_file");
    }

    /* ==== DOMAIN 3: fork + execve + wait ==== */
    {
        const uint64_t iters = 100;
        char *argv_noop[] = { "/bin/noop", NULL };
        char *envp_noop[] = { "PATH=/bin", NULL };
        for (int w = 0; w < 5; w++) {
            pid_t pid = fork();
            if (pid < 0) fail_bench("fork_exec_wait_noop");
            if (pid == 0) {
                execve("/bin/noop", argv_noop, envp_noop);
                _exit(127);
            }
            int st = 0;
            if (waitpid(pid, &st, 0) != pid || !WIFEXITED(st) || WEXITSTATUS(st) != 0)
                fail_bench("fork_exec_wait_noop");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            pid_t pid = fork();
            if (pid < 0) fail_bench("fork_exec_wait_noop");
            if (pid == 0) {
                execve("/bin/noop", argv_noop, envp_noop);
                _exit(127);
            }
            int st = 0;
            if (waitpid(pid, &st, 0) != pid || !WIFEXITED(st) || WEXITSTATUS(st) != 0)
                fail_bench("fork_exec_wait_noop");
        }
        uint64_t t1 = now_ns();
        report("fork_exec_wait_noop", iters, t0, t1);
    }

    /* ==== DOMAIN 4: io_uring ==== */
    run_io_uring_benches();

    /* ==== DOMAIN 5: IPv6 Networking (::1) ==== */
    {
        int srv = socket(AF_INET6, SOCK_STREAM, 0);
        if (srv < 0) {
            skip_bench("tcp6_loopback_rr", strerror(errno));
            skip_bench("tcp6_loopback_16k", strerror(errno));
            skip_bench("udp6_loopback_64", strerror(errno));
        } else {
            int one = 1;
            setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
            struct sockaddr_in6 a6;
            memset(&a6, 0, sizeof(a6));
            a6.sin6_family = AF_INET6;
            a6.sin6_addr = in6addr_loopback;
            if (bind(srv, (struct sockaddr *)&a6, sizeof(a6)) != 0 ||
                listen(srv, 4) != 0) {
                close(srv);
                skip_bench("tcp6_loopback_rr", strerror(errno));
                skip_bench("tcp6_loopback_16k", strerror(errno));
                skip_bench("udp6_loopback_64", strerror(errno));
            } else {
                socklen_t alen = sizeof(a6);
                getsockname(srv, (struct sockaddr *)&a6, &alen);
                int cli = socket(AF_INET6, SOCK_STREAM, 0);
                if (cli < 0 || connect(cli, (struct sockaddr *)&a6, sizeof(a6)) != 0) {
                    if (cli >= 0) close(cli);
                    close(srv);
                    skip_bench("tcp6_loopback_rr", strerror(errno));
                    skip_bench("tcp6_loopback_16k", strerror(errno));
                    skip_bench("udp6_loopback_64", strerror(errno));
                } else {
                    int acc = accept(srv, NULL, NULL);
                    if (acc < 0) fail_bench("tcp6_loopback_rr");
                    setsockopt(cli, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
                    setsockopt(acc, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

                    char s64[64], r64[64];
                    memset(s64, 0x77, sizeof(s64));
                    const uint64_t rr_iters = 4000;
                    for (int w = 0; w < 50; w++) {
                        write_all(cli, s64, 64, "tcp6_loopback_rr");
                        read_all(acc, r64, 64, "tcp6_loopback_rr");
                    }
                    uint64_t t0 = now_ns();
                    for (uint64_t i = 0; i < rr_iters; i++) {
                        write_all(cli, s64, 64, "tcp6_loopback_rr");
                        read_all(acc, r64, 64, "tcp6_loopback_rr");
                    }
                    uint64_t t1 = now_ns();
                    report("tcp6_loopback_rr", rr_iters, t0, t1);

                    static unsigned char s16[16384], r16[16384];
                    memset(s16, 0x88, sizeof(s16));
                    const uint64_t b_iters = 2000;
                    for (int w = 0; w < 20; w++) {
                        write_all(cli, s16, sizeof(s16), "tcp6_loopback_16k");
                        read_all(acc, r16, sizeof(r16), "tcp6_loopback_16k");
                    }
                    t0 = now_ns();
                    for (uint64_t i = 0; i < b_iters; i++) {
                        write_all(cli, s16, sizeof(s16), "tcp6_loopback_16k");
                        read_all(acc, r16, sizeof(r16), "tcp6_loopback_16k");
                    }
                    t1 = now_ns();
                    report("tcp6_loopback_16k", b_iters, t0, t1);

                    close(cli);
                    close(acc);
                    close(srv);

                    /* UDPv6 loopback */
                    int urx = socket(AF_INET6, SOCK_DGRAM, 0);
                    int utx = socket(AF_INET6, SOCK_DGRAM, 0);
                    struct sockaddr_in6 ua;
                    memset(&ua, 0, sizeof(ua));
                    ua.sin6_family = AF_INET6;
                    ua.sin6_addr = in6addr_loopback;
                    if (urx < 0 || utx < 0 || bind(urx, (struct sockaddr *)&ua, sizeof(ua)) != 0)
                        fail_bench("udp6_loopback_64");
                    socklen_t ulen = sizeof(ua);
                    getsockname(urx, (struct sockaddr *)&ua, &ulen);
                    const uint64_t uiters = 10000;
                    for (int w = 0; w < 100; w++) {
                        if (sendto(utx, s64, 64, 0, (struct sockaddr *)&ua, sizeof(ua)) != 64)
                            fail_bench("udp6_loopback_64");
                        if (recvfrom(urx, r64, 64, 0, NULL, NULL) != 64)
                            fail_bench("udp6_loopback_64");
                    }
                    t0 = now_ns();
                    for (uint64_t i = 0; i < uiters; i++) {
                        if (sendto(utx, s64, 64, 0, (struct sockaddr *)&ua, sizeof(ua)) != 64)
                            fail_bench("udp6_loopback_64");
                        if (recvfrom(urx, r64, 64, 0, NULL, NULL) != 64)
                            fail_bench("udp6_loopback_64");
                    }
                    t1 = now_ns();
                    report("udp6_loopback_64", uiters, t0, t1);
                    close(urx);
                    close(utx);
                }
            }
        }
    }

    /* ==== DOMAIN 6: Virtual Filesystems (/proc) ==== */
    {
        static char pbuf[16384];
        const uint64_t iters = 2000;

        /* /proc/self/stat */
        for (int w = 0; w < 20; w++) {
            int fd = open("/proc/self/stat", O_RDONLY);
            if (fd < 0) fail_bench("proc_self_stat");
            if (read(fd, pbuf, sizeof(pbuf)) <= 0) fail_bench("proc_self_stat");
            close(fd);
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            int fd = open("/proc/self/stat", O_RDONLY);
            if (fd < 0) fail_bench("proc_self_stat");
            if (read(fd, pbuf, sizeof(pbuf)) <= 0) fail_bench("proc_self_stat");
            close(fd);
        }
        uint64_t t1 = now_ns();
        report("proc_self_stat", iters, t0, t1);

        /* /proc/self/maps with 64 extra non-mergeable VMAs */
        void *mvmas[64];
        for (int k = 0; k < 64; k++) {
            int prot = (k & 1) ? PROT_READ : (PROT_READ | PROT_WRITE);
            mvmas[k] = mmap(NULL, 4096, prot, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (mvmas[k] == MAP_FAILED) fail_bench("proc_self_maps_64vma");
        }
        const uint64_t miters = 1000;
        for (int w = 0; w < 20; w++) {
            int fd = open("/proc/self/maps", O_RDONLY);
            if (fd < 0) fail_bench("proc_self_maps_64vma");
            while (read(fd, pbuf, sizeof(pbuf)) > 0) {}
            close(fd);
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < miters; i++) {
            int fd = open("/proc/self/maps", O_RDONLY);
            if (fd < 0) fail_bench("proc_self_maps_64vma");
            while (read(fd, pbuf, sizeof(pbuf)) > 0) {}
            close(fd);
        }
        t1 = now_ns();
        report("proc_self_maps_64vma", miters, t0, t1);
        for (int k = 0; k < 64; k++) munmap(mvmas[k], 4096);

        /* /proc/meminfo */
        for (int w = 0; w < 20; w++) {
            int fd = open("/proc/meminfo", O_RDONLY);
            if (fd < 0) fail_bench("proc_meminfo");
            if (read(fd, pbuf, sizeof(pbuf)) <= 0) fail_bench("proc_meminfo");
            close(fd);
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            int fd = open("/proc/meminfo", O_RDONLY);
            if (fd < 0) fail_bench("proc_meminfo");
            if (read(fd, pbuf, sizeof(pbuf)) <= 0) fail_bench("proc_meminfo");
            close(fd);
        }
        t1 = now_ns();
        report("proc_meminfo", iters, t0, t1);
    }

    /* ==== DOMAIN 7: Untested Data-Movement, VM, Lock, Timer, Crypto Syscalls ==== */
    {
        /* copy_file_range 64KB tmpfs -> tmpfs */
        static unsigned char buf64[65536];
        memset(buf64, 0x2b, sizeof(buf64));
        int fsrc = open("/tmp/cfr_src", O_CREAT | O_RDWR | O_TRUNC, 0644);
        int fdst = open("/tmp/cfr_dst", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fsrc < 0 || fdst < 0) fail_bench("copy_file_range_64k");
        if (pwrite(fsrc, buf64, sizeof(buf64), 0) != (ssize_t)sizeof(buf64))
            fail_bench("copy_file_range_64k");
        if (pwrite(fdst, buf64, sizeof(buf64), 0) != (ssize_t)sizeof(buf64))
            fail_bench("copy_file_range_64k");
        const uint64_t cfr_iters = 2000;
        for (int w = 0; w < 20; w++) {
            loff_t oi = 0, oo = 0;
            if (syscall(SYS_copy_file_range, fsrc, &oi, fdst, &oo, (size_t)65536, 0U) != 65536)
                fail_bench("copy_file_range_64k");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < cfr_iters; i++) {
            loff_t oi = 0, oo = 0;
            if (syscall(SYS_copy_file_range, fsrc, &oi, fdst, &oo, (size_t)65536, 0U) != 65536)
                fail_bench("copy_file_range_64k");
        }
        uint64_t t1 = now_ns();
        report("copy_file_range_64k", cfr_iters, t0, t1);

        /* sendfile 64KB tmpfs -> pipe + drain */
        int sp[2];
        if (pipe(sp) != 0) fail_bench("sendfile_pipe_64k");
        fcntl(sp[1], F_SETPIPE_SZ, 65536);
        for (int w = 0; w < 20; w++) {
            off_t off = 0;
            if (sendfile(sp[1], fsrc, &off, 65536) != 65536) fail_bench("sendfile_pipe_64k");
            read_all(sp[0], buf64, 65536, "sendfile_pipe_64k");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < cfr_iters; i++) {
            off_t off = 0;
            if (sendfile(sp[1], fsrc, &off, 65536) != 65536) fail_bench("sendfile_pipe_64k");
            read_all(sp[0], buf64, 65536, "sendfile_pipe_64k");
        }
        t1 = now_ns();
        report("sendfile_pipe_64k", cfr_iters, t0, t1);
        close(sp[0]);
        close(sp[1]);
        close(fsrc);
        close(fdst);
        unlink("/tmp/cfr_src");
        unlink("/tmp/cfr_dst");

        /* madvise(MADV_DONTNEED) + refault 64KB (16 pages) */
        unsigned char *mp = mmap(NULL, 65536, PROT_READ | PROT_WRITE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (mp == MAP_FAILED) fail_bench("madvise_dontneed_64k");
        const uint64_t miters = 500;
        for (int w = 0; w < 10; w++) {
            for (size_t o = 0; o < 65536; o += 4096) mp[o] = 1;
            if (madvise(mp, 65536, MADV_DONTNEED) != 0) fail_bench("madvise_dontneed_64k");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < miters; i++) {
            for (size_t o = 0; o < 65536; o += 4096) mp[o] = (unsigned char)i;
            if (madvise(mp, 65536, MADV_DONTNEED) != 0) fail_bench("madvise_dontneed_64k");
        }
        t1 = now_ns();
        report("madvise_dontneed_64k", miters, t0, t1);
        munmap(mp, 65536);

        /* flock LOCK_EX + LOCK_UN */
        int lfd = open("/tmp/flock_file", O_CREAT | O_RDWR, 0644);
        if (lfd < 0) fail_bench("flock_lock_unlock");
        const uint64_t fl_iters = 20000;
        for (int w = 0; w < 100; w++) {
            if (flock(lfd, LOCK_EX) != 0 || flock(lfd, LOCK_UN) != 0) fail_bench("flock_lock_unlock");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < fl_iters; i++) {
            if (flock(lfd, LOCK_EX) != 0 || flock(lfd, LOCK_UN) != 0) fail_bench("flock_lock_unlock");
        }
        t1 = now_ns();
        report("flock_lock_unlock", fl_iters, t0, t1);
        close(lfd);
        unlink("/tmp/flock_file");

        /* getrandom 64 bytes */
        unsigned char rbytes[64];
        const uint64_t gr_iters = 20000;
        for (int w = 0; w < 100; w++) {
            if (getrandom(rbytes, sizeof(rbytes), 0) != 64) fail_bench("getrandom_64b");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < gr_iters; i++) {
            if (getrandom(rbytes, sizeof(rbytes), 0) != 64) fail_bench("getrandom_64b");
        }
        t1 = now_ns();
        report("getrandom_64b", gr_iters, t0, t1);

        /* timerfd arm + disarm */
        int tfd = timerfd_create(CLOCK_MONOTONIC, TFD_NONBLOCK);
        if (tfd < 0) fail_bench("timerfd_arm_disarm");
        struct itimerspec arm = { {0, 0}, {10, 0} };
        struct itimerspec disarm = { {0, 0}, {0, 0} };
        const uint64_t tf_iters = 10000;
        for (int w = 0; w < 100; w++) {
            if (timerfd_settime(tfd, 0, &arm, NULL) != 0 ||
                timerfd_settime(tfd, 0, &disarm, NULL) != 0)
                fail_bench("timerfd_arm_disarm");
        }
        t0 = now_ns();
        for (uint64_t i = 0; i < tf_iters; i++) {
            if (timerfd_settime(tfd, 0, &arm, NULL) != 0 ||
                timerfd_settime(tfd, 0, &disarm, NULL) != 0)
                fail_bench("timerfd_arm_disarm");
        }
        t1 = now_ns();
        report("timerfd_arm_disarm", tf_iters, t0, t1);
        close(tfd);
    }

    /* ==== DOMAIN 8: Active Container Features (seccomp, memcg, inotify) ==== */
    /* 8a. getpid under 10-instruction seccomp-BPF filter */
    {
        pid_t pid = fork();
        if (pid < 0) fail_bench("container_getpid_seccomp");
        if (pid == 0) {
            if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
                skip_bench("container_getpid_seccomp", strerror(errno));
                _exit(0);
            }
            struct sock_filter filt[] = {
                BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (offsetof(struct seccomp_data, arch))),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_AARCH64, 1, 0),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS),
                BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (offsetof(struct seccomp_data, nr))),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_reboot, 4, 0),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_mount, 3, 0),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_kexec_load, 2, 0),
                BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_ptrace, 1, 0),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
                BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM),
            };
            struct sock_fprog prog = {
                .len = (unsigned short)(sizeof(filt) / sizeof(filt[0])),
                .filter = filt,
            };
            if (prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog) != 0) {
                skip_bench("container_getpid_seccomp", strerror(errno));
                _exit(0);
            }
            const uint64_t iters = 100000;
            for (int w = 0; w < 1000; w++) (void)syscall(SYS_getpid);
            uint64_t t0 = now_ns();
            for (uint64_t i = 0; i < iters; i++) (void)syscall(SYS_getpid);
            uint64_t t1 = now_ns();
            report("container_getpid_seccomp", iters, t0, t1);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
    }

    /* 8b. Anonymous page faults inside non-root cgroup v2 with memory.max */
    if (!g_cg2_ready) {
        skip_bench("container_fault_memcg", "no_cgroup2");
    } else {
        int sc = open("/sys/fs/cgroup/cgroup.subtree_control", O_WRONLY);
        if (sc >= 0) {
            (void)write(sc, "+memory", 7);
            close(sc);
        }
        mkdir("/sys/fs/cgroup/bench_cg", 0755);
        int mf = open("/sys/fs/cgroup/bench_cg/memory.max", O_WRONLY);
        if (mf < 0) {
            skip_bench("container_fault_memcg", "no_memcg");
        } else {
            (void)write(mf, "268435456", 9);
            close(mf);
            pid_t pid = fork();
            if (pid < 0) fail_bench("container_fault_memcg");
            if (pid == 0) {
                int pf = open("/sys/fs/cgroup/bench_cg/cgroup.procs", O_WRONLY);
                if (pf < 0) {
                    skip_bench("container_fault_memcg", "no_procs");
                    _exit(0);
                }
                char pids[32];
                int n = snprintf(pids, sizeof(pids), "%d", getpid());
                if (write(pf, pids, (size_t)n) <= 0) {
                    close(pf);
                    skip_bench("container_fault_memcg", "attach_fail");
                    _exit(0);
                }
                close(pf);
                const uint64_t iters = 100;
                const size_t sz = 256 * 1024; /* 64 pages */
                for (int w = 0; w < 5; w++) {
                    unsigned char *p = mmap(NULL, sz, PROT_READ | PROT_WRITE,
                                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
                    if (p == MAP_FAILED) fail_bench("container_fault_memcg");
                    for (size_t o = 0; o < sz; o += 4096) p[o] = 1;
                    munmap(p, sz);
                }
                uint64_t t0 = now_ns();
                for (uint64_t i = 0; i < iters; i++) {
                    unsigned char *p = mmap(NULL, sz, PROT_READ | PROT_WRITE,
                                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
                    if (p == MAP_FAILED) fail_bench("container_fault_memcg");
                    for (size_t o = 0; o < sz; o += 4096) p[o] = (unsigned char)i;
                    munmap(p, sz);
                }
                uint64_t t1 = now_ns();
                report("container_fault_memcg", iters, t0, t1);
                _exit(0);
            }
            int st = 0;
            waitpid(pid, &st, 0);
            rmdir("/sys/fs/cgroup/bench_cg");
        }
    }

    /* 8c. open/close with active inotify watch on directory */
    {
        mkdir("/tmp/ino_dir", 0755);
        int fd = open("/tmp/ino_dir/f", O_CREAT | O_RDWR, 0644);
        if (fd < 0) fail_bench("container_open_inotify");
        close(fd);
        int ifd = inotify_init1(IN_NONBLOCK);
        if (ifd < 0) {
            skip_bench("container_open_inotify", strerror(errno));
        } else {
            int wd = inotify_add_watch(ifd, "/tmp/ino_dir", IN_OPEN | IN_CLOSE_NOWRITE | IN_MODIFY);
            if (wd < 0) fail_bench("container_open_inotify");
            char ibuf[4096];
            const uint64_t iters = 10000;
            uint64_t t0 = now_ns();
            for (uint64_t i = 0; i < iters; i++) {
                int f = open("/tmp/ino_dir/f", O_RDONLY);
                if (f < 0) fail_bench("container_open_inotify");
                close(f);
                if ((i & 31) == 31) {
                    while (read(ifd, ibuf, sizeof(ibuf)) > 0) {}
                }
            }
            uint64_t t1 = now_ns();
            report("container_open_inotify", iters, t0, t1);
            close(ifd);
        }
        unlink("/tmp/ino_dir/f");
        rmdir("/tmp/ino_dir");
    }

    /* ==== DOMAIN 9: Composite Macro-Workflow (64-conn epoll + TCP + stat + tmpfs 4KB) ==== */
    {
        const int NCONN = 64;
        static unsigned char body[4096], rbody[4096];
        memset(body, 0x61, sizeof(body));
        int ftmp = open("/tmp/http_obj", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (ftmp < 0) fail_bench("macro_epoll_http_64c");
        if (pwrite(ftmp, body, sizeof(body), 0) != (ssize_t)sizeof(body))
            fail_bench("macro_epoll_http_64c");

        int srv = socket(AF_INET, SOCK_STREAM, 0);
        if (srv < 0) fail_bench("macro_epoll_http_64c");
        int one = 1;
        setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        struct sockaddr_in addr;
        memset(&addr, 0, sizeof(addr));
        addr.sin_family = AF_INET;
        addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        if (bind(srv, (struct sockaddr *)&addr, sizeof(addr)) != 0 ||
            listen(srv, NCONN + 16) != 0)
            fail_bench("macro_epoll_http_64c");
        socklen_t alen = sizeof(addr);
        getsockname(srv, (struct sockaddr *)&addr, &alen);

        int cli[64], acc[64];
        int ep = epoll_create1(0);
        if (ep < 0) fail_bench("macro_epoll_http_64c");
        for (int i = 0; i < NCONN; i++) {
            cli[i] = socket(AF_INET, SOCK_STREAM, 0);
            if (cli[i] < 0) fail_bench("macro_epoll_http_64c");
            if (connect(cli[i], (struct sockaddr *)&addr, sizeof(addr)) != 0)
                fail_bench("macro_epoll_http_64c");
            acc[i] = accept(srv, NULL, NULL);
            if (acc[i] < 0) fail_bench("macro_epoll_http_64c");
            setsockopt(cli[i], IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
            setsockopt(acc[i], IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
            struct epoll_event ev;
            ev.events = EPOLLIN;
            ev.data.u32 = (uint32_t)i;
            if (epoll_ctl(ep, EPOLL_CTL_ADD, acc[i], &ev) != 0)
                fail_bench("macro_epoll_http_64c");
        }

        char req[128], rreq[128];
        memset(req, 'G', sizeof(req));
        struct epoll_event out[16];
        struct stat st;
        const uint64_t iters = 640; /* 10 full sweeps across 64 conns */
        for (int w = 0; w < 16; w++) {
            int idx = w % NCONN;
            write_all(cli[idx], req, sizeof(req), "macro_epoll_http_64c");
            int n = epoll_wait(ep, out, 16, 1000);
            if (n != 1) fail_bench("macro_epoll_http_64c");
            int cidx = (int)out[0].data.u32;
            read_all(acc[cidx], rreq, sizeof(rreq), "macro_epoll_http_64c");
            if (stat("/tmp/http_obj", &st) != 0) fail_bench("macro_epoll_http_64c");
            if (pread(ftmp, body, 4096, 0) != 4096) fail_bench("macro_epoll_http_64c");
            write_all(acc[cidx], body, 4096, "macro_epoll_http_64c");
            read_all(cli[cidx], rbody, 4096, "macro_epoll_http_64c");
        }
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < iters; i++) {
            int idx = (int)(i % (uint64_t)NCONN);
            write_all(cli[idx], req, sizeof(req), "macro_epoll_http_64c");
            int n = epoll_wait(ep, out, 16, 1000);
            if (n != 1) fail_bench("macro_epoll_http_64c");
            int cidx = (int)out[0].data.u32;
            read_all(acc[cidx], rreq, sizeof(rreq), "macro_epoll_http_64c");
            if (stat("/tmp/http_obj", &st) != 0) fail_bench("macro_epoll_http_64c");
            if (pread(ftmp, body, 4096, 0) != 4096) fail_bench("macro_epoll_http_64c");
            write_all(acc[cidx], body, 4096, "macro_epoll_http_64c");
            read_all(cli[cidx], rbody, 4096, "macro_epoll_http_64c");
        }
        uint64_t t1 = now_ns();
        report("macro_epoll_http_64c", iters, t0, t1);

        close(ep);
        for (int i = 0; i < NCONN; i++) {
            close(cli[i]);
            close(acc[i]);
        }
        close(srv);
        close(ftmp);
        unlink("/tmp/http_obj");
    }

    printf("BENCH_DONE\n");
    fflush(stdout);
    return 0;
}
