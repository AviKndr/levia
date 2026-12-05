// SPDX-License-Identifier: Apache-2.0 OR MIT
// Long-running endurance soak & Linux 7.3/7.4 live UAPI self-check workload.
// Modes (argv[1]):
//   verify7374      - live UAPI verification for Linux 7.3.7 & 7.4-rc5 features
//   mm <secs>       - sustained mmap/mprotect/mremap/CoW/tmpfs/THP/RWF_DONTCACHE soak
//   ext4 <secs>     - sustained ext4 buffered_iomap + JBD2 wraparound soak (on /mnt)
//   smp <secs>      - sustained 4-vCPU clone/wait/futex/pipe/epoll/SCM_RIGHTS/signal soak
//   net <secs>      - sustained TCPv4/v6 churn + UDPv4/v6 burst + AF_UNIX soak
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/futex.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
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
#include <sys/prctl.h>
#include <sys/reboot.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef SYS_fchroot
#define SYS_fchroot 472
#endif
#ifndef SYS_close_range
#define SYS_close_range 436
#endif
#ifndef SYS_landlock_create_ruleset
#define SYS_landlock_create_ruleset 444
#define SYS_landlock_add_rule 445
#define SYS_landlock_restrict_self 446
#endif
#ifndef SYS_userfaultfd
#define SYS_userfaultfd 282
#endif
#ifndef SYS_preadv2
#define SYS_preadv2 286
#define SYS_pwritev2 287
#endif

#define FD_FAILFS_ROOT (-10004)
#define CLOSE_RANGE_UNSHARE_F (1U << 1)
#define CLOSE_RANGE_CLOEXEC_F (1U << 2)
#define CLOSE_RANGE_EXCEPT_F (1U << 3)
#define CLOSE_RANGE_CLOEXEC_ONLY_F (1U << 4)
#define RWF_DONTCACHE_F 0x80U

#define UFFD_API_VAL 0xAAULL
#define UFFDIO_API_CMD 0xc018aa3fU
#define UFFDIO_REGISTER_CMD 0xc020aa00U
#define UFFDIO_RWPROTECT_CMD 0xc018aa09U
#define UFFDIO_SET_MODE_CMD 0x4010aa0aU
#define UFFDIO_REGISTER_MODE_RWP_F (1ULL << 3)
#define UFFD_FEATURE_RWP_F (1ULL << 17)
#define UFFD_FEATURE_RWP_ASYNC_F (1ULL << 18)
#define UFFD_RWP_MODE_RWP_F (1ULL << 0)

#define LL_CREATE_VERSION (1U << 0)
#define LL_RULE_NAMESPACE 3U
#define LL_RULE_CAPABILITY 4U
#define LL_PERM_NS_USE (1ULL << 0)
#define LL_PERM_CAP_USE (1ULL << 1)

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

static long read_mem_total_kb(void) {
    FILE *f = fopen("/proc/meminfo", "r");
    if (!f) return -1;
    char line[128];
    long val = -1;
    while (fgets(line, sizeof(line), f)) {
        if (strncmp(line, "MemTotal:", 9) == 0) {
            sscanf(line + 9, "%ld", &val);
            break;
        }
    }
    fclose(f);
    return val;
}

// ---- Live Linux 7.3.7 & 7.4-rc5 UAPI verification ----
static int run_verify7374(void) {
    int errs = 0;

    // 1. close_range CLOSE_RANGE_EXCEPT & CLOSE_RANGE_CLOEXEC_ONLY (Linux 7.4)
    {
        int fds[5];
        for (int i = 0; i < 5; i++) {
            fds[i] = open("/dev/null", O_RDONLY | ((i & 1) ? O_CLOEXEC : 0));
            if (fds[i] < 0) { printf("V7374_FAIL open null\n"); return 1; }
        }
        // Conflict CLOEXEC | CLOEXEC_ONLY -> EINVAL
        if (syscall(SYS_close_range, fds[0], fds[4], CLOSE_RANGE_CLOEXEC_F | CLOSE_RANGE_CLOEXEC_ONLY_F) == 0 || errno != EINVAL) {
            printf("V7374_FAIL close_range conflict errno=%d\n", errno);
            errs++;
        }
        // CLOEXEC_ONLY across [fds[0], fds[2]] closes only fds[1]
        if (syscall(SYS_close_range, fds[0], fds[2], CLOSE_RANGE_CLOEXEC_ONLY_F) != 0) {
            printf("V7374_FAIL close_range cloexec_only errno=%d\n", errno);
            errs++;
        }
        if (fcntl(fds[0], F_GETFD) < 0 || fcntl(fds[1], F_GETFD) >= 0 || fcntl(fds[2], F_GETFD) < 0) {
            printf("V7374_FAIL close_range cloexec_only state\n");
            errs++;
        }
        // EXCEPT in a forked child so we don't close stdout/stderr
        pid_t p = fork();
        if (p == 0) {
            int keep_lo = fds[2], keep_hi = fds[3];
            if (syscall(SYS_close_range, keep_lo, keep_hi, CLOSE_RANGE_EXCEPT_F) != 0) _exit(10);
            if (fcntl(fds[0], F_GETFD) >= 0) _exit(11);
            if (fcntl(fds[2], F_GETFD) < 0) _exit(12);
            if (fcntl(fds[3], F_GETFD) < 0) _exit(13);
            if (fcntl(fds[4], F_GETFD) >= 0) _exit(14);
            _exit(0);
        }
        int st = 0;
        waitpid(p, &st, 0);
        if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
            printf("V7374_FAIL close_range except child_st=%d\n", st);
            errs++;
        }
        for (int i = 0; i < 5; i++) close(fds[i]);
        printf("V7374_PASS close_range_except_cloexec_only\n");
    }

    // 2. fchroot(FD_FAILFS_ROOT) & fchdir(FD_FAILFS_ROOT) (Linux 7.3)
    {
        pid_t p = fork();
        if (p == 0) {
            if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) _exit(20);
            if (syscall(SYS_fchroot, FD_FAILFS_ROOT, 0) != 0) _exit(21);
            int fd = open("/dev/null", O_RDONLY);
            if (fd >= 0 || errno != EOPNOTSUPP) _exit(22);
            if (fchdir(FD_FAILFS_ROOT) != 0) _exit(23);
            char cwd[64];
            if (getcwd(cwd, sizeof(cwd)) != NULL || errno != EOPNOTSUPP) _exit(24);
            _exit(0);
        }
        int st = 0;
        waitpid(p, &st, 0);
        if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
            printf("V7374_FAIL fchroot_failfs child_st=%d\n", st);
            errs++;
        } else {
            printf("V7374_PASS fchroot_failfs\n");
        }
    }

    // 3. RWF_DONTCACHE preadv2/pwritev2 (Linux 7.3)
    {
        int fd = open("/tmp/dontcache_test", O_CREAT | O_RDWR | O_TRUNC, 0600);
        if (fd < 0) { printf("V7374_FAIL dontcache open\n"); errs++; }
        else {
            char wbuf[4096], rbuf[4096];
            memset(wbuf, 0x5A, sizeof(wbuf));
            struct iovec wiov = { wbuf, sizeof(wbuf) };
            struct iovec riov = { rbuf, sizeof(rbuf) };
            ssize_t wn = syscall(SYS_pwritev2, fd, &wiov, 1, 0L, 0L, RWF_DONTCACHE_F);
            ssize_t rn = syscall(SYS_preadv2, fd, &riov, 1, 0L, 0L, RWF_DONTCACHE_F);
            if (wn != 4096 || rn != 4096 || memcmp(wbuf, rbuf, 4096) != 0) {
                printf("V7374_FAIL rwf_dontcache wn=%zd rn=%zd errno=%d\n", wn, rn, errno);
                errs++;
            } else {
                printf("V7374_PASS rwf_dontcache\n");
            }
            close(fd);
            unlink("/tmp/dontcache_test");
        }
    }

    // 4. userfaultfd RWP + UFFDIO_SET_MODE (RWP_ASYNC) + UFFDIO_RWPROTECT (Linux 7.3)
    {
        int ufd = (int)syscall(SYS_userfaultfd, O_CLOEXEC | O_NONBLOCK);
        if (ufd < 0) {
            printf("V7374_FAIL uffd open errno=%d\n", errno);
            errs++;
        } else {
            struct { uint64_t api, features, ioctls; } api_req = { UFFD_API_VAL, UFFD_FEATURE_RWP_F, 0 };
            if (ioctl(ufd, UFFDIO_API_CMD, &api_req) != 0 ||
                (api_req.features & (UFFD_FEATURE_RWP_F | UFFD_FEATURE_RWP_ASYNC_F)) != (UFFD_FEATURE_RWP_F | UFFD_FEATURE_RWP_ASYNC_F)) {
                printf("V7374_FAIL uffd api feat=0x%llx errno=%d\n", (unsigned long long)api_req.features, errno);
                errs++;
            } else {
                char *pg = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
                pg[0] = 0x42;
                struct { uint64_t start, len, mode, ioctls; } reg = { (uint64_t)pg, 4096, UFFDIO_REGISTER_MODE_RWP_F, 0 };
                struct { uint64_t enable, disable; } sm = { UFFD_FEATURE_RWP_ASYNC_F, 0 };
                struct { uint64_t start, len, mode; } rwp = { (uint64_t)pg, 4096, UFFD_RWP_MODE_RWP_F };
                if (ioctl(ufd, UFFDIO_REGISTER_CMD, &reg) != 0 ||
                    ioctl(ufd, UFFDIO_SET_MODE_CMD, &sm) != 0 ||
                    ioctl(ufd, UFFDIO_RWPROTECT_CMD, &rwp) != 0) {
                    printf("V7374_FAIL uffd rwp setup errno=%d\n", errno);
                    errs++;
                } else {
                    // Read + write on RWP_ASYNC-protected page resolves silently in-kernel!
                    volatile char v = pg[0];
                    pg[1] = (char)(v + 1);
                    if (v != 0x42 || pg[1] != 0x43) {
                        printf("V7374_FAIL uffd rwp_async data mismatch\n");
                        errs++;
                    } else {
                        printf("V7374_PASS uffd_rwp_async\n");
                    }
                }
                munmap(pg, 4096);
            }
            close(ufd);
        }
    }

    // 5. Landlock ABI v12 namespace + capability rules (Linux 7.4)
    {
        long abi = syscall(SYS_landlock_create_ruleset, NULL, 0, LL_CREATE_VERSION);
        if (abi != 12) {
            printf("V7374_FAIL landlock abi=%ld expected=12\n", abi);
            errs++;
        } else {
            pid_t p = fork();
            if (p == 0) {
                struct {
                    uint64_t handled_fs, handled_net, scoped;
                    uint64_t quiet_fs, quiet_net, quiet_scoped;
                    uint64_t handled_permissions;
                } attr = { 0, 0, 0, 0, 0, 0, LL_PERM_NS_USE | LL_PERM_CAP_USE };
                int rs = (int)syscall(SYS_landlock_create_ruleset, &attr, sizeof(attr), 0);
                if (rs < 0) _exit(30);
                struct { uint64_t perms, allowed, quiet; } ns_r = { LL_PERM_NS_USE, CLONE_NEWUTS, 0 };
                struct { uint64_t perms, allowed, quiet; } cap_r = { LL_PERM_CAP_USE, (1ULL << 21), 0 }; // CAP_SYS_ADMIN only
                if (syscall(SYS_landlock_add_rule, rs, LL_RULE_NAMESPACE, &ns_r, 0) != 0) _exit(31);
                if (syscall(SYS_landlock_add_rule, rs, LL_RULE_CAPABILITY, &cap_r, 0) != 0) _exit(32);
                if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) _exit(33);
                if (syscall(SYS_landlock_restrict_self, rs, 0) != 0) _exit(34);
                close(rs);
                // CLONE_NEWUTS allowed; CLONE_NEWIPC must fail with EPERM!
                if (unshare(CLONE_NEWIPC) == 0 || errno != EPERM) _exit(35);
                if (unshare(CLONE_NEWUTS) != 0) _exit(36);
                _exit(0);
            }
            int st = 0;
            waitpid(p, &st, 0);
            if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
                printf("V7374_FAIL landlock_v12 child_st=%d\n", st);
                errs++;
            } else {
                printf("V7374_PASS landlock_abi_v12\n");
            }
        }
    }

    if (errs == 0) printf("VERIFY7374_CLEAN\n");
    return errs ? 1 : 0;
}

// ---- Domain 1: MM + Fragmentation + CoW + THP + tmpfs Soak ----
static volatile int g_stop = 0;
static volatile uint64_t g_ops = 0;

static void *mm_worker(void *arg) {
    int id = (int)(uintptr_t)arg;
    uint32_t rng = 0x12345678u ^ (uint32_t)(id * 2654435761u);
    void *slots[16];
    size_t slens[16];
    memset(slots, 0, sizeof(slots));
    memset(slens, 0, sizeof(slens));
    char tpath[64];
    snprintf(tpath, sizeof(tpath), "/tmp/soak_mm_%d", id);

    while (!g_stop) {
        rng = rng * 1664525u + 1013904223u;
        int idx = (int)(rng & 15u);
        if (slots[idx]) {
            munmap(slots[idx], slens[idx]);
            slots[idx] = NULL;
            slens[idx] = 0;
        }
        size_t sz;
        unsigned kind = (rng >> 8) & 7u;
        if (kind == 0) sz = 2 * 1024 * 1024; // 2 MiB THP candidate
        else if (kind <= 2) sz = 256 * 1024;
        else if (kind <= 4) sz = 64 * 1024;
        else sz = 4096 * (1u + ((rng >> 12) & 7u));

        char *p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p != MAP_FAILED) {
            for (size_t o = 0; o < sz; o += 4096) p[o] = (char)(id + (o >> 12));
            if (sz >= 16384 && (rng & 32u)) {
                mprotect(p + 4096, 4096, PROT_READ);
                madvise(p + 8192, 4096, MADV_DONTNEED);
                p[8192] = 0x77;
            }
            if (sz == 64 * 1024 && (rng & 64u)) {
                char *np = mremap(p, sz, 128 * 1024, MREMAP_MAYMOVE);
                if (np != MAP_FAILED) {
                    p = np;
                    sz = 128 * 1024;
                    p[124 * 1024] = 0x33;
                }
            }
            slots[idx] = p;
            slens[idx] = sz;
        }
        // Periodic tmpfs file churn + RWF_DONTCACHE
        if ((rng & 127u) == 0) {
            int fd = open(tpath, O_CREAT | O_RDWR | O_TRUNC, 0600);
            if (fd >= 0) {
                char buf[8192];
                memset(buf, (int)(rng & 0xff), sizeof(buf));
                struct iovec iov = { buf, sizeof(buf) };
                (void)syscall(SYS_pwritev2, fd, &iov, 1, 0L, 0L, RWF_DONTCACHE_F);
                char *mp = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
                if (mp != MAP_FAILED) {
                    mp[0] ^= 1;
                    munmap(mp, 8192);
                }
                close(fd);
                unlink(tpath);
            }
        }
        __atomic_fetch_add(&g_ops, 1, __ATOMIC_RELAXED);
    }
    for (int i = 0; i < 16; i++) {
        if (slots[i]) munmap(slots[i], slens[i]);
    }
    unlink(tpath);
    return NULL;
}

static uint64_t probe_mm_ns(void) {
    uint64_t t0 = now_ns();
    for (int i = 0; i < 256; i++) {
        char *p = mmap(NULL, 16384, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p != MAP_FAILED) {
            p[0] = 1; p[4096] = 2; p[8192] = 3; p[12288] = 4;
            munmap(p, 16384);
        }
    }
    return (now_ns() - t0) / 256;
}

static int run_soak_mm(int secs) {
    long total_kb = read_mem_total_kb();
    printf("SOAK_START domain=mm secs=%d mem_total_kb=%ld mem_free_kb=%ld\n", secs, total_kb, read_mem_free_kb());
    fflush(stdout);
    g_stop = 0; g_ops = 0;
    pthread_t th[3];
    for (int i = 0; i < 3; i++) pthread_create(&th[i], NULL, mm_worker, (void *)(uintptr_t)i);

    uint64_t t_start = now_ns();
    for (int s = 1; s <= secs; s++) {
        // Periodic CoW fork from main thread
        char *cow = mmap(NULL, 256 * 1024, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (cow != MAP_FAILED) {
            for (size_t o = 0; o < 256 * 1024; o += 4096) cow[o] = (char)s;
            pid_t p = fork();
            if (p == 0) {
                for (size_t o = 0; o < 256 * 1024; o += 8192) cow[o] ^= 0xff;
                _exit(0);
            }
            if (p > 0) waitpid(p, NULL, 0);
            munmap(cow, 256 * 1024);
        }
        uint64_t target = t_start + (uint64_t)s * 1000000000ULL;
        while (now_ns() < target) usleep(20000);
        if (s % 10 == 0 || s == secs) {
            uint64_t pns = probe_mm_ns();
            printf("SOAK_SAMPLE domain=mm t=%d mem_free_kb=%ld ops=%llu probe_ns=%llu\n",
                   s, read_mem_free_kb(), (unsigned long long)__atomic_load_n(&g_ops, __ATOMIC_RELAXED),
                   (unsigned long long)pns);
            fflush(stdout);
        }
    }
    g_stop = 1;
    for (int i = 0; i < 3; i++) pthread_join(th[i], NULL);
    usleep(100000);
    printf("SOAK_DONE domain=mm mem_total_kb=%ld mem_free_kb=%ld ops=%llu\n",
           total_kb, read_mem_free_kb(), (unsigned long long)g_ops);
    fflush(stdout);
    return 0;
}

// ---- Domain 2: Ext4 buffered_iomap + JBD2 Journal Wraparound Soak ----
static uint64_t probe_ext4_ns(void) {
    char buf[4096];
    memset(buf, 0xA5, sizeof(buf));
    uint64_t t0 = now_ns();
    for (int i = 0; i < 16; i++) {
        int fd = open("/mnt/.soak_probe", O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd >= 0) {
            (void)write(fd, buf, sizeof(buf));
            fsync(fd);
            close(fd);
            unlink("/mnt/.soak_probe");
        }
    }
    return (now_ns() - t0) / 16;
}

static int run_soak_ext4(int secs) {
    long total_kb = read_mem_total_kb();
    printf("SOAK_START domain=ext4 secs=%d mem_total_kb=%ld mem_free_kb=%ld\n", secs, total_kb, read_mem_free_kb());
    fflush(stdout);
    mkdir("/mnt/soak_dir", 0755);
    for (int d = 0; d < 8; d++) {
        char p[64];
        snprintf(p, sizeof(p), "/mnt/soak_dir/d%d", d);
        mkdir(p, 0755);
    }
    char *wbuf = malloc(32768);
    char *rbuf = malloc(32768);
    memset(wbuf, 0x3C, 32768);

    uint64_t t_start = now_ns();
    uint64_t next_sample = t_start + 10000000000ULL;
    uint64_t ops = 0, bytes_written = 0;
    uint32_t rng = 0xCAFEBABEu;
    int sample_sec = 0;

    while (1) {
        uint64_t now = now_ns();
        if (now >= t_start + (uint64_t)secs * 1000000000ULL) break;
        rng = rng * 1664525u + 1013904223u;
        int d = (int)(rng & 7u);
        int f = (int)((rng >> 3) & 31u);
        char p1[96], p2[96];
        snprintf(p1, sizeof(p1), "/mnt/soak_dir/d%d/f%d", d, f);
        snprintf(p2, sizeof(p2), "/mnt/soak_dir/d%d/r%d", (d + 1) & 7, f);

        size_t sz = 4096u * (1u + ((rng >> 10) & 7u)); // 4K..32K
        wbuf[0] = (char)(rng & 0xff);
        wbuf[sz - 1] = (char)((rng >> 8) & 0xff);

        int fd = open(p1, O_CREAT | O_RDWR | O_TRUNC, 0644);
        if (fd >= 0) {
            ssize_t wn = write(fd, wbuf, sz);
            if (wn > 0) bytes_written += (uint64_t)wn;
            if ((ops & 15u) == 0) fsync(fd);
            else if ((ops & 7u) == 0) fdatasync(fd);
            if ((ops & 31u) == 0) {
                (void)pread(fd, rbuf, sz, 0);
                if (rbuf[0] != wbuf[0] || rbuf[sz - 1] != wbuf[sz - 1]) {
                    printf("SOAK_ERR domain=ext4 data_corrupt op=%llu\n", (unsigned long long)ops);
                    return 1;
                }
            }
            if ((ops & 63u) == 0) (void)ftruncate(fd, 4096);
            close(fd);
            if ((ops & 3u) == 0) {
                if (rename(p1, p2) == 0) unlink(p2);
                else unlink(p1);
            } else if ((ops & 3u) == 1) {
                unlink(p1);
            }
        }
        ops++;
        if (now >= next_sample) {
            sample_sec = (int)((now - t_start) / 1000000000ULL);
            uint64_t pns = probe_ext4_ns();
            printf("SOAK_SAMPLE domain=ext4 t=%d mem_free_kb=%ld ops=%llu mb=%llu probe_ns=%llu\n",
                   sample_sec, read_mem_free_kb(), (unsigned long long)ops,
                   (unsigned long long)(bytes_written >> 20), (unsigned long long)pns);
            fflush(stdout);
            next_sample += 10000000000ULL;
        }
    }
    // Cleanup files so e2fsck also verifies all freed blocks/inodes return cleanly!
    for (int d = 0; d < 8; d++) {
        for (int f = 0; f < 32; f++) {
            char p[96];
            snprintf(p, sizeof(p), "/mnt/soak_dir/d%d/f%d", d, f); unlink(p);
            snprintf(p, sizeof(p), "/mnt/soak_dir/d%d/r%d", d, f); unlink(p);
        }
        char dp[64];
        snprintf(dp, sizeof(dp), "/mnt/soak_dir/d%d", d); rmdir(dp);
    }
    rmdir("/mnt/soak_dir");
    sync();
    free(wbuf); free(rbuf);
    printf("SOAK_DONE domain=ext4 mem_total_kb=%ld mem_free_kb=%ld ops=%llu mb=%llu\n",
           total_kb, read_mem_free_kb(), (unsigned long long)ops, (unsigned long long)(bytes_written >> 20));
    fflush(stdout);
    return 0;
}

// ---- Domain 3: 4-vCPU SMP Scheduler + Futex + Pipe/Epoll/SCM_RIGHTS + Signals Soak ----
static uint32_t g_futex_word = 0;
static volatile uint64_t g_sig_cnt = 0;
static void sigusr1_handler(int sig) { (void)sig; __atomic_fetch_add(&g_sig_cnt, 1, __ATOMIC_RELAXED); }

static void *smp_futex_worker(void *arg) {
    int id = (int)(uintptr_t)arg;
    int pfd[2];
    if (pipe2(pfd, O_CLOEXEC | O_NONBLOCK) != 0) return NULL;
    int ep = epoll_create1(EPOLL_CLOEXEC);
    int efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    struct epoll_event ev = { .events = EPOLLIN, .data.fd = pfd[0] };
    epoll_ctl(ep, EPOLL_CTL_ADD, pfd[0], &ev);
    ev.data.fd = efd;
    epoll_ctl(ep, EPOLL_CTL_ADD, efd, &ev);

    int sp[2];
    socketpair(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0, sp);

    uint64_t iter = 0;
    while (!g_stop) {
        // Contended futex wake/wait cycle (exercises FEAT_RCPC Mutex + Futex waitqueue)
        uint32_t prev = __atomic_fetch_add(&g_futex_word, 1, __ATOMIC_ACQ_REL);
        if ((prev & 3u) == 0) {
            syscall(SYS_futex, &g_futex_word, FUTEX_WAKE_PRIVATE, 4, NULL, NULL, 0);
        } else {
            struct timespec ts = { 0, 50000 }; // 50us max wait
            syscall(SYS_futex, &g_futex_word, FUTEX_WAIT_PRIVATE, prev + 1, &ts, NULL, 0);
        }
        // Pipe + eventfd + epoll roundtrip
        char c = (char)id;
        uint64_t one = 1;
        (void)write(pfd[1], &c, 1);
        (void)write(efd, &one, sizeof(one));
        struct epoll_event out[4];
        int n = epoll_wait(ep, out, 4, 1);
        for (int k = 0; k < n; k++) {
            if (out[k].data.fd == pfd[0]) (void)read(pfd[0], &c, 1);
            else (void)read(efd, &one, sizeof(one));
        }
        // Periodic SCM_RIGHTS FD passing + close_range(CLOEXEC_ONLY)
        if ((iter & 31u) == 0 && sp[0] >= 0) {
            int send_fd = open("/dev/null", O_RDONLY | O_CLOEXEC);
            if (send_fd >= 0) {
                char msg_b = 'x';
                struct iovec iov = { &msg_b, 1 };
                union { char buf[CMSG_SPACE(sizeof(int))]; struct cmsghdr align; } u;
                struct msghdr mh = { 0 };
                mh.msg_iov = &iov; mh.msg_iovlen = 1;
                mh.msg_control = u.buf; mh.msg_controllen = sizeof(u.buf);
                struct cmsghdr *cm = CMSG_FIRSTHDR(&mh);
                cm->cmsg_level = SOL_SOCKET; cm->cmsg_type = SCM_RIGHTS; cm->cmsg_len = CMSG_LEN(sizeof(int));
                memcpy(CMSG_DATA(cm), &send_fd, sizeof(int));
                if (sendmsg(sp[0], &mh, 0) == 1) {
                    struct msghdr rm = { 0 };
                    char rb = 0; struct iovec riov = { &rb, 1 };
                    union { char buf[CMSG_SPACE(sizeof(int))]; struct cmsghdr align; } ru;
                    rm.msg_iov = &riov; rm.msg_iovlen = 1;
                    rm.msg_control = ru.buf; rm.msg_controllen = sizeof(ru.buf);
                    if (recvmsg(sp[1], &rm, 0) == 1) {
                        struct cmsghdr *rcm = CMSG_FIRSTHDR(&rm);
                        if (rcm && rcm->cmsg_type == SCM_RIGHTS) {
                            int rfd = -1;
                            memcpy(&rfd, CMSG_DATA(rcm), sizeof(int));
                            if (rfd >= 0) close(rfd);
                        }
                    }
                }
                close(send_fd);
            }
        }
        iter++;
        __atomic_fetch_add(&g_ops, 1, __ATOMIC_RELAXED);
    }
    if (sp[0] >= 0) { close(sp[0]); close(sp[1]); }
    close(efd); close(ep); close(pfd[0]); close(pfd[1]);
    return NULL;
}

static uint64_t probe_smp_ns(void) {
    int pfd[2];
    if (pipe(pfd) != 0) return 0;
    char c = 1;
    uint64_t t0 = now_ns();
    for (int i = 0; i < 256; i++) {
        (void)write(pfd[1], &c, 1);
        (void)read(pfd[0], &c, 1);
    }
    uint64_t dt = (now_ns() - t0) / 256;
    close(pfd[0]); close(pfd[1]);
    return dt;
}

static int run_soak_smp(int secs) {
    signal(SIGUSR1, sigusr1_handler);
    long total_kb = read_mem_total_kb();
    printf("SOAK_START domain=smp secs=%d mem_total_kb=%ld mem_free_kb=%ld\n", secs, total_kb, read_mem_free_kb());
    fflush(stdout);
    g_stop = 0; g_ops = 0; g_sig_cnt = 0;
    pthread_t th[3];
    for (int i = 0; i < 3; i++) pthread_create(&th[i], NULL, smp_futex_worker, (void *)(uintptr_t)i);

    uint64_t t_start = now_ns();
    uint64_t next_sample = t_start + 10000000000ULL;
    uint64_t forks = 0;
    while (1) {
        uint64_t now = now_ns();
        if (now >= t_start + (uint64_t)secs * 1000000000ULL) break;
        pid_t p = fork();
        if (p == 0) _exit(0);
        if (p > 0) { waitpid(p, NULL, 0); forks++; }
        if ((forks & 7u) == 0) kill(getpid(), SIGUSR1);
        if (now >= next_sample) {
            int s = (int)((now - t_start) / 1000000000ULL);
            uint64_t pns = probe_smp_ns();
            printf("SOAK_SAMPLE domain=smp t=%d mem_free_kb=%ld ops=%llu forks=%llu sigs=%llu probe_ns=%llu\n",
                   s, read_mem_free_kb(),
                   (unsigned long long)__atomic_load_n(&g_ops, __ATOMIC_RELAXED),
                   (unsigned long long)forks,
                   (unsigned long long)__atomic_load_n(&g_sig_cnt, __ATOMIC_RELAXED),
                   (unsigned long long)pns);
            fflush(stdout);
            next_sample += 10000000000ULL;
        }
    }
    g_stop = 1;
    syscall(SYS_futex, &g_futex_word, FUTEX_WAKE_PRIVATE, 16, NULL, NULL, 0);
    for (int i = 0; i < 3; i++) pthread_join(th[i], NULL);
    usleep(100000);
    printf("SOAK_DONE domain=smp mem_total_kb=%ld mem_free_kb=%ld ops=%llu forks=%llu sigs=%llu\n",
           total_kb, read_mem_free_kb(), (unsigned long long)g_ops,
           (unsigned long long)forks, (unsigned long long)g_sig_cnt);
    fflush(stdout);
    return 0;
}

// ---- Domain 4: TCPv4/v6 Connection Churn + UDPv4/v6 Burst Endurance Soak ----
static int g_tcp4_srv = -1, g_tcp6_srv = -1;

static void *tcp_accept_worker(void *arg) {
    int srv = (int)(intptr_t)arg;
    char buf[1024];
    struct pollfd pfd = { .fd = srv, .events = POLLIN, .revents = 0 };
    while (!g_stop) {
        int c = accept(srv, NULL, NULL);
        if (c < 0) {
            if (errno == EAGAIN || errno == EINTR) {
                (void)poll(&pfd, 1, 50);
                continue;
            }
            break;
        }
        ssize_t n = recv(c, buf, sizeof(buf), 0);
        if (n > 0) (void)send(c, buf, (size_t)n, 0);
        close(c);
    }
    return NULL;
}

static void *udp_burst_worker(void *arg) {
    int v6 = (int)(intptr_t)arg;
    int s1 = socket(v6 ? AF_INET6 : AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    int s2 = socket(v6 ? AF_INET6 : AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    if (s1 < 0 || s2 < 0) return NULL;
    char buf[256];
    memset(buf, 0x55, sizeof(buf));
    if (!v6) {
        struct sockaddr_in a = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = 0 };
        bind(s1, (struct sockaddr *)&a, sizeof(a));
        socklen_t al = sizeof(a);
        getsockname(s1, (struct sockaddr *)&a, &al);
        while (!g_stop) {
            if (sendto(s2, buf, sizeof(buf), 0, (struct sockaddr *)&a, sizeof(a)) == sizeof(buf)) {
                (void)recv(s1, buf, sizeof(buf), 0);
                __atomic_fetch_add(&g_ops, 1, __ATOMIC_RELAXED);
            }
        }
    } else {
        struct sockaddr_in6 a = { .sin6_family = AF_INET6, .sin6_addr = IN6ADDR_LOOPBACK_INIT, .sin6_port = 0 };
        bind(s1, (struct sockaddr *)&a, sizeof(a));
        socklen_t al = sizeof(a);
        getsockname(s1, (struct sockaddr *)&a, &al);
        while (!g_stop) {
            if (sendto(s2, buf, sizeof(buf), 0, (struct sockaddr *)&a, sizeof(a)) == sizeof(buf)) {
                (void)recv(s1, buf, sizeof(buf), 0);
                __atomic_fetch_add(&g_ops, 1, __ATOMIC_RELAXED);
            }
        }
    }
    close(s1); close(s2);
    return NULL;
}

static int run_soak_net(int secs) {
    long total_kb = read_mem_total_kb();
    printf("SOAK_START domain=net secs=%d mem_total_kb=%ld mem_free_kb=%ld\n", secs, total_kb, read_mem_free_kb());
    fflush(stdout);
    g_stop = 0; g_ops = 0;

    int one = 1;
    g_tcp4_srv = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    setsockopt(g_tcp4_srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in a4 = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK), .sin_port = 0 };
    bind(g_tcp4_srv, (struct sockaddr *)&a4, sizeof(a4));
    socklen_t a4l = sizeof(a4); getsockname(g_tcp4_srv, (struct sockaddr *)&a4, &a4l);
    listen(g_tcp4_srv, 128);

    g_tcp6_srv = socket(AF_INET6, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    setsockopt(g_tcp6_srv, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in6 a6 = { .sin6_family = AF_INET6, .sin6_addr = IN6ADDR_LOOPBACK_INIT, .sin6_port = 0 };
    bind(g_tcp6_srv, (struct sockaddr *)&a6, sizeof(a6));
    socklen_t a6l = sizeof(a6); getsockname(g_tcp6_srv, (struct sockaddr *)&a6, &a6l);
    listen(g_tcp6_srv, 128);

    pthread_t t4, t6, u4, u6;
    pthread_create(&t4, NULL, tcp_accept_worker, (void *)(intptr_t)g_tcp4_srv);
    pthread_create(&t6, NULL, tcp_accept_worker, (void *)(intptr_t)g_tcp6_srv);
    pthread_create(&u4, NULL, udp_burst_worker, (void *)(intptr_t)0);
    pthread_create(&u6, NULL, udp_burst_worker, (void *)(intptr_t)1);

    uint64_t t_start = now_ns();
    uint64_t next_sample = t_start + 10000000000ULL;
    uint64_t tcp_conns = 0, tcp_errs = 0;
    char msg[256], rbuf[256];
    memset(msg, 0x7E, sizeof(msg));

    while (1) {
        uint64_t now = now_ns();
        if (now >= t_start + (uint64_t)secs * 1000000000ULL) break;
        int is_v6 = (int)(tcp_conns & 1u);
        int c = socket(is_v6 ? AF_INET6 : AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (c >= 0) {
            struct linger lg = { 1, 0 }; // RST close avoids port exhaustion on fast local churn
            setsockopt(c, SOL_SOCKET, SO_LINGER, &lg, sizeof(lg));
            uint64_t ct0 = now_ns();
            int rc = is_v6
                ? connect(c, (struct sockaddr *)&a6, sizeof(a6))
                : connect(c, (struct sockaddr *)&a4, sizeof(a4));
            uint64_t ct1 = now_ns();
            if (rc == 0) {
                ssize_t sn = send(c, msg, sizeof(msg), 0);
                ssize_t rn = (sn == sizeof(msg)) ? recv(c, rbuf, sizeof(rbuf), 0) : -1;
                uint64_t ct2 = now_ns();
                if (sn == sizeof(msg) && rn == sizeof(msg)) {
                    tcp_conns++;
                    if (ct2 - ct0 > 500000000ULL) {
                        printf("NET_SLOW conn=%llu v6=%d conn_ms=%llu io_ms=%llu\n",
                               (unsigned long long)tcp_conns, is_v6,
                               (unsigned long long)((ct1 - ct0) / 1000000ULL),
                               (unsigned long long)((ct2 - ct1) / 1000000ULL));
                        fflush(stdout);
                    }
                } else {
                    printf("NET_ERR phase=io conn=%llu v6=%d sn=%zd rn=%zd errno=%d dt_ms=%llu\n",
                           (unsigned long long)tcp_conns, is_v6, sn, rn, errno,
                           (unsigned long long)((ct2 - ct0) / 1000000ULL));
                    fflush(stdout);
                    tcp_errs++;
                }
            } else {
                struct sockaddr_storage ss; socklen_t ssl = sizeof(ss);
                unsigned lport = 0;
                if (getsockname(c, (struct sockaddr *)&ss, &ssl) == 0) {
                    lport = (ss.ss_family == AF_INET)
                        ? ntohs(((struct sockaddr_in *)&ss)->sin_port)
                        : ntohs(((struct sockaddr_in6 *)&ss)->sin6_port);
                }
                printf("NET_ERR phase=connect conn=%llu v6=%d lport=%u srv4=%u srv6=%u errno=%d dt_ms=%llu\n",
                       (unsigned long long)tcp_conns, is_v6, lport,
                       (unsigned)ntohs(a4.sin_port), (unsigned)ntohs(a6.sin6_port), errno,
                       (unsigned long long)((ct1 - ct0) / 1000000ULL));
                fflush(stdout);
                tcp_errs++;
            }
            close(c);
        }
        if (now >= next_sample) {
            int s = (int)((now - t_start) / 1000000000ULL);
            // Measure 16-connection TCPv4 probe RTT
            uint64_t pt0 = now_ns();
            for (int k = 0; k < 16; k++) {
                int pc = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
                if (pc >= 0) {
                    struct linger lg = { 1, 0 };
                    setsockopt(pc, SOL_SOCKET, SO_LINGER, &lg, sizeof(lg));
                    if (connect(pc, (struct sockaddr *)&a4, sizeof(a4)) == 0) {
                        (void)send(pc, msg, 64, 0);
                        (void)recv(pc, rbuf, 64, 0);
                    }
                    close(pc);
                }
            }
            uint64_t pns = (now_ns() - pt0) / 16;
            printf("SOAK_SAMPLE domain=net t=%d mem_free_kb=%ld tcp_conns=%llu udp_ops=%llu errs=%llu probe_ns=%llu\n",
                   s, read_mem_free_kb(), (unsigned long long)tcp_conns,
                   (unsigned long long)__atomic_load_n(&g_ops, __ATOMIC_RELAXED),
                   (unsigned long long)tcp_errs, (unsigned long long)pns);
            fflush(stdout);
            next_sample += 10000000000ULL;
        }
    }
    g_stop = 1;
    pthread_join(t4, NULL); pthread_join(t6, NULL);
    pthread_join(u4, NULL); pthread_join(u6, NULL);
    close(g_tcp4_srv); close(g_tcp6_srv);
    usleep(100000);
    printf("SOAK_DONE domain=net mem_total_kb=%ld mem_free_kb=%ld tcp_conns=%llu udp_ops=%llu errs=%llu\n",
           total_kb, read_mem_free_kb(), (unsigned long long)tcp_conns,
           (unsigned long long)g_ops, (unsigned long long)tcp_errs);
    fflush(stdout);
    return tcp_errs > (tcp_conns / 100 + 5) ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: soak_workload <verify7374|mm|ext4|smp|net> [secs]\n");
        return 2;
    }
    int secs = argc >= 3 ? atoi(argv[2]) : 60;
    if (strcmp(argv[1], "verify7374") == 0) return run_verify7374();
    if (strcmp(argv[1], "mm") == 0) return run_soak_mm(secs);
    if (strcmp(argv[1], "ext4") == 0) return run_soak_ext4(secs);
    if (strcmp(argv[1], "smp") == 0) return run_soak_smp(secs);
    if (strcmp(argv[1], "net") == 0) return run_soak_net(secs);
    return 2;
}
