// SPDX-License-Identifier: Apache-2.0
// General Android 17 kernel & POSIX ABI self-test suite for Levia Android.
// Compiled with NDK aarch64-linux-android35-clang and run unprivileged in guest.
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/dma-buf.h>
#include <linux/dma-heap.h>
#include <linux/futex.h>
#include <linux/memfd.h>
#include <netinet/in.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/signalfd.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/timerfd.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <time.h>
#include <unistd.h>

#ifndef PR_SET_VMA
#define PR_SET_VMA 0x53564d41
#define PR_SET_VMA_ANON_NAME 0
#endif

static int g_pass = 0;
static int g_fail = 0;

static void report(const char *name, int ok, const char *detail) {
    if (ok) {
        g_pass++;
        printf("PASS %s%s%s\n", name, detail && detail[0] ? " :: " : "", detail ? detail : "");
    } else {
        g_fail++;
        printf("FAIL %s%s%s\n", name, detail && detail[0] ? " :: " : "", detail ? detail : "");
    }
    fflush(stdout);
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

// --- Test 1: clone(CLONE_THREAD) vs exit_group() SMP race regression ---
static void *race_spinner(void *arg) {
    (void)arg;
    volatile uint32_t x = 0;
    for (int i = 0; i < 100000; i++) x += i;
    return NULL;
}

static void test_clone_exit_group_race(void) {
    int ok = 1;
    char msg[128] = "120/120 clean exits";
    for (int iter = 0; iter < 120; iter++) {
        pid_t pid = fork();
        if (pid < 0) {
            snprintf(msg, sizeof(msg), "fork failed iter=%d errno=%d", iter, errno);
            ok = 0;
            break;
        }
        if (pid == 0) {
            pthread_t th[4];
            for (int t = 0; t < 4; t++) {
                (void)pthread_create(&th[t], NULL, race_spinner, NULL);
            }
            _exit(0);
        }
        uint64_t deadline = now_ns() + 2000000000ULL;
        int status = 0;
        pid_t r = 0;
        while ((r = waitpid(pid, &status, WNOHANG)) == 0) {
            if (now_ns() >= deadline) {
                kill(pid, SIGKILL);
                waitpid(pid, &status, 0);
                snprintf(msg, sizeof(msg), "child hung at iter=%d (pid=%d)", iter, pid);
                ok = 0;
                break;
            }
            usleep(1000);
        }
        if (!ok) break;
        if (r != pid || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
            snprintf(msg, sizeof(msg), "unexpected status=0x%x at iter=%d", status, iter);
            ok = 0;
            break;
        }
    }
    report("clone_exit_group_race", ok, msg);
}

// --- Test 2: Infinite FUTEX_WAIT + signals must NEVER return ETIMEDOUT ---
static atomic_uint g_futex_word = 0;
static atomic_int g_futex_etimedout = 0;
static atomic_int g_futex_done = 0;
static atomic_int g_sigusr1_cnt = 0;

static void sigusr1_handler(int sig) {
    (void)sig;
    atomic_fetch_add(&g_sigusr1_cnt, 1);
}

static void *futex_waiter_fn(void *arg) {
    (void)arg;
    while (atomic_load(&g_futex_word) == 0) {
        long rc = syscall(SYS_futex, &g_futex_word, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
        if (rc < 0) {
            if (errno == ETIMEDOUT) {
                atomic_store(&g_futex_etimedout, 1);
                break;
            }
            if (errno != EINTR && errno != EAGAIN) {
                atomic_store(&g_futex_etimedout, errno);
                break;
            }
        }
    }
    atomic_store(&g_futex_done, 1);
    return NULL;
}

static void test_futex_infinite_signal(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = sigusr1_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0; // no SA_RESTART so EINTR occurs
    sigaction(SIGUSR1, &sa, NULL);

    atomic_store(&g_futex_word, 0);
    atomic_store(&g_futex_etimedout, 0);
    atomic_store(&g_futex_done, 0);
    atomic_store(&g_sigusr1_cnt, 0);

    pthread_t th;
    if (pthread_create(&th, NULL, futex_waiter_fn, NULL) != 0) {
        report("futex_infinite_signal", 0, "pthread_create failed");
        return;
    }
    for (int i = 0; i < 25; i++) {
        usleep(1000);
        pthread_kill(th, SIGUSR1);
    }
    atomic_store(&g_futex_word, 1);
    syscall(SYS_futex, &g_futex_word, FUTEX_WAKE_PRIVATE, 1, NULL, NULL, 0);
    pthread_join(th, NULL);

    int err = atomic_load(&g_futex_etimedout);
    int sigs = atomic_load(&g_sigusr1_cnt);
    char msg[128];
    snprintf(msg, sizeof(msg), "err=%d sigusr1_delivered=%d", err, sigs);
    report("futex_infinite_signal", err == 0 && atomic_load(&g_futex_done) == 1 && sigs > 0, msg);
}

// --- Test 3: sched_yield fairness on pinned single CPU ---
static atomic_int g_yield_turn = 0;
static atomic_int g_yield_steps = 0;

static void *yield_worker(void *arg) {
    int id = *(int *)arg;
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(0, &set);
    sched_setaffinity(0, sizeof(set), &set);
    for (int i = 0; i < 200; i++) {
        while (atomic_load(&g_yield_turn) != id) {
            sched_yield();
        }
        atomic_fetch_add(&g_yield_steps, 1);
        atomic_store(&g_yield_turn, 1 - id);
    }
    return NULL;
}

static void test_sched_yield_fairness(void) {
    atomic_store(&g_yield_turn, 0);
    atomic_store(&g_yield_steps, 0);
    int id0 = 0, id1 = 1;
    pthread_t t0, t1;
    uint64_t t_start = now_ns();
    pthread_create(&t0, NULL, yield_worker, &id0);
    pthread_create(&t1, NULL, yield_worker, &id1);
    pthread_join(t0, NULL);
    pthread_join(t1, NULL);
    double ms = (double)(now_ns() - t_start) / 1e6;
    int steps = atomic_load(&g_yield_steps);
    char msg[128];
    snprintf(msg, sizeof(msg), "steps=%d elapsed=%.2fms", steps, ms);
    report("sched_yield_fairness", steps == 400 && ms < 2000.0, msg);
}

// --- Test 4: memfd_create + seals + shared mmap + PR_SET_VMA_ANON_NAME ---
static void test_memfd_and_vma_name(void) {
    int fd = (int)syscall(SYS_memfd_create, "levia_selftest", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (fd < 0) {
        char msg[64];
        snprintf(msg, sizeof(msg), "memfd_create errno=%d", errno);
        report("memfd_seals_and_vma_name", 0, msg);
        return;
    }
    int ok = 1;
    char msg[128] = "seals + shared mmap + anon vma name ok";
    if (ftruncate(fd, 8192) != 0) { ok = 0; strcpy(msg, "ftruncate failed"); }
    uint8_t *m1 = ok ? mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0) : MAP_FAILED;
    uint8_t *m2 = ok ? mmap(NULL, 8192, PROT_READ, MAP_SHARED, fd, 0) : MAP_FAILED;
    if (ok && (m1 == MAP_FAILED || m2 == MAP_FAILED)) { ok = 0; strcpy(msg, "mmap failed"); }
    if (ok) {
        memcpy(m1, "LEVIA_MEMFD_OK_42", 18);
        if (memcmp(m2, "LEVIA_MEMFD_OK_42", 18) != 0) { ok = 0; strcpy(msg, "shared coherence mismatch"); }
    }
    if (m1 != MAP_FAILED) munmap(m1, 8192);
    if (m2 != MAP_FAILED) munmap(m2, 8192);
    if (ok) {
        if (fcntl(fd, F_ADD_SEALS, F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_SEAL) != 0) {
            ok = 0;
            snprintf(msg, sizeof(msg), "F_ADD_SEALS errno=%d", errno);
        } else if (ftruncate(fd, 4096) == 0 || errno != EPERM) {
            ok = 0;
            snprintf(msg, sizeof(msg), "sealed ftruncate not EPERM (errno=%d)", errno);
        }
    }
    close(fd);

    void *anon = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ok && anon != MAP_FAILED) {
        if (prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, (unsigned long)anon, 4096, (unsigned long)"levia_vma_tag") != 0) {
            ok = 0;
            snprintf(msg, sizeof(msg), "PR_SET_VMA_ANON_NAME errno=%d", errno);
        } else {
            FILE *fp = fopen("/proc/self/maps", "r");
            int found = 0;
            if (fp) {
                char line[512];
                while (fgets(line, sizeof(line), fp)) {
                    if (strstr(line, "[anon:levia_vma_tag]")) { found = 1; break; }
                }
                fclose(fp);
            }
            if (!found) { ok = 0; strcpy(msg, "anon vma tag missing in /proc/self/maps"); }
        }
    }
    if (anon != MAP_FAILED) munmap(anon, 4096);
    report("memfd_seals_and_vma_name", ok, msg);
}

// --- Test 5: W^X JIT mprotect + icache execution ---
static void test_wx_jit_exec(void) {
    uint32_t *code = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) {
        report("wx_jit_mprotect", 0, "mmap failed");
        return;
    }
    // ARM64: add w0, w0, #42 ; ret
    code[0] = 0x1100a800U;
    code[1] = 0xd65f03c0U;
    __builtin___clear_cache((char *)code, (char *)(code + 2));
    int ok = 0;
    char msg[128] = "";
    if (mprotect(code, 4096, PROT_READ | PROT_EXEC) != 0) {
        snprintf(msg, sizeof(msg), "mprotect R|X errno=%d", errno);
    } else {
        typedef int (*jit_fn)(int);
        jit_fn fn = (jit_fn)(void *)code;
        int res = fn(100);
        ok = (res == 142);
        snprintf(msg, sizeof(msg), "jit(100)=%d", res);
    }
    munmap(code, 4096);
    report("wx_jit_mprotect", ok, msg);
}

// --- Test 6: Unix SCM_RIGHTS + Loopback TCP 1 MiB + Loopback UDP ---
static void test_net_and_scm_rights(void) {
    int ok = 1;
    char msg[160] = "SCM_RIGHTS + TCP 1MiB + UDP ok";

    // 6a. SCM_RIGHTS
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) != 0) {
        report("net_and_scm_rights", 0, "socketpair failed");
        return;
    }
    int mfd = (int)syscall(SYS_memfd_create, "scm_fd", MFD_CLOEXEC);
    if (mfd >= 0) {
        (void)write(mfd, "SCM_PASS_OK", 11);
        lseek(mfd, 0, SEEK_SET);
        char byte = 'X';
        struct iovec iov = { .iov_base = &byte, .iov_len = 1 };
        union { char buf[CMSG_SPACE(sizeof(int))]; struct cmsghdr align; } u;
        memset(&u, 0, sizeof(u));
        struct msghdr mh;
        memset(&mh, 0, sizeof(mh));
        mh.msg_iov = &iov;
        mh.msg_iovlen = 1;
        mh.msg_control = u.buf;
        mh.msg_controllen = sizeof(u.buf);
        struct cmsghdr *cmsg = CMSG_FIRSTHDR(&mh);
        cmsg->cmsg_level = SOL_SOCKET;
        cmsg->cmsg_type = SCM_RIGHTS;
        cmsg->cmsg_len = CMSG_LEN(sizeof(int));
        memcpy(CMSG_DATA(cmsg), &mfd, sizeof(int));
        if (sendmsg(sv[0], &mh, 0) != 1) {
            ok = 0; snprintf(msg, sizeof(msg), "sendmsg errno=%d", errno);
        } else {
            char rbyte = 0;
            struct iovec riov = { .iov_base = &rbyte, .iov_len = 1 };
            union { char buf[CMSG_SPACE(sizeof(int))]; struct cmsghdr align; } ru;
            memset(&ru, 0, sizeof(ru));
            struct msghdr rmh;
            memset(&rmh, 0, sizeof(rmh));
            rmh.msg_iov = &riov;
            rmh.msg_iovlen = 1;
            rmh.msg_control = ru.buf;
            rmh.msg_controllen = sizeof(ru.buf);
            if (recvmsg(sv[1], &rmh, 0) != 1) {
                ok = 0; snprintf(msg, sizeof(msg), "recvmsg errno=%d", errno);
            } else {
                struct cmsghdr *rc = CMSG_FIRSTHDR(&rmh);
                int rfd = -1;
                if (rc && rc->cmsg_type == SCM_RIGHTS) memcpy(&rfd, CMSG_DATA(rc), sizeof(int));
                char buf[16] = {0};
                if (rfd < 0 || pread(rfd, buf, 11, 0) != 11 || memcmp(buf, "SCM_PASS_OK", 11) != 0) {
                    ok = 0; snprintf(msg, sizeof(msg), "SCM_RIGHTS bad payload rfd=%d", rfd);
                }
                if (rfd >= 0) close(rfd);
            }
        }
        close(mfd);
    } else {
        ok = 0; strcpy(msg, "memfd failed");
    }
    close(sv[0]);
    close(sv[1]);

    // 6b. Loopback TCP 1 MiB checksum
    if (ok) {
        int ls = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        int one = 1;
        setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        struct sockaddr_in sin;
        memset(&sin, 0, sizeof(sin));
        sin.sin_family = AF_INET;
        sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        sin.sin_port = 0;
        socklen_t slen = sizeof(sin);
        if (ls < 0 || bind(ls, (struct sockaddr *)&sin, sizeof(sin)) != 0 ||
            listen(ls, 4) != 0 || getsockname(ls, (struct sockaddr *)&sin, &slen) != 0) {
            ok = 0; snprintf(msg, sizeof(msg), "tcp listen errno=%d", errno);
        } else {
            int cs = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
            if (cs < 0 || connect(cs, (struct sockaddr *)&sin, sizeof(sin)) != 0) {
                ok = 0; snprintf(msg, sizeof(msg), "tcp connect errno=%d", errno);
            } else {
                int as = accept4(ls, NULL, NULL, SOCK_CLOEXEC);
                if (as < 0) {
                    ok = 0; snprintf(msg, sizeof(msg), "tcp accept errno=%d", errno);
                } else {
                    const size_t total = 1024 * 1024;
                    uint8_t sbuf[16384], rbuf[16384];
                    for (size_t i = 0; i < sizeof(sbuf); i++) sbuf[i] = (uint8_t)((i * 31 + 7) & 0xff);
                    size_t sent = 0, recvd = 0;
                    uint64_t ssum = 0, rsum = 0;
                    fcntl(cs, F_SETFL, O_NONBLOCK);
                    fcntl(as, F_SETFL, O_NONBLOCK);
                    uint64_t dl = now_ns() + 5000000000ULL;
                    while (recvd < total && now_ns() < dl) {
                        if (sent < total) {
                            size_t chunk = (total - sent < sizeof(sbuf)) ? (total - sent) : sizeof(sbuf);
                            ssize_t w = send(cs, sbuf, chunk, MSG_NOSIGNAL);
                            if (w > 0) {
                                for (ssize_t k = 0; k < w; k++) ssum += sbuf[k];
                                sent += (size_t)w;
                            }
                        }
                        ssize_t r = recv(as, rbuf, sizeof(rbuf), 0);
                        if (r > 0) {
                            for (ssize_t k = 0; k < r; k++) rsum += rbuf[k];
                            recvd += (size_t)r;
                        } else if (r < 0 && errno != EAGAIN && errno != EWOULDBLOCK) {
                            ok = 0; snprintf(msg, sizeof(msg), "tcp recv errno=%d", errno); break;
                        } else if (sent >= total) {
                            usleep(200);
                        }
                    }
                    if (ok && (recvd != total || ssum != rsum)) {
                        ok = 0; snprintf(msg, sizeof(msg), "tcp mismatch recvd=%zu ssum=%llu rsum=%llu",
                                         recvd, (unsigned long long)ssum, (unsigned long long)rsum);
                    }
                    close(as);
                }
            }
            if (cs >= 0) close(cs);
        }
        if (ls >= 0) close(ls);
    }

    // 6c. Loopback UDP
    if (ok) {
        int us = socket(AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0);
        struct sockaddr_in sin;
        memset(&sin, 0, sizeof(sin));
        sin.sin_family = AF_INET;
        sin.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        socklen_t slen = sizeof(sin);
        if (us < 0 || bind(us, (struct sockaddr *)&sin, sizeof(sin)) != 0 ||
            getsockname(us, (struct sockaddr *)&sin, &slen) != 0) {
            ok = 0; snprintf(msg, sizeof(msg), "udp bind errno=%d", errno);
        } else {
            const char *payload = "LEVIA_UDP_PING_2026";
            char rbuf[64] = {0};
            if (sendto(us, payload, strlen(payload), 0, (struct sockaddr *)&sin, sizeof(sin)) != (ssize_t)strlen(payload) ||
                recv(us, rbuf, sizeof(rbuf), 0) != (ssize_t)strlen(payload) ||
                strcmp(rbuf, payload) != 0) {
                ok = 0; snprintf(msg, sizeof(msg), "udp echo failed errno=%d", errno);
            }
        }
        if (us >= 0) close(us);
    }
    report("net_and_scm_rights", ok, msg);
}

// --- Test 7: ext4 VFS ops + xattr + mmap + tmpfs nanosecond mtime ---
static void test_vfs_ext4_and_tmpfs_ns(void) {
    const char *dir = "/data/local/tmp/levia_vfs_selftest";
    const char *f1 = "/data/local/tmp/levia_vfs_selftest/a.bin";
    const char *f2 = "/data/local/tmp/levia_vfs_selftest/b.bin";
    const char *sym = "/data/local/tmp/levia_vfs_selftest/link";
    unlink(f1); unlink(f2); unlink(sym); rmdir(dir);

    int ok = 1;
    char msg[160] = "ext4 rw/fsync/fallocate/mmap/rename/symlink/xattr + tmpfs ns ok";
    if (mkdir(dir, 0755) != 0) {
        report("vfs_ext4_and_tmpfs_ns", 0, "mkdir failed");
        return;
    }
    int fd = open(f1, O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC, 0644);
    if (fd < 0) {
        ok = 0; snprintf(msg, sizeof(msg), "open errno=%d", errno);
    } else {
        if (fallocate(fd, 0, 0, 16384) != 0 && errno != EOPNOTSUPP) {
            ok = 0; snprintf(msg, sizeof(msg), "fallocate errno=%d", errno);
        }
        if (ok && (pwrite(fd, "EXT4_HEAD", 9, 0) != 9 || pwrite(fd, "EXT4_TAIL", 9, 8192) != 9 || fsync(fd) != 0)) {
            ok = 0; snprintf(msg, sizeof(msg), "pwrite/fsync errno=%d", errno);
        }
        if (ok) {
            char *m = mmap(NULL, 16384, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
            if (m == MAP_FAILED) {
                ok = 0; snprintf(msg, sizeof(msg), "ext4 mmap errno=%d", errno);
            } else {
                if (memcmp(m, "EXT4_HEAD", 9) != 0 || memcmp(m + 8192, "EXT4_TAIL", 9) != 0) {
                    ok = 0; strcpy(msg, "ext4 mmap read mismatch");
                } else {
                    memcpy(m + 4096, "MMAP_WRITE_OK", 13);
                    msync(m, 16384, MS_SYNC);
                }
                munmap(m, 16384);
            }
        }
        if (ok) {
            char check[16] = {0};
            if (pread(fd, check, 13, 4096) != 13 || memcmp(check, "MMAP_WRITE_OK", 13) != 0) {
                ok = 0; strcpy(msg, "ext4 mmap writeback mismatch");
            }
        }
        if (ok) {
            if (fsetxattr(fd, "user.levia", "v17", 3, 0) != 0) {
                ok = 0; snprintf(msg, sizeof(msg), "fsetxattr errno=%d", errno);
            } else {
                char xv[16] = {0};
                ssize_t xl = fgetxattr(fd, "user.levia", xv, sizeof(xv));
                if (xl != 3 || memcmp(xv, "v17", 3) != 0) {
                    ok = 0; snprintf(msg, sizeof(msg), "fgetxattr mismatch len=%zd", xl);
                }
                fremovexattr(fd, "user.levia");
            }
        }
        close(fd);
    }
    if (ok && (rename(f1, f2) != 0 || symlink(f2, sym) != 0)) {
        ok = 0; snprintf(msg, sizeof(msg), "rename/symlink errno=%d", errno);
    }
    if (ok) {
        char target[256] = {0};
        ssize_t rl = readlink(sym, target, sizeof(target) - 1);
        if (rl <= 0 || strcmp(target, f2) != 0) {
            ok = 0; strcpy(msg, "readlink mismatch");
        }
    }
    unlink(sym); unlink(f2); unlink(f1); rmdir(dir);

    // Check tmpfs sub-second nanosecond mtime progression (RamFsClock regression test)
    if (ok) {
        const char *tf = "/dev/shm/levia_ns_test";
        int tfd = open(tf, O_RDWR | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
        if (tfd >= 0) {
            (void)write(tfd, "1", 1);
            struct stat st1, st2;
            fstat(tfd, &st1);
            usleep(5000);
            (void)write(tfd, "2", 1);
            fstat(tfd, &st2);
            close(tfd);
            unlink(tf);
            uint64_t t1 = (uint64_t)st1.st_mtim.tv_sec * 1000000000ULL + (uint64_t)st1.st_mtim.tv_nsec;
            uint64_t t2 = (uint64_t)st2.st_mtim.tv_sec * 1000000000ULL + (uint64_t)st2.st_mtim.tv_nsec;
            if (t2 <= t1 || (st1.st_mtim.tv_nsec == 0 && st2.st_mtim.tv_nsec == 0)) {
                ok = 0;
                snprintf(msg, sizeof(msg), "tmpfs ns mtime not advancing t1=%llu.%09ld t2=%llu.%09ld",
                         (unsigned long long)st1.st_mtim.tv_sec, st1.st_mtim.tv_nsec,
                         (unsigned long long)st2.st_mtim.tv_sec, st2.st_mtim.tv_nsec);
            }
        }
    }
    report("vfs_ext4_and_tmpfs_ns", ok, msg);
}

// --- Test 8: epoll + eventfd + timerfd + signalfd ---
static void test_epoll_event_timer_signal(void) {
    sigset_t mask, oldmask;
    sigemptyset(&mask);
    sigaddset(&mask, SIGUSR2);
    pthread_sigmask(SIG_BLOCK, &mask, &oldmask);

    int ep = epoll_create1(EPOLL_CLOEXEC);
    int efd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    int tfd = timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
    int sfd = signalfd(-1, &mask, SFD_CLOEXEC | SFD_NONBLOCK);

    int ok = (ep >= 0 && efd >= 0 && tfd >= 0 && sfd >= 0);
    char msg[128] = "epoll(eventfd+timerfd+signalfd) ok";
    if (ok) {
        struct epoll_event ev;
        ev.events = EPOLLIN;
        ev.data.u32 = 1; epoll_ctl(ep, EPOLL_CTL_ADD, efd, &ev);
        ev.data.u32 = 2; epoll_ctl(ep, EPOLL_CTL_ADD, tfd, &ev);
        ev.data.u32 = 3; epoll_ctl(ep, EPOLL_CTL_ADD, sfd, &ev);

        uint64_t one = 7;
        (void)write(efd, &one, sizeof(one));
        struct itimerspec its;
        memset(&its, 0, sizeof(its));
        its.it_value.tv_nsec = 15000000; // 15ms
        timerfd_settime(tfd, 0, &its, NULL);
        kill(getpid(), SIGUSR2);

        int seen = 0;
        uint64_t dl = now_ns() + 1000000000ULL;
        while (seen != 7 && now_ns() < dl) {
            struct epoll_event out[4];
            int n = epoll_wait(ep, out, 4, 200);
            for (int i = 0; i < n; i++) {
                if (out[i].data.u32 == 1) {
                    uint64_t v = 0;
                    if (read(efd, &v, sizeof(v)) == 8 && v == 7) seen |= 1;
                } else if (out[i].data.u32 == 2) {
                    uint64_t v = 0;
                    if (read(tfd, &v, sizeof(v)) == 8 && v >= 1) seen |= 2;
                } else if (out[i].data.u32 == 3) {
                    struct signalfd_siginfo si;
                    if (read(sfd, &si, sizeof(si)) == sizeof(si) && si.ssi_signo == SIGUSR2) seen |= 4;
                }
            }
        }
        if (seen != 7) { ok = 0; snprintf(msg, sizeof(msg), "seen mask=0x%x (expected 0x7)", seen); }
    }
    if (sfd >= 0) close(sfd);
    if (tfd >= 0) close(tfd);
    if (efd >= 0) close(efd);
    if (ep >= 0) close(ep);
    pthread_sigmask(SIG_SETMASK, &oldmask, NULL);
    report("epoll_event_timer_signal", ok, msg);
}

// --- Test 9: /proc/self/cmdline + /proc/meminfo physical accounting invariants ---
static void test_proc_cmdline_and_meminfo(void) {
    int ok = 1;
    char msg[192] = "";
    char cmd[256] = {0};
    int cfd = open("/proc/self/cmdline", O_RDONLY);
    ssize_t cn = (cfd >= 0) ? read(cfd, cmd, sizeof(cmd) - 1) : -1;
    if (cfd >= 0) close(cfd);
    if (cn <= 0 || strstr(cmd, "android17_sys_selftest") == NULL) {
        ok = 0;
        snprintf(msg, sizeof(msg), "bad /proc/self/cmdline len=%zd val='%s'", cn, cmd);
    }

    uint64_t mtotal = 0, mfree = 0, mavail = 0, mcached = 0, mmapped = 0, manon = 0;
    FILE *fp = fopen("/proc/meminfo", "r");
    if (!fp) {
        ok = 0; strcpy(msg, "open /proc/meminfo failed");
    } else {
        char line[256];
        while (fgets(line, sizeof(line), fp)) {
            unsigned long long v = 0;
            if (sscanf(line, "MemTotal: %llu kB", &v) == 1) mtotal = v;
            else if (sscanf(line, "MemFree: %llu kB", &v) == 1) mfree = v;
            else if (sscanf(line, "MemAvailable: %llu kB", &v) == 1) mavail = v;
            else if (sscanf(line, "Cached: %llu kB", &v) == 1) mcached = v;
            else if (sscanf(line, "Mapped: %llu kB", &v) == 1) mmapped = v;
            else if (sscanf(line, "AnonPages: %llu kB", &v) == 1) manon = v;
        }
        fclose(fp);
        if (ok) {
            if (mtotal == 0 || mfree == 0 || mavail > mtotal || mmapped > mcached || manon > mtotal) {
                ok = 0;
            }
            snprintf(msg, sizeof(msg), "Total=%llu Free=%llu Avail=%llu Cached=%llu Mapped=%llu Anon=%llu",
                     (unsigned long long)mtotal, (unsigned long long)mfree, (unsigned long long)mavail,
                     (unsigned long long)mcached, (unsigned long long)mmapped, (unsigned long long)manon);
        }
    }
    report("proc_cmdline_and_meminfo", ok, msg);
}

// --- Test 10: /dev/dma_heap/system allocation, mmap, sync, close ---
static void test_dmabuf_heap(void) {
    int hfd = open("/dev/dma_heap/system", O_RDONLY | O_CLOEXEC);
    if (hfd < 0) {
        char msg[96];
        snprintf(msg, sizeof(msg), "open /dev/dma_heap/system errno=%d", errno);
        report("dmabuf_system_heap", 0, msg);
        return;
    }
    struct dma_heap_allocation_data req;
    memset(&req, 0, sizeof(req));
    req.len = 256 * 1024;
    req.fd_flags = O_RDWR | O_CLOEXEC;
    int ok = 1;
    char msg[128] = "256KiB alloc+mmap+sync+close ok";
    if (ioctl(hfd, DMA_HEAP_IOCTL_ALLOC, &req) != 0) {
        ok = 0; snprintf(msg, sizeof(msg), "DMA_HEAP_IOCTL_ALLOC errno=%d", errno);
    } else {
        int bfd = (int)req.fd;
        uint8_t *p = mmap(NULL, req.len, PROT_READ | PROT_WRITE, MAP_SHARED, bfd, 0);
        if (p == MAP_FAILED) {
            ok = 0; snprintf(msg, sizeof(msg), "dmabuf mmap errno=%d", errno);
        } else {
            struct dma_buf_sync s0 = { .flags = DMA_BUF_SYNC_START | DMA_BUF_SYNC_RW };
            struct dma_buf_sync s1 = { .flags = DMA_BUF_SYNC_END | DMA_BUF_SYNC_RW };
            (void)ioctl(bfd, DMA_BUF_IOCTL_SYNC, &s0);
            memset(p, 0x5a, req.len);
            (void)ioctl(bfd, DMA_BUF_IOCTL_SYNC, &s1);
            if (p[0] != 0x5a || p[req.len - 1] != 0x5a) {
                ok = 0; strcpy(msg, "dmabuf data verify failed");
            }
            munmap(p, req.len);
        }
        close(bfd);
    }
    close(hfd);
    report("dmabuf_system_heap", ok, msg);
}

int main(void) {
    test_clone_exit_group_race();
    test_futex_infinite_signal();
    test_sched_yield_fairness();
    test_memfd_and_vma_name();
    test_wx_jit_exec();
    test_net_and_scm_rights();
    test_vfs_ext4_and_tmpfs_ns();
    test_epoll_event_timer_signal();
    test_proc_cmdline_and_meminfo();
    test_dmabuf_heap();
    printf("SUMMARY pass=%d fail=%d\n", g_pass, g_fail);
    return g_fail == 0 ? 0 : 1;
}
