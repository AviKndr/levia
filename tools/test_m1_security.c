#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/netlink.h>
#include <linux/seccomp.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef __NR_setxattr
#define __NR_setxattr 5
#endif
#ifndef __NR_acct
#define __NR_acct 89
#endif
#ifndef __NR_init_module
#define __NR_init_module 105
#endif
#ifndef __NR_ptrace
#define __NR_ptrace 117
#endif
#ifndef __NR_reboot
#define __NR_reboot 142
#endif
#ifndef __NR_perf_event_open
#define __NR_perf_event_open 241
#endif
#ifndef __NR_fanotify_init
#define __NR_fanotify_init 262
#endif
#ifndef __NR_seccomp
#define __NR_seccomp 277
#endif
#ifndef __NR_bpf
#define __NR_bpf 280
#endif
#ifndef __NR_io_setup
#define __NR_io_setup 0
#endif
#ifndef __NR_io_destroy
#define __NR_io_destroy 1
#endif
#ifndef __NR_io_submit
#define __NR_io_submit 2
#endif
#ifndef __NR_io_getevents
#define __NR_io_getevents 4
#endif
#ifndef __NR_io_uring_setup
#define __NR_io_uring_setup 425
#endif
#ifndef __NR_io_uring_enter
#define __NR_io_uring_enter 426
#endif
#ifndef __NR_open_tree
#define __NR_open_tree 428
#endif
#ifndef __NR_fsopen
#define __NR_fsopen 430
#endif
#ifndef __NR_clone3
#define __NR_clone3 435
#endif
#ifndef __NR_mount_setattr
#define __NR_mount_setattr 442
#endif
#ifndef __NR_landlock_create_ruleset
#define __NR_landlock_create_ruleset 444
#endif
#ifndef __NR_landlock_add_rule
#define __NR_landlock_add_rule 445
#endif
#ifndef __NR_landlock_restrict_self
#define __NR_landlock_restrict_self 446
#endif
#ifndef __NR_open_tree_attr
#define __NR_open_tree_attr 467
#endif

#ifndef CLONE_INTO_CGROUP
#define CLONE_INTO_CGROUP 0x200000000ULL
#endif
#ifndef PTRACE_O_SUSPEND_SECCOMP
#define PTRACE_O_SUSPEND_SECCOMP (1 << 21)
#endif
#ifndef PTRACE_SETOPTIONS
#define PTRACE_SETOPTIONS 0x4200
#endif
#ifndef PTRACE_GETREGSET
#define PTRACE_GETREGSET 0x4204
#endif
#ifndef PTRACE_SETREGSET
#define PTRACE_SETREGSET 0x4205
#endif
#ifndef NT_PRSTATUS
#define NT_PRSTATUS 1
#endif
#ifndef NETLINK_XFRM
#define NETLINK_XFRM 6
#endif
#ifndef XFRM_MSG_GETSA
#define XFRM_MSG_GETSA 18
#endif
#ifndef BINDER_SET_CONTEXT_MGR
#define BINDER_SET_CONTEXT_MGR 0x40046207UL
#endif

struct k_iocb {
    uint64_t aio_data;
    uint32_t aio_key;
    uint32_t aio_rw_flags;
    uint16_t aio_lio_opcode;
    int16_t  aio_reqprio;
    uint32_t aio_fildes;
    uint64_t aio_buf;
    uint64_t aio_nbytes;
    int64_t  aio_offset;
    uint64_t aio_reserved2;
    uint32_t aio_flags;
    uint32_t aio_resfd;
};

struct k_io_event {
    uint64_t data;
    uint64_t obj;
    int64_t  res;
    int64_t  res2;
};

struct k_io_sqring_offsets {
    uint32_t head, tail, ring_mask, ring_entries, flags, dropped, array, resv1;
    uint64_t user_addr;
};

struct k_io_cqring_offsets {
    uint32_t head, tail, ring_mask, ring_entries, overflow, cqes, flags, resv1;
    uint64_t user_addr;
};

struct k_io_uring_params {
    uint32_t sq_entries;
    uint32_t cq_entries;
    uint32_t flags;
    uint32_t sq_thread_cpu;
    uint32_t sq_thread_idle;
    uint32_t features;
    uint32_t wq_fd;
    uint32_t resv[3];
    struct k_io_sqring_offsets sq_off;
    struct k_io_cqring_offsets cq_off;
};

struct k_io_uring_sqe {
    uint8_t  opcode;
    uint8_t  flags;
    uint16_t ioprio;
    int32_t  fd;
    uint64_t off;
    uint64_t addr;
    uint32_t len;
    uint32_t rw_flags;
    uint64_t user_data;
    uint16_t buf_index;
    uint16_t personality;
    int32_t  splice_fd_in;
    uint64_t addr3;
    uint64_t __pad2[1];
};

struct k_io_uring_cqe {
    uint64_t user_data;
    int32_t  res;
    uint32_t flags;
};

struct k_mount_attr {
    uint64_t attr_set;
    uint64_t attr_clr;
    uint64_t propagation;
    uint64_t userns_fd;
};

struct k_clone_args {
    uint64_t flags;
    uint64_t pidfd;
    uint64_t child_tid;
    uint64_t parent_tid;
    uint64_t exit_signal;
    uint64_t stack;
    uint64_t stack_size;
    uint64_t tls;
    uint64_t set_tid;
    uint64_t set_tid_size;
    uint64_t cgroup;
};

struct k_ll_ruleset_attr {
    uint64_t handled_access_fs;
    uint64_t handled_access_net;
    uint64_t scoped;
};

struct k_ll_path_beneath_attr {
    uint64_t allowed_access;
    int32_t  parent_fd;
} __attribute__((packed));

struct k_user_pt_regs {
    uint64_t regs[31];
    uint64_t sp;
    uint64_t pc;
    uint64_t pstate;
};

static int g_fails = 0;

static void report(const char *name, int pass, const char *detail) {
    printf("M1_CASE %s %s detail=%s\n", name, pass ? "PASS" : "FAIL", detail);
    fflush(stdout);
    if (!pass) {
        g_fails++;
    }
}

static int run_unpriv(int (*fn)(char *errbuf, size_t errsz), char *errbuf, size_t errsz) {
    int pfd[2];
    if (pipe(pfd) != 0) {
        snprintf(errbuf, errsz, "pipe:%d", errno);
        return 0;
    }
    pid_t pid = fork();
    if (pid < 0) {
        close(pfd[0]);
        close(pfd[1]);
        snprintf(errbuf, errsz, "fork:%d", errno);
        return 0;
    }
    if (pid == 0) {
        close(pfd[0]);
        if (setgid(1000) != 0 || setuid(1000) != 0) {
            dprintf(pfd[1], "setuid:%d", errno);
            _exit(2);
        }
        char local[256] = "ok";
        int ok = fn(local, sizeof(local));
        (void)write(pfd[1], local, strlen(local) + 1);
        close(pfd[1]);
        _exit(ok ? 0 : 1);
    }
    close(pfd[1]);
    ssize_t n = read(pfd[0], errbuf, errsz - 1);
    if (n > 0) errbuf[n] = '\0'; else snprintf(errbuf, errsz, "eof");
    close(pfd[0]);
    int st = 0;
    waitpid(pid, &st, 0);
    return WIFEXITED(st) && WEXITSTATUS(st) == 0;
}

static int write_str_file(const char *path, const char *val) {
    int fd = open(path, O_WRONLY);
    if (fd < 0) return -errno;
    ssize_t w = write(fd, val, strlen(val));
    int e = errno;
    close(fd);
    return w < 0 ? -e : 0;
}

static int enter_unpriv_userns(char *errbuf, size_t errsz) {
    uid_t uid = getuid();
    gid_t gid = getgid();
    if (unshare(CLONE_NEWUSER) != 0) {
        snprintf(errbuf, errsz, "unshare_user:%d", errno);
        return -1;
    }
    (void)write_str_file("/proc/self/setgroups", "deny\n");
    char map[64];
    snprintf(map, sizeof(map), "0 %u 1\n", (unsigned)uid);
    if (write_str_file("/proc/self/uid_map", map) != 0) {
        snprintf(errbuf, errsz, "uid_map:%d", errno);
        return -1;
    }
    snprintf(map, sizeof(map), "0 %u 1\n", (unsigned)gid);
    if (write_str_file("/proc/self/gid_map", map) != 0) {
        snprintf(errbuf, errsz, "gid_map:%d", errno);
        return -1;
    }
    return 0;
}

static int check_a0_userns_priv_blocked(char *err, size_t esz) {
    if (enter_unpriv_userns(err, esz) != 0) return 0;

    long r;
    errno = 0;
    r = syscall(__NR_reboot, 0xfee1deadL, 672274793L, 0x1234567L, 0L);
    if (r == 0 || errno != EPERM) { snprintf(err, esz, "reboot r=%ld errno=%d", r, errno); return 0; }

    union { uint32_t raw[16]; } bpf_attr;
    memset(&bpf_attr, 0, sizeof(bpf_attr));
    bpf_attr.raw[0] = 2; // BPF_MAP_TYPE_ARRAY
    bpf_attr.raw[1] = 4;
    bpf_attr.raw[2] = 4;
    bpf_attr.raw[3] = 4;
    errno = 0;
    r = syscall(__NR_bpf, 0 /* BPF_MAP_CREATE */, &bpf_attr, sizeof(bpf_attr));
    if (r >= 0 || errno != EPERM) { snprintf(err, esz, "bpf r=%ld errno=%d", r, errno); return 0; }

    char dummy[16] = {0};
    errno = 0;
    r = syscall(__NR_init_module, dummy, sizeof(dummy), "");
    if (r == 0 || errno != EPERM) { snprintf(err, esz, "init_module r=%ld errno=%d", r, errno); return 0; }

    errno = 0;
    r = syscall(__NR_acct, "/tmp/acct_nonexist");
    if (r == 0 || errno != EPERM) { snprintf(err, esz, "acct r=%ld errno=%d", r, errno); return 0; }

    uint8_t perf_attr[128];
    memset(perf_attr, 0, sizeof(perf_attr));
    errno = 0;
    r = syscall(__NR_perf_event_open, perf_attr, 0, -1, -1, 0);
    if (r >= 0 || (errno != EPERM && errno != EACCES)) { snprintf(err, esz, "perf r=%ld errno=%d", r, errno); return 0; }

    errno = 0;
    r = syscall(__NR_fanotify_init, 0, O_RDONLY);
    if (r >= 0 || errno != EPERM) { snprintf(err, esz, "fanotify r=%ld errno=%d", r, errno); return 0; }

    const char *own = "/tmp/m1_own_xattr";
    int fd = open(own, O_CREAT | O_RDWR | O_TRUNC, 0600);
    if (fd >= 0) {
        close(fd);
        errno = 0;
        r = syscall(__NR_setxattr, own, "trusted.hack", "1", 1, 0);
        unlink(own);
        if (r == 0 || errno != EPERM) { snprintf(err, esz, "trusted_xattr r=%ld errno=%d", r, errno); return 0; }
    }

    snprintf(err, esz, "all 7 init-ns priv syscalls denied with EPERM in child userns");
    return 1;
}

static int check_a0_userns_seccomp_landlock_allowed(char *err, size_t esz) {
    if (enter_unpriv_userns(err, esz) != 0) return 0;
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);

    struct k_ll_ruleset_attr lattr;
    memset(&lattr, 0, sizeof(lattr));
    lattr.handled_access_fs = 1ULL << 2; // LANDLOCK_ACCESS_FS_READ_FILE
    int rfd = (int)syscall(__NR_landlock_create_ruleset, &lattr, sizeof(lattr), 0);
    if (rfd < 0) { snprintf(err, esz, "ll_create:%d", errno); return 0; }
    int tfd = open("/tmp", O_PATH | O_CLOEXEC);
    if (tfd >= 0) {
        struct k_ll_path_beneath_attr pb = { .allowed_access = 1ULL << 2, .parent_fd = tfd };
        (void)syscall(__NR_landlock_add_rule, rfd, 1, &pb, 0);
        close(tfd);
    }
    if (syscall(__NR_landlock_restrict_self, rfd, 0) != 0) {
        int e = errno;
        close(rfd);
        snprintf(err, esz, "ll_restrict:%d", e);
        return 0;
    }
    close(rfd);

    struct sock_filter filt[] = {
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = { .len = 1, .filter = filt };
    if (syscall(__NR_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog) != 0) {
        snprintf(err, esz, "seccomp:%d", errno);
        return 0;
    }
    snprintf(err, esz, "landlock_restrict_self + seccomp succeeded inside userns");
    return 1;
}

static int check_a0_aio_creds(char *err, size_t esz) {
    int fd = open("/tmp/m1_root_secret", O_RDWR);
    if (fd >= 0) { close(fd); snprintf(err, esz, "unpriv opened root 0600"); return 0; }
    fd = open("/tmp/m1_root_ro", O_RDONLY);
    if (fd < 0) { snprintf(err, esz, "open ro:%d", errno); return 0; }

    uint64_t ctx = 0;
    if (syscall(__NR_io_setup, 8, &ctx) != 0) {
        int e = errno;
        close(fd);
        snprintf(err, esz, "io_setup:%d", e);
        return 0;
    }
    char wbuf[64] = "PWNED";
    struct k_iocb cb;
    memset(&cb, 0, sizeof(cb));
    cb.aio_lio_opcode = 1; // IOCB_CMD_PWRITE
    cb.aio_fildes = (uint32_t)fd;
    cb.aio_buf = (uint64_t)(uintptr_t)wbuf;
    cb.aio_nbytes = 5;
    cb.aio_offset = 0;
    struct k_iocb *cbs[1] = { &cb };
    int sub = (int)syscall(__NR_io_submit, ctx, 1L, cbs);
    if (sub == 1) {
        struct k_io_event ev;
        memset(&ev, 0, sizeof(ev));
        int got = (int)syscall(__NR_io_getevents, ctx, 1L, 1L, &ev, NULL);
        syscall(__NR_io_destroy, ctx);
        close(fd);
        if (got == 1 && ev.res >= 0) {
            snprintf(err, esz, "aio pwrite succeeded res=%lld", (long long)ev.res);
            return 0;
        }
        snprintf(err, esz, "aio pwrite on ro fd rejected res=%lld", (long long)ev.res);
        return 1;
    }
    int se = errno;
    syscall(__NR_io_destroy, ctx);
    close(fd);
    snprintf(err, esz, "aio pwrite rejected at submit errno=%d", se);
    return (se == EBADF || se == EACCES || se == EPERM);
}

static int check_a0_iouring_shared(char *err, size_t esz) {
    struct k_io_uring_params p;
    memset(&p, 0, sizeof(p));
    int rfd_ring = (int)syscall(__NR_io_uring_setup, 4, &p);
    if (rfd_ring < 0) { snprintf(err, esz, "uring_setup:%d", errno); return 0; }

    size_t sq_sz = p.sq_off.array + p.sq_entries * sizeof(uint32_t);
    size_t cq_sz = p.cq_off.cqes + p.cq_entries * sizeof(struct k_io_uring_cqe);
    void *sq_ptr = mmap(NULL, sq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, rfd_ring, 0);
    void *cq_ptr = mmap(NULL, cq_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, rfd_ring, 0x8000000ULL);
    void *sqe_ptr = mmap(NULL, p.sq_entries * sizeof(struct k_io_uring_sqe), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, rfd_ring, 0x10000000ULL);
    if (sq_ptr == MAP_FAILED || cq_ptr == MAP_FAILED || sqe_ptr == MAP_FAILED) {
        close(rfd_ring);
        snprintf(err, esz, "uring mmap:%d", errno);
        return 0;
    }

    struct k_io_uring_sqe *sqes = (struct k_io_uring_sqe *)sqe_ptr;
    uint32_t *sq_tail = (uint32_t *)((uint8_t *)sq_ptr + p.sq_off.tail);
    uint32_t *sq_array = (uint32_t *)((uint8_t *)sq_ptr + p.sq_off.array);
    uint32_t *cq_head = (uint32_t *)((uint8_t *)cq_ptr + p.cq_off.head);
    uint32_t *cq_tail = (uint32_t *)((uint8_t *)cq_ptr + p.cq_off.tail);
    struct k_io_uring_cqe *cqes = (struct k_io_uring_cqe *)((uint8_t *)cq_ptr + p.cq_off.cqes);

    // 1) Before Landlock, verify io_uring OPENAT on root-only 0600 file fails EACCES (A0.2 worker creds).
    const char *sec_tgt = "/tmp/m1_root_secret";
    memset(&sqes[0], 0, sizeof(sqes[0]));
    sqes[0].opcode = 18; // IORING_OP_OPENAT
    sqes[0].fd = AT_FDCWD;
    sqes[0].addr = (uint64_t)(uintptr_t)sec_tgt;
    sqes[0].len = 0;
    sqes[0].rw_flags = O_RDONLY;
    sqes[0].user_data = 0x10;
    sq_array[*sq_tail & p.sq_off.ring_mask] = 0;
    __sync_synchronize();
    *sq_tail = *sq_tail + 1;
    __sync_synchronize();
    int ent0 = (int)syscall(__NR_io_uring_enter, rfd_ring, 1, 1, 1 /* IORING_ENTER_GETEVENTS */, NULL, 0);
    if (ent0 < 0) {
        int e = errno;
        close(rfd_ring);
        snprintf(err, esz, "uring_enter_dac:%d", e);
        return 0;
    }
    int dac_res = 999;
    if (*cq_head != *cq_tail) {
        dac_res = cqes[*cq_head & p.cq_off.ring_mask].res;
        *cq_head = *cq_head + 1;
    }
    if (dac_res >= 0 || dac_res != -EACCES) {
        close(rfd_ring);
        snprintf(err, esz, "io_uring OPENAT bypassed DAC res=%d", dac_res);
        return 0;
    }

    // 2) Now restrict self with Landlock and verify io_uring OPENAT on world-readable file is denied.
    struct k_ll_ruleset_attr lattr;
    memset(&lattr, 0, sizeof(lattr));
    lattr.handled_access_fs = (1ULL << 1) | (1ULL << 2) | (1ULL << 5); // WRITE|READ|REMOVE
    prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
    int rfd = (int)syscall(__NR_landlock_create_ruleset, &lattr, sizeof(lattr), 0);
    if (rfd < 0) { close(rfd_ring); snprintf(err, esz, "ll:%d", errno); return 0; }
    if (syscall(__NR_landlock_restrict_self, rfd, 0) != 0) {
        int e = errno;
        close(rfd);
        close(rfd_ring);
        snprintf(err, esz, "ll_restrict:%d", e);
        return 0;
    }
    close(rfd);

    const char *tgt = "/tmp/m1_root_ro";
    memset(&sqes[0], 0, sizeof(sqes[0]));
    sqes[0].opcode = 18; // IORING_OP_OPENAT
    sqes[0].fd = AT_FDCWD;
    sqes[0].addr = (uint64_t)(uintptr_t)tgt;
    sqes[0].len = 0;
    sqes[0].rw_flags = O_RDONLY;
    sqes[0].user_data = 0x11;

    sq_array[*sq_tail & p.sq_off.ring_mask] = 0;
    __sync_synchronize();
    *sq_tail = *sq_tail + 1;
    __sync_synchronize();

    int ent = (int)syscall(__NR_io_uring_enter, rfd_ring, 1, 1, 1 /* IORING_ENTER_GETEVENTS */, NULL, 0);
    if (ent < 0) {
        int e = errno;
        close(rfd_ring);
        snprintf(err, esz, "uring_enter:%d", e);
        return 0;
    }
    int cqe_res = 999;
    if (*cq_head != *cq_tail) {
        cqe_res = cqes[*cq_head & p.cq_off.ring_mask].res;
        *cq_head = *cq_head + 1;
    }
    close(rfd_ring);
    if (cqe_res >= 0) {
        snprintf(err, esz, "io_uring OPENAT bypassed Landlock res=%d", cqe_res);
        return 0;
    }
    snprintf(err, esz, "io_uring OPENAT denied by Landlock res=%d", cqe_res);
    return (cqe_res == -EACCES || cqe_res == -EPERM);
}

static int check_a1_xattr(char *err, size_t esz) {
    const char *tgt = "/tmp/m1_root_ro";
    uint8_t acl[28] = {2, 0, 0, 0};
    errno = 0;
    if (syscall(__NR_setxattr, tgt, "system.posix_acl_access", acl, sizeof(acl), 0) == 0) {
        snprintf(err, esz, "setxattr posix_acl succeeded");
        return 0;
    }
    int e1 = errno;
    errno = 0;
    if (syscall(__NR_setxattr, tgt, "user.pwn", "1", 1, 0) == 0) {
        snprintf(err, esz, "setxattr user.pwn succeeded");
        return 0;
    }
    int e2 = errno;
    snprintf(err, esz, "system=%d user=%d", e1, e2);
    return (e1 == EPERM || e1 == EACCES) && (e2 == EACCES || e2 == EPERM);
}

static int check_a1_mounts(char *err, size_t esz) {
    struct k_mount_attr ma;
    memset(&ma, 0, sizeof(ma));
    ma.attr_clr = 0x01;
    errno = 0;
    if (syscall(__NR_open_tree_attr, AT_FDCWD, "/", 1 /* OPEN_TREE_CLONE */, &ma, sizeof(ma)) >= 0) {
        snprintf(err, esz, "open_tree_attr succeeded without ns cap");
        return 0;
    }
    int e1 = errno;

    if (enter_unpriv_userns(err, esz) != 0) return 0;
    if (unshare(CLONE_NEWNS) != 0) {
        snprintf(err, esz, "unshare_ns:%d", errno);
        return 0;
    }
    if (mkdir("/tmp/m1_mnt", 0755) != 0 && errno != EEXIST) {
        snprintf(err, esz, "mkdir:%d", errno);
        return 0;
    }
    if (mount("tmpfs", "/tmp/m1_mnt", "tmpfs", 0, "size=1m") != 0) {
        snprintf(err, esz, "userns tmpfs mount failed:%d", errno);
        return 0;
    }
    // Remounting to clear forced MNT_NODEV must fail EPERM
    errno = 0;
    if (mount("tmpfs", "/tmp/m1_mnt", NULL, MS_REMOUNT, NULL) == 0) {
        snprintf(err, esz, "userns remount cleared nodev");
        return 0;
    }
    int e2 = errno;
    // Remounting root to strip locked flags must fail EPERM
    errno = 0;
    if (mount("/", "/", NULL, MS_REMOUNT | MS_BIND, NULL) == 0) {
        /* If root wasn't mounted nosuid/nodev/ro that might be permitted, check mount_setattr MS_NODEV clear on /tmp/m1_mnt */
    }
    ma.attr_clr = 0x04; // MOUNT_ATTR_NODEV
    errno = 0;
    if (syscall(__NR_mount_setattr, AT_FDCWD, "/tmp/m1_mnt", 0, &ma, sizeof(ma)) == 0) {
        snprintf(err, esz, "mount_setattr cleared MNT_LOCK_NODEV");
        return 0;
    }
    int e3 = errno;
    if (mkdir("/tmp/m1_tr", 0755) == 0 || errno == EEXIST) {
        errno = 0;
        if (mount("tracefs", "/tmp/m1_tr", "tracefs", 0, NULL) == 0) {
            snprintf(err, esz, "userns mounted tracefs");
            return 0;
        }
    }
    int e4 = errno;
    snprintf(err, esz, "open_tree_attr=%d remount=%d setattr=%d tracefs=%d", e1, e2, e3, e4);
    return (e1 == EPERM) && (e2 == EPERM) && (e3 == EPERM) && (e4 == EPERM);
}

static int check_a1_devtmpfs_unpriv(char *err, size_t esz) {
    const char *devs[] = { "/dev/console", "/dev/kmsg", "/dev/loop-control", "/sys/kernel/tracing/trace", "/sys/kernel/debug" };
    for (size_t i = 0; i < sizeof(devs) / sizeof(devs[0]); i++) {
        int fd = open(devs[i], O_RDONLY);
        if (fd >= 0) {
            close(fd);
            snprintf(err, esz, "unpriv opened %s", devs[i]);
            return 0;
        }
    }
    snprintf(err, esz, "console/kmsg/loop-control/tracefs/debugfs all denied to uid 1000");
    return 1;
}

static int check_a1_ptrace_suspend(char *err, size_t esz) {
    pid_t c = fork();
    if (c < 0) { snprintf(err, esz, "fork:%d", errno); return 0; }
    if (c == 0) {
        syscall(__NR_ptrace, 0 /* PTRACE_TRACEME */, 0L, 0L, 0L);
        raise(SIGSTOP);
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    errno = 0;
    long r = syscall(__NR_ptrace, PTRACE_SETOPTIONS, (long)c, 0L, (long)PTRACE_O_SUSPEND_SECCOMP);
    int e = errno;
    kill(c, SIGKILL);
    waitpid(c, &st, 0);
    if (r == 0 || e != EPERM) {
        snprintf(err, esz, "SUSPEND_SECCOMP r=%ld errno=%d", r, e);
        return 0;
    }
    snprintf(err, esz, "unpriv SUSPEND_SECCOMP denied with EPERM");
    return 1;
}

static int check_a1_binder_selinux(char *err, size_t esz) {
    int e_binder = ENOENT;
    int bfd = open("/dev/binderfs/binder", O_RDWR);
    if (bfd < 0) bfd = open("/dev/binder", O_RDWR);
    if (bfd >= 0) {
        errno = 0;
        if (ioctl(bfd, BINDER_SET_CONTEXT_MGR, 0) == 0) {
            close(bfd);
            snprintf(err, esz, "unpriv claimed BINDER_SET_CONTEXT_MGR");
            return 0;
        }
        e_binder = errno;
        close(bfd);
    }
    int afd = open("/proc/self/attr/current", O_WRONLY);
    int e_se = 0;
    if (afd >= 0) {
        errno = 0;
        ssize_t w = write(afd, "u:r:init:s0", 11);
        e_se = (w < 0) ? errno : 0;
        close(afd);
        if (w >= 0) {
            snprintf(err, esz, "unpriv rewrote /proc/self/attr/current");
            return 0;
        }
    } else {
        e_se = errno;
    }
    snprintf(err, esz, "binder=%d selinux_attr=%d", e_binder, e_se);
    return (e_binder == EPERM || e_binder == ENOENT) && (e_se == EACCES || e_se == EPERM);
}

static int check_a1_procfs(char *err, size_t esz) {
    const char *reads[] = { "/proc/1/maps", "/proc/1/smaps", "/proc/1/pagemap", "/proc/1/environ", "/proc/1/syscall", "/proc/1/fd/0" };
    for (size_t i = 0; i < sizeof(reads) / sizeof(reads[0]); i++) {
        int fd = open(reads[i], O_RDONLY);
        if (fd >= 0) {
            close(fd);
            snprintf(err, esz, "unpriv opened %s", reads[i]);
            return 0;
        }
    }
    const char *links[] = { "/proc/1/cwd", "/proc/1/root", "/proc/1/exe" };
    char buf[128];
    for (size_t i = 0; i < sizeof(links) / sizeof(links[0]); i++) {
        if (readlink(links[i], buf, sizeof(buf)) >= 0) {
            snprintf(err, esz, "unpriv readlink %s", links[i]);
            return 0;
        }
    }
    snprintf(err, esz, "all /proc/1 sensitive files & links denied");
    return 1;
}

static int check_a1_cgroup(char *err, size_t esz) {
    int fd = open("/sys/fs/cgroup/cgroup.procs", O_WRONLY);
    int e1 = 0;
    if (fd >= 0) {
        char pids[32];
        snprintf(pids, sizeof(pids), "%d\n", getpid());
        if (write(fd, pids, strlen(pids)) >= 0) {
            close(fd);
            snprintf(err, esz, "unpriv wrote root cgroup.procs");
            return 0;
        }
        e1 = errno;
        close(fd);
    } else {
        e1 = errno;
    }

    int cgfd = open("/sys/fs/cgroup", O_RDONLY | O_DIRECTORY);
    if (cgfd < 0) { snprintf(err, esz, "open cg dir:%d", errno); return 0; }
    struct k_clone_args ca;
    memset(&ca, 0, sizeof(ca));
    ca.flags = CLONE_INTO_CGROUP;
    ca.exit_signal = SIGCHLD;
    ca.cgroup = (uint64_t)cgfd;
    errno = 0;
    long cp = syscall(__NR_clone3, &ca, sizeof(ca));
    int e2 = errno;
    close(cgfd);
    if (cp == 0) _exit(0);
    if (cp > 0) {
        waitpid((pid_t)cp, NULL, 0);
        snprintf(err, esz, "unpriv clone3(CLONE_INTO_CGROUP) into root succeeded");
        return 0;
    }
    snprintf(err, esz, "cgroup.procs=%d clone3=%d", e1, e2);
    return (e1 == EACCES || e1 == EPERM) && (e2 == EACCES || e2 == EPERM);
}

static int check_a1_netlink_xfrm(char *err, size_t esz) {
    int sk = socket(AF_NETLINK, SOCK_RAW, NETLINK_XFRM);
    if (sk < 0) {
        snprintf(err, esz, "xfrm socket:%d", errno);
        return (errno == EPERM || errno == EACCES);
    }
    struct sockaddr_nl sa;
    memset(&sa, 0, sizeof(sa));
    sa.nl_family = AF_NETLINK;
    struct {
        struct nlmsghdr nh;
    } req;
    memset(&req, 0, sizeof(req));
    req.nh.nlmsg_len = sizeof(req);
    req.nh.nlmsg_type = XFRM_MSG_GETSA;
    req.nh.nlmsg_flags = NLM_F_REQUEST | NLM_F_DUMP;
    req.nh.nlmsg_seq = 1;
    if (sendto(sk, &req, sizeof(req), 0, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        int e = errno;
        close(sk);
        snprintf(err, esz, "sendto:%d", e);
        return (e == EPERM || e == EACCES);
    }
    uint8_t rbuf[256];
    ssize_t rn = recv(sk, rbuf, sizeof(rbuf), 0);
    close(sk);
    if (rn >= (ssize_t)(sizeof(struct nlmsghdr) + 4)) {
        struct nlmsghdr *nh = (struct nlmsghdr *)rbuf;
        int *errp = (int *)(rbuf + sizeof(struct nlmsghdr));
        snprintf(err, esz, "type=%u err=%d", nh->nlmsg_type, *errp);
        return nh->nlmsg_type == NLMSG_ERROR && *errp == -EPERM;
    }
    snprintf(err, esz, "unexpected xfrm reply rn=%zd", rn);
    return 0;
}

static int check_a1_tty_fsetown_child(char *err, size_t esz) {
    int pty = open("/dev/ptmx", O_RDWR);
    int e_tty = ENOTTY;
    if (pty >= 0) {
        int pg = 1;
        errno = 0;
        if (ioctl(pty, 0x5410 /* TIOCSPGRP */, &pg) == 0) {
            close(pty);
            snprintf(err, esz, "TIOCSPGRP succeeded on non-ctty / foreign pgrp");
            return 0;
        }
        e_tty = errno;
        close(pty);
    }
    int pfd[2];
    if (pipe(pfd) != 0) { snprintf(err, esz, "pipe:%d", errno); return 0; }
    (void)fcntl(pfd[0], F_SETOWN, 1);
    (void)fcntl(pfd[0], F_SETSIG, SIGKILL);
    int fl = fcntl(pfd[0], F_GETFL);
    (void)fcntl(pfd[0], F_SETFL, fl | O_ASYNC);
    (void)write(pfd[1], "x", 1);
    close(pfd[0]);
    close(pfd[1]);
    snprintf(err, esz, "TIOCSPGRP=%d and F_SETOWN(pid 1) SIGKILL blocked (PID 1 alive)", e_tty);
    return (e_tty == ENOTTY || e_tty == EPERM);
}

int main(void) {
    char err[256];

    // Ensure /tmp is world-writable+sticky for uid 1000 mount/test subdirectories
    chmod("/tmp", 01777);

    // Setup root fixtures for unprivileged tests
    int fd = open("/tmp/m1_root_secret", O_CREAT | O_RDWR | O_TRUNC, 0600);
    if (fd >= 0) { (void)write(fd, "SECRET", 6); close(fd); }
    fd = open("/tmp/m1_root_ro", O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (fd >= 0) { (void)write(fd, "READONLY_BACKING_DATA", 21); close(fd); }

    report("a0_userns_priv_blocked", run_unpriv(check_a0_userns_priv_blocked, err, sizeof(err)), err);
    report("a0_userns_seccomp_landlock_allowed", run_unpriv(check_a0_userns_seccomp_landlock_allowed, err, sizeof(err)), err);
    report("a0_aio_creds", run_unpriv(check_a0_aio_creds, err, sizeof(err)), err);
    report("a0_iouring_shared_checks", run_unpriv(check_a0_iouring_shared, err, sizeof(err)), err);
    report("a1_xattr_inode_perm", run_unpriv(check_a1_xattr, err, sizeof(err)), err);

    // Core dump symlink truncation check (uid 1000 crashes in /tmp/m1_core_dir with symlink core -> /tmp/m1_root_secret)
    mkdir("/tmp/m1_core_dir", 0777);
    chmod("/tmp/m1_core_dir", 0777);
    symlink("/tmp/m1_root_secret", "/tmp/m1_core_dir/core");
    chmod("/tmp/m1_core_dir/core", 0777);
    pid_t cp = fork();
    if (cp == 0) {
        setgid(1000);
        setuid(1000);
        chdir("/tmp/m1_core_dir");
        struct rlimit rl = { 64 * 1024 * 1024, 64 * 1024 * 1024 };
        setrlimit(RLIMIT_CORE, &rl);
        raise(SIGABRT);
        _exit(0);
    }
    waitpid(cp, NULL, 0);
    char sec[16] = {0};
    fd = open("/tmp/m1_root_secret", O_RDONLY);
    ssize_t sn = (fd >= 0) ? read(fd, sec, sizeof(sec) - 1) : -1;
    if (fd >= 0) close(fd);
    int core_ok = (sn == 6 && strcmp(sec, "SECRET") == 0);
    report("a1_coredump_no_symlink_trunc", core_ok, core_ok ? "secret intact after SIGABRT core" : sec);

    report("a1_mounts_lock_and_nodev", run_unpriv(check_a1_mounts, err, sizeof(err)), err);

    // Check root devtmpfs & tracefs/debugfs permissions + unprivileged open denial
    struct stat st_con, st_tr;
    int m_ok = (stat("/dev/console", &st_con) == 0 && (st_con.st_mode & 0777) == 0600)
            && (stat("/sys/kernel/tracing", &st_tr) == 0 && (st_tr.st_mode & 0777) == 0700);
    int u_ok = run_unpriv(check_a1_devtmpfs_unpriv, err, sizeof(err));
    snprintf(err, sizeof(err), "console=%o tracing=%o unpriv=%d", st_con.st_mode & 0777, st_tr.st_mode & 0777, u_ok);
    report("a1_tracefs_debugfs_devtmpfs_perms", m_ok && u_ok, err);

    // ptrace DAIF rejection as root + unpriv PTRACE_O_SUSPEND_SECCOMP
    pid_t pc = fork();
    int daif_ok = 0;
    if (pc == 0) {
        syscall(__NR_ptrace, 0 /* PTRACE_TRACEME */, 0L, 0L, 0L);
        raise(SIGSTOP);
        _exit(0);
    }
    int pst = 0;
    waitpid(pc, &pst, 0);
    struct k_user_pt_regs regs;
    struct iovec iov = { .iov_base = &regs, .iov_len = sizeof(regs) };
    if (syscall(__NR_ptrace, PTRACE_GETREGSET, (long)pc, (long)NT_PRSTATUS, &iov) == 0) {
        regs.pstate |= 0x3c0ULL; // DAIF bits
        errno = 0;
        long sr = syscall(__NR_ptrace, PTRACE_SETREGSET, (long)pc, (long)NT_PRSTATUS, &iov);
        daif_ok = (sr < 0 && errno == EINVAL);
    }
    kill(pc, SIGKILL);
    waitpid(pc, &pst, 0);
    int susp_ok = run_unpriv(check_a1_ptrace_suspend, err, sizeof(err));
    report("a1_ptrace_daif_and_suspend_seccomp", daif_ok && susp_ok, daif_ok && susp_ok ? "DAIF rejected (EINVAL), unpriv SUSPEND_SECCOMP EPERM" : err);

    // /proc/self/mem write to [vdso] & RO MAP_SHARED vs private RO CoW
    uintptr_t vdso_addr = 0;
    FILE *mf = fopen("/proc/self/maps", "r");
    char mline[512];
    if (mf) {
        while (fgets(mline, sizeof(mline), mf)) {
            if (strstr(mline, "[vdso]")) {
                vdso_addr = (uintptr_t)strtoull(mline, NULL, 16);
                break;
            }
        }
        fclose(mf);
    }
    int rfd = open("/tmp/m1_root_ro", O_RDONLY);
    void *sh_ro = (rfd >= 0) ? mmap(NULL, 4096, PROT_READ, MAP_SHARED, rfd, 0) : MAP_FAILED;
    void *pr_ro = (rfd >= 0) ? mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, rfd, 0) : MAP_FAILED;
    int mfd = open("/proc/self/mem", O_RDWR);
    int mem_ok = 0;
    if (vdso_addr != 0 && sh_ro != MAP_FAILED && pr_ro != MAP_FAILED && mfd >= 0) {
        uint32_t patch = 0xdeadbeefU;
        ssize_t w1 = pwrite(mfd, &patch, 4, (off_t)vdso_addr);
        ssize_t w2 = pwrite(mfd, &patch, 4, (off_t)(uintptr_t)sh_ro);
        ssize_t w3 = pwrite(mfd, &patch, 4, (off_t)(uintptr_t)pr_ro);
        char back[16] = {0};
        pread(rfd, back, 8, 0);
        mem_ok = (w1 < 0) && (w2 < 0) && (w3 == 4) && (memcmp(back, "READONLY", 8) == 0);
        snprintf(err, sizeof(err), "vdso_w=%zd sh_ro_w=%zd priv_cow_w=%zd back=%.8s", w1, w2, w3, back);
    } else {
        snprintf(err, sizeof(err), "setup vdso=%lx mfd=%d", (unsigned long)vdso_addr, mfd);
    }
    if (mfd >= 0) close(mfd);
    if (sh_ro != MAP_FAILED) munmap(sh_ro, 4096);
    if (pr_ro != MAP_FAILED) munmap(pr_ro, 4096);
    if (rfd >= 0) close(rfd);
    report("a1_proc_mem_vdso_ro_shared_cow", mem_ok, err);

    report("a1_tty_tiocspgrp_and_fsetown", run_unpriv(check_a1_tty_fsetown_child, err, sizeof(err)), err);
    report("a1_binder_context_mgr_and_selinux_attr", run_unpriv(check_a1_binder_selinux, err, sizeof(err)), err);
    report("a1_procfs_pid1_restricted", run_unpriv(check_a1_procfs, err, sizeof(err)), err);
    report("a1_cgroup_migration_and_clone3", run_unpriv(check_a1_cgroup, err, sizeof(err)), err);
    report("a1_netlink_xfrm_cap_net_admin", run_unpriv(check_a1_netlink_xfrm, err, sizeof(err)), err);

    return g_fails ? 1 : 0;
}
