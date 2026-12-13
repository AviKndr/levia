#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/bpf.h>
#include <linux/filter.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef __NR_memfd_create
#define __NR_memfd_create 279
#endif
#ifndef __NR_membarrier
#define __NR_membarrier 283
#endif
#ifndef __NR_io_uring_setup
#define __NR_io_uring_setup 425
#endif
#ifndef __NR_bpf
#define __NR_bpf 280
#endif

#ifndef F_ADD_SEALS
#define F_ADD_SEALS 1033
#endif
#ifndef F_SEAL_SEAL
#define F_SEAL_SEAL 0x0001
#define F_SEAL_SHRINK 0x0002
#define F_SEAL_GROW 0x0004
#define F_SEAL_WRITE 0x0008
#define F_SEAL_FUTURE_WRITE 0x0010
#endif
#ifndef MFD_ALLOW_SEALING
#define MFD_ALLOW_SEALING 0x0002U
#endif
#ifndef HWCAP2_MTE
#define HWCAP2_MTE (1ULL << 18)
#endif
#ifndef MEMBARRIER_CMD_GLOBAL
#define MEMBARRIER_CMD_GLOBAL 1
#endif
#ifndef ASHMEM_SET_SIZE
#define ASHMEM_SET_SIZE       0x40087703UL
#define ASHMEM_SET_PROT_MASK  0x40087705UL
#endif
#ifndef BPF_TO_BE
#define BPF_TO_BE 0x08
#endif
#ifndef SO_ATTACH_BPF
#define SO_ATTACH_BPF 50
#endif

#define INSN_RAW(c, d, s, o, i) \
    ((struct bpf_insn){ .code = (c), .dst_reg = (d), .src_reg = (s), .off = (o), .imm = (i) })

static int g_fails = 0;

static void report(const char *name, int pass, const char *detail) {
    printf("M2_CASE %s %s detail=%s\n", name, pass ? "PASS" : "FAIL", detail ? detail : "");
    fflush(stdout);
    if (!pass) g_fails++;
}

static uint64_t exec_get_sp(const char *self_path) {
    int pfd[2];
    if (pipe(pfd) != 0) return 0;
    pid_t pid = fork();
    if (pid == 0) {
        close(pfd[0]);
        dup2(pfd[1], STDOUT_FILENO);
        close(pfd[1]);
        execl(self_path, self_path, "--print-sp", NULL);
        _exit(127);
    }
    close(pfd[1]);
    char buf[64] = {0};
    ssize_t n = read(pfd[0], buf, sizeof(buf) - 1);
    close(pfd[0]);
    int st = 0;
    waitpid(pid, &st, 0);
    if (n <= 0) return 0;
    return strtoull(buf, NULL, 16);
}

static long sys_bpf(int cmd, union bpf_attr *attr, size_t size) {
    return syscall(__NR_bpf, cmd, attr, (unsigned int)size);
}

static int load_bpf_prog(uint32_t prog_type, const struct bpf_insn *insns, uint32_t cnt, char *logbuf, size_t lsz) {
    union bpf_attr attr;
    memset(&attr, 0, sizeof(attr));
    attr.prog_type = prog_type;
    attr.insn_cnt = cnt;
    attr.insns = (uint64_t)(uintptr_t)insns;
    attr.license = (uint64_t)(uintptr_t)"GPL";
    if (logbuf && lsz > 0) {
        attr.log_level = 1;
        attr.log_size = (uint32_t)lsz;
        attr.log_buf = (uint64_t)(uintptr_t)logbuf;
    }
    return (int)sys_bpf(BPF_PROG_LOAD, &attr, sizeof(attr));
}

static char g_bpf_log[65536];

static int load_bpf_prog_at(uint32_t prog_type, uint32_t attach, const struct bpf_insn *insns, uint32_t cnt) {
    union bpf_attr attr;
    memset(&attr, 0, sizeof(attr));
    memset(g_bpf_log, 0, sizeof(g_bpf_log));
    attr.prog_type = prog_type;
    attr.expected_attach_type = attach;
    attr.insn_cnt = cnt;
    attr.insns = (uint64_t)(uintptr_t)insns;
    attr.license = (uint64_t)(uintptr_t)"GPL";
    attr.log_level = 1;
    attr.log_size = sizeof(g_bpf_log);
    attr.log_buf = (uint64_t)(uintptr_t)g_bpf_log;
    return (int)sys_bpf(BPF_PROG_LOAD, &attr, sizeof(attr));
}

/* Last non-empty verifier log line that is not the "processed N insns" footer. */
static void bpf_log_reason(char *out, size_t osz) {
    out[0] = '\0';
    char *save = NULL;
    for (char *ln = strtok_r(g_bpf_log, "\n", &save); ln; ln = strtok_r(NULL, "\n", &save)) {
        if (ln[0] == '\0' || strncmp(ln, "processed ", 10) == 0) continue;
        snprintf(out, osz, "%s", ln);
    }
}

/* A hostile program must be rejected by the verifier with EACCES and a specific
 * log line: a rejection for an unrelated reason (EINVAL at attach-type check,
 * ENOSPC log truncation, a generic message) does not count. */
static int bpf_expect_reject(const char *tag, uint32_t type, uint32_t attach, const struct bpf_insn *insns,
                             uint32_t cnt, char *det, size_t dsz) {
    errno = 0;
    int fd = load_bpf_prog_at(type, attach, insns, cnt);
    int e = errno;
    char why[160];
    bpf_log_reason(why, sizeof(why));
    size_t n = strlen(det);
    if (fd >= 0) {
        close(fd);
        snprintf(det + n, dsz - n, "%s=LOADED; ", tag);
        return 0;
    }
    snprintf(det + n, dsz - n, "%s=e%d[%.70s]; ", tag, e, why);
    return e == EACCES && why[0] != '\0' && strcmp(why, "verification failed") != 0;
}

static void *membarrier_worker(void *arg) {
    volatile int *done = (volatile int *)arg;
    while (!*done) {
        usleep(1000);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--print-sp") == 0) {
        volatile uint64_t local_var = 0x12345678ULL;
        printf("%llx\n", (unsigned long long)(uintptr_t)&local_var);
        return 0;
    }

    char det[256];

    /* 1. Stack ASLR & no MTE HWCAP2 */
    uint64_t sp1 = exec_get_sp("/bin/test_m2_mm_dos_bpf");
    uint64_t sp2 = exec_get_sp("/bin/test_m2_mm_dos_bpf");
    uint64_t hwcap2 = getauxval(AT_HWCAP2);
    int aslr_ok = (sp1 != 0 && sp2 != 0 && sp1 != sp2 && ((hwcap2 & HWCAP2_MTE) == 0));
    snprintf(det, sizeof(det), "sp1=%llx sp2=%llx hwcap2=%llx",
             (unsigned long long)sp1, (unsigned long long)sp2, (unsigned long long)hwcap2);
    report("a21_stack_aslr_and_no_mte", aslr_ok, det);

    /* 2. >4 GiB RAM mapping */
    unsigned long long mem_kb = 0;
    FILE *mi = fopen("/proc/meminfo", "r");
    if (mi) {
        char line[256];
        while (fgets(line, sizeof(line), mi)) {
            if (sscanf(line, "MemTotal: %llu kB", &mem_kb) == 1) break;
        }
        fclose(mi);
    }
    void *big = mmap(NULL, 64ULL * 1024 * 1024, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int touch_ok = 0;
    if (big != MAP_FAILED) {
        ((volatile uint8_t *)big)[0] = 0xAA;
        ((volatile uint8_t *)big)[64ULL * 1024 * 1024 - 1] = 0x55;
        touch_ok = (((volatile uint8_t *)big)[0] == 0xAA && ((volatile uint8_t *)big)[64ULL * 1024 * 1024 - 1] == 0x55);
        munmap(big, 64ULL * 1024 * 1024);
    }
    int ram_ok = (mem_kb > 4ULL * 1024 * 1024 && touch_ok);
    snprintf(det, sizeof(det), "MemTotal_kB=%llu touch=%d", mem_kb, touch_ok);
    report("a21_above_4g_ram", ram_ok, det);

    /* 3. Sealed memfd & ashmem RO mprotect blocked.
     * A read-only MAP_SHARED mapping of a memfd opened read-write keeps
     * VM_MAYWRITE, so Linux (6.7+, mapping_deny_writable()) refuses
     * F_SEAL_WRITE with EBUSY while it exists. Sealed first, a new read-only
     * shared mapping has no VM_MAYWRITE and mprotect(PROT_WRITE) fails. */
    int mfd = (int)syscall(__NR_memfd_create, "m2seal", MFD_ALLOW_SEALING);
    int seal_ok = 0;
    if (mfd >= 0 && ftruncate(mfd, 4096) == 0) {
        void *mp = mmap(NULL, 4096, PROT_READ, MAP_SHARED, mfd, 0);
        int busy = -1;
        if (mp != MAP_FAILED) {
            busy = fcntl(mfd, F_ADD_SEALS, F_SEAL_WRITE) == 0 ? 0 : errno;
            munmap(mp, 4096);
        }
        if (fcntl(mfd, F_ADD_SEALS, F_SEAL_WRITE | F_SEAL_FUTURE_WRITE) == 0) {
            mp = mmap(NULL, 4096, PROT_READ, MAP_SHARED, mfd, 0);
            if (mp != MAP_FAILED) {
                errno = 0;
                int mr = mprotect(mp, 4096, PROT_READ | PROT_WRITE);
                seal_ok = (busy == EBUSY && mr < 0 && (errno == EACCES || errno == EPERM));
                snprintf(det, sizeof(det), "seal_with_ro_shared_map=%d memfd_mprotect=%d errno=%d", busy, mr, errno);
                munmap(mp, 4096);
            } else {
                snprintf(det, sizeof(det), "seal_with_ro_shared_map=%d mmap_after_seal errno=%d", busy, errno);
            }
        } else {
            snprintf(det, sizeof(det), "seal_with_ro_shared_map=%d F_ADD_SEALS errno=%d", busy, errno);
        }
    } else {
        snprintf(det, sizeof(det), "memfd=%d errno=%d", mfd, errno);
    }
    if (mfd >= 0) close(mfd);

    int afd = open("/dev/ashmem", O_RDWR);
    int ash_ok = 0;
    if (afd >= 0) {
        ioctl(afd, ASHMEM_SET_SIZE, 4096UL);
        ioctl(afd, ASHMEM_SET_PROT_MASK, (unsigned long)PROT_READ);
        void *ap = mmap(NULL, 4096, PROT_READ, MAP_SHARED, afd, 0);
        if (ap != MAP_FAILED) {
            errno = 0;
            int ar = mprotect(ap, 4096, PROT_READ | PROT_WRITE);
            ash_ok = (ar < 0 && (errno == EACCES || errno == EPERM));
            munmap(ap, 4096);
        }
        close(afd);
    } else {
        ash_ok = 1; /* if ashmem node absent, memfd seal already checks RO protection */
    }
    report("a22_ro_mprotect_blocked", seal_ok && ash_ok, det);

    /* 4. mremap cross-VMA rejection */
    void *base = mmap(NULL, 16384, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int mremap_ok = 0;
    if (base != MAP_FAILED) {
        void *p1 = mmap(base, 4096, PROT_READ | PROT_WRITE, MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        int mf2 = (int)syscall(__NR_memfd_create, "m2b", 0);
        if (mf2 >= 0 && ftruncate(mf2, 4096) == 0) {
            void *p2 = mmap((char *)base + 8192, 4096, PROT_READ, MAP_FIXED | MAP_SHARED, mf2, 0);
            if (p1 != MAP_FAILED && p2 != MAP_FAILED) {
                errno = 0;
                void *mv = mremap(p1, 12288, 12288, MREMAP_MAYMOVE | MREMAP_FIXED, (char *)base + 16384 * 4);
                mremap_ok = (mv == MAP_FAILED && (errno == EFAULT || errno == EINVAL));
                snprintf(det, sizeof(det), "mremap_mv=%p errno=%d", mv, errno);
            }
            close(mf2);
        }
        munmap(base, 16384);
    }
    report("a22_mremap_cross_vma", mremap_ok, det);

    /* 5. membarrier global synchronization */
    volatile int mb_done = 0;
    pthread_t th;
    int mb_ok = 0;
    if (pthread_create(&th, NULL, membarrier_worker, (void *)&mb_done) == 0) {
        int mbr = (int)syscall(__NR_membarrier, MEMBARRIER_CMD_GLOBAL, 0);
        mb_done = 1;
        pthread_join(th, NULL);
        mb_ok = (mbr == 0);
        snprintf(det, sizeof(det), "membarrier_global=%d errno=%d", mbr, errno);
    }
    report("a22_membarrier_global", mb_ok, det);

    /* 6. cgroup.freeze pauses task in syscall & thaws */
    int frz_ok = 0;
    mkdir("/sys/fs/cgroup/m2frz", 0755);
    int pfd[2];
    if (pipe(pfd) == 0) {
        pid_t cp = fork();
        if (cp == 0) {
            close(pfd[0]);
            usleep(30000);
            uint8_t b = 1;
            write(pfd[1], &b, 1);
            close(pfd[1]);
            _exit(0);
        }
        close(pfd[1]);
        FILE *fp = fopen("/sys/fs/cgroup/m2frz/cgroup.procs", "w");
        if (fp) {
            fprintf(fp, "%d\n", cp);
            fclose(fp);
        }
        fp = fopen("/sys/fs/cgroup/m2frz/cgroup.freeze", "w");
        if (fp) {
            fprintf(fp, "1\n");
            fclose(fp);
        }
        usleep(80000);
        fcntl(pfd[0], F_SETFL, O_NONBLOCK);
        uint8_t got = 0;
        ssize_t rn_frozen = read(pfd[0], &got, 1);
        fp = fopen("/sys/fs/cgroup/m2frz/cgroup.freeze", "w");
        if (fp) {
            fprintf(fp, "0\n");
            fclose(fp);
        }
        fcntl(pfd[0], F_SETFL, 0);
        ssize_t rn_thaw = read(pfd[0], &got, 1);
        int st = 0;
        waitpid(cp, &st, 0);
        close(pfd[0]);
        frz_ok = (rn_frozen < 0 && errno == EAGAIN && rn_thaw == 1 && WIFEXITED(st) && WEXITSTATUS(st) == 0);
        snprintf(det, sizeof(det), "frozen_rn=%zd thaw_rn=%zd got=%u", rn_frozen, rn_thaw, got);
    }
    rmdir("/sys/fs/cgroup/m2frz");
    report("a22_cgroup_freeze_syscall", frz_ok, det);

    /* 7. A2.3 DoS resource limits: mincore, io_uring, 5000 PTYs */
    uint8_t mvec[64];
    errno = 0;
    long mc_r = mincore((void *)0x10000000UL, 0x1000000000ULL, mvec);
    int mc_ok = (mc_r < 0 && (errno == ENOMEM || errno == EINVAL));

    uint8_t ur_params[128];
    memset(ur_params, 0, sizeof(ur_params));
    errno = 0;
    long ur_r = syscall(__NR_io_uring_setup, 1U << 20, ur_params);
    int ur_ok = (ur_r < 0 && (errno == EINVAL || errno == ENOMEM));

    int pty_ok = 1;
    int ptys_opened = 0;
    for (int i = 0; i < 5000; i++) {
        int m = open("/dev/ptmx", O_RDWR | O_NOCTTY);
        if (m < 0) {
            pty_ok = 0;
            snprintf(det, sizeof(det), "ptmx failed at %d errno=%d", i, errno);
            break;
        }
        ptys_opened++;
        close(m);
    }
    if (pty_ok) snprintf(det, sizeof(det), "mincore=%ld(e=%d) uring=%ld ptys=%d", mc_r, errno, ur_r, ptys_opened);
    report("a23_dos_caps", mc_ok && ur_ok && pty_ok, det);

    /* 8. A3 hostile eBPF reproducers */
    /* 8a: Ctx write to non-writable offset (0 = optval sk / optval) on CGROUP_SOCKOPT */
    struct bpf_insn h_ctx[] = {
        INSN_RAW(BPF_ST | BPF_MEM | BPF_W, 1, 0, 8, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 1),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    int fd_ctx = load_bpf_prog(BPF_PROG_TYPE_CGROUP_SOCKOPT, h_ctx, 3, NULL, 0);

    /* 8b: 64-bit TO_BE exploit: r2=1; be64 r2; r2-=1; lookup map val; r0+=r2; write OOB */
    union bpf_attr mattr;
    memset(&mattr, 0, sizeof(mattr));
    mattr.map_type = BPF_MAP_TYPE_ARRAY;
    mattr.key_size = 4;
    mattr.value_size = 8;
    mattr.max_entries = 1;
    int mapfd = (int)sys_bpf(BPF_MAP_CREATE, &mattr, sizeof(mattr));
    struct bpf_insn h_be64[] = {
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 2, 0, 0, 0),
        INSN_RAW(BPF_STX | BPF_MEM | BPF_W, 10, 2, -4, 0),
        INSN_RAW(BPF_LD | 0x18, 1, BPF_PSEUDO_MAP_FD, 0, mapfd),
        INSN_RAW(0, 0, 0, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 2, 10, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 2, 0, 0, -4),
        INSN_RAW(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_map_lookup_elem),
        INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 5, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 3, 0, 0, 1),
        INSN_RAW(BPF_ALU | BPF_END | BPF_TO_BE, 3, 0, 0, 64),
        INSN_RAW(BPF_ALU64 | BPF_SUB | BPF_K, 3, 0, 0, 1),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_X, 0, 3, 0, 0),
        INSN_RAW(BPF_ST | BPF_MEM | BPF_W, 0, 0, 0, 42),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    int fd_be64 = (mapfd >= 0) ? load_bpf_prog(BPF_PROG_TYPE_SOCKET_FILTER, h_be64, 15, NULL, 0) : -1;
    int map_fixture_ok = mapfd >= 0;

    /* 8c: Callee stack frame read of uninitialized callee stack (missing st.stack_init = 0) */
    struct bpf_insn h_stk[] = {
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 2, 0, 0, 0),
        INSN_RAW(BPF_STX | BPF_MEM | BPF_DW, 10, 2, -8, 0),
        INSN_RAW(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL, 0, 1),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 0, 10, -8, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    int fd_stk = load_bpf_prog(BPF_PROG_TYPE_SOCKET_FILTER, h_stk, 6, NULL, 0);

    /* 8d: Use-after-map_delete_elem via duplicate map FD load */
    struct bpf_insn h_del[] = {
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 2, 0, 0, 0),
        INSN_RAW(BPF_STX | BPF_MEM | BPF_W, 10, 2, -4, 0),
        INSN_RAW(BPF_LD | 0x18, 1, BPF_PSEUDO_MAP_FD, 0, mapfd),
        INSN_RAW(0, 0, 0, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 2, 10, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 2, 0, 0, -4),
        INSN_RAW(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_map_lookup_elem),
        INSN_RAW(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 8, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 6, 0, 0, 0),
        INSN_RAW(BPF_LD | 0x18, 1, BPF_PSEUDO_MAP_FD, 0, mapfd),
        INSN_RAW(0, 0, 0, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 2, 10, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 2, 0, 0, -4),
        INSN_RAW(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_map_delete_elem),
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, 0, 6, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    int fd_del = (mapfd >= 0) ? load_bpf_prog(BPF_PROG_TYPE_SOCKET_FILTER, h_del, 18, NULL, 0) : -1;

    /* 8e: Valid SOCKET_FILTER reading skb->data / skb->data_end via BPF_PROG_TEST_RUN + KPROBE EOPNOTSUPP + SO_ATTACH_BPF type check */
    struct bpf_insn good_skb[] = {
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 2, 1, 76, 0),
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 3, 1, 80, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_X, 4, 2, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_ADD | BPF_K, 4, 0, 0, 4),
        INSN_RAW(BPF_JMP | BPF_JGT | BPF_X, 4, 3, 2, 0),
        INSN_RAW(BPF_LDX | BPF_MEM | BPF_B, 0, 2, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    int fd_good = load_bpf_prog(BPF_PROG_TYPE_SOCKET_FILTER, good_skb, 9, NULL, 0);
    int test_run_ok = 0;
    if (fd_good >= 0) {
        uint8_t pkt[16] = { 0xAB, 0xCD, 0xEF, 0x01 };
        union bpf_attr tr;
        memset(&tr, 0, sizeof(tr));
        tr.test.prog_fd = (uint32_t)fd_good;
        tr.test.data_size_in = sizeof(pkt);
        tr.test.data_in = (uint64_t)(uintptr_t)pkt;
        tr.test.repeat = 1;
        int rr = (int)sys_bpf(BPF_PROG_TEST_RUN, &tr, sizeof(tr));
        test_run_ok = (rr == 0 && tr.test.retval == 0xAB);
    }

    struct bpf_insn kp_prog[] = {
        INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 0),
        INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    };
    int fd_kp = load_bpf_prog(BPF_PROG_TYPE_KPROBE, kp_prog, 2, NULL, 0);
    int kp_test_rej = 0, attach_rej = 0;
    if (fd_kp >= 0) {
        uint8_t dummy[16] = {0};
        union bpf_attr tr2;
        memset(&tr2, 0, sizeof(tr2));
        tr2.test.prog_fd = (uint32_t)fd_kp;
        tr2.test.data_size_in = sizeof(dummy);
        tr2.test.data_in = (uint64_t)(uintptr_t)dummy;
        errno = 0;
        long rr2 = sys_bpf(BPF_PROG_TEST_RUN, &tr2, sizeof(tr2));
        kp_test_rej = (rr2 < 0 && errno == EOPNOTSUPP);

        int sfd = socket(AF_INET, SOCK_DGRAM, 0);
        if (sfd >= 0) {
            errno = 0;
            int sr = setsockopt(sfd, SOL_SOCKET, SO_ATTACH_BPF, &fd_kp, sizeof(fd_kp));
            attach_rej = (sr < 0 && errno == EINVAL);
            close(sfd);
        }
        close(fd_kp);
    }
    if (fd_ctx >= 0) close(fd_ctx);
    if (fd_be64 >= 0) close(fd_be64);
    if (fd_stk >= 0) close(fd_stk);
    if (fd_del >= 0) close(fd_del);
    if (fd_good >= 0) close(fd_good);
    if (mapfd >= 0) close(mapfd);

    int bpf_ok = (map_fixture_ok && fd_ctx < 0 && fd_be64 < 0 && fd_stk < 0 && fd_del < 0 && test_run_ok && kp_test_rej && attach_rej);
    snprintf(det, sizeof(det), "map=%d ctx=%d be64=%d stk=%d del=%d good=%d tr=%d kp_tr=%d so_att=%d",
             map_fixture_ok, fd_ctx, fd_be64, fd_stk, fd_del, fd_good, test_run_ok, kp_test_rej, attach_rej);
    report("a3_ebpf_soundness_and_testrun", bpf_ok, det);

    /* 9. The same hostile classes, each pinned to EACCES plus a verifier log
     * reason, and the normalize_scalar signed-range case. 8c and 8d are stricter
     * than Linux: Linux accepts an uninitialised stack read for CAP_PERFMON
     * (allow_uninit_stack) and keeps map-value pointers valid after
     * map_delete_elem under RCU; Levia rejects both by design. */
    {
        char rdet[1024] = "";
        int ok = 1;
        memset(&mattr, 0, sizeof(mattr));
        mattr.map_type = BPF_MAP_TYPE_ARRAY;
        mattr.key_size = 4;
        mattr.value_size = 8;
        mattr.max_entries = 1;
        int mfd2 = (int)sys_bpf(BPF_MAP_CREATE, &mattr, sizeof(mattr));
        if (mfd2 < 0) {
            snprintf(rdet, sizeof(rdet), "map fixture: errno %d", errno);
            ok = 0;
        } else {
            h_be64[2].imm = mfd2;
            h_del[2].imm = mfd2;
            h_del[9].imm = mfd2;
            ok &= bpf_expect_reject("ctx_wr", BPF_PROG_TYPE_CGROUP_SOCKOPT, BPF_CGROUP_SETSOCKOPT, h_ctx, 3, rdet, sizeof(rdet));
            ok &= bpf_expect_reject("be64", BPF_PROG_TYPE_SOCKET_FILTER, 0, h_be64, 15, rdet, sizeof(rdet));
            ok &= bpf_expect_reject("stk", BPF_PROG_TYPE_SOCKET_FILTER, 0, h_stk, 6, rdet, sizeof(rdet));
            ok &= bpf_expect_reject("del", BPF_PROG_TYPE_SOCKET_FILTER, 0, h_del, 18, rdet, sizeof(rdet));
            close(mfd2);
        }
        /* normalize_scalar: r6 = u32 ctx field - 1 may be -1; "r6 s<= 5" must not
         * clamp umax to 5, so the "r6 > 5" branch stays reachable. */
        struct bpf_insn ns_ok[] = {
            INSN_RAW(BPF_LDX | BPF_MEM | BPF_W, 6, 1, 0, 0),
            INSN_RAW(BPF_ALU64 | BPF_SUB | BPF_K, 6, 0, 0, 1),
            INSN_RAW(BPF_JMP | BPF_JSGT | BPF_K, 6, 0, 3, 5),
            INSN_RAW(BPF_JMP | BPF_JGT | BPF_K, 6, 0, 1, 5),
            INSN_RAW(BPF_JMP | BPF_JA, 0, 0, 1, 0),
            INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 1),
            INSN_RAW(BPF_ALU64 | BPF_MOV | BPF_K, 0, 0, 0, 0),
            INSN_RAW(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        };
        struct bpf_insn ns_bad[8];
        memcpy(ns_bad, ns_ok, sizeof(ns_ok));
        ns_bad[5] = INSN_RAW(BPF_LDX | BPF_MEM | BPF_DW, 0, 9, 0, 0);
        errno = 0;
        int fd_ns = load_bpf_prog_at(BPF_PROG_TYPE_CGROUP_DEVICE, BPF_CGROUP_DEVICE, ns_ok, 8);
        size_t n = strlen(rdet);
        snprintf(rdet + n, sizeof(rdet) - n, "ns_ctl=%d(e%d); ", fd_ns >= 0, fd_ns >= 0 ? 0 : errno);
        if (fd_ns >= 0) close(fd_ns); else ok = 0;
        ok &= bpf_expect_reject("ns_signed", BPF_PROG_TYPE_CGROUP_DEVICE, BPF_CGROUP_DEVICE, ns_bad, 8, rdet, sizeof(rdet));
        report("a3_ebpf_rejections_errno_and_log", ok, rdet);
    }

    return g_fails ? 1 : 0;
}
