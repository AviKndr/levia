#!/bin/bash
# Track 7C end-to-end debug & security smoke harness.
# Compiles a static AArch64 musl smoke binary exercising ptrace (SYSCALL/TRACESYSGOOD,
# SINGLESTEP, GETREGSET/SETREGSET NT_PRSTATUS/NT_PRFPREG/NT_ARM_TLS), trapped EL0 MRS
# CPUID emulation, ELF64 ET_CORE core dumps, seccomp SECCOMP_RET_USER_NOTIF, securebits,
# Landlock ABI version, and keyctl, then boots QEMU (-snapshot, </dev/null) unless
# COMPILE_ONLY=1 is set.
#
# Usage:
#   [IMAGE=...] [TIMEOUT=180] [ACCEL=hvf|tcg] tools/debug-smoke.sh
#   COMPILE_ONLY=1 tools/debug-smoke.sh   # compile C payload only (no QEMU)
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
if [ -n "${VM_DIR:-}" ]; then
  VM="$VM_DIR"
elif [ -d "$KTREE/../vm" ]; then
  VM="$KTREE/../vm"
elif [ -d "$KTREE/../../vm" ]; then
  VM="$KTREE/../../vm"
else
  echo "debug-smoke: ERROR: cannot locate vm directory" >&2
  exit 1
fi

CC_MUSL="${CC_MUSL:-$KTREE/avos/tools/aarch64-linux-musl-gcc}"
TIMEOUT_S="${TIMEOUT:-180}"
ACCEL="${ACCEL:-hvf}"
CPU=host
[ "$ACCEL" = "tcg" ] && CPU=max,pauth-impdef=on
OUT="${OUT_DIR:-$(mktemp -d /tmp/avos_debug_smoke.XXXXXX)}"
if [ -z "${OUT_DIR:-}" ]; then
  trap 'rm -rf "$OUT"' EXIT
fi

cat > "$OUT/debug_smoke.c" <<'EOF'
#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/keyctl.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <linux/securebits.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>
#include <asm/ptrace.h>

#ifndef PTRACE_O_TRACESYSGOOD
#define PTRACE_O_TRACESYSGOOD 0x00000001
#endif
#ifndef NT_PRSTATUS
#define NT_PRSTATUS 1
#endif
#ifndef NT_PRFPREG
#define NT_PRFPREG 2
#endif
#ifndef NT_ARM_TLS
#define NT_ARM_TLS 0x401
#endif
#ifndef SECCOMP_GET_NOTIF_SIZES
#define SECCOMP_GET_NOTIF_SIZES 3
#endif
#ifndef SECCOMP_FILTER_FLAG_NEW_LISTENER
#define SECCOMP_FILTER_FLAG_NEW_LISTENER (1UL << 3)
#endif
#ifndef SECCOMP_RET_USER_NOTIF
#define SECCOMP_RET_USER_NOTIF 0x7fc00000U
#endif
#ifndef LANDLOCK_CREATE_RULESET_VERSION
#define LANDLOCK_CREATE_RULESET_VERSION (1U << 0)
#endif

static int fail(const char *msg) {
    fprintf(stderr, "SMOKE_FAIL: %s (errno=%d: %s)\n", msg, errno, strerror(errno));
    return 1;
}

static int test_mrs_emulation(void) {
    uint64_t midr = 0, isar0 = 0, pfr0 = 0, ctr = 0;
    __asm__ volatile("mrs %0, midr_el1" : "=r"(midr));
    __asm__ volatile("mrs %0, id_aa64isar0_el1" : "=r"(isar0));
    __asm__ volatile("mrs %0, id_aa64pfr0_el1" : "=r"(pfr0));
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    if (midr == 0) {
        return fail("midr_el1 read returned 0");
    }
    printf("SMOKE_PASS: mrs_emulation midr=0x%llx isar0=0x%llx pfr0=0x%llx ctr=0x%llx\n",
           (unsigned long long)midr, (unsigned long long)isar0,
           (unsigned long long)pfr0, (unsigned long long)ctr);
    return 0;
}

static int test_ptrace_syscall_and_regset(void) {
    pid_t pid = fork();
    if (pid < 0) return fail("fork for ptrace_syscall");
    if (pid == 0) {
        if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) != 0) _exit(10);
        raise(SIGSTOP);
        (void)syscall(SYS_getpid);
        (void)syscall(SYS_getuid);
        _exit(0);
    }

    int st = 0;
    if (waitpid(pid, &st, 0) != pid || !WIFSTOPPED(st)) {
        return fail("waitpid initial SIGSTOP");
    }
    if (ptrace(PTRACE_SETOPTIONS, pid, NULL, (void *)(uintptr_t)PTRACE_O_TRACESYSGOOD) != 0) {
        return fail("PTRACE_SETOPTIONS TRACESYSGOOD");
    }

    int sysgood_stops = 0;
    int got_regset = 0;
    while (1) {
        if (ptrace(PTRACE_SYSCALL, pid, NULL, NULL) != 0) {
            return fail("PTRACE_SYSCALL");
        }
        if (waitpid(pid, &st, 0) != pid) return fail("waitpid syscall loop");
        if (WIFEXITED(st)) {
            if (WEXITSTATUS(st) != 0) return fail("tracee nonzero exit");
            break;
        }
        if (!WIFSTOPPED(st)) return fail("unexpected tracee state");
        if (WSTOPSIG(st) == (SIGTRAP | 0x80)) {
            sysgood_stops++;
            if (!got_regset) {
                struct user_pt_regs regs;
                struct iovec iov = { .iov_base = &regs, .iov_len = sizeof(regs) };
                if (ptrace(PTRACE_GETREGSET, pid, (void *)(uintptr_t)NT_PRSTATUS, &iov) != 0 ||
                    iov.iov_len < sizeof(regs)) {
                    return fail("PTRACE_GETREGSET NT_PRSTATUS");
                }
                struct user_fpsimd_state fp;
                struct iovec fpiov = { .iov_base = &fp, .iov_len = sizeof(fp) };
                if (ptrace(PTRACE_GETREGSET, pid, (void *)(uintptr_t)NT_PRFPREG, &fpiov) != 0 ||
                    fpiov.iov_len < sizeof(fp)) {
                    return fail("PTRACE_GETREGSET NT_PRFPREG");
                }
                uint64_t tls = 0, saved_tls = 0;
                struct iovec tiov = { .iov_base = &saved_tls, .iov_len = sizeof(saved_tls) };
                if (ptrace(PTRACE_GETREGSET, pid, (void *)(uintptr_t)NT_ARM_TLS, &tiov) != 0 ||
                    tiov.iov_len != sizeof(saved_tls)) {
                    return fail("PTRACE_GETREGSET NT_ARM_TLS");
                }
                uint64_t sentinel = 0x1122334455667788ULL;
                tiov.iov_base = &sentinel;
                tiov.iov_len = sizeof(sentinel);
                if (ptrace(PTRACE_SETREGSET, pid, (void *)(uintptr_t)NT_ARM_TLS, &tiov) != 0) {
                    return fail("PTRACE_SETREGSET NT_ARM_TLS");
                }
                tiov.iov_base = &tls;
                tiov.iov_len = sizeof(tls);
                if (ptrace(PTRACE_GETREGSET, pid, (void *)(uintptr_t)NT_ARM_TLS, &tiov) != 0 ||
                    tls != sentinel) {
                    return fail("NT_ARM_TLS roundtrip mismatch");
                }
                tiov.iov_base = &saved_tls;
                tiov.iov_len = sizeof(saved_tls);
                (void)ptrace(PTRACE_SETREGSET, pid, (void *)(uintptr_t)NT_ARM_TLS, &tiov);
                got_regset = 1;
            }
        }
    }
    if (sysgood_stops < 4 || !got_regset) {
        return fail("insufficient TRACESYSGOOD stops or regset failure");
    }
    printf("SMOKE_PASS: ptrace_syscall_regset stops=%d\n", sysgood_stops);
    return 0;
}

static void step_target_seq(void) {
    __asm__ volatile(
        "mov x10, #1\n"
        "add x10, x10, #2\n"
        "add x10, x10, #3\n"
        "add x10, x10, #4\n"
        :
        :
        : "x10");
}

static int test_ptrace_singlestep(void) {
    pid_t pid = fork();
    if (pid < 0) return fail("fork for singlestep");
    if (pid == 0) {
        if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) != 0) _exit(10);
        raise(SIGSTOP);
        step_target_seq();
        _exit(0);
    }
    int st = 0;
    if (waitpid(pid, &st, 0) != pid || !WIFSTOPPED(st)) return fail("singlestep SIGSTOP");

    int steps = 0;
    uint64_t prev_pc = 0;
    int pc_advances = 0;
    for (int i = 0; i < 64; i++) {
        if (ptrace(PTRACE_SINGLESTEP, pid, NULL, NULL) != 0) return fail("PTRACE_SINGLESTEP");
        if (waitpid(pid, &st, 0) != pid) return fail("waitpid singlestep");
        if (WIFEXITED(st)) break;
        if (!WIFSTOPPED(st) || WSTOPSIG(st) != SIGTRAP) return fail("singlestep did not stop with SIGTRAP");
        steps++;
        struct user_pt_regs regs;
        struct iovec iov = { .iov_base = &regs, .iov_len = sizeof(regs) };
        if (ptrace(PTRACE_GETREGSET, pid, (void *)(uintptr_t)NT_PRSTATUS, &iov) == 0) {
            if (prev_pc != 0 && regs.pc != prev_pc) pc_advances++;
            prev_pc = regs.pc;
        }
        if (steps >= 12) {
            (void)ptrace(PTRACE_CONT, pid, NULL, NULL);
            waitpid(pid, &st, 0);
            break;
        }
    }
    if (steps < 8 || pc_advances < 6) {
        return fail("singlestep PC failed to advance");
    }
    printf("SMOKE_PASS: ptrace_singlestep steps=%d pc_advances=%d\n", steps, pc_advances);
    return 0;
}

static int validate_core_file(const char *path) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    Elf64_Ehdr eh;
    ssize_t n = read(fd, &eh, sizeof(eh));
    if (n != (ssize_t)sizeof(eh)) { close(fd); return -1; }
    if (memcmp(eh.e_ident, ELFMAG, SELFMAG) != 0 ||
        eh.e_ident[EI_CLASS] != ELFCLASS64 ||
        eh.e_type != ET_CORE ||
        eh.e_machine != EM_AARCH64 ||
        eh.e_phnum < 2) {
        close(fd);
        return -1;
    }
    int has_note = 0, has_load = 0;
    if (lseek(fd, (off_t)eh.e_phoff, SEEK_SET) >= 0) {
        for (int i = 0; i < eh.e_phnum; i++) {
            Elf64_Phdr ph;
            if (read(fd, &ph, sizeof(ph)) != (ssize_t)sizeof(ph)) break;
            if (ph.p_type == PT_NOTE) has_note = 1;
            if (ph.p_type == PT_LOAD) has_load = 1;
        }
    }
    close(fd);
    return (has_note && has_load) ? 0 : -1;
}

static int test_elf_coredump(void) {
    if (chdir("/tmp") != 0) return fail("chdir /tmp");
    unlink("/tmp/core");
    pid_t pid = fork();
    if (pid < 0) return fail("fork for coredump");
    if (pid == 0) {
        struct rlimit rl = { .rlim_cur = 8 * 1024 * 1024, .rlim_max = 8 * 1024 * 1024 };
        setrlimit(RLIMIT_CORE, &rl);
        raise(SIGABRT);
        _exit(99);
    }
    int st = 0;
    if (waitpid(pid, &st, 0) != pid) return fail("waitpid coredump");
    if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGABRT) return fail("coredump child signal");

    char pid_core[64];
    snprintf(pid_core, sizeof(pid_core), "/tmp/core.%d", (int)pid);
    if (validate_core_file("/tmp/core") == 0 || validate_core_file(pid_core) == 0) {
        printf("SMOKE_PASS: elf_coredump WCOREDUMP=%d\n", WCOREDUMP(st) ? 1 : 0);
        return 0;
    }
    return fail("missing or invalid ET_CORE file");
}

static int test_seccomp_user_notif(void) {
    struct seccomp_notif_sizes sz = {0};
    if (syscall(SYS_seccomp, SECCOMP_GET_NOTIF_SIZES, 0, &sz) != 0) {
        return fail("SECCOMP_GET_NOTIF_SIZES");
    }
    if (sz.seccomp_notif != sizeof(struct seccomp_notif) ||
        sz.seccomp_notif_resp != sizeof(struct seccomp_notif_resp) ||
        sz.seccomp_data != sizeof(struct seccomp_data)) {
        return fail("seccomp_notif_sizes mismatch");
    }

    int sv[2];
    if (pipe(sv) != 0) return fail("pipe");

    struct sock_filter filter[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_getppid, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_USER_NOTIF | 0x42),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = {
        .len = (unsigned short)(sizeof(filter) / sizeof(filter[0])),
        .filter = filter,
    };

    pid_t child = fork();
    if (child < 0) return fail("fork for user_notif");
    if (child == 0) {
        close(sv[0]);
        if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) _exit(11);
        int lfd = (int)syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER,
                               SECCOMP_FILTER_FLAG_NEW_LISTENER, &prog);
        if (lfd < 0) _exit(12);
        if (write(sv[1], &lfd, sizeof(lfd)) != (ssize_t)sizeof(lfd)) _exit(13);
        close(sv[1]);

        /* Second child inherits listener filter so sibling process can notify it via listener fd,
         * OR read via pidfd/shared fd. Actually parent has no lfd unless pidfd_getfd; wait: fork
         * inside seccomp child shares lfd cleanly while parent waits! */
        pid_t gc = fork();
        if (gc < 0) _exit(14);
        if (gc == 0) {
            close(lfd);
            long got = syscall(SYS_getppid);
            _exit(got == 0x1337 ? 0 : 20);
        }
        struct seccomp_notif req;
        memset(&req, 0, sizeof(req));
        if (ioctl(lfd, SECCOMP_IOCTL_NOTIF_RECV, &req) != 0) _exit(15);
        if (ioctl(lfd, SECCOMP_IOCTL_NOTIF_ID_VALID, &req.id) != 0) _exit(16);
        struct seccomp_notif_resp resp = {
            .id = req.id,
            .val = 0x1337,
            .error = 0,
            .flags = 0,
        };
        if (ioctl(lfd, SECCOMP_IOCTL_NOTIF_SEND, &resp) != 0) _exit(17);
        close(lfd);
        int gst = 0;
        if (waitpid(gc, &gst, 0) != gc || !WIFEXITED(gst) || WEXITSTATUS(gst) != 0) _exit(18);
        _exit(0);
    }
    close(sv[1]);
    int unused = -1;
    (void)read(sv[0], &unused, sizeof(unused));
    close(sv[0]);
    int cst = 0;
    if (waitpid(child, &cst, 0) != child || !WIFEXITED(cst) || WEXITSTATUS(cst) != 0) {
        return fail("seccomp user_notif supervisor/tracee failed");
    }
    printf("SMOKE_PASS: seccomp_user_notif sizes=(%u,%u,%u)\n",
           sz.seccomp_notif, sz.seccomp_notif_resp, sz.seccomp_data);
    return 0;
}

static int test_security_basics(void) {
    int sb = prctl(PR_GET_SECUREBITS);
    if (sb < 0) return fail("PR_GET_SECUREBITS");
    int ll_abi = (int)syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    if (ll_abi < 4) return fail("landlock ABI version < 4");
    long key = syscall(SYS_add_key, "user", "debug_smoke_k", "val", 3, KEY_SPEC_PROCESS_KEYRING);
    if (key < 0) return fail("SYS_add_key");
    char buf[16];
    long rlen = syscall(SYS_keyctl, KEYCTL_READ, key, buf, sizeof(buf));
    if (rlen != 3 || memcmp(buf, "val", 3) != 0) return fail("SYS_keyctl KEYCTL_READ");
    printf("SMOKE_PASS: security_basics securebits=0x%x landlock_abi=%d key=%ld\n",
           sb, ll_abi, key);
    return 0;
}

int main(void) {
    if (test_mrs_emulation() != 0) return 1;
    if (test_ptrace_syscall_and_regset() != 0) return 1;
    if (test_ptrace_singlestep() != 0) return 1;
    if (test_elf_coredump() != 0) return 1;
    if (test_seccomp_user_notif() != 0) return 1;
    if (test_security_basics() != 0) return 1;
    printf("DEBUG_SMOKE_ALL_PASS\n");
    return 0;
}
EOF

WORK="$OUT/initrd_root"
mkdir -p "$WORK/bin"
if [ -x "$CC_MUSL" ]; then
  "$CC_MUSL" -O2 -Wall -Werror -static -o "$WORK/bin/debug_smoke" "$OUT/debug_smoke.c"
else
  echo "debug-smoke: ERROR: missing static aarch64 musl compiler at $CC_MUSL" >&2
  exit 1
fi

if [ "${COMPILE_ONLY:-0}" = "1" ]; then
  echo "DEBUG_SMOKE_COMPILE_ONLY_OK binary=$WORK/bin/debug_smoke"
  exit 0
fi

BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
IMG="${1:-${IMAGE:-$BB/levia_kernel/image/Image}}"
if [ ! -f "$IMG" ]; then
  echo "debug-smoke: ERROR: kernel Image not found at $IMG" >&2
  exit 1
fi

(cd "$WORK" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)
"$CC_MUSL" -O2 -Wall -Werror -static -o "$WORK/bin/debug_smoke" "$OUT/debug_smoke.c"

cat > "$WORK/debug_smoke.sh" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null || true
mount -t proc proc /proc
mount -t sysfs sysfs /sys 2>/dev/null || true
mount -t devtmpfs devtmpfs /dev 2>/dev/null || true
mount -t tmpfs tmpfs /tmp 2>/dev/null || true

echo "=== cpuinfo ==="
grep -iE "processor|Features|CPU" /proc/cpuinfo || true
echo "=== vulnerabilities ==="
if [ -d /sys/devices/system/cpu/vulnerabilities ]; then
  grep -H . /sys/devices/system/cpu/vulnerabilities/* || true
fi
echo "=== panic_on_oops ==="
cat /proc/sys/kernel/panic_on_oops 2>/dev/null || true

/bin/debug_smoke

if command -v strace >/dev/null 2>&1; then
  strace -e trace=getpid,exit_group /bin/true >/dev/null 2>&1 && echo "SMOKE_INFO: optional_strace=ok" || true
else
  echo "SMOKE_INFO: optional_strace=absent"
fi
if command -v gdb >/dev/null 2>&1; then
  echo "SMOKE_INFO: optional_gdb=present"
else
  echo "SMOKE_INFO: optional_gdb=absent"
fi

sync
poweroff -f
EOF
chmod +x "$WORK/debug_smoke.sh"
(cd "$WORK" && find . | cpio -o -H newc --quiet | gzip -9) > "$OUT/debug_smoke.cpio.gz"

if pgrep -a qemu >/dev/null 2>&1; then
  echo "debug-smoke: ERROR: stray qemu process running" >&2
  pgrep -a qemu >&2
  exit 1
fi

LOGF="$OUT/debug_smoke.log"
rc=0
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M "virt,accel=$ACCEL" -cpu "$CPU" -smp 4 -m 2048 \
  -kernel "$IMG" -initrd "$OUT/debug_smoke.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/debug_smoke.sh panic=-1 loglevel=7" \
  -drive "file=$VM/disk.ext4,format=raw,if=none,id=d0" -device virtio-blk-pci,drive=d0 \
  -nographic -no-reboot -snapshot </dev/null > "$LOGF" 2>&1 || rc=$?

echo "QEMU_EXIT=$rc (log=$LOGF)"
if [ "$rc" -ne 0 ]; then
  echo "FAIL - debug-smoke QEMU_EXIT=$rc" >&2
  tail -n 40 "$LOGF" >&2
  exit 1
fi
if grep -a -qE "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel" "$LOGF"; then
  echo "FAIL - panic/oops during debug-smoke" >&2
  grep -a -n -E "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel" "$LOGF" >&2
  exit 1
fi
for tag in \
  "SMOKE_PASS: mrs_emulation" \
  "SMOKE_PASS: ptrace_syscall_regset" \
  "SMOKE_PASS: ptrace_singlestep" \
  "SMOKE_PASS: elf_coredump" \
  "SMOKE_PASS: seccomp_user_notif" \
  "SMOKE_PASS: security_basics" \
  "DEBUG_SMOKE_ALL_PASS"
do
  grep -a -q "$tag" "$LOGF" || {
    echo "FAIL - missing expected marker: $tag" >&2
    tail -n 50 "$LOGF" >&2
    exit 1
  }
done
grep -a "SMOKE_" "$LOGF"
echo "DEBUG_SMOKE_CLEAN"
