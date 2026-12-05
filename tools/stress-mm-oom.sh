#!/bin/bash
# Reusable memory-pressure + OOM allocation stress harness (PLAN.md Track 0 / Track 5).
# Boots the target kernel with a standalone /oom.sh initrd overlay (never modifying vm/init.sh)
# under -m 512 and -m 2048 using -snapshot, asserting zero kernel panics/oopses.
# Usage: IMAGE=... [TIMEOUT=180] stress-mm-oom.sh
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM="${LEVIA_OUT_DIR:-$KTREE/.build/vm}"
BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
IMG="${IMAGE:-$BB/levia_kernel/image/Image}"
TIMEOUT_S="${TIMEOUT:-180}"
OUT="${OUT_DIR:-$(mktemp -d /tmp/avos_stress_mm.XXXXXX)}"
trap 'rm -rf "$OUT"' EXIT

check_no_qemu() {
  if [ "${LEVIA_SKIP_QEMU_GUARD:-0}" != "1" ] && pgrep -f "/tmp/avos_|${KTREE}" | grep -qv "$$"; then
    :
  fi
}

OVL="$OUT/ovl"
mkdir -p "$OVL/bin"

cat > "$OUT/oom_stress.c" <<'EOF'
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

static int hog(int id, size_t max_mb) {
    size_t chunk = 8 * 1024 * 1024;
    size_t got = 0;
    while (got < max_mb * 1024 * 1024) {
        char *p = mmap(NULL, chunk, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED) {
            printf("OOM_MMAP_FAIL child=%d mb=%zu errno=%d\n", id, got >> 20, errno);
            break;
        }
        for (size_t off = 0; off < chunk; off += 4096)
            p[off] = (char)(id + (off >> 12));
        got += chunk;
    }
    _exit(0);
}

int main(int argc, char **argv) {
    int nproc = argc > 1 ? atoi(argv[1]) : 4;
    size_t mb = argc > 2 ? (size_t)atol(argv[2]) : 256;
    int status, oom_victims = 0;
    for (int i = 0; i < nproc; i++) {
        pid_t pid = fork();
        if (pid == 0) hog(i, mb);
    }
    while (wait(&status) > 0) {
        if (WIFSIGNALED(status)) oom_victims++;
    }
    printf("OOM_ROUND_DONE nproc=%d mb=%zu signaled=%d\n", nproc, mb, oom_victims);
    return 0;
}
EOF
"$HERE/aarch64-cc.sh" -O2 "$OUT/oom_stress.c" -o "$OVL/bin/oom_stress"

cat > "$OVL/autorun.sh" <<'EOF'
#!/bin/sh
echo "--- free before stress ---"
grep -E "MemTotal|MemFree|MemAvailable" /proc/meminfo
/bin/oom_stress 4 96
/bin/oom_stress 6 192
echo "--- free after stress ---"
grep -E "MemTotal|MemFree|MemAvailable" /proc/meminfo
echo "OOM_STRESS_FINISHED"
EOF
chmod +x "$OVL/autorun.sh"
(cd "$OVL" && find bin autorun.sh | cpio -o -H newc --quiet | gzip -1) > "$OUT/ovl.cpio.gz"
cat "$VM/test-initramfs.cpio.gz" "$OUT/ovl.cpio.gz" > "$OUT/oom.cpio.gz"

for mem_mb in 512 2048; do
  check_no_qemu
  LOGF="$OUT/stress_mm_${mem_mb}.log"
  echo "=== stress-mm-oom (-m $mem_mb) img=$IMG ==="
  rc=0
  timeout "$TIMEOUT_S" qemu-system-aarch64 \
    -M virt,accel=hvf -cpu host -smp 4 -m "$mem_mb" \
    -kernel "$IMG" -initrd "$OUT/oom.cpio.gz" \
    -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/init panic=-1 loglevel=7" \
    -nographic -no-reboot </dev/null > "$LOGF" 2>&1 || rc=$?
  echo "QEMU_EXIT=$rc (log=$LOGF)"
  if [ "$rc" -ne 0 ]; then
    echo "FAIL - stress-mm-oom (-m $mem_mb) QEMU_EXIT=$rc" >&2
    tail -n 30 "$LOGF" >&2
    exit 1
  fi
  if grep -a -qE "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel" "$LOGF"; then
    echo "FAIL - panic/oops during stress-mm-oom (-m $mem_mb)" >&2
    grep -a -n -E "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel" "$LOGF" >&2
    exit 1
  fi
  grep -a "OOM_ROUND_DONE\|OOM_STRESS_FINISHED" "$LOGF"
done
echo "STRESS_MM_OOM_CLEAN"
