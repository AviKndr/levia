#!/usr/bin/env bash
# Multi-minute automated endurance soak suite + Linux 7.3/7.4 live UAPI verifier.
# Domains:
#   1. verify7374 + mm   (mmap/mprotect/mremap/CoW/THP/tmpfs/RWF_DONTCACHE under -m 512)
#   2. ext4              (buffered_iomap + JBD2 wraparound + host e2fsck -fn check)
#   3. smp               (4-vCPU fork/clone/futex/pipe/epoll/SCM_RIGHTS/signal storm)
#   4. net               (TCPv4/v6 short-lived connection churn + UDPv4/v6 burst)
# Usage: soak-endurance.sh [--secs N] [--domains "mm ext4 smp net"] [--image PATH]
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM="${VM_DIR:-$KTREE/../vm}"
BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
IMG="${IMAGE:-$BB/levia_kernel/image/Image}"
CC_MUSL="$KTREE/avos/tools/aarch64-linux-musl-gcc"
SECS=90
DOMAINS="mm ext4 smp net"
MKE2FS="$(command -v mke2fs || echo /opt/homebrew/opt/e2fsprogs/sbin/mke2fs)"
E2FSCK="$(command -v e2fsck || echo /opt/homebrew/opt/e2fsprogs/sbin/e2fsck)"

while [[ $# -gt 0 ]]; do
    case "$1" in
        --secs) SECS="$2"; shift 2 ;;
        --domains) DOMAINS="$2"; shift 2 ;;
        --image) IMG="$2"; shift 2 ;;
        -h|--help)
            echo "usage: $0 [--secs N] [--domains \"mm ext4 smp net\"] [--image PATH]"
            exit 0 ;;
        *) echo "unknown arg: $1" >&2; exit 2 ;;
    esac
done

[[ -f "$IMG" ]] || { echo "missing kernel image: $IMG" >&2; exit 1; }
[[ -x "$CC_MUSL" ]] || { echo "missing musl cross compiler: $CC_MUSL" >&2; exit 1; }
[[ -x "$MKE2FS" && -x "$E2FSCK" ]] || { echo "missing e2fsprogs (mke2fs/e2fsck)" >&2; exit 1; }

if pgrep -ax qemu-system-aarch64 >/dev/null 2>&1; then
    echo "FAIL: stray qemu-system-aarch64 process active" >&2
    exit 1
fi

OUT="$(mktemp -d /tmp/avos_soak.XXXXXX)"
trap 'rm -rf "$OUT"' EXIT

WORK="$OUT/initrd_root"
mkdir -p "$WORK"
(cd "$WORK" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)

"$CC_MUSL" -O2 -static -pthread -o "$WORK/bin/soak_workload" "$HERE/soak_workload.c"

# Create a fresh 64 MiB ext4 image (small 4 MiB journal so 90s forces multiple full journal wraps!)
EXT4_IMG="$OUT/soak_ext4.img"
truncate -s 64M "$EXT4_IMG"
"$MKE2FS" -q -t ext4 -b 4096 -J size=4 -F "$EXT4_IMG"

run_domain() {
    local dom="$1"
    local mode_script="$WORK/soak_init.sh"
    local logf="$OUT/soak_${dom}.log"
    local timeout_s=$((SECS + 90))
    local extra_args=()

    if [[ "$dom" == "ext4" ]]; then
        extra_args=(-drive "file=$EXT4_IMG,format=raw,if=none,id=d0" -device virtio-blk-pci,drive=d0)
        cat > "$mode_script" <<EOF
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev
mount -t tmpfs tmpfs /tmp
mkdir -p /mnt
# Verify Linux 7.4 rejects buffered_iomap + data=journal
if mount -t ext4 -o buffered_iomap,data=journal /dev/vda /mnt 2>/dev/null; then
    echo "SOAK_ERR domain=ext4 buffered_iomap_data_journal_should_fail"
    umount /mnt
    poweroff -f
fi
echo "V7374_PASS ext4_buffered_iomap_rejects_data_journal"
mount -t ext4 -o buffered_iomap,data=ordered /dev/vda /mnt || { echo "SOAK_ERR domain=ext4 mount_failed"; poweroff -f; }
echo "V7374_PASS ext4_buffered_iomap_mount"
/bin/soak_workload ext4 $SECS || echo "SOAK_ERR domain=ext4 workload_rc=\$?"
sync
umount /mnt || echo "SOAK_ERR domain=ext4 umount_failed"
sync
poweroff -f
EOF
    elif [[ "$dom" == "mm" ]]; then
        cat > "$mode_script" <<EOF
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev
mount -t tmpfs tmpfs /tmp
/bin/soak_workload verify7374 || echo "SOAK_ERR domain=verify7374 failed"
/bin/soak_workload mm $SECS || echo "SOAK_ERR domain=mm workload_rc=\$?"
sync
poweroff -f
EOF
    elif [[ "$dom" == "net" ]]; then
        cat > "$mode_script" <<EOF
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev
mount -t tmpfs tmpfs /tmp
ip link set lo up 2>/dev/null || ifconfig lo 127.0.0.1 up 2>/dev/null || true
/bin/soak_workload net $SECS || echo "SOAK_ERR domain=net workload_rc=\$?"
sync
poweroff -f
EOF
    else
        cat > "$mode_script" <<EOF
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null
mount -t proc proc /proc
mount -t sysfs sysfs /sys
mount -t devtmpfs devtmpfs /dev
mount -t tmpfs tmpfs /tmp
/bin/soak_workload $dom $SECS || echo "SOAK_ERR domain=$dom workload_rc=\$?"
sync
poweroff -f
EOF
    fi
    chmod +x "$mode_script"
    (cd "$WORK" && find . | cpio -o -H newc --quiet | gzip -9) > "$OUT/soak_${dom}.cpio.gz"

    echo "=== SOAK domain=$dom secs=$SECS (-smp 4 -m 512) ==="
    local rc=0
    timeout "$timeout_s" qemu-system-aarch64 \
        -M virt,accel=hvf -cpu host -smp 4 -m 512 \
        -kernel "$IMG" -initrd "$OUT/soak_${dom}.cpio.gz" \
        -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/soak_init.sh panic=-1 loglevel=4" \
        ${extra_args[@]+"${extra_args[@]}"} \
        -nographic -no-reboot </dev/null > "$logf" 2>&1 || rc=$?

    if [[ "$rc" -ne 0 ]]; then
        echo "FAIL: soak domain=$dom QEMU_EXIT=$rc" >&2
        tail -n 40 "$logf" >&2
        return 1
    fi
    if grep -a -qE "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel|SOAK_ERR|V7374_FAIL" "$logf"; then
        echo "FAIL: soak domain=$dom hit kernel error or soak assertion:" >&2
        grep -a -n -E "avos-rust: PANIC|Kernel panic|Oops:|Internal error:|Unable to handle kernel|SOAK_ERR|V7374_FAIL" "$logf" >&2
        tail -n 30 "$logf" >&2
        return 1
    fi
    grep -a -E "^(V7374_PASS|VERIFY7374_CLEAN|SOAK_START|SOAK_SAMPLE|SOAK_DONE|NET_ERR|NET_SLOW)" "$logf" || true

    # Analyze memory leak (start->done), steady-state memory slope, throughput drift, and latency drift in Python.
    python3 - "$dom" "$logf" <<'PY' || return 1
import re, sys, statistics
dom, logf = sys.argv[1], sys.argv[2]
samples = []
start_free = None
done_free = None
total_kb = None
with open(logf, errors="replace") as f:
    for ln in f:
        ln = ln.strip()
        if ln.startswith("SOAK_START "):
            m = re.search(r"mem_total_kb=(\d+)", ln)
            if m: total_kb = int(m.group(1))
            mf = re.search(r"mem_free_kb=(\d+)", ln)
            if mf: start_free = int(mf.group(1))
        elif ln.startswith("SOAK_SAMPLE "):
            t = int(re.search(r"t=(\d+)", ln).group(1))
            mf = int(re.search(r"mem_free_kb=(\d+)", ln).group(1))
            pns = int(re.search(r"probe_ns=(\d+)", ln).group(1))
            om = re.search(r"(?:ops|tcp_conns)=(\d+)", ln)
            ops = int(om.group(1)) if om else 0
            samples.append((t, mf, pns, ops))
        elif ln.startswith("SOAK_DONE "):
            m = re.search(r"mem_free_kb=(\d+)", ln)
            if m: done_free = int(m.group(1))

if done_free is None or start_free is None or not samples:
    print(f"FAIL [{dom}]: missing SOAK_START / SOAK_DONE / SOAK_SAMPLE lines", file=sys.stderr)
    sys.exit(1)

# 1. End-to-end settled memory leak: start_free (idle before soak) vs done_free (idle after cleanup).
leak_kb = max(0, start_free - done_free)
leak_pct = (100.0 * leak_kb / total_kb) if total_kb else 0.0

# 2. Steady-state live memory slope: samples[1] (after initial warmup) vs samples[-1].
slope_drop_kb = 0
if len(samples) >= 3:
    slope_drop_kb = max(0, samples[1][1] - samples[-1][1])
slope_drop_pct = (100.0 * slope_drop_kb / total_kb) if total_kb else 0.0

# 3. Interval throughput drift (ops/s early vs late).
rates = []
prev_t, prev_ops = 0, 0
for (t, mf, pns, ops) in samples:
    dt = t - prev_t
    if dt > 0:
        rates.append((ops - prev_ops) / dt)
    prev_t, prev_ops = t, ops
k = max(1, len(samples) // 3)
early_p = statistics.median(s[2] for s in samples[:k])
late_p = statistics.median(s[2] for s in samples[-k:])
drift_pct = (100.0 * (late_p - early_p) / max(early_p, 1000))
early_r = statistics.median(rates[:k]) if rates else 0.0
late_r = statistics.median(rates[-k:]) if rates else 0.0
tput_pct = (100.0 * (late_r - early_r) / early_r) if early_r > 0 else 0.0

print(
    f"SOAK_AUDIT [{dom}]: samples={len(samples)} "
    f"leak={leak_kb}KB ({leak_pct:.2f}%) slope_drop={slope_drop_kb}KB ({slope_drop_pct:.2f}%) "
    f"tput={early_r:.0f}->{late_r:.0f}/s ({tput_pct:+.1f}%) "
    f"probe={early_p}->{late_p}ns ({drift_pct:+.1f}%)"
)
if leak_pct > 2.0:
    print(f"FAIL [{dom}]: end-to-end memory leak {leak_kb}KB ({leak_pct:.2f}%) exceeds 2.0% threshold!", file=sys.stderr)
    sys.exit(1)
if slope_drop_pct > 3.5:
    print(f"FAIL [{dom}]: steady-state memory drop {slope_drop_kb}KB ({slope_drop_pct:.2f}%) exceeds 3.5% threshold!", file=sys.stderr)
    sys.exit(1)
if len(rates) >= 4 and early_r > 0 and late_r < early_r * 0.85:
    print(f"FAIL [{dom}]: sustained throughput degraded {early_r:.0f} -> {late_r:.0f} ops/s ({tput_pct:+.1f}%)!", file=sys.stderr)
    sys.exit(1)
if len(samples) >= 4 and late_p > early_p * 1.50 and (late_p - early_p) > 50000:
    print(f"FAIL [{dom}]: latency drift {early_p}ns -> {late_p}ns ({drift_pct:+.1f}%) exceeds threshold!", file=sys.stderr)
    sys.exit(1)
PY

    if [[ "$dom" == "ext4" ]]; then
        echo "Running offline e2fsck -fn on $EXT4_IMG..."
        if ! "$E2FSCK" -fn "$EXT4_IMG"; then
            echo "FAIL: e2fsck -fn detected corruption/leaks after ext4 soak!" >&2
            return 1
        fi
        echo "E2FSCK_CLEAN: 0 errors, 0 leaks after ext4 soak"
    fi
}

ANY_FAIL=0
for d in $DOMAINS; do
    if ! run_domain "$d"; then
        ANY_FAIL=1
    fi
done

if [[ "$ANY_FAIL" -ne 0 ]]; then
    echo "SOAK_ENDURANCE_FAILED domains=[$DOMAINS] secs_per_domain=$SECS" >&2
    exit 1
fi
echo "SOAK_ENDURANCE_ALL_CLEAN domains=[$DOMAINS] secs_per_domain=$SECS"
