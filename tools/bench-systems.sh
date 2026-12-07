#!/usr/bin/env bash
# Compare Lane C vs Lane B across untested subsystems, 4-core SMP, ext4/virtio-blk,
# execve, io_uring, IPv6, /proc, container mode (seccomp/memcg/inotify), and macro workflows.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM_DIR="${LEVIA_OUT_DIR:-$KTREE/.build/vm}"

RUNS=3
C_IMAGE="$VM_DIR/stock-linux-7.3-arm64.Image"
[[ -f "$C_IMAGE" ]] || C_IMAGE="$VM_DIR/stock-linux-6.18-arm64.Image"
RUST_IMAGE="$KTREE/bazel-bin/levia_kernel/image/Image"
JSON_OUT=""

while [[ $# -gt 0 ]]; do
    case "$1" in
        --runs)
            RUNS="$2"
            shift 2
            ;;
        --c-image)
            C_IMAGE="$2"
            shift 2
            ;;
        --rust-image)
            RUST_IMAGE="$2"
            shift 2
            ;;
        --json)
            JSON_OUT="$2"
            shift 2
            ;;
        -h|--help)
            echo "usage: $0 [--runs N] [--c-image PATH] [--rust-image PATH] [--json PATH]"
            exit 0
            ;;
        *)
            echo "unknown arg: $1" >&2
            exit 2
            ;;
    esac
done

[[ -f "$C_IMAGE" ]] || { echo "missing C image: $C_IMAGE" >&2; exit 1; }
[[ -f "$RUST_IMAGE" ]] || { echo "missing Rust image: $RUST_IMAGE" >&2; exit 1; }
[[ -f "$VM_DIR/test-initramfs.cpio.gz" ]] || { echo "missing $VM_DIR/test-initramfs.cpio.gz (run tools/prepare-vm-assets.sh)" >&2; exit 1; }

if pgrep -ax qemu-system-aarch64 >/dev/null 2>&1; then
    echo "refusing to run: existing qemu-system-aarch64 process active" >&2
    exit 1
fi

MKE2FS=""
for cand in mke2fs /opt/homebrew/bin/mke2fs /opt/homebrew/opt/e2fsprogs/sbin/mke2fs /sbin/mke2fs /usr/sbin/mke2fs; do
    if command -v "$cand" >/dev/null 2>&1; then
        MKE2FS="$(command -v "$cand")"
        break
    elif [[ -x "$cand" ]]; then
        MKE2FS="$cand"
        break
    fi
done
[[ -n "$MKE2FS" ]] || { echo "missing mke2fs" >&2; exit 1; }

WORK="$(mktemp -d "${TMPDIR:-/tmp}/avos_bench_systems.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

mkdir -p "$WORK/ovl/bin"
"$HERE/aarch64-cc.sh" -O2 -pthread "$HERE/bench_systems.c" -o "$WORK/ovl/bin/bench_bin"

cat >"$WORK/noop.c" <<'EOF'
int main(void) { return 0; }
EOF
"$HERE/aarch64-cc.sh" -O2 "$WORK/noop.c" -o "$WORK/ovl/bin/noop"

cat >"$WORK/ovl/autorun.sh" <<'EOF'
#!/bin/sh
/bin/bench_bin
EOF
chmod 0755 "$WORK/ovl/autorun.sh"
(cd "$WORK/ovl" && find bin autorun.sh | cpio -o -H newc --quiet | gzip -1) >"$WORK/ovl.cpio.gz"
cat "$VM_DIR/test-initramfs.cpio.gz" "$WORK/ovl.cpio.gz" >"$WORK/bench-initrd.gz"

# Fresh 64 MiB ext4 base disk image (copied cleanly before every VM run)
truncate -s 64M "$WORK/base.ext4" 2>/dev/null || dd if=/dev/zero of="$WORK/base.ext4" bs=1M count=64 2>/dev/null
"$MKE2FS" -t ext4 -F -q -b 4096 "$WORK/base.ext4" >/dev/null 2>&1

ACCEL="${ACCEL:-hvf}"
CPU="${CPU:-host}"
if [[ "$ACCEL" = "tcg" ]]; then
    CPU="${TCG_CPU:-max,pauth-impdef=on}"
fi
SMP="${SMP:-4}"
MEM="${MEM:-1024}"
TIMEOUT_S="${TIMEOUT:-180}"

run_one() {
    local kind="$1"
    local img="$2"
    local idx="$3"
    local log="$WORK/${kind}_${idx}.log"
    local rc=0
    cp "$WORK/base.ext4" "$WORK/run.ext4"
    timeout "$TIMEOUT_S" qemu-system-aarch64 \
        -M "virt,accel=$ACCEL" -cpu "$CPU" -smp "$SMP" -m "$MEM" \
        -kernel "$img" -initrd "$WORK/bench-initrd.gz" \
        -drive "file=$WORK/run.ext4,format=raw,if=none,id=d0" \
        -device virtio-blk-pci,drive=d0 \
        -append "console=ttyAMA0 rdinit=/init panic=-1 quiet" \
        -nographic -no-reboot </dev/null >"$log" 2>&1 || rc=$?
    if [[ $rc -ne 0 ]] || ! grep -q '^BENCH_DONE' "$log" || grep -q '^BENCH_ERR' "$log"; then
        echo "FAILED run ${kind}#${idx} (rc=$rc):" >&2
        cat "$log" >&2
        exit 1
    fi
    if [[ "$kind" = "rust" ]] && grep -qE "BUG:|WARNING:|lockdep" "$log"; then
        echo "WARNING/BUG detected in rust#${idx}:" >&2
        grep -E "BUG:|WARNING:|lockdep" "$log" | head -n 10 >&2
    fi
}

for r in $(seq 1 "$RUNS"); do
    echo "Running systems benchmark pair $r/$RUNS (SMP=$SMP)..."
    run_one "c" "$C_IMAGE" "$r"
    run_one "rust" "$RUST_IMAGE" "$r"
done

python3 - "$WORK" "$RUNS" "$JSON_OUT" <<'PY'
import json
import os
import statistics
import sys

work = sys.argv[1]
runs = int(sys.argv[2])
json_out = sys.argv[3]

results = {"c": {}, "rust": {}}
skips = {"c": {}, "rust": {}}
order = []

for kind in ("c", "rust"):
    for r in range(1, runs + 1):
        path = os.path.join(work, f"{kind}_{r}.log")
        with open(path) as f:
            for ln in f:
                ln = ln.strip()
                if ln.startswith("BENCH "):
                    parts = ln.split()
                    if len(parts) != 5:
                        continue
                    _, name, iters, total_ns, ns_per_op = parts
                    if name not in order:
                        order.append(name)
                    results[kind].setdefault(name, []).append(float(ns_per_op))
                elif ln.startswith("BENCH_SKIP "):
                    parts = ln.split(None, 2)
                    if len(parts) >= 2:
                        name = parts[1]
                        reason = parts[2] if len(parts) > 2 else "skip"
                        if name not in order:
                            order.append(name)
                        skips[kind][name] = reason

print("")
print(f"{'Workload':<26} {'C med (ns/op)':>15} {'Rust med (ns/op)':>17} {'Rust/C':>10}")
print("-" * 72)

summary = {"runs": runs, "workloads": {}}
for name in order:
    c_vals = results["c"].get(name, [])
    r_vals = results["rust"].get(name, [])
    if len(c_vals) != runs or len(r_vals) != runs:
        cs = skips["c"].get(name, f"n={len(c_vals)}")
        rs = skips["rust"].get(name, f"n={len(r_vals)}")
        print(f"{name:<26} {'SKIP(' + cs + ')':>15} {'SKIP(' + rs + ')':>17} {'N/A':>10}")
        summary["workloads"][name] = {"skipped": True, "c": cs, "rust": rs}
        continue
    c_med = statistics.median(c_vals)
    r_med = statistics.median(r_vals)
    ratio = r_med / c_med if c_med > 0 else float("nan")
    flag = "  <-- SLOWER" if ratio > 1.05 else ""
    print(f"{name:<26} {c_med:>15.1f} {r_med:>17.1f} {ratio:>9.2f}x{flag}")
    summary["workloads"][name] = {
        "c_ns_per_op": c_vals,
        "rust_ns_per_op": r_vals,
        "c_median": round(c_med, 2),
        "rust_median": round(r_med, 2),
        "rust_over_c": round(ratio, 4),
    }

if json_out:
    with open(json_out, "w") as f:
        json.dump(summary, f, indent=2)
PY
