#!/usr/bin/env bash
# Sustained multi-window throughput & p50/p95/p99 tail-latency comparison:
# Lane C (Linux 7.2.3) vs Lane B (Rust kernel) under identical -smp 4 -m 1024.
# Default: 20s per workload x 5 workloads = 100s continuous sustained load per kernel.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM_DIR="$(cd "$KTREE/../vm" && pwd)"

SECS=20
C_IMAGE="$KTREE/bazel-bin/arch/arm64/boot/Image"
RUST_IMAGE="$KTREE/bazel-bin/levia_kernel/image/Image"
JSON_OUT=""

while [[ $# -gt 0 ]]; do
    case "$1" in
        --secs)
            SECS="$2"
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
            echo "usage: $0 [--secs N] [--c-image PATH] [--rust-image PATH] [--json PATH]"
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
[[ -x "$KTREE/avos/tools/aarch64-linux-musl-gcc" ]] || { echo "missing musl cross compiler" >&2; exit 1; }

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

source "$VM_DIR/paths.sh"
if [[ ! -x "${GEN_INIT_CPIO:-}" ]]; then
    (cd "$KTREE" && bazel build --platforms=@platforms//host //usr:gen_init_cpio)
fi

WORK="$(mktemp -d "${TMPDIR:-/tmp}/avos_bench_sust.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

"$KTREE/avos/tools/aarch64-linux-musl-gcc" -O2 -static -pthread \
    "$HERE/bench_sustained.c" -o "$WORK/init"

cat >"$WORK/initrd.spec" <<EOF
dir /bin 0755 0 0
dir /dev 0755 0 0
nod /dev/console 0600 0 0 c 5 1
nod /dev/null 0666 0 0 c 1 3
dir /mnt 0755 0 0
dir /mnt/ext4 0755 0 0
dir /proc 0755 0 0
dir /sys 0755 0 0
dir /tmp 1777 0 0
file /init $WORK/init 0755 0 0
EOF

"$GEN_INIT_CPIO" "$WORK/initrd.spec" | gzip -9 >"$WORK/sust-initrd.gz"

truncate -s 64M "$WORK/base.ext4" 2>/dev/null || dd if=/dev/zero of="$WORK/base.ext4" bs=1M count=64 2>/dev/null
"$MKE2FS" -t ext4 -F -q -b 4096 "$WORK/base.ext4" >/dev/null 2>&1

SMP="${SMP:-4}"
MEM="${MEM:-1024}"
TIMEOUT_S=$((SECS * 6 + 90))

run_one() {
    local kind="$1"
    local img="$2"
    local log="$WORK/${kind}.log"
    local rc=0
    cp "$WORK/base.ext4" "$WORK/run.ext4"
    echo "Running sustained benchmark on ${kind} (${SECS}s x 5 workloads = $((SECS * 5))s, -smp $SMP -m $MEM)..."
    timeout "$TIMEOUT_S" qemu-system-aarch64 \
        -M virt,accel=hvf -cpu host -smp "$SMP" -m "$MEM" \
        -kernel "$img" -initrd "$WORK/sust-initrd.gz" \
        -drive "file=$WORK/run.ext4,format=raw,if=none,id=d0" \
        -device virtio-blk-pci,drive=d0 \
        -append "console=ttyAMA0 rdinit=/init panic=-1 quiet sust_secs=$SECS" \
        -nographic -no-reboot </dev/null >"$log" 2>&1 || rc=$?
    if [[ $rc -ne 0 ]] || ! grep -q '^SUST_DONE' "$log" || grep -q '^SUST_ERR' "$log"; then
        echo "FAILED sustained run ${kind} (rc=$rc):" >&2
        tail -n 40 "$log" >&2
        exit 1
    fi
    if [[ "$kind" = "rust" ]] && grep -qE "avos-rust: PANIC|Kernel panic|Oops:|BUG:|WARNING:|lockdep" "$log"; then
        echo "KERNEL ERROR detected in rust sustained run:" >&2
        grep -E "avos-rust: PANIC|Kernel panic|Oops:|BUG:|WARNING:|lockdep" "$log" | head -n 10 >&2
        exit 1
    fi
}

run_one "c" "$C_IMAGE"
run_one "rust" "$RUST_IMAGE"

python3 - "$WORK" "$SECS" "$JSON_OUT" <<'PY'
import json, os, re, sys

work, secs, json_out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
data = {"c": {}, "rust": {}}
order = []

for kind in ("c", "rust"):
    with open(os.path.join(work, f"{kind}.log"), errors="replace") as f:
        for ln in f:
            ln = ln.strip()
            if not ln.startswith("SUST "):
                continue
            toks = ln.split()
            name = toks[1]
            if name not in order:
                order.append(name)
            kv = {}
            for t in toks[2:]:
                k, v = t.split("=", 1)
                kv[k] = float(v)
            data[kind][name] = kv

print("")
print(f"Sustained Benchmark Summary ({secs}s/workload, {secs*len(order)}s continuous load per kernel, -smp 4 -m 1024)")
print(f"{'Workload':<24} {'C ops/s':>10} {'R ops/s':>10} {'Tput R/C':>9} | {'C p50(us)':>9} {'R p50(us)':>9} | {'C p99(us)':>10} {'R p99(us)':>10} {'p99 R/C':>8} | {'R drift':>8}")
print("-" * 124)

summary = {"secs_per_workload": secs, "workloads": {}}
for name in order:
    c = data["c"].get(name)
    r = data["rust"].get(name)
    if not c or not r:
        print(f"{name:<24} MISSING")
        continue
    tput_ratio = r["ops_s"] / c["ops_s"] if c["ops_s"] > 0 else 0.0
    p99_ratio = r["p99"] / c["p99"] if c["p99"] > 0 else 0.0
    print(
        f"{name:<24} {c['ops_s']:>10.1f} {r['ops_s']:>10.1f} {tput_ratio:>8.2f}x | "
        f"{c['p50']/1e3:>9.2f} {r['p50']/1e3:>9.2f} | "
        f"{c['p99']/1e3:>10.2f} {r['p99']/1e3:>10.2f} {p99_ratio:>7.2f}x | "
        f"{r['drift_tput']:>+7.1f}%"
    )
    summary["workloads"][name] = {
        "c": c,
        "rust": r,
        "tput_rust_over_c": round(tput_ratio, 4),
        "p99_rust_over_c": round(p99_ratio, 4),
    }

print("")
print("Rust detailed tail & memory audit:")
for name in order:
    r = data["rust"].get(name)
    if not r:
        continue
    print(
        f"  {name:<24} ops={int(r['ops']):>8} mean={r['mean_ns']/1e3:>7.2f}us "
        f"p50={r['p50']/1e3:>7.2f}us p95={r['p95']/1e3:>7.2f}us p99={r['p99']/1e3:>7.2f}us "
        f"(early_p99={r['early_p99']/1e3:.2f}us -> late_p99={r['late_p99']/1e3:.2f}us, "
        f"drift_tput={r['drift_tput']:+.1f}%, mem_drop={int(r['mem_drop_kb'])}KB)"
    )

if json_out:
    with open(json_out, "w") as f:
        json.dump(summary, f, indent=2)
PY
