#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
if [ -n "${LEVIA_OUT_DIR:-}" ]; then
  OUT_DIR="$LEVIA_OUT_DIR"
elif [ -d "$REPO_ROOT/.build/vm" ] || [ ! -d "/Users/avikndr/avos/build/distro-nix" ]; then
  OUT_DIR="$REPO_ROOT/.build/vm"
else
  OUT_DIR="/Users/avikndr/avos/build/distro-nix"
fi
QEMU_BIN="${QEMU_BIN:-/Users/avikndr/avos/kernel/avos/distro/qemu/.build/qemu-gpu-runtime/bin/qemu-system-aarch64}"
QEMU_ROM_DIR="${QEMU_ROM_DIR:-/opt/homebrew/share/qemu}"

KERNEL_MODE="rust"
PHASE="desktop"
IMAGE=""
KERNEL_PATH=""
GRAPHICS=0
AUDIO=0
SNAPSHOT=1
MEMORY=2048
SMP=4

while [ $# -gt 0 ]; do
  case "$1" in
    --rust) KERNEL_MODE="rust" ;;
    --stock-kernel|--c-kernel) KERNEL_MODE="stock" ;;
    --kernel) KERNEL_PATH="${2:?}"; shift ;;
    --phase) PHASE="${2:?}"; shift ;;
    --image) IMAGE="${2:?}"; shift ;;
    --graphics) GRAPHICS=1 ;;
    --audio) AUDIO=1 ;;
    --snapshot) SNAPSHOT=1 ;;
    --no-snapshot) SNAPSHOT=0 ;;
    --memory) MEMORY="${2:?}"; shift ;;
    --smp) SMP="${2:?}"; shift ;;
    *)
      echo "Unknown option: $1" >&2
      exit 1
      ;;
  esac
  shift
done

if [ -z "$IMAGE" ]; then
  IMAGE="$OUT_DIR/avos-nixos-${PHASE}.ext4"
fi

if [ -n "$KERNEL_PATH" ]; then
  KERNEL="$KERNEL_PATH"
elif [ "$KERNEL_MODE" = "rust" ]; then
  KERNEL="$REPO_ROOT/bazel-bin/levia_kernel/image/Image"
else
  KERNEL="$OUT_DIR/stock-linux-6.18-arm64.Image"
fi

if [ ! -f "$KERNEL" ]; then
  echo "Kernel image missing: $KERNEL" >&2
  exit 1
fi
if [ ! -f "$IMAGE" ]; then
  echo "Root disk image missing: $IMAGE" >&2
  exit 1
fi
if [ ! -x "$QEMU_BIN" ]; then
  QEMU_BIN="$(command -v qemu-system-aarch64)"
fi

SNAP_OPT=""
if [ "$SNAPSHOT" -eq 1 ]; then
  SNAP_OPT=",snapshot=on"
fi

ARGS=(
  -L "$QEMU_ROM_DIR"
  -M "virt,accel=hvf"
  -cpu host
  -smp "$SMP"
  -m "$MEMORY"
  -kernel "$KERNEL"
  -append "root=/dev/vda rw rootwait init=/nix/var/nix/profiles/system/init console=ttyAMA0 earlycon=pl011,0x9000000 loglevel=6 systemd.log_level=info"
  -drive "file=$IMAGE,format=raw,if=none,id=d0${SNAP_OPT}"
  -device "virtio-blk-pci,drive=d0"
  -netdev "user,id=n0"
  -device "virtio-net-pci,netdev=n0"
  -device "virtio-rng-pci"
  -device "virtio-keyboard-pci"
  -device "virtio-tablet-pci"
  -serial mon:stdio
)

if [ "$GRAPHICS" -eq 1 ]; then
  ARGS+=(
    -device "virtio-gpu-gl-pci,xres=1920,yres=1200"
    -display "cocoa,gl=es,immersive=off"
  )
else
  ARGS+=(
    -device "virtio-gpu-pci"
    -display none
  )
fi

if [ "$AUDIO" -eq 1 ]; then
  if "$QEMU_BIN" -audiodev help 2>/dev/null | grep -q coreaudio; then
    ARGS+=(-audiodev "coreaudio,id=snd0" -device "virtio-sound-pci,audiodev=snd0")
  else
    ARGS+=(-audiodev "none,id=snd0" -device "virtio-sound-pci,audiodev=snd0")
  fi
fi

exec "$QEMU_BIN" "${ARGS[@]}"
