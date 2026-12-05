#!/usr/bin/env bash
# Compile C/C++ sources to native aarch64-linux binaries via the Nix builder container,
# patching ELF interpreter/rpath for test-initramfs.cpio.gz (/lib:/mnt/suites/lib).
#
# Usage:
#   tools/aarch64-cc.sh [--c++] -O2 -pthread probe.c -o probe
set -euo pipefail

USE_CXX=0
IS_STATIC=0
OUT_FILE="a.out"
ARGS=()
SRCS=()

while [ $# -gt 0 ]; do
  case "$1" in
    --c++)
      USE_CXX=1
      shift
      ;;
    --cc)
      USE_CXX=0
      shift
      ;;
    -static|--static)
      IS_STATIC=1
      ARGS+=("$1")
      shift
      ;;
    -o)
      OUT_FILE="${2:?missing output path after -o}"
      shift 2
      ;;
    *.c|*.cc|*.cpp|*.cxx|*.S)
      if [ "$1" != "${1%.cc}" ] || [ "$1" != "${1%.cpp}" ] || [ "$1" != "${1%.cxx}" ]; then
        USE_CXX=1
      fi
      SRCS+=("$1")
      shift
      ;;
    *)
      ARGS+=("$1")
      shift
      ;;
  esac
done

if [ ${#SRCS[@]} -eq 0 ]; then
  echo "aarch64-cc.sh: no input source files given" >&2
  exit 1
fi

find_builder() {
  if ! docker info >/dev/null 2>&1; then
    docker context use colima >/dev/null 2>&1 || true
  fi
  local cand="${LEVIA_NIX_BUILDER:-}"
  if [ -n "$cand" ]; then
    echo "$cand"
    return 0
  fi
  for name in avos-nix-builder levia-nix-builder; do
    if docker ps --format '{{.Names}}' | grep -qx "$name"; then
      echo "$name"
      return 0
    fi
  done
  echo "aarch64-cc.sh: no running Nix builder container (run tools/prepare-vm-assets.sh first)" >&2
  exit 1
}

BUILDER="$(find_builder)"
JOB_ID="levia-cc-$$-$RANDOM"
CDIR="/tmp/$JOB_ID"
docker exec "$BUILDER" mkdir -p "$CDIR"
cleanup() {
  docker exec "$BUILDER" rm -rf "$CDIR" >/dev/null 2>&1 || true
}
trap cleanup EXIT

REMOTE_SRCS=()
for s in "${SRCS[@]}"; do
  b="$(basename "$s")"
  docker cp "$s" "$BUILDER:$CDIR/$b"
  REMOTE_SRCS+=("$CDIR/$b")
done

EXTRA_FLAGS_STR=""
if [ ${#ARGS[@]} -gt 0 ]; then
  for a in "${ARGS[@]}"; do
    EXTRA_FLAGS_STR+=" $(printf '%q' "$a")"
  done
fi

docker exec "$BUILDER" sh -eu -c "
  GCC_WRAP=\$(ls -1d /nix/store/*-gcc-wrapper-16.*/bin /nix/store/*-gcc-wrapper-*/bin 2>/dev/null | head -n 1)
  PATCHELF=\$(ls -1 /nix/store/*-patchelf-*/bin/patchelf 2>/dev/null | head -n 1)
  CC_BIN=\"\$GCC_WRAP/gcc\"
  if [ '$USE_CXX' -eq 1 ]; then
    CC_BIN=\"\$GCC_WRAP/g++\"
  fi
  \"\$CC_BIN\" ${REMOTE_SRCS[*]} $EXTRA_FLAGS_STR -o '$CDIR/out.bin'
  if [ '$IS_STATIC' -eq 0 ]; then
    \"\$PATCHELF\" --set-interpreter /lib/ld-linux-aarch64.so.1 --set-rpath /lib:/mnt/suites/lib '$CDIR/out.bin'
  fi
"

mkdir -p "$(dirname "$OUT_FILE")"
docker cp "$BUILDER:$CDIR/out.bin" "$OUT_FILE.tmp"
chmod 0755 "$OUT_FILE.tmp"
mv -f "$OUT_FILE.tmp" "$OUT_FILE"
