#!/usr/bin/env bash
# Build arm64 upstream LTP syscall & networking test binaries inside the Nix aarch64 builder
# container and pack them with patchelf + shared libraries into:
#   .build/vm/ltp.ext4
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR="${LEVIA_OUT_DIR:-$REPO_ROOT/.build/vm}"
LTP_TAG="${LTP_TAG:-20250130}"
FORCE=0

for arg in "$@"; do
  case "$arg" in
    --force) FORCE=1 ;;
    *)
      echo "build-ltp-disk.sh: unknown arg: $arg" >&2
      exit 2
      ;;
  esac
done

mkdir -p "$OUT_DIR"
if [ "$FORCE" != "1" ] && [ -f "$OUT_DIR/ltp.ext4" ]; then
  echo "[build-ltp-disk] $OUT_DIR/ltp.ext4 already exists (pass --force to rebuild)"
  exit 0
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
  echo "build-ltp-disk.sh: no running Nix builder container" >&2
  exit 1
}

BUILDER="$(find_builder)"
echo "[build-ltp-disk] Using builder container: $BUILDER (LTP=$LTP_TAG)"

docker exec -i -e LTP_TAG="$LTP_TAG" "$BUILDER" sh -eu <<'EOS'
export PATH="/root/.nix-profile/bin:$PATH"
BUILD_ROOT="/var/tmp/levia-ltp-build"
STAGE="$BUILD_ROOT/stage"
LTP_DIR="$BUILD_ROOT/ltp"
rm -rf "$STAGE"
mkdir -p "$BUILD_ROOT" "$STAGE/opt/ltp" "$STAGE/lib"

GIT_BIN=$(command -v git || ls -1 /nix/store/*-git-*/bin/git 2>/dev/null | head -n 1 || true)
GCC_WRAP=$(ls -1d /nix/store/*-gcc-wrapper-*/bin 2>/dev/null | head -n 1)
BINUTILS_BIN=$(ls -1d /nix/store/*-binutils-*/bin 2>/dev/null | head -n 1)
PATCHELF=$(ls -1 /nix/store/*-patchelf-*/bin/patchelf 2>/dev/null | head -n 1)
LDD_BIN=$(ls -1 /nix/store/*-glibc-2.*-bin/bin/ldd 2>/dev/null | head -n 1)
MKE2FS_BIN=$(ls -1 /nix/store/*-e2fsprogs-*-bin/bin/mke2fs /nix/store/*-system-path/bin/mke2fs 2>/dev/null | head -n 1)
PYTHON_BIN=$(ls -1 /nix/store/*-python3-3.*/bin/python3 2>/dev/null | head -n 1)
COREUTILS_BIN=$(ls -1d /nix/store/*-coreutils-*/bin /nix/store/*-coreutils-full-*/bin 2>/dev/null | head -n 1)
FIND_BIN=$(ls -1d /nix/store/*-findutils-*/bin 2>/dev/null | head -n 1)
GREP_BIN=$(ls -1d /nix/store/*-gnugrep-*/bin 2>/dev/null | head -n 1)
SED_BIN=$(ls -1d /nix/store/*-gnused-*/bin 2>/dev/null | head -n 1)
GAWK_BIN=$(ls -1d /nix/store/*-gawk-*/bin 2>/dev/null | head -n 1)

export PATH="$GCC_WRAP:$BINUTILS_BIN:$COREUTILS_BIN:$FIND_BIN:$GREP_BIN:$SED_BIN:$GAWK_BIN:$PATH"

if [ ! -d "$LTP_DIR/.git" ]; then
  rm -rf "$LTP_DIR"
  echo "[build-ltp-disk] Cloning linux-test-project/ltp ($LTP_TAG)..."
  nix --extra-experimental-features "nix-command flakes" shell nixpkgs#git -c \
    git clone --depth 1 --branch "$LTP_TAG" https://github.com/linux-test-project/ltp.git "$LTP_DIR"
fi

PKG_ACLOCAL=$(dirname "$(ls -1 /nix/store/*pkg-config*/share/aclocal/pkg.m4 2>/dev/null | head -n 1)")
ACLOCAL_EXTRA=$(ls -1d /nix/store/*autoconf-archive*/share/aclocal 2>/dev/null | head -n 1 || true)
export ACLOCAL_PATH="$PKG_ACLOCAL${ACLOCAL_EXTRA:+:$ACLOCAL_EXTRA}"
LINUX_HDR=$(ls -1d /nix/store/*-linux-headers-7.*/include /nix/store/*-linux-headers-*/include 2>/dev/null | head -n 1 || true)
LIBCAP_DEV=$(ls -1d /nix/store/*-libcap-*-dev/include 2>/dev/null | head -n 1 || true)
LIBCAP_LIB=$(ls -1d /nix/store/*-libcap-*-lib/lib 2>/dev/null | head -n 1 || true)
NUMA_DEV=$(ls -1d /nix/store/*-numactl-*-dev/include 2>/dev/null | head -n 1 || true)
NUMA_LIB=$(ls -1d /nix/store/*-numactl-*/lib 2>/dev/null | grep -v -- "-dev/" | head -n 1 || true)
export CPATH="${LIBCAP_DEV:-}${NUMA_DEV:+:$NUMA_DEV}${LINUX_HDR:+:$LINUX_HDR}"
export LIBRARY_PATH="${LIBCAP_LIB:-}${NUMA_LIB:+:$NUMA_LIB}"

echo "[build-ltp-disk] Configuring and building LTP syscalls..."
nix --extra-experimental-features "nix-command flakes" shell \
  nixpkgs#autoconf nixpkgs#automake nixpkgs#m4 nixpkgs#pkg-config \
  nixpkgs#gnumake nixpkgs#gcc nixpkgs#binutils nixpkgs#bison nixpkgs#flex \
  nixpkgs#libcap.dev nixpkgs#numactl.dev nixpkgs#perl nixpkgs#diffutils \
  nixpkgs#gnused nixpkgs#gawk nixpkgs#gnugrep nixpkgs#findutils nixpkgs#coreutils -c \
  sh -eu -c "
    cd '$LTP_DIR'
    if [ ! -f configure ]; then
      make autotools
    fi
    if [ ! -f include/mk/config.mk ]; then
      ./configure --prefix=/opt/ltp
    fi
    make -j4 -C lib
    make -k -j4 -C libs || true
    mkdir -p '$STAGE/opt/ltp/testcases/bin' '$STAGE/opt/ltp/runtest'
    for d in testcases/kernel/syscalls/*; do
      [ -f \"\$d/Makefile\" ] || continue
      make -k -j4 -C \"\$d\" >/dev/null 2>&1 || true
      make -k -j4 -C \"\$d\" DESTDIR='$STAGE' install >/dev/null 2>&1 || true
    done
    cp -a runtest/* '$STAGE/opt/ltp/runtest/' 2>/dev/null || true
  "

"$PYTHON_BIN" - "$STAGE" "$BINUTILS_BIN/readelf" "$LDD_BIN" "$PATCHELF" <<'PY'
import os, re, shutil, subprocess, sys
stage, readelf, ldd, patchelf = sys.argv[1:5]
libdir = os.path.join(stage, "lib")
bindir = os.path.join(stage, "opt", "ltp", "testcases", "bin")
os.makedirs(libdir, exist_ok=True)
os.makedirs(bindir, exist_ok=True)

staged = set()
def parse_ldd(path):
    r = subprocess.run([ldd, path], capture_output=True, text=True, check=False)
    deps = []
    for ln in r.stdout.splitlines():
        m = re.search(r"=>\s*(\S+)", ln)
        if m and os.path.exists(m.group(1)):
            deps.append(m.group(1))
        else:
            m2 = re.match(r"\s*(/\S+)", ln)
            if m2 and os.path.exists(m2.group(1)):
                deps.append(m2.group(1))
    return deps

def stage_so(path):
    queue = [path]
    while queue:
        cur = queue.pop(0)
        if not os.path.exists(cur):
            continue
        b = os.path.basename(cur)
        dst = os.path.join(libdir, b)
        if b in staged:
            continue
        staged.add(b)
        if not os.path.exists(dst):
            shutil.copy2(os.path.realpath(cur), dst)
            os.chmod(dst, 0o755)
        for d in parse_ldd(cur):
            if os.path.basename(d) not in staged:
                queue.append(d)

tests = []
patched = 0
for fn in sorted(os.listdir(bindir)):
    p = os.path.join(bindir, fn)
    if not os.path.isfile(p) or not os.access(p, os.X_OK):
        continue
    with open(p, "rb") as f:
        if f.read(4) != b"\x7fELF":
            continue
    if not (fn.endswith("_child") or fn.endswith("_helper") or fn.endswith("_exec")):
        tests.append(fn)
    ph = subprocess.run([readelf, "-l", p], capture_output=True, text=True, check=False)
    if "INTERP" in ph.stdout:
        for d in parse_ldd(p):
            stage_so(d)
        subprocess.run(
            [patchelf, "--set-interpreter", "/lib/ld-linux-aarch64.so.1", "--set-rpath", "/mnt/ltp/lib:/lib", p],
            capture_output=True,
            check=False,
        )
        patched += 1

for fn in sorted(os.listdir(libdir)):
    if fn == "ld-linux-aarch64.so.1":
        continue
    so = os.path.join(libdir, fn)
    subprocess.run([patchelf, "--set-rpath", "/mnt/ltp/lib:/lib", so], capture_output=True, check=False)

with open(os.path.join(stage, "opt", "ltp", "avos-syscall-tests.txt"), "w") as f:
    for t in tests:
        f.write(t + "\n")

print(f"[build-ltp-disk] Staged {len(tests)} syscall test binaries, patched {patched} ELFs, {len(staged)} shared libs")
if len(tests) < 50:
    raise SystemExit("Too few LTP binaries built!")
PY

used_mb=$(du -sm "$STAGE" | cut -f1)
size_mb=$((used_mb + 64))
rm -f "$BUILD_ROOT/ltp.ext4"
"$MKE2FS_BIN" -q -t ext4 -d "$STAGE" -L "levia-ltp" -O ^orphan_file "$BUILD_ROOT/ltp.ext4" "${size_mb}M"
EOS

docker cp "$BUILDER:/var/tmp/levia-ltp-build/ltp.ext4" "$OUT_DIR/ltp.ext4.tmp"
mv -f "$OUT_DIR/ltp.ext4.tmp" "$OUT_DIR/ltp.ext4"
ls -lh "$OUT_DIR/ltp.ext4"
