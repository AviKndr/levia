#!/usr/bin/env bash
# Build upstream arm64 Linux 6.18 kselftest binaries + upstream gVisor Linux syscall
# test binaries inside the Nix aarch64 builder container, and pack them into:
#   .build/vm/suites-arm64.ext4
#   .build/vm/suites-manifest.json
#
# All third-party sources stay strictly in /var/tmp/levia-suites-build inside the container.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR="${LEVIA_OUT_DIR:-$REPO_ROOT/.build/vm}"
GVISOR_COMMIT="24d414c719b49530eeae5180e89b80f753f6de4a"

mkdir -p "$OUT_DIR"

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
  echo "build-test-suites.sh: no running Nix builder container (run tools/prepare-vm-assets.sh first)" >&2
  exit 1
}

BUILDER="$(find_builder)"
echo "[build-test-suites] Using builder container: $BUILDER (gVisor=$GVISOR_COMMIT)"

docker exec -i -e GVISOR_COMMIT="$GVISOR_COMMIT" "$BUILDER" sh -eu <<'EOS'
BUILD_ROOT="/var/tmp/levia-suites-build"
STAGE="$BUILD_ROOT/stage"
rm -rf "$STAGE"
mkdir -p "$BUILD_ROOT" "$STAGE/kselftest" "$STAGE/gvisor" "$STAGE/lib"

# Ensure required Nix paths are present
LINUX_TARBALL=$(ls -1 /nix/store/*-linux-6.18.*.tar.xz 2>/dev/null | head -n 1 || true)
if [ -z "$LINUX_TARBALL" ]; then
  LINUX_TARBALL=$(nix --extra-experimental-features "nix-command flakes" build --no-link --print-out-paths nixpkgs#linux_6_18.src | head -n 1)
fi
GTEST_DEV=$(ls -1d /nix/store/*-gtest-1.*-dev 2>/dev/null | head -n 1 || true)
if [ -z "$GTEST_DEV" ]; then
  GTEST_DEV=$(nix --extra-experimental-features "nix-command flakes" build --no-link --print-out-paths nixpkgs#gtest.dev | head -n 1)
fi
GTEST_LIB=$(ls -1d /nix/store/*-gtest-1.*/lib 2>/dev/null | grep -v -- "-dev/" | head -n 1 || true)
ABSL_DEV=$(ls -1d /nix/store/*-abseil-cpp-*-dev 2>/dev/null | head -n 1 || true)
if [ -z "$ABSL_DEV" ]; then
  ABSL_DEV=$(nix --extra-experimental-features "nix-command flakes" build --no-link --print-out-paths nixpkgs#abseil-cpp.dev | head -n 1)
fi
ABSL_LIB=$(ls -1d /nix/store/*-abseil-cpp-*/lib 2>/dev/null | grep -v -- "-dev/" | grep -v -- "-testing/" | head -n 1 || true)
LIBCAP_DEV=$(ls -1d /nix/store/*-libcap-*-dev 2>/dev/null | head -n 1 || true)
if [ -z "$LIBCAP_DEV" ]; then
  LIBCAP_DEV=$(nix --extra-experimental-features "nix-command flakes" build --no-link --print-out-paths nixpkgs#libcap.dev | head -n 1)
fi
LIBCAP_LIB=$(ls -1d /nix/store/*-libcap-*-lib/lib 2>/dev/null | head -n 1)

GCC_WRAP=$(ls -1d /nix/store/*-gcc-wrapper-16.*/bin /nix/store/*-gcc-wrapper-*/bin 2>/dev/null | head -n 1)
BINUTILS_BIN=$(ls -1d /nix/store/*-binutils-2.*/bin 2>/dev/null | head -n 1)
MAKE_BIN=$(ls -1 /nix/store/*-gnumake-*/bin/make 2>/dev/null | head -n 1)
RSYNC_BIN=$(ls -1 /nix/store/*-rsync-*/bin/rsync 2>/dev/null | head -n 1)
PATCHELF=$(ls -1 /nix/store/*-patchelf-*/bin/patchelf 2>/dev/null | head -n 1)
LDD_BIN=$(ls -1 /nix/store/*-glibc-2.*-bin/bin/ldd 2>/dev/null | head -n 1)
MKE2FS_BIN=$(ls -1 /nix/store/*-e2fsprogs-*-bin/bin/mke2fs 2>/dev/null | head -n 1)
COREUTILS_BIN=$(ls -1d /nix/store/*-coreutils-9.*/bin /nix/store/*-coreutils-full-9.*/bin 2>/dev/null | head -n 1)
FIND_BIN=$(ls -1d /nix/store/*-findutils-*/bin 2>/dev/null | head -n 1)
GREP_BIN=$(ls -1d /nix/store/*-gnugrep-*/bin 2>/dev/null | head -n 1)
SED_BIN=$(ls -1d /nix/store/*-gnused-*/bin 2>/dev/null | head -n 1)
GAWK_BIN=$(ls -1d /nix/store/*-gawk-*/bin 2>/dev/null | head -n 1)
PKGCFG_BIN=$(ls -1d /nix/store/*-pkg-config-wrapper-*/bin 2>/dev/null | head -n 1)
LINUX_HDR=$(ls -1d /nix/store/*-linux-headers-7.*/include /nix/store/*-linux-headers-*/include 2>/dev/null | head -n 1)
PYTHON_BIN=$(ls -1 /nix/store/*-python3-3.*/bin/python3 2>/dev/null | head -n 1)

export PATH="$GCC_WRAP:$BINUTILS_BIN:$(dirname "$MAKE_BIN"):$(dirname "$RSYNC_BIN"):$COREUTILS_BIN:$FIND_BIN:$GREP_BIN:$SED_BIN:$GAWK_BIN:$PKGCFG_BIN:$PATH"

# ---- Part A: Arm64 Linux 6.18 kselftest ----
LINUX_DIR="$BUILD_ROOT/linux-6.18"
if [ ! -d "$LINUX_DIR/tools/testing/selftests" ]; then
  echo "[build-test-suites] Extracting Linux 6.18 selftests sources..."
  rm -rf "$LINUX_DIR"
  mkdir -p "$LINUX_DIR"
  nix --extra-experimental-features "nix-command flakes" shell nixpkgs#gnutar nixpkgs#xz -c \
    tar -xJf "$LINUX_TARBALL" --strip-components=1 -C "$LINUX_DIR" \
      --wildcards '*/Makefile' '*/scripts' '*/tools' '*/include/uapi' '*/include/linux/compiler*' '*/arch/arm64/include/uapi' 2>/dev/null || \
  nix --extra-experimental-features "nix-command flakes" shell nixpkgs#gnutar nixpkgs#xz -c \
    tar -xJf "$LINUX_TARBALL" --strip-components=1 -C "$LINUX_DIR"
fi

KSELFTEST_TARGETS="capabilities clone3 core futex ipc kcmp memfd mincore mqueue openat2 pidfd prctl proc ptrace rlimits seccomp sigaltstack size splice sync timers tmpfs"
echo "[build-test-suites] Building arm64 kselftests..."
for tgt in $KSELFTEST_TARGETS; do
  mkdir -p "$STAGE/kselftest/$tgt"
  make -k -j4 -C "$LINUX_DIR/tools/testing/selftests" \
    ARCH=arm64 \
    CC="$GCC_WRAP/gcc" \
    KHDR_INCLUDES="-I$LINUX_HDR" \
    USERCFLAGS="-O2 -I$LIBCAP_DEV/include" \
    USERLDFLAGS="-L$LIBCAP_LIB" \
    TARGETS="$tgt" \
    SKIP_TARGETS="" \
    INSTALL_PATH="$STAGE/kselftest/$tgt" \
    install >/tmp/ks_build_${tgt}.log 2>&1 || {
      echo "  [kselftest] partial/skip target=$tgt (see /tmp/ks_build_${tgt}.log)"
    }
done

# ---- Part B: Upstream gVisor Syscall Suite ----
GVISOR_DIR="$BUILD_ROOT/gvisor"
if [ ! -d "$GVISOR_DIR/.git" ]; then
  git clone --depth 1 https://github.com/google/gvisor.git "$GVISOR_DIR"
fi
cd "$GVISOR_DIR"
GVISOR_SHA="$(git rev-parse HEAD)"

GV_BUILD="$BUILD_ROOT/gv_obj"
rm -rf "$GV_BUILD"
mkdir -p "$GV_BUILD"

CXX="$GCC_WRAP/g++"
CXXFLAGS="-std=c++20 -O2 -pthread -I$GVISOR_DIR -I$GTEST_DEV/include -I$ABSL_DEV/include -I$LIBCAP_DEV/include -D_GNU_SOURCE -Wno-error -Wno-deprecated-declarations -Wno-unused-result"
LDFLAGS="-L$GTEST_LIB -L$ABSL_LIB -L$LIBCAP_LIB -Wl,-rpath,/mnt/suites/lib:/lib -Wl,--as-needed"

echo "[build-test-suites] Compiling gVisor test/util support library..."
UTIL_OBJS=""
for src in "$GVISOR_DIR"/test/util/*.cc; do
  base="$(basename "$src" .cc)"
  case "$base" in
    *_test|*fuchsia*|*runfiles*|save_util_other|test_main|test_util_impl) continue ;;
  esac
  obj="$GV_BUILD/${base}.o"
  if "$CXX" $CXXFLAGS -c "$src" -o "$obj" 2>/tmp/gv_util_${base}.err; then
    UTIL_OBJS="$UTIL_OBJS $obj"
  else
    echo "  [gvisor-util] skip $base"
  fi
done
cat > "$GV_BUILD/test_util_impl_nobench.cc" <<'EOF'
#include <signal.h>
#include "gtest/gtest.h"
#include "absl/flags/parse.h"
#include "test/util/logging.h"

namespace gvisor {
namespace testing {

void SetupGvisorDeathTest() {}

void TestInit(int* argc, char*** argv) {
  ::testing::InitGoogleTest(argc, *argv);
  ::absl::ParseCommandLine(*argc, *argv);
  struct sigaction sa = {};
  sa.sa_handler = SIG_IGN;
  TEST_CHECK(sigaction(SIGPIPE, &sa, nullptr) == 0);
}

int RunAllTests() {
  return RUN_ALL_TESTS();
}

}  // namespace testing
}  // namespace gvisor
EOF
"$CXX" $CXXFLAGS -c "$GV_BUILD/test_util_impl_nobench.cc" -o "$GV_BUILD/test_util_impl_nobench.o"
UTIL_OBJS="$UTIL_OBJS $GV_BUILD/test_util_impl_nobench.o"
"$BINUTILS_BIN/ar" rcs "$GV_BUILD/libgvisor_util.a" $UTIL_OBJS
"$CXX" $CXXFLAGS -c "$GVISOR_DIR/test/util/test_main.cc" -o "$GV_BUILD/test_main.o"

echo "[build-test-suites] Compiling gVisor syscall test helper library..."
SYSCALL_HELPER_OBJS=""
for hname in ip_socket_test_util socket_bind_to_device_util unix_domain_socket_test_util socket_netlink_util socket_netlink_route_util iptables_util; do
  hsrc="$GVISOR_DIR/test/syscalls/linux/${hname}.cc"
  hobj="$GV_BUILD/${hname}.o"
  if [ -f "$hsrc" ] && "$CXX" $CXXFLAGS -c "$hsrc" -o "$hobj" 2>/tmp/gv_helper_${hname}.err; then
    SYSCALL_HELPER_OBJS="$SYSCALL_HELPER_OBJS $hobj"
  else
    echo "  [gvisor-helper] skip $hname"
  fi
done
"$BINUTILS_BIN/ar" rcs "$GV_BUILD/libgvisor_syscall_helpers.a" $SYSCALL_HELPER_OBJS

for oname in base_poll_test socket_ipv4_datagram_based_socket_unbound socket_ipv4_datagram_based_socket_unbound_loopback; do
  osrc="$GVISOR_DIR/test/syscalls/linux/${oname}.cc"
  if [ -f "$osrc" ]; then
    "$CXX" $CXXFLAGS -c "$osrc" -o "$GV_BUILD/${oname}.o" 2>/tmp/gv_helper_${oname}.err || echo "  [gvisor-helper] skip $oname"
  fi
done

ABSL_LIBS=""
for so in "$ABSL_LIB"/libabsl_*.so; do
  [ -e "$so" ] && ABSL_LIBS="$ABSL_LIBS $so"
done

GVISOR_TESTS="
  access affinity alarm bind brk capabilities chdir chmod chown chroot
  clock_getres clock_gettime clock_nanosleep close_range copy_file_range creat
  dup epoll eventfd exit fadvise64 fallocate fcntl flock fork
  getdents getrusage itimer kill link lseek membarrier memfd mincore mkdir mlock
  mmap mprotect mremap munmap nanosleep open open_create pipe pipe2 poll
  prctl pread64 pwrite64 read readv rename rlimits sched_yield seccomp select
  sigaction sigaltstack signalfd sigprocmask socket_ipv4_tcp
  socket_ipv4_udp_unbound socket_unix_dgram socket_unix_pair
  socket_unix_seqpacket socket_unix_stream stat statfs symlink timerfd
  truncate uidgid umask uname unlink vfork wait write writev xattr
"

echo "[build-test-suites] Compiling upstream gVisor syscall test binaries..."
in_flight=0
for name in $GVISOR_TESTS; do
  src="$GVISOR_DIR/test/syscalls/linux/${name}.cc"
  [ -f "$src" ] || continue
  extra_objs=""
  case "$name" in
    poll|select)
      [ -f "$GV_BUILD/base_poll_test.o" ] && extra_objs="$GV_BUILD/base_poll_test.o"
      ;;
    socket_ipv4_udp_unbound)
      for uo in socket_ipv4_datagram_based_socket_unbound socket_ipv4_datagram_based_socket_unbound_loopback; do
        [ -f "$GV_BUILD/${uo}.o" ] && extra_objs="$extra_objs $GV_BUILD/${uo}.o"
      done
      ;;
  esac
  (
    main_obj="$GV_BUILD/test_main.o"
    if grep -Eq '(^|[[:space:]])int[[:space:]]+main[[:space:]]*\(' "$src"; then
      main_obj=""
    fi
    if ! "$CXX" $CXXFLAGS "$src" $extra_objs $main_obj "$GV_BUILD/libgvisor_syscall_helpers.a" "$GV_BUILD/libgvisor_util.a" \
        $LDFLAGS -lgtest -lgmock -Wl,--start-group $ABSL_LIBS -Wl,--end-group -lcap -lpthread -ldl -lm -o "$STAGE/gvisor/$name" \
        2>/tmp/gv_${name}.err; then
      echo "  [gvisor] skip $name (build err)"
      rm -f "$STAGE/gvisor/$name"
    fi
  ) &
  in_flight=$((in_flight + 1))
  if [ "$in_flight" -ge 4 ]; then
    wait
    in_flight=0
  fi
done
wait
GV_OK=$(find "$STAGE/gvisor" -maxdepth 1 -type f | wc -l | tr -d ' ')
GV_TOTAL=$(echo $GVISOR_TESTS | wc -w | tr -d ' ')
GV_SKIP=$((GV_TOTAL - GV_OK))
echo "[build-test-suites] gVisor compiled: ok=$GV_OK skip=$GV_SKIP"

# ---- Part C: Patch ELF binaries & stage transitive shared libraries ----
echo "[build-test-suites] Patching ELF interpreters/rpaths and staging libs..."
"$PYTHON_BIN" - "$STAGE" "$BINUTILS_BIN/readelf" "$LDD_BIN" "$PATCHELF" <<'PY'
import os, re, shutil, subprocess, sys

stage, readelf, ldd, patchelf = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
libdir = os.path.join(stage, "lib")
os.makedirs(libdir, exist_ok=True)
staged = set()

def parse_ldd(path):
    res = subprocess.run([ldd, path], capture_output=True, text=True, check=False)
    deps = []
    for line in res.stdout.splitlines():
        m = re.search(r"(=>\s+)?(/[^\s(]+\.so[^\s(]*)", line)
        if m:
            p = m.group(2)
            if os.path.exists(p):
                deps.append(p)
    return deps

def stage_so(src):
    queue = [src]
    while queue:
        cur = queue.pop(0)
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

patched = 0
for sub in ("kselftest", "gvisor"):
    root = os.path.join(stage, sub)
    for dp, _, fns in os.walk(root):
        for fn in sorted(fns):
            p = os.path.join(dp, fn)
            if not os.path.isfile(p) or not os.access(p, os.X_OK):
                continue
            with open(p, "rb") as f:
                if f.read(4) != b"\x7fELF":
                    continue
            ph = subprocess.run([readelf, "-l", p], capture_output=True, text=True, check=False)
            if "INTERP" in ph.stdout:
                for d in parse_ldd(p):
                    stage_so(d)
                subprocess.run(
                    [patchelf, "--set-interpreter", "/lib/ld-linux-aarch64.so.1", "--set-rpath", "/mnt/suites/lib:/lib", p],
                    capture_output=True,
                    check=False,
                )
                patched += 1

for fn in sorted(os.listdir(libdir)):
    if fn == "ld-linux-aarch64.so.1":
        continue
    so = os.path.join(libdir, fn)
    subprocess.run([patchelf, "--set-rpath", "/mnt/suites/lib:/lib", so], capture_output=True, check=False)

print(f"[build-test-suites] Patched {patched} ELF binaries, staged {len(staged)} shared libraries")
PY

# Emit suites-manifest.json
"$PYTHON_BIN" - "$STAGE" "$GVISOR_COMMIT" "$GVISOR_SHA" <<'PY'
import json, os, subprocess, sys
stage, pinned, actual = sys.argv[1], sys.argv[2], sys.argv[3]
def is_elf_exec(p):
    if not os.path.isfile(p) or not os.access(p, os.X_OK):
        return False
    with open(p, "rb") as f:
        return f.read(4) == b"\x7fELF"

gvisor_bins = sorted(
    os.path.relpath(os.path.join(stage, "gvisor", fn), stage)
    for fn in os.listdir(os.path.join(stage, "gvisor"))
    if is_elf_exec(os.path.join(stage, "gvisor", fn))
)
ks_bins = []
for dp, _, fns in os.walk(os.path.join(stage, "kselftest")):
    for fn in sorted(fns):
        p = os.path.join(dp, fn)
        if is_elf_exec(p):
            ks_bins.append(os.path.relpath(p, stage))
ks_bins.sort()
manifest = {
    "gvisor_pinned_commit": pinned,
    "gvisor_commit": actual,
    "linux_kselftest_version": "6.18.66",
    "gvisor_bins": gvisor_bins,
    "kselftest_bins": ks_bins,
}
with open(os.path.join(stage, "suites-manifest.json"), "w") as f:
    json.dump(manifest, f, indent=2)
print(f"Manifest: gvisor={len(gvisor_bins)} binaries, kselftest={len(ks_bins)} binaries")
PY

used_mb=$(du -sm "$STAGE" | cut -f1)
size_mb=$((used_mb + 64))
rm -f "$BUILD_ROOT/suites-arm64.ext4"
"$MKE2FS_BIN" -q -t ext4 -d "$STAGE" -L "levia-suites" -O ^orphan_file "$BUILD_ROOT/suites-arm64.ext4" "${size_mb}M"
EOS

docker cp "$BUILDER:/var/tmp/levia-suites-build/suites-arm64.ext4" "$OUT_DIR/suites-arm64.ext4.tmp"
docker cp "$BUILDER:/var/tmp/levia-suites-build/stage/suites-manifest.json" "$OUT_DIR/suites-manifest.json.tmp"
mv -f "$OUT_DIR/suites-arm64.ext4.tmp" "$OUT_DIR/suites-arm64.ext4"
mv -f "$OUT_DIR/suites-manifest.json.tmp" "$OUT_DIR/suites-manifest.json"
ls -lh "$OUT_DIR/suites-arm64.ext4" "$OUT_DIR/suites-manifest.json"
