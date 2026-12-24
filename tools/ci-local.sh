#!/usr/bin/env bash
# Local CI verification runner for Levia.
# Default: static checks, bhost, daemon tests, Verus (--no-cache), bimg, strict no-C,
# and fast QEMU smoke suites (debug-smoke, m12b-smoke, verify_m1..m4).
# With --full: also runs Track B, Track C D6, NixOS verify-phase, diff-suites,
# LTP socket differential compare, and Android 17 general tests.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"

FULL=0
SKIP_BUILD=0
SKIP_VERUS_NOCACHE=0
for arg in "$@"; do
  case "$arg" in
    --full) FULL=1 ;;
    --skip-build) SKIP_BUILD=1 ;;
    --fast-verus) SKIP_VERUS_NOCACHE=1 ;;
    -h|--help)
      echo "usage: tools/ci-local.sh [--full] [--skip-build] [--fast-verus]"
      exit 0
      ;;
    *)
      echo "ci-local.sh: unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

echo "=== [1/5] Static checks & host tests ==="
python3 tools/check-unsafe-budget.py
python3 tools/check-crate-graph.py
python3 tools/check-abi.py
python3 tools/check-no-c-in-image.py
python3 tools/check-verus.py --static-only
python3 tools/check-doc-claims.py
python3 tools/test_bench_console.py
python3 tools/test_bench_victory.py
python3 tools/test_check_verus_static.py
python3 tools/test_diff_suites_parse.py
./tools/bhost
(cd levia_os/daemons && cargo test)

echo "=== [2/5] Verus verification ==="
if [ "$SKIP_VERUS_NOCACHE" = "1" ]; then
  python3 tools/check-verus.py --contract-report
else
  python3 tools/check-verus.py --no-cache --contract-report
fi

echo "=== [3/5] Kernel build & strict no-C gate ==="
if [ "$SKIP_BUILD" != "1" ]; then
  ./tools/bimg --nostamp
fi
python3 tools/check-no-c-in-image.py --strict

echo "=== [4/5] Core QEMU smoke & security suites ==="
bash tools/debug-smoke.sh
bash tools/m12b-smoke.sh
python3 tools/verify_m1_security.py
python3 tools/verify_m2_mm_dos_bpf.py
python3 tools/verify_m3_fs_net_hangs.py
python3 tools/verify_m4_enforcement.py

if [ "$FULL" = "1" ]; then
  echo "=== [5/5] Full differential, NixOS & Android 17 suites ==="
  bash tools/m5-verify.sh
  python3 tools/verify_track_b.py --kernel rust --mode headless
  python3 tools/verify_track_c_d6.py --kernel rust
  python3 levia_os/verify-phase.py --phase n1 --rust
  XFAIL_ARG=()
  if [ -f tools/diff-suites-xfail.json ]; then
    XFAIL_ARG=(--xfail tools/diff-suites-xfail.json)
  fi
  python3 tools/diff-suites.py "${XFAIL_ARG[@]}" --jobs 2
  bash tools/ltp-compare.sh tools/ltp-socket-tests.txt
  python3 levia_android/test-android17-general.py
else
  echo "=== [5/5] Full suites skipped (pass --full to run Track B/C, NixOS, diff-suites, LTP, Android 17) ==="
fi

echo "CI_LOCAL_ALL_PASS"
