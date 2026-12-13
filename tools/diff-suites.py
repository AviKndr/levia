#!/usr/bin/env python3
"""Differential HVF QEMU runner for upstream gVisor syscall tests and arm64 kselftests.

Executes identical compiled binaries from suites-arm64.ext4 side-by-side on:
  - stock-linux-7.3-arm64.Image (differential oracle; 6.18 if 7.3 is absent)
  - bazel-bin/levia_kernel/image/Image (levia_kernel)
"""
import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
sys.path.insert(0, os.path.join(REPO_ROOT, "tools"))
from console_health import DANGER_RE, format_findings, scan_text  # noqa: E402
BEGIN_RE = re.compile(r"^=== SUITE_BEGIN (\S+) ===$")
END_RE = re.compile(r"^=== SUITE_END (\S+) rc=(-?\d+) ===$")
GTEST_OK_RE = re.compile(r"^\[\s+OK\s+\]\s+(\S+)")
GTEST_FAIL_RE = re.compile(r"^\[\s+FAILED\s+\]\s+(\S+)")
GTEST_SKIP_RE = re.compile(r"^\[\s+SKIPPED\s+\]\s+(\S+)")
KTAP_OK_RE = re.compile(r"^(not )?ok\s+\d+\s+(.*)$")
# A kernel log line can land on the same console line as a TAP result
# ("ok 17 global.KILL_one[   81.145088] audit: ..."). The printk timestamp
# and what follows it are not part of the case name.
KLOG_TAIL_RE = re.compile(r"\[\s*\d+\.\d{6}\]\s.*$")
# A pid in a /proc path ("... gives path '/proc/2477/exe'") differs between
# the two kernels' runs; the case is the same.
PROC_PID_RE = re.compile(r"/proc/\d+/")
# gtest's closing "[  FAILED  ] 2 tests, listed below:" is not a test case.
GTEST_FAIL_SUMMARY_RE = re.compile(r"^\[\s+FAILED\s+\]\s+\d+ tests?, listed below")


# Binaries that get more than --per-test-timeout seconds (owner decision,
# 2026-12-12). gvisor:alarm runs AlarmTest.Interrupt and the other alarm cases
# in one binary; together they can pass 20 s on a correct kernel (it failed on
# b84 and b85 at the limit and passed in both b86 runs). A slower limit does
# not pass a wrong answer: a case that fails still fails.
BINARY_TIMEOUT_S = {
    "gvisor:alarm": 60,
}


def binary_timeout(tid, per_test_timeout):
    """The timeout(1) limit for one binary: its override, if larger."""
    return max(per_test_timeout, BINARY_TIMEOUT_S.get(tid, 0))


def shard_script(tests, per_test_timeout):
    lines = [
        "#!/bin/sh",
        "mkdir -p /mnt/suites /tmp/test_tmp",
        "mount -t ext4 -o ro /dev/vda /mnt/suites || exit 2",
        "export LD_LIBRARY_PATH=/mnt/suites/lib:/lib",
        "export TEST_TMPDIR=/tmp/test_tmp",
        "export TMPDIR=/tmp/test_tmp",
        "export HOME=/tmp",
        "/sbin/ip link set lo up 2>/dev/null || true",
    ]
    for tid, rel_path in tests:
        lines.append("rm -rf /tmp/test_tmp/* 2>/dev/null || true")
        lines.append(f'echo "=== SUITE_BEGIN {tid} ==="')
        extra_arg = " --gtest_color=no" if tid.startswith("gvisor:") else ""
        lines.append(
            f'rc=0; timeout {binary_timeout(tid, per_test_timeout)} "/mnt/suites/{rel_path}"{extra_arg} 2>&1 || rc=$?'
        )
        lines.append(f'echo "=== SUITE_END {tid} rc=$rc ==="')
    return "\n".join(lines) + "\n"


def make_shard_initrd(base_initrd, tests, per_test_timeout, out_initrd):
    autorun = shard_script(tests, per_test_timeout)

    with tempfile.TemporaryDirectory(prefix="levia_ds_ovl_") as td:
        ap = os.path.join(td, "autorun.sh")
        with open(ap, "w", encoding="utf-8") as f:
            f.write(autorun)
        os.chmod(ap, 0o755)
        ovl_gz = os.path.join(td, "ovl.cpio.gz")
        subprocess.run(
            f"(cd '{td}' && echo autorun.sh | cpio -o -H newc --quiet | gzip -1) > '{ovl_gz}'",
            shell=True,
            check=True,
        )
        with open(out_initrd, "wb") as out_f:
            with open(base_initrd, "rb") as bf:
                shutil.copyfileobj(bf, out_f)
            with open(ovl_gz, "rb") as of:
                shutil.copyfileobj(of, out_f)


def run_shard(kernel_img, initrd, suites_disk, timeout_s, log_path):
    cmd = [
        "qemu-system-aarch64",
        "-M", "virt,accel=hvf",
        "-cpu", "host",
        "-smp", "2",
        "-m", "1024",
        "-kernel", kernel_img,
        "-initrd", initrd,
        "-append", "console=ttyAMA0 rdinit=/init panic=-1",
        "-drive", f"file={suites_disk},format=raw,if=none,id=d0,snapshot=on",
        "-device", "virtio-blk-pci,drive=d0",
        "-nographic",
        "-no-reboot",
    ]
    with open(log_path, "wb") as lf:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT)
        try:
            rc = p.wait(timeout=timeout_s)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
            rc = -99
    txt = open(log_path, encoding="utf-8", errors="replace").read()
    findings = scan_text(txt)
    if findings:
        print(format_findings(findings, label=log_path), file=sys.stderr, flush=True)
    return rc, bool(findings), txt


def parse_shard_log(txt):
    binaries = {}
    cases = {}
    cur_tid = None
    cur_lines = []
    for raw in txt.replace("\r", "").splitlines():
        ln = raw.strip()
        mb = BEGIN_RE.match(ln)
        if mb:
            cur_tid = mb.group(1)
            cur_lines = []
            continue
        me = END_RE.match(ln)
        if me and cur_tid == me.group(1):
            brc = int(me.group(2))
            suite_kind = cur_tid.split(":", 1)[0]
            subcases = {}
            for cl in cur_lines:
                if suite_kind == "gvisor":
                    m_ok = GTEST_OK_RE.match(cl)
                    m_fl = None if GTEST_FAIL_SUMMARY_RE.match(cl) else GTEST_FAIL_RE.match(cl)
                    m_sk = GTEST_SKIP_RE.match(cl)
                    if m_ok:
                        subcases[f"{cur_tid}::{m_ok.group(1)}"] = "PASS"
                    elif m_fl:
                        subcases[f"{cur_tid}::{m_fl.group(1).rstrip(',')}"] = "FAIL"
                    elif m_sk:
                        subcases[f"{cur_tid}::{m_sk.group(1)}"] = "SKIP"
                else:
                    mk = KTAP_OK_RE.match(cl)
                    if mk:
                        is_not = bool(mk.group(1))
                        desc = PROC_PID_RE.sub("/proc/N/", KLOG_TAIL_RE.sub("", mk.group(2)).strip())
                        if "# SKIP" in desc or "# skip" in desc:
                            st = "SKIP"
                        elif is_not:
                            st = "FAIL"
                        else:
                            st = "PASS"
                        subcases[f"{cur_tid}::{desc}"] = st
            if not subcases:
                if brc == 0:
                    subcases[f"{cur_tid}::__exit__"] = "PASS"
                elif brc == 4:  # kselftest KSFT_SKIP
                    subcases[f"{cur_tid}::__exit__"] = "SKIP"
                else:
                    subcases[f"{cur_tid}::__exit__"] = "FAIL"
            binaries[cur_tid] = {"rc": brc, "cases": len(subcases)}
            cases.update(subcases)
            cur_tid = None
            cur_lines = []
            continue
        if cur_tid is not None:
            cur_lines.append(ln)
    return binaries, cases


def main():
    ap = argparse.ArgumentParser(description="Side-by-side gVisor + kselftest differential runner")
    ap.add_argument("--suite", choices=["gvisor", "kselftest", "all"], default="all")
    ap.add_argument("--filter", default="")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--per-test-timeout", type=int, default=20)
    _def_73 = os.path.join(VM_OUT, "stock-linux-7.3-arm64.Image")
    _def_618 = os.path.join(VM_OUT, "stock-linux-6.18-arm64.Image")
    ap.add_argument("--stock-image", default=_def_73 if os.path.exists(_def_73) else _def_618)
    ap.add_argument("--rust-image", default=os.path.join(REPO_ROOT, "bazel-bin/levia_kernel/image/Image"))
    ap.add_argument("--suites-disk", default=os.path.join(VM_OUT, "suites-arm64.ext4"))
    ap.add_argument("--manifest", default=os.path.join(VM_OUT, "suites-manifest.json"))
    ap.add_argument("--initrd", default=os.path.join(VM_OUT, "test-initramfs.cpio.gz"))
    ap.add_argument("--out-dir", default=os.path.join(VM_OUT, "diff-suites"))
    ap.add_argument("--strict", dest="strict", action="store_true", default=True,
                    help="Fail (exit 1) on any unexpected Stock-PASS / Levia-not-PASS regression (default)")
    ap.add_argument("--no-strict", "--allow-regressions", dest="strict", action="store_false",
                    help="Report regressions without failing exit code")
    ap.add_argument("--xfail", default="",
                    help="Optional JSON allowlist of documented expected regressions")
    args = ap.parse_args()

    for p in (args.stock_image, args.rust_image, args.suites_disk, args.manifest, args.initrd):
        if not os.path.exists(p):
            print(f"ERROR: missing required file: {p}", file=sys.stderr)
            return 2

    manifest = json.load(open(args.manifest, encoding="utf-8"))
    tests = []
    if args.suite in ("gvisor", "all"):
        for rel in manifest.get("gvisor_bins", []):
            name = os.path.basename(rel)
            tests.append((f"gvisor:{name}", rel))
    if args.suite in ("kselftest", "all"):
        for rel in manifest.get("kselftest_bins", []):
            name = rel.replace("kselftest/", "")
            tests.append((f"kselftest:{name}", rel))

    if args.filter:
        rx = re.compile(args.filter)
        tests = [t for t in tests if rx.search(t[0])]

    if not tests:
        print("ERROR: no matching tests selected", file=sys.stderr)
        return 2

    os.makedirs(args.out_dir, exist_ok=True)
    jobs = max(1, min(args.jobs, len(tests)))
    shards = [[] for _ in range(jobs)]
    for idx, t in enumerate(tests):
        shards[idx % jobs].append(t)

    shard_tasks = []
    for si, sh in enumerate(shards):
        initrd_p = os.path.join(args.out_dir, f"shard_{si}.cpio.gz")
        make_shard_initrd(args.initrd, sh, args.per_test_timeout, initrd_p)
        vm_timeout = max(60, sum(binary_timeout(tid, args.per_test_timeout) for tid, _ in sh) + 45)
        shard_tasks.append(("stock", si, args.stock_image, initrd_p, vm_timeout))
        shard_tasks.append(("levia", si, args.rust_image, initrd_p, vm_timeout))

    print(f"[diff-suites] Running {len(tests)} binaries across {jobs} shards x 2 kernels...")
    stock_cases, levia_cases = {}, {}
    stock_bins, levia_bins = {}, {}
    panics = []

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(4, len(shard_tasks))) as ex:
        futs = {}
        for kind, si, kimg, initrd_p, tmo in shard_tasks:
            log_p = os.path.join(args.out_dir, f"{kind}_shard_{si}.log")
            futs[ex.submit(run_shard, kimg, initrd_p, args.suites_disk, tmo, log_p)] = (kind, si, log_p)
        for fut in concurrent.futures.as_completed(futs):
            kind, si, log_p = futs[fut]
            rc, panic, txt = fut.result()
            if panic:
                panics.append(f"{kind}_shard_{si}")
            bins, cases = parse_shard_log(txt)
            if kind == "stock":
                stock_bins.update(bins)
                stock_cases.update(cases)
            else:
                levia_bins.update(bins)
                levia_cases.update(cases)
            print(f"  done {kind} shard {si}: rc={rc} panic={panic} binaries={len(bins)} cases={len(cases)}")

    all_case_ids = sorted(set(stock_cases) | set(levia_cases))
    parity_pass = 0
    stock_only_pass = []
    levia_only_pass = []
    both_fail = []
    both_skip = []
    for cid in all_case_ids:
        ss = stock_cases.get(cid, "MISSING")
        ls = levia_cases.get(cid, "MISSING")
        if ss == "PASS" and ls == "PASS":
            parity_pass += 1
        elif ss == "PASS" and ls != "PASS":
            stock_only_pass.append((cid, ls))
        elif ls == "PASS" and ss != "PASS":
            levia_only_pass.append((cid, ss))
        elif ss == "SKIP" and ls == "SKIP":
            both_skip.append(cid)
        else:
            both_fail.append((cid, ss, ls))

    xfail_cases: dict[str, str] = {}
    xfail_prefixes: dict[str, str] = {}
    if args.xfail:
        with open(args.xfail, "r", encoding="utf-8") as xf:
            xdata = json.load(xf)
        if isinstance(xdata, dict):
            if "cases" in xdata or "prefixes" in xdata:
                xfail_cases = {str(k): str(v) for k, v in xdata.get("cases", {}).items()}
                xfail_prefixes = {str(k): str(v) for k, v in xdata.get("prefixes", {}).items()}
            else:
                xfail_cases = {str(k): str(v) for k, v in xdata.items()}

    def xfail_reason(cid: str) -> str | None:
        if cid in xfail_cases:
            return xfail_cases[cid]
        for pref, rsn in xfail_prefixes.items():
            if cid.startswith(pref):
                return rsn
        return None

    unexpected_regressions = []
    documented_xfails = []
    for cid, ls in stock_only_pass:
        rsn = xfail_reason(cid)
        if rsn is not None:
            documented_xfails.append((cid, ls, rsn))
        else:
            unexpected_regressions.append((cid, ls))

    reg_by_bin = {}
    for cid, ls in unexpected_regressions:
        bid = cid.split("::", 1)[0]
        reg_by_bin.setdefault(bid, []).append((cid.split("::", 1)[1], ls))

    raw_by_bin = {}
    for cid, ls in stock_only_pass:
        bid = cid.split("::", 1)[0]
        raw_by_bin.setdefault(bid, []).append((cid.split("::", 1)[1], ls))

    stock_label = os.path.basename(args.stock_image)
    summary_lines = [
        f"# Differential Suites Report ({stock_label} vs Levia)",
        "",
        f"- Binaries selected: `{len(tests)}` (gVisor + arm64 kselftest)",
        f"- Total test cases parsed: `{len(all_case_ids)}`",
        f"- Stock PASS: `{sum(1 for v in stock_cases.values() if v == 'PASS')}`",
        f"- Levia PASS: `{sum(1 for v in levia_cases.values() if v == 'PASS')}`",
        f"- Parity PASS (both PASS): `{parity_pass}`",
        f"- Raw Regressions (Stock PASS, Levia != PASS): `{len(stock_only_pass)}`",
        f"- Documented XFAILs matched: `{len(documented_xfails)}`",
        f"- Unexpected Regressions: `{len(unexpected_regressions)}`",
        f"- Levia-only PASS: `{len(levia_only_pass)}`",
        f"- Both SKIP: `{len(both_skip)}`",
        f"- Both FAIL/Other: `{len(both_fail)}`",
        f"- Kernel console dangers: `{panics}`",
        "",
        "## Unexpected Regressions by Binary",
    ]
    for bid in sorted(reg_by_bin):
        items = reg_by_bin[bid]
        summary_lines.append(f"- `{bid}` ({len(items)}): " + ", ".join(f"{c}({st})" for c, st in items[:8]))
    if documented_xfails:
        summary_lines += ["", "## Raw Regressions by Binary (All Stock-Only Pass)"]
        for bid in sorted(raw_by_bin):
            items = raw_by_bin[bid]
            summary_lines.append(f"- `{bid}` ({len(items)}): " + ", ".join(f"{c}({st})" for c, st in items[:8]))
    summary_md = "\n".join(summary_lines) + "\n"

    sum_path = os.path.join(VM_OUT, "diff-suites-summary.md")
    rep_path = os.path.join(VM_OUT, "diff-suites-report.json")
    with open(sum_path, "w", encoding="utf-8") as f:
        f.write(summary_md)
    with open(rep_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "binaries": len(tests),
                "total_cases": len(all_case_ids),
                "parity_pass": parity_pass,
                "stock_only_pass": stock_only_pass,
                "unexpected_regressions": unexpected_regressions,
                "documented_xfails": len(documented_xfails),
                "levia_only_pass": levia_only_pass,
                "both_skip": len(both_skip),
                "both_fail": len(both_fail),
                "panics": panics,
                "stock_binaries": stock_bins,
                "levia_binaries": levia_bins,
            },
            f,
            indent=2,
        )

    print("\n" + summary_md)
    print(f"[diff-suites] Report: {rep_path}")
    if panics:
        return 1
    if args.strict and unexpected_regressions:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
