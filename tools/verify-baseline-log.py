#!/usr/bin/env python3
"""Validate clean C and Lane B baseline logs and compute D6 per-test verdict equality."""
import argparse
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from console_health import DANGER_RE, format_findings, scan_text  # noqa: E402


def read_text(path):
    return open(path, encoding="utf-8", errors="replace").read().replace("\r\n", "\n").replace("\r", "\n")


def check_banner(txt, sha, is_laneb, label, allow_dirty=False):
    errs = []
    banners = [ln.strip() for ln in txt.splitlines() if "Linux version " in ln]
    if not banners:
        errs.append(f"{label}: missing 'Linux version ...' boot banner")
        return errs
    b = banners[0]
    if "-dirty" in b and not allow_dirty:
        errs.append(f"{label}: kernel banner is dirty: {b}")
    if sha:
        m = re.search(r"-g([0-9a-f]+)", b)
        if not m:
            errs.append(f"{label}: banner missing git commit hash '-g<sha>': {b}")
        elif not (m.group(1).startswith(sha) or sha.startswith(m.group(1))):
            errs.append(f"{label}: banner commit g{m.group(1)} != HEAD {sha}: {b}")
    if is_laneb:
        if not re.search(r"-\S*rust\b|\(rust_kernel\)", b):
            errs.append(f"{label}: Levia banner missing rust identifier: {b}")
    else:
        if re.search(r"-rust\b|\(rust_kernel\)", b):
            errs.append(f"{label}: stock oracle banner unexpectedly looks like Levia: {b}")
    return errs


def check_c_log(path, sha, qemu_exit=None, allow_no_boot=False, allow_dirty=False, require_modules=False):
    txt = read_text(path)
    errs = check_banner(txt, sha, is_laneb=False, label=f"C({os.path.basename(path)})", allow_dirty=allow_dirty)
    if require_modules and "in-tree modules loaded: 32 of 32" not in txt:
        errs.append(f"C({os.path.basename(path)}): missing '[PASS] in-tree modules loaded: 32 of 32' (check base prepare.sh staging)")
    if not allow_no_boot:
        if "[PASS] dmesg clean" not in txt:
            errs.append(f"C({os.path.basename(path)}): missing '[PASS] dmesg clean'")
        if "AVOS_TEST_RESULT: ALL PASS" not in txt:
            errs.append(f"C({os.path.basename(path)}): missing 'AVOS_TEST_RESULT: ALL PASS'")
    if DANGER_RE.search(txt):
        errs.append(f"C({os.path.basename(path)}): kernel panic/oops/BUG/WARNING detected in console log")
    qe = qemu_exit
    if qe is None:
        m = re.search(r"QEMU_EXIT=(\d+)", txt)
        if m:
            qe = int(m.group(1))
    if qe is not None and qe != 0:
        errs.append(f"C({os.path.basename(path)}): QEMU_EXIT={qe} != 0")
    return errs


def check_laneb_log(path, sha, qemu_exit=None, allow_no_boot=False, allow_dirty=False):
    txt = read_text(path)
    errs = check_banner(txt, sha, is_laneb=True, label=f"LaneB({os.path.basename(path)})", allow_dirty=allow_dirty)
    if DANGER_RE.search(txt):
        errs.append(f"LaneB({os.path.basename(path)}): {format_findings(scan_text(txt))}")
    if "version magic" in txt and "avos_test" in txt:
        errs.append(f"LaneB({os.path.basename(path)}): same-commit avos_test.ko vermagic mismatch")
    if not allow_no_boot:
        if "[PASS] dmesg clean" not in txt:
            errs.append(f"LaneB({os.path.basename(path)}): missing '[PASS] dmesg clean'")
        if "AVOS_TEST_RESULT: ALL PASS" not in txt:
            errs.append(f"LaneB({os.path.basename(path)}): missing 'AVOS_TEST_RESULT: ALL PASS'")
    qe = qemu_exit
    if qe is None:
        m = re.search(r"QEMU_EXIT=(\d+)", txt)
        if m:
            qe = int(m.group(1))
    if qe is not None and qe != 0:
        errs.append(f"LaneB({os.path.basename(path)}): QEMU_EXIT={qe} != 0")
    return errs


def parse_ltp_results(path):
    """Parse init.sh AVOS_LTP_RESULT, /lt.sh chunk logs, or init.sh default syscall verbose logs."""
    if os.path.isdir(path):
        files = sorted(glob.glob(os.path.join(path, "*.log")))
    else:
        files = [path]
    results = {}
    conf_reasons = {}
    fail_reasons = {}
    summary = {"total": 0, "pass": 0, "fail": 0, "conf": 0, "mode": "explicit"}
    raw_fails = set()
    raw_confs = set()

    for fp in files:
        txt = read_text(fp)
        for m in re.finditer(r"^AVOS_LTP_CONF:\s+(\S+)\s+\|(.*)$", txt, re.M):
            raw_confs.add(m.group(1))
            conf_reasons[m.group(1)] = m.group(2).strip()
        for m in re.finditer(r"^AVOS_LTP_WHY:\s+(\S+)\s+\|(.*)$", txt, re.M):
            fail_reasons[m.group(1)] = m.group(2).strip()
        for m in re.finditer(r"^AVOS_LTP_FAIL:\s+(\S+)\s+rc=", txt, re.M):
            raw_fails.add(m.group(1))
        for m in re.finditer(r"^AVOS_LTP_RESULT:\s+(\S+)\s+(\S+)\s+(pass|fail|conf)\s+rc=([^\s]+)", txt, re.M):
            results[m.group(2)] = m.group(3)
        for m in re.finditer(r"^AVOS_LTP:\s+total=(\d+)\s+pass=(\d+)\s+fail=(\d+)\s+conf=(\d+)", txt, re.M):
            summary["total"] += int(m.group(1))
            summary["pass"] += int(m.group(2))
            summary["fail"] += int(m.group(3))
            summary["conf"] += int(m.group(4))
        if not results:
            cur, body = None, []
            for ln in txt.splitlines():
                m = re.match(r"^=== ([A-Za-z0-9_.-]+)(?: rc=(\d+))?$", ln.strip())
                if m:
                    if m.group(2) is not None and cur == m.group(1):
                        rc = int(m.group(2))
                        joined = "\n".join(body)
                        if "can't execute" in joined:
                            results[cur] = "nobin"
                        elif rc == 32 or (rc != 0 and "TCONF" in joined and "TFAIL" not in joined and "TBROK" not in joined):
                            results[cur] = "conf"
                            cm = re.search(r"TCONF[:\s]*(.+)", joined)
                            if cm:
                                conf_reasons[cur] = cm.group(1).strip()[:110]
                        elif rc == 0 and not re.search(r"TFAIL|TBROK", joined):
                            results[cur] = "pass"
                        else:
                            results[cur] = "fail"
                            fm = re.search(r"(?:TFAIL|TBROK)[:\s]*(.+)", joined)
                            if fm:
                                fail_reasons[cur] = fm.group(1).strip()[:140]
                        cur, body = None, []
                    else:
                        cur, body = m.group(1), []
                elif cur is not None:
                    body.append(ln)

    if not results and summary["total"] > 0:
        summary["mode"] = "syscall_summary"
        for t in raw_confs:
            results[t] = "conf"
        for t in raw_fails:
            results[t] = "fail"
        summary["verbose_complete"] = (len(raw_confs) == summary["conf"]) and (len(raw_fails) == summary["fail"])
    elif results:
        summary["total"] = len(results)
        summary["pass"] = sum(v == "pass" for v in results.values())
        summary["fail"] = sum(v == "fail" for v in results.values())
        summary["conf"] = sum(v == "conf" for v in results.values())
        summary["verbose_complete"] = True
    return results, conf_reasons, fail_reasons, summary


def norm_conf(s):
    s = re.sub(r"\s+", " ", s.lower()).strip()
    s = re.sub(r"tst_[a-z0-9_]+\.c:\d+:\s*", "", s)
    s = re.sub(r"[a-z0-9_]+\.c:\d+:\s*", "", s)
    return s


def diff_ltp(c_path, r_path):
    c_res, c_conf, _, c_sum = parse_ltp_results(c_path)
    r_res, r_conf, r_why, r_sum = parse_ltp_results(r_path)

    if c_sum["mode"] == "syscall_summary" or r_sum["mode"] == "syscall_summary":
        c_fail = {t for t, v in c_res.items() if v == "fail"}
        r_fail = {t for t, v in r_res.items() if v == "fail"}
        c_cf = {t for t, v in c_res.items() if v == "conf"}
        r_cf = {t for t, v in r_res.items() if v == "conf"}

        rust_only_fail = sorted(r_fail - c_fail)
        c_only_fail = sorted(c_fail - r_fail)
        total_mismatch = c_sum["total"] != r_sum["total"]
        verbose_ok = c_sum.get("verbose_complete", False) and r_sum.get("verbose_complete", False)

        # Over an identical test universe U (same total), C_pass - R_pass == (R_fail|R_conf) - (C_fail|C_conf).
        c_pass_rust_not = sorted((r_fail | r_cf) - (c_fail | c_cf)) if (verbose_ok and not total_mismatch) else []
        rust_pass_c_not = sorted((c_fail | c_cf) - (r_fail | r_cf)) if (verbose_ok and not total_mismatch) else []

        conf_diff = []
        for t in sorted(c_cf & r_cf):
            cr = norm_conf(c_conf.get(t, ""))
            rr = norm_conf(r_conf.get(t, ""))
            if cr and rr and cr != rr:
                conf_diff.append((t, c_conf.get(t, ""), r_conf.get(t, "")))

        print(
            f"C(total={c_sum['total']} pass={c_sum['pass']} fail={c_sum['fail']} conf={c_sum['conf']}) "
            f"vs LaneB(total={r_sum['total']} pass={r_sum['pass']} fail={r_sum['fail']} conf={r_sum['conf']}) "
            f"[syscall-summary{'-nonverbose' if not verbose_ok else ''}]"
        )
        print(f"  RUST_FAILS - C_FAILS ({len(rust_only_fail)}): {rust_only_fail}")
        print(f"  C_FAILS - RUST_FAILS ({len(c_only_fail)}): {c_only_fail}")
        if total_mismatch:
            print(f"  TOTAL_MISMATCH: C={c_sum['total']} != LaneB={r_sum['total']}")
        if not verbose_ok:
            print("  NOTE: non-verbose syscall log (missing AVOS_LTP_CONF lines; re-run with LTP_VERBOSE=1 for full C_PASS-RUST_PASS)")
        else:
            print(f"  C_PASS - RUST_PASS   ({len(c_pass_rust_not)}): {c_pass_rust_not}")
            print(f"  RUST_PASS - C_PASS   ({len(rust_pass_c_not)}): {rust_pass_c_not}")
            for t in c_pass_rust_not:
                st = "fail" if t in r_fail else "conf"
                print(f"    reg [{t}]: c=pass rust={st} {r_why.get(t) or r_conf.get(t) or ''}")
        if conf_diff:
            print(f"  CONF_REASON_DIFF ({len(conf_diff)}):")
            for t, cr, rr in conf_diff[:20]:
                print(f"    conf [{t}]: C='{cr}' | Rust='{rr}'")
        ok = (not total_mismatch) and (not rust_only_fail) and (not c_pass_rust_not) and (r_sum["pass"] >= c_sum["pass"])
        if not verbose_ok and ok:
            verdict = "EQUAL_FAILS_ONLY_NONVERBOSE"
        else:
            verdict = "EQUAL" if ok else "GAP"
        print("  D6_VERDICT:", verdict)
        return 0 if (ok and verbose_ok) else 1

    all_tests = sorted(set(c_res) | set(r_res))
    c_pass = {t for t, v in c_res.items() if v == "pass"}
    r_pass = {t for t, v in r_res.items() if v == "pass"}
    c_fail = {t for t, v in c_res.items() if v == "fail"}
    r_fail = {t for t, v in r_res.items() if v == "fail"}

    rust_only_fail = sorted(r_fail - c_fail)
    c_pass_rust_not = sorted(c_pass - r_pass)
    missing_in_rust = sorted(set(c_res) - set(r_res))
    missing_in_c = sorted(set(r_res) - set(c_res))

    conf_diff = []
    for t in all_tests:
        if c_res.get(t) == "conf" and r_res.get(t) == "conf":
            cr = norm_conf(c_conf.get(t, ""))
            rr = norm_conf(r_conf.get(t, ""))
            if cr and rr and cr != rr:
                conf_diff.append((t, c_conf.get(t, ""), r_conf.get(t, "")))

    print(
        f"C(total={len(c_res)} pass={len(c_pass)} fail={len(c_fail)} conf={sum(v=='conf' for v in c_res.values())}) "
        f"vs LaneB(total={len(r_res)} pass={len(r_pass)} fail={len(r_fail)} conf={sum(v=='conf' for v in r_res.values())})"
    )
    print(f"  RUST_FAILS - C_FAILS ({len(rust_only_fail)}): {rust_only_fail}")
    print(f"  C_PASS - RUST_PASS   ({len(c_pass_rust_not)}): {c_pass_rust_not}")
    if missing_in_rust:
        print(f"  MISSING_IN_RUST ({len(missing_in_rust)}): {missing_in_rust[:20]}")
    if missing_in_c:
        print(f"  MISSING_IN_C    ({len(missing_in_c)}): {missing_in_c[:20]}")
    for t in c_pass_rust_not:
        print(f"    reg [{t}]: c=pass rust={r_res.get(t, 'missing')} {r_why.get(t) or r_conf.get(t) or ''}")
    if conf_diff:
        print(f"  CONF_REASON_DIFF ({len(conf_diff)}):")
        for t, cr, rr in conf_diff[:20]:
            print(f"    conf [{t}]: C='{cr}' | Rust='{rr}'")
    ok = bool(c_res) and not rust_only_fail and not c_pass_rust_not and not missing_in_rust
    print("  D6_VERDICT:", "EQUAL" if ok else "GAP")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check-c", help="Validate C baseline serial log")
    ap.add_argument("--check-laneb", help="Validate Lane B baseline serial log")
    ap.add_argument("--sha", default="", help="Expected short HEAD commit hash (7-12 hex chars)")
    ap.add_argument("--qemu-exit", type=int, default=None, help="Explicit QEMU exit code if not logged")
    ap.add_argument("--allow-no-boot", action="store_true", help="For /lt.sh logs without init.sh AVOS_TEST_RESULT")
    ap.add_argument("--allow-dirty", action="store_true", help="Dev-only: allow -dirty kernel banner (incompatible with --sha)")
    ap.add_argument("--require-intree-modules", action="store_true", help="Require 'in-tree modules loaded: 32 of 32' in C log")
    ap.add_argument("--diff-ltp", nargs=2, metavar=("C_LOG", "LANEB_LOG"), help="Compute D6 per-test diff")
    ap.add_argument("--strict-d6", action="store_true", help="Exit 1 on D6 gap")
    args = ap.parse_args()

    if args.allow_dirty and args.sha:
        print("FAIL - --allow-dirty cannot be combined with --sha (official baselines require clean HEAD)")
        return 1

    if args.check_c:
        errs = check_c_log(args.check_c, args.sha, args.qemu_exit, args.allow_no_boot, args.allow_dirty, args.require_intree_modules)
        if errs:
            print("FAIL - invalid C baseline log:")
            for e in errs:
                print(f"  {e}")
            return 1
        print(f"VALID_C_BASELINE: {args.check_c}")
        return 0

    if args.check_laneb:
        errs = check_laneb_log(args.check_laneb, args.sha, args.qemu_exit, args.allow_no_boot, args.allow_dirty)
        if errs:
            print("FAIL - invalid Lane B baseline log:")
            for e in errs:
                print(f"  {e}")
            return 1
        print(f"VALID_LANEB_BASELINE: {args.check_laneb}")
        return 0

    if args.diff_ltp:
        rc = diff_ltp(args.diff_ltp[0], args.diff_ltp[1])
        return rc if args.strict_d6 else 0

    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
