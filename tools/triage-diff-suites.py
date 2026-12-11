#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Group diff-suites regressions (stock PASS, Levia not PASS) by test binary.

Reads the report written by tools/diff-suites.py and the per-shard console
logs, and prints a markdown table: per binary the number of regressions by
Levia status (FAIL / SKIP / MISSING), the suite exit code (124 = the binary
hit its timeout, so later cases are MISSING), and the distinct gtest/kselftest
failure messages, so a root cause can be written next to each group.

  python3 tools/triage-diff-suites.py [--report R] [--logs DIR] [--root-causes F] [--out triage.md]

--root-causes takes a JSON map {"<suite>:<binary>": "root cause text"}; the
text is printed in the table. Groups without one are listed as "untriaged";
entries that say "Not yet analysed" anywhere also count as untriaged.
This tool never marks anything as expected: diff-suites.py --xfail is the only
allowlist, and it takes only entries with written root causes.
"""
import argparse
import collections
import json
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM = os.path.join(REPO, ".build", "vm")


def parse_logs(log_dir, prefix):
    out = {}
    if not os.path.isdir(log_dir):
        return out
    for fn in sorted(os.listdir(log_dir)):
        if not (fn.startswith(prefix) and fn.endswith(".log")):
            continue
        cur, buf = None, []
        with open(os.path.join(log_dir, fn), errors="replace") as f:
            for line in f:
                m = re.match(r"=== SUITE_BEGIN (\S+) ===", line)
                if m:
                    cur, buf = m.group(1), []
                    continue
                m = re.match(r"=== SUITE_END (\S+) rc=(\S+) ===", line)
                if m and cur:
                    out[cur] = (buf, m.group(2))
                    cur = None
                    continue
                if cur:
                    buf.append(line.rstrip("\n"))
    return out


def failure_messages(buf, limit=6):
    msgs, seen = [], set()
    for i, line in enumerate(buf):
        if "Failure" in line or re.match(r"#\s+\S+\.c:\d+:", line):
            text = " ".join(x.strip() for x in buf[i:i + 3] if x.strip())
            text = re.sub(r"/var/tmp/levia-suites-build/\S*/", "", text)
            key = re.sub(r"\d+", "N", text)[:160]
            if key in seen:
                continue
            seen.add(key)
            msgs.append(text[:220])
            if len(msgs) >= limit:
                break
    return msgs


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--report", default=os.path.join(VM, "diff-suites-report.json"))
    ap.add_argument("--logs", default=os.path.join(VM, "diff-suites"))
    ap.add_argument("--root-causes", default="")
    ap.add_argument("--out", default="")
    args = ap.parse_args()

    rep = json.load(open(args.report))
    causes = json.load(open(args.root_causes)) if args.root_causes else {}
    logs = parse_logs(args.logs, "levia_shard_")

    groups = collections.defaultdict(collections.Counter)
    for cid, st in rep.get("unexpected_regressions", []):
        suite, rest = cid.split(":", 1)
        binary = rest.split("::")[0]
        groups[f"{suite}:{binary}"][st] += 1

    lines = [
        f"# diff-suites regression triage",
        "",
        f"Report: `{os.path.relpath(args.report, REPO)}`: {rep.get('total_cases')} cases, "
        f"{rep.get('parity_pass')} parity PASS, {len(rep.get('unexpected_regressions', []))} regressions "
        f"(stock PASS, Levia not PASS), {rep.get('documented_xfails', 0) if isinstance(rep.get('documented_xfails'), int) else len(rep.get('documented_xfails', []))} documented xfails, "
        f"{len(rep.get('panics', []))} panics.",
        "",
        "| Binary | Regressions | Levia status | rc | Root cause | Distinct failures (first 6) |",
        "| --- | ---: | --- | --- | --- | --- |",
    ]
    untriaged = 0
    for key, cnt in sorted(groups.items(), key=lambda kv: -sum(kv[1].values())):
        buf, rc = logs.get(key, ([], "?"))
        msgs = failure_messages(buf)
        cause = causes.get(key)
        if not cause:
            untriaged += sum(cnt.values())
            cause = "untriaged"
        elif "not yet analysed" in cause.lower():
            # the entry names symptoms but (some of) the cause is unknown:
            # its regressions are still untriaged
            untriaged += sum(cnt.values())
        st = ", ".join(f"{k} {v}" for k, v in cnt.most_common())
        cell = "<br>".join(m.replace("|", "\\|") for m in msgs) or "(no failure text; see rc)"
        lines.append(f"| `{key}` | {sum(cnt.values())} | {st} | {rc} | {cause} | {cell} |")
    lines += ["", f"Untriaged regressions: {untriaged}."]
    text = "\n".join(lines) + "\n"
    if args.out:
        with open(args.out, "w") as f:
            f.write(text)
        print(f"wrote {args.out}: {len(groups)} groups, {untriaged} untriaged regressions")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
