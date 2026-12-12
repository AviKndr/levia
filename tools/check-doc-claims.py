#!/usr/bin/env python3
"""Keep README.md's tree numbers measured, not hand-maintained (PLAN A9.2.1).

The block between the markers below is generated from the tree:

    <!-- tree-stats:begin -->  ...  <!-- tree-stats:end -->

  tools/check-doc-claims.py            # exit 1 if README's block is stale
  tools/check-doc-claims.py --write    # regenerate the block in place
  tools/check-doc-claims.py --print    # print the block

Sources: git ls-files (files and lines), the BUILD.bazel files (targets),
tools/check-verus.py --static-only (Verus source audit) and
tools/check-unsafe-budget.py (unsafe accounting). Verus *run* results are not
here: they come from a Verus run, whose log the README links.
"""
from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
BEGIN = "<!-- tree-stats:begin -->"
END = "<!-- tree-stats:end -->"


def sh(*args: str) -> str:
    r = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    return r.stdout + r.stderr


def tree_files() -> list[str]:
    out = sh("git", "ls-files", "-co", "--exclude-standard", "--", "levia_kernel")
    return [f for f in out.splitlines() if f.endswith(".rs") and (ROOT / f).is_file()]


def is_test_file(path: str) -> bool:
    parts = path.split("/")
    return any(p in ("tests", "test") for p in parts[:-1]) or parts[-1] in ("tests.rs", "test.rs") \
        or parts[-1].endswith("_tests.rs") or parts[-1].startswith("test_")


def count_targets(kind: str) -> int:
    n = 0
    pat = re.compile(r"^\s*" + kind + r"\(", re.M)
    for b in (ROOT / "levia_kernel").rglob("BUILD.bazel"):
        n += len(pat.findall(b.read_text(errors="replace")))
    return n


def verus_static() -> dict[str, int]:
    out = sh(sys.executable, "tools/check-verus.py", "--static-only")
    m = re.search(r"^STATIC (.*)$", out, re.M)
    if not m or "STATIC CLEAN" not in out:
        sys.exit("check-doc-claims: tools/check-verus.py --static-only did not report STATIC CLEAN:\n" + out[-2000:])
    v: dict[str, int] = {}
    for k, val in re.findall(r"(\w+)=(\d+)", m.group(1)):
        v[k] = int(val)
    v["proof"] = sum(int(x) for x in re.findall(r"\bproof=\s*(\d+)", out))
    v["spec"] = sum(int(x) for x in re.findall(r"\bspec=\s*(\d+)", out))
    v["crates"] = len(re.findall(r"^\s+\S+\s+exec=", out, re.M))
    return v


def unsafe_stats() -> dict[str, int]:
    out = sh(sys.executable, "tools/check-unsafe-budget.py")
    m = re.search(
        r"CLEAN - (\d+) crates within unsafe budget \((\d+)/\d+ unsafe blocks; Lane B: (\d+)/\d+ unsafe fn, "
        r"(\d+)/\d+ unsafe impl\); (\d+) lines inside unsafe blocks.*?, (\d+) asm",
        out,
    )
    if not m:
        sys.exit("check-doc-claims: tools/check-unsafe-budget.py did not report CLEAN:\n" + out[-2000:])
    keys = ("crates", "blocks", "fns", "impls", "lines", "asm")
    return dict(zip(keys, (int(x) for x in m.groups())))


def check_unsafe_table(text: str) -> list[str]:
    """README's per-crate unsafe ceiling table must match unsafe-budget.policy."""
    policy: dict[str, str] = {}
    for line in (ROOT / "levia_kernel" / "unsafe-budget.policy").read_text().splitlines():
        f = line.split("#", 1)[0].split()
        if len(f) == 4:
            policy[f[0]] = f"{f[1]} / {f[2]} / {f[3]}"
    rows = dict(re.findall(r"^\| `([\w/]+)` \|[^\n]*\| `(\d+ / \d+ / \d+)` \|$", text, re.M))
    errs = [f"README unsafe table: {k} says {rows.get(k)}, policy says {v}" for k, v in policy.items() if rows.get(k) != v]
    errs += [f"README unsafe table: {k} is not in unsafe-budget.policy" for k in rows if k not in policy]
    return errs


def build_block() -> str:
    files = tree_files()
    lines = 0
    test_files = 0
    for f in files:
        lines += (ROOT / f).read_bytes().count(b"\n")
        test_files += is_test_file(f)
    crate_dirs = sum(1 for d in (ROOT / "levia_kernel" / "crates").iterdir() if (d / "BUILD.bazel").is_file())
    v = verus_static()
    u = unsafe_stats()
    rows = [
        ("Rust source files under `levia_kernel/`", f"{len(files)} ({len(files) - test_files} non-test)"),
        ("Lines in them", f"{lines:,}"),
        ("Subsystem crate directories (`levia_kernel/crates/`)", f"{crate_dirs}"),
        ("Bazel `rust_library` / `rust_test` targets", f"{count_targets('rust_library')} / {count_targets('rust_test')}"),
        ("Crates the Verus gate covers", f"{v['crates']}"),
        ("`exec` functions in `verus!`", f"{v['exec']:,}"),
        ("…of which have no `ensures`", f"{v['exec_no_ensures']:,} (ratchet: may only fall)"),
        ("`ensures` clauses", f"{v['ensures']:,}"),
        ("`proof` / `spec` functions", f"{v['proof']:,} / {v['spec']:,}"),
        ("Named contracts (`verus/contracts.policy`)", f"{v['contracts']}"),
        ("`#[verifier::external_body]` (audited TCB)", f"{v['external_body']}"),
        ("Loops/recursion exempt from `decreases`", f"{v['no_decreases']}"),
        ("`cfg(not(verus_keep_ghost))` sites (code Verus never checks)", f"{v['cfg_not_ghost']} (ratchet: may only fall)"),
        ("`unsafe` blocks / `unsafe fn` / `unsafe impl`", f"{u['blocks']} / {u['fns']} / {u['impls']}"),
        ("Lines inside `unsafe` blocks", f"{u['lines']:,}"),
        ("`asm!` / `global_asm!` lines", f"{u['asm']:,}"),
    ]
    body = ["| Measure | Value |", "|---|---|"] + [f"| {a} | {b} |" for a, b in rows]
    return "\n".join(
        [BEGIN, "<!-- generated by tools/check-doc-claims.py --write; CI fails if stale -->", *body, END]
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--write", action="store_true")
    g.add_argument("--print", action="store_true")
    a = ap.parse_args()
    block = build_block()
    if a.print:
        print(block)
        return 0
    text = README.read_text()
    m = re.search(re.escape(BEGIN) + r".*?" + re.escape(END), text, re.S)
    if not m:
        print(f"check-doc-claims: {README.name} has no {BEGIN} ... {END} block", file=sys.stderr)
        return 1
    if a.write:
        README.write_text(text[: m.start()] + block + text[m.end():])
        print("check-doc-claims: README.md tree-stats block written")
        return 0
    errs = check_unsafe_table(text)
    for e in errs:
        print(f"check-doc-claims: {e}", file=sys.stderr)
    if m.group(0) != block:
        print("check-doc-claims: README.md tree-stats block is stale; run tools/check-doc-claims.py --write",
              file=sys.stderr)
        for old, new in zip(m.group(0).splitlines(), block.splitlines()):
            if old != new:
                print(f"  - {old}\n  + {new}", file=sys.stderr)
        return 1
    if errs:
        return 1
    print("check-doc-claims: README.md tree-stats block and unsafe table match the tree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
