#!/usr/bin/env python3
"""Invariant: per-crate unsafe ceilings (blocks + unsafe fn / unsafe impl) stay within levia_kernel/unsafe-budget.policy."""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POLICY = os.path.join(ROOT, "levia_kernel/unsafe-budget.policy")


_LEX_RE = re.compile(
    r"//[^\n]*"
    r"|/\*"
    r"|b?r(#*)\""
    r"|b?\"(?:\\.|[^\"\\])*\""
    r"|b?'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'",
    re.DOTALL,
)
_BLK_RE = re.compile(r"/\*|\*/")


def strip_comments_and_strings(src):
    out = []
    pos = 0
    n = len(src)
    while pos < n:
        m = _LEX_RE.search(src, pos)
        if not m:
            out.append(src[pos:])
            break
        s, e = m.start(), m.end()
        if s > pos:
            out.append(src[pos:s])
        tok = m.group(0)
        if tok == "/*":
            depth = 1
            cur = e
            while depth > 0:
                bm = _BLK_RE.search(src, cur)
                if not bm:
                    cur = n
                    break
                depth += 1 if bm.group(0) == "/*" else -1
                cur = bm.end()
            out.append(" ")
            pos = cur
        elif m.group(1) is not None:
            end_tok = '"' + ("#" * len(m.group(1)))
            end_idx = src.find(end_tok, e)
            pos = n if end_idx == -1 else end_idx + len(end_tok)
            out.append('""')
        elif tok.startswith("//"):
            pos = e
        elif tok.startswith(('"', 'b"')):
            out.append('""')
            pos = e
        else:
            out.append("''")
            pos = e
    return "".join(out)


CFG_TEST_RE = re.compile(
    r"#\[\s*cfg\s*\(\s*(?:test|all\s*\((?:[^()]|\([^()]*\))*\btest\b(?:[^()]|\([^()]*\))*\))\s*\)\s*\]"
)
CFG_TEST_MOD_RE = re.compile(
    r"#\[\s*cfg\s*\(\s*(?:test|all\s*\((?:[^()]|\([^()]*\))*\btest\b(?:[^()]|\([^()]*\))*\))\s*\)\s*\]\s*mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;"
)
WS_ATTR_RE = re.compile(r"(?:\s|#\[[^\]]*\])+")


def strip_cfg_test_items(src):
    """Strip #[cfg(test)]-annotated items only, preserving production code that follows them."""
    out = []
    i, n = 0, len(src)
    while i < n:
        m = CFG_TEST_RE.search(src, i)
        if not m:
            out.append(src[i:])
            break
        out.append(src[i : m.start()])
        j = m.end()
        wm = WS_ATTR_RE.match(src, j)
        if wm:
            j = wm.end()
        while j < n and src[j] not in "{;":
            j += 1
        if j < n and src[j] == ";":
            i = j + 1
        elif j < n and src[j] == "{":
            depth = 1
            j += 1
            while j < n and depth > 0:
                if src[j] == "{":
                    depth += 1
                elif src[j] == "}":
                    depth -= 1
                j += 1
            i = j
        else:
            i = n
    return "".join(out)


def _test_only_mod_files(cdir):
    skip = {"tests.rs", "pgtable_tests.rs", "slub_tests.rs"}
    for root_name in ("lib.rs", "src/lib.rs", "src/main.rs"):
        rp = os.path.join(cdir, root_name)
        if os.path.isfile(rp):
            txt = strip_comments_and_strings(open(rp, encoding="utf-8").read())
            for m in CFG_TEST_MOD_RE.finditer(txt):
                skip.add(m.group(1) + ".rs")
    return skip


def count_crate_unsafe(cdir):
    blk = ufn = uimp = 0
    skip_files = _test_only_mod_files(cdir)
    for dp, _, fns in os.walk(cdir):
        for fn in sorted(fns):
            if not fn.endswith(".rs") or fn in skip_files:
                continue
            raw = open(os.path.join(dp, fn), encoding="utf-8").read()
            cleaned = strip_cfg_test_items(strip_comments_and_strings(raw))
            blk += len(re.findall(r"\bunsafe\s*\{", cleaned))
            ufn += len(re.findall(r"\bunsafe\s+(?:const\s+)?(?:extern(?:\s+\"[^\"]*\")?\s+)?fn\b", cleaned))
            uimp += len(re.findall(r"\bunsafe\s+impl\b", cleaned))
    return blk, ufn, uimp


def read_policy():
    pol = {}
    for ln in open(POLICY, encoding="utf-8"):
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        parts = ln.split()
        if len(parts) == 2:
            pol[parts[0]] = (int(parts[1]), None, None)
        elif len(parts) == 4:
            pol[parts[0]] = (int(parts[1]), int(parts[2]), int(parts[3]))
        else:
            raise ValueError(f"bad policy line: {ln}")
    return pol


def main():
    if not os.path.exists(POLICY):
        print(f"FAIL - missing {POLICY}")
        return 1
    pol = read_policy()
    rk = os.path.join(ROOT, "levia_kernel")
    actual = {}
    for d in sorted(glob.glob(os.path.join(rk, "crates/*"))) + [os.path.join(rk, "vdso"), os.path.join(rk, "image")]:
        if os.path.isdir(d):
            rel = os.path.relpath(d, rk)
            actual[rel] = count_crate_unsafe(d)

    errs = []
    for k in sorted(set(actual) - set(pol)):
        errs.append(f"crate {k} ({actual[k][0]} unsafe blocks) is missing from unsafe-budget.policy")
    for k in sorted(set(pol) - set(actual)):
        errs.append(f"stale crate {k} in unsafe-budget.policy")
    for k, (blk, ufn, uimp) in sorted(actual.items()):
        if k not in pol:
            continue
        pblk, pfn, pimp = pol[k]
        if blk > pblk:
            errs.append(f"{k}: {blk} unsafe blocks exceeds ceiling {pblk}")
        if pfn is not None and ufn > pfn:
            errs.append(f"{k}: {ufn} unsafe fn exceeds ceiling {pfn}")
        if pimp is not None and uimp > pimp:
            errs.append(f"{k}: {uimp} unsafe impl exceeds ceiling {pimp}")

    if errs:
        print("FAIL - unsafe budget violated:")
        for e in errs:
            print(f"  {e}")
        return 1

    total_blk = sum(v[0] for v in actual.values())
    ceil_blk = sum(v[0] for v in pol.values())
    laneb_fn = sum(actual[k][1] for k, v in pol.items() if v[1] is not None and k in actual)
    laneb_fn_ceil = sum(v[1] for v in pol.values() if v[1] is not None)
    laneb_imp = sum(actual[k][2] for k, v in pol.items() if v[2] is not None and k in actual)
    laneb_imp_ceil = sum(v[2] for v in pol.values() if v[2] is not None)
    print(
        f"CLEAN - {len(actual)} crates within unsafe budget "
        f"({total_blk}/{ceil_blk} unsafe blocks; Lane B: {laneb_fn}/{laneb_fn_ceil} unsafe fn, {laneb_imp}/{laneb_imp_ceil} unsafe impl)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
