#!/usr/bin/env python3
"""Invariant: all Lane B crates verify with 0 errors, enforce per-crate outside_verus_fn &
external_body ratchets, match tcb-manifest.policy, forbid assume/admit, and validate global size_of."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POLICY = os.path.join(ROOT, "levia_kernel/verus/verus-crates.policy")
TCB_MANIFEST = os.path.join(ROOT, "levia_kernel/verus/tcb-manifest.policy")
CONTRACTS_POLICY = os.path.join(ROOT, "levia_kernel/verus/contracts.policy")
DEFAULT_VERUS = os.path.expanduser("~/.local/verus/verus-arm64-macos/verus")
DEFAULT_CACHE_DIR = os.path.expanduser("~/.cache/levia-verus/v2")
CACHE_SCHEMA_VERSION = "v2"
EXTERNAL_BODY_MAX = 14
UNCALLED_TRANSITIVE_MAX = 255  # standalone levia_kernel baseline without Lane A tokens
NO_DECREASES_MAX = 218
# Honest-reporting ratchets (PLAN A8.1): bodies Verus never sees, and exec fns
# inside verus! that carry no ensures. Measured 2026-12-10; may only go down.
CFG_NOT_GHOST_MAX = 588  # ratchet: never increase (measured 2026-12-10)
EXEC_NO_ENSURES_MAX = 7153  # ratchet: never increase (measured 2026-12-10, after batches 7-8)

ENSURES_RE = re.compile(r"(?m)^[ \t]*ensures\b")
REQUIRES_RE = re.compile(r"(?m)^[ \t]*requires\b")

FN_RE = re.compile(
    r"(?m)^[ \t]*(?:pub(?:\s*\([^)]*\))?\s+)?"
    r"(?:(open|closed)\s+)?(?:(spec|proof|exec)\s+)?"
    r"(?:(unsafe)\s+)?(?:(const)\s+)?(?:extern(?:\s+\"[^\"]*\")?\s+)?"
    r"fn\s+([A-Za-z_][A-Za-z0-9_]*)\b"
)
CONST_RE = re.compile(r"(?m)^[ \t]*(?:pub(?:\s*\([^)]*\))?\s+)?const\s+[A-Za-z_][A-Za-z0-9_]*\s*:")
EXT_BODY_RE = re.compile(r"#\[\s*verifier::external_body\s*\]")
NO_DECREASES_RE = re.compile(r"#\[\s*verifier::exec_allows_no_decreases_clause\s*\]")
CFG_NOT_GHOST_RE = re.compile(r"cfg\s*\(\s*not\s*\(\s*verus_keep_ghost\s*\)\s*\)")
ENSURES_WORD_RE = re.compile(r"\bensures\b")
FORBIDDEN_VERUS_RE = re.compile(r"\b(assume|admit|assume_specification)\b|#\[\s*verifier::external\s*\]")
GLOBAL_SIZEOF_RE = re.compile(r"\bglobal\s+size_of\s+([A-Za-z_][A-Za-z0-9_:]*)\s*==\s*([0-9_]+)\s*;")
IDENT_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\b")


_LEX_RE = re.compile(
    r"//[^\n]*"
    r"|/\*"
    r"|b?r(#*)\""
    r"|b?\"(?:\\.|[^\"\\])*\""
    r"|b?'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'",
    re.DOTALL,
)
_BLK_RE = re.compile(r"/\*|\*/")


def _blank_preserving_newlines(span):
    if "\n" not in span:
        return " " * len(span)
    return "\n".join(" " * len(part) for part in span.split("\n"))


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
            out.append(_blank_preserving_newlines(src[s:cur]))
            pos = cur
        elif m.group(1) is not None:
            end_tok = '"' + ("#" * len(m.group(1)))
            end_idx = src.find(end_tok, e)
            end_pos = n if end_idx == -1 else end_idx + len(end_tok)
            out.append(_blank_preserving_newlines(src[s:end_pos]))
            pos = end_pos
        else:
            out.append(_blank_preserving_newlines(tok))
            pos = e
    return "".join(out)


def split_verus_spans(clean):
    spans = []
    pos = 0
    while True:
        m = re.search(r"\bverus!\s*\{", clean[pos:])
        if not m:
            break
        s = pos + m.end()
        depth = 1
        k = s
        n = len(clean)
        while k < n and depth > 0:
            if clean[k] == "{":
                depth += 1
            elif clean[k] == "}":
                depth -= 1
            k += 1
        spans.append((s, k - 1))
        pos = k
    in_parts = [clean[a:b] for a, b in spans]
    out_parts = []
    last = 0
    for a, b in spans:
        out_parts.append(clean[last:a])
        last = b
    out_parts.append(clean[last:])
    return spans, "\n".join(in_parts), "\n".join(out_parts)


def parse_contracts_policy():
    if not os.path.exists(CONTRACTS_POLICY):
        raise ValueError(f"missing contracts policy {CONTRACTS_POLICY}")
    crate_mins = {}
    named_contracts = []
    for ln in open(CONTRACTS_POLICY, encoding="utf-8"):
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        parts = shlex.split(ln)
        if parts[0] == "crate" and len(parts) == 5:
            cr = parts[1]
            kv = {}
            for p in parts[2:]:
                k, v = p.split("=", 1)
                kv[k] = int(v)
            crate_mins[cr] = (kv["min_ensures"], kv["min_proof"], kv["min_spec"])
        elif parts[0] == "contract" and len(parts) == 5:
            cat, cr, rel_f, fn_name = parts[1], parts[2], parts[3], parts[4]
            if cat not in ("security", "abi", "correctness", "speed"):
                raise ValueError(f"bad contract category {cat!r} in {CONTRACTS_POLICY}")
            named_contracts.append((cat, cr, rel_f, fn_name))
        else:
            raise ValueError(f"bad contracts.policy line: {ln}")
    return crate_mins, named_contracts


def verify_named_contract(rk, cr, rel_f, fn_name):
    path = os.path.join(rk, cr, rel_f)
    if not os.path.isfile(path):
        return f"missing file for contract {cr}/{rel_f}::{fn_name}"
    clean = strip_comments_and_strings(open(path, encoding="utf-8").read())
    _, in_txt, _ = split_verus_spans(clean)
    pat = re.compile(
        r"(?m)^[ \t]*(?:pub(?:\s*\([^)]*\))?\s+)?"
        r"(?:(?:open|closed)\s+)?(?:(?:spec|proof|exec)\s+)?"
        r"(?:unsafe\s+)?(?:const\s+)?(?:extern(?:\s+\"[^\"]*\")?\s+)?"
        rf"fn\s+{re.escape(fn_name)}\b"
    )
    m = pat.search(in_txt)
    if not m:
        return f"missing verus! fn for contract {cr}/{rel_f}::{fn_name}"
    # Scan from fn signature to opening body brace '{' (tracking parens/brackets/angles).
    pos = m.end()
    n = len(in_txt)
    depth_p = depth_b = depth_a = 0
    while pos < n:
        ch = in_txt[pos]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "<":
            depth_a += 1
        elif ch == ">":
            if pos > 0 and in_txt[pos - 1] in ("-", "="):
                pass
            else:
                depth_a = max(0, depth_a - 1)
        elif ch == "{" and depth_p == 0 and depth_b == 0:
            # Verify it is not inside an ensures/requires block expression like `({ ... })`
            # by checking whether we already saw `ensures` and non-empty body before a top-level `{`
            # at start-of-line.
            ls = in_txt.rfind("\n", 0, pos)
            if ls == -1 or in_txt[ls + 1 : pos].strip() == "" or in_txt[ls + 1 : pos].strip().startswith("where") or ")" in in_txt[ls + 1 : pos]:
                break
        pos += 1
    sig = in_txt[m.start() : pos]
    em = re.search(r"\bensures\b(.*)", sig, re.DOTALL)
    if not em:
        return f"contract {cr}/{rel_f}::{fn_name} lacks an ensures clause"
    ens_body = re.sub(r"\s+", " ", em.group(1)).strip().rstrip(",")
    if not ens_body or ens_body == "true":
        return f"contract {cr}/{rel_f}::{fn_name} has a vacuous ensures clause"
    return None


def parse_tcb_manifest():
    if not os.path.exists(TCB_MANIFEST):
        raise ValueError(f"missing TCB manifest {TCB_MANIFEST}")
    items = Counter()
    classes = {}
    for ln in open(TCB_MANIFEST, encoding="utf-8"):
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        parts = shlex.split(ln)
        if len(parts) != 5 or parts[4] not in ("tcb", "debt"):
            raise ValueError(f"bad tcb-manifest line: {ln}")
        key = tuple(parts[:4])
        items[key] += 1
        classes[key] = parts[4]
    return items, classes


def parse_policy():
    entries = []
    for ln in open(POLICY, encoding="utf-8"):
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        parts = shlex.split(ln)
        if len(parts) < 3:
            raise ValueError(f"bad verus policy line: {ln}")
        max_eb = None
        max_out = None
        verus_args = []
        for a in parts[3:]:
            if a.startswith("--max-eb="):
                max_eb = int(a.split("=", 1)[1])
            elif a.startswith("--max-outside="):
                max_out = int(a.split("=", 1)[1])
            else:
                verus_args.append(a)
        if max_eb is None or max_out is None:
            raise ValueError(f"verus policy line missing --max-eb or --max-outside: {ln}")
        entries.append((parts[0], parts[1], int(parts[2]), max_eb, max_out, verus_args))
    return entries


def audit_sources(rk, entries):
    per_crate = {}
    outside_chunks = []
    exec_items = []
    exec_bodies_by_name = {}
    actual_eb = Counter()
    violations = []

    lc_txt = ""

    trait_entry_roots = {
        "drop", "deref", "deref_mut", "clone", "from", "next", "alloc", "dealloc", "write_str",
        "name", "root", "lookup", "getattr", "read", "write", "readdir", "create", "mkdir",
        "unlink", "rmdir", "rename", "symlink", "readlink", "link", "setattr", "statfs",
        "backing_fs", "fs_ctl", "mknod", "truncate", "sync",
    }
    entry_root_names = set()

    for dp, dns, fns in os.walk(rk):
        dns[:] = [d for d in dns if d != "target"]
        for fn in sorted(fns):
            if not fn.endswith(".rs") or fn == "tests.rs":
                continue
            p = os.path.join(dp, fn)
            if os.path.relpath(p, rk) == "crates/sync/vshim.rs":
                continue
            clean = strip_comments_and_strings(open(p, encoding="utf-8").read())
            _, _, out_txt = split_verus_spans(clean)
            outside_chunks.append(out_txt)

    for crate_rel, _, _, max_eb, max_out, _ in entries:
        cdir = os.path.join(rk, crate_rel)
        st = {"exec": 0, "proof": 0, "spec": 0, "const": 0, "ensures": 0, "requires": 0, "external_body": 0, "no_decreases": 0, "outside_fn": 0, "cfg_not_ghost": 0, "exec_no_ensures": 0, "max_eb": max_eb, "max_outside": max_out}
        for dp, dns, fns in os.walk(cdir):
            dns[:] = [d for d in dns if d != "target"]
            for fn in sorted(fns):
                if not fn.endswith(".rs") or fn == "tests.rs":
                    continue
                if crate_rel == "crates/sync" and fn == "vshim.rs":
                    continue
                p = os.path.join(dp, fn)
                rel_p = os.path.relpath(p, ROOT)
                rel_in_crate = os.path.relpath(p, cdir)
                raw = open(p, encoding="utf-8").read()
                clean = strip_comments_and_strings(raw)
                spans, _, out_txt = split_verus_spans(clean)
                st["cfg_not_ghost"] += len(CFG_NOT_GHOST_RE.findall(clean))
                for a, b in spans:
                    seg = clean[a:b]
                    for m in EXT_BODY_RE.finditer(seg):
                        st["external_body"] += 1
                        tail = seg[m.end() : m.end() + 600]
                        im = re.match(
                            r"(?:\s|#\[[^\]]*\])*\s*(?:pub(?:\s*\([^)]*\))?\s+)?"
                            r"(?:(?:open|closed)\s+)?(?:(?:spec|proof|exec)\s+)?"
                            r"(?:unsafe\s+)?(?:const\s+)?(?:extern(?:\s+\"[^\"]*\")?\s+)?"
                            r"(fn|struct|enum|type|trait)\s+([A-Za-z_][A-Za-z0-9_]*)",
                            tail,
                        )
                        kind, iname = (im.group(1), im.group(2)) if im else ("?", "?")
                        actual_eb[(crate_rel, rel_in_crate, kind, iname)] += 1
                    st["no_decreases"] += len(NO_DECREASES_RE.findall(seg))
                    for am in FORBIDDEN_VERUS_RE.finditer(seg):
                        # Ignore harmless word occurrences like assume inside identifiers? \b handles that.
                        line = clean[: a + am.start()].count("\n") + 1
                        violations.append(f"{rel_p}:{line}: forbidden {am.group(0)} inside verus!")
                    for gm in GLOBAL_SIZEOF_RE.finditer(seg):
                        tname, tsz = gm.group(1), gm.group(2).replace("_", "")
                        if tname != "usize":
                            has_lc = bool(re.search(rf"check_size!\(\s*{re.escape(tname)}\s*,", lc_txt))
                            has_assert = bool(re.search(rf"size_of::<(?:[A-Za-z0-9_]+::)?{re.escape(tname)}>\(\)\s*==\s*{re.escape(tsz)}", out_txt))
                            if not has_lc and not has_assert:
                                line = clean[: a + gm.start()].count("\n") + 1
                                violations.append(f"{rel_p}:{line}: global size_of {tname} == {tsz} lacks compile-time size_of/layout_check assertion")
                    fn_matches = list(FN_RE.finditer(seg))
                    for idx, fm in enumerate(fn_matches):
                        kind = fm.group(2)
                        name = fm.group(5)
                        if kind == "spec":
                            st["spec"] += 1
                        elif kind == "proof":
                            st["proof"] += 1
                        else:
                            st["exec"] += 1
                            exec_items.append((crate_rel, rel_p, name))
                            body_open = seg.find("{", fm.end())
                            sig_end = body_open if body_open != -1 else len(seg)
                            semi = seg.find(";", fm.end())
                            if semi != -1 and semi < sig_end:
                                sig_end = semi
                            if not ENSURES_WORD_RE.search(seg[fm.end() : sig_end]):
                                st["exec_no_ensures"] += 1
                            pstart = fm.start()
                            while pstart > 0 and seg[pstart - 1] not in "{};":
                                pstart -= 1
                            hdr_ctx = seg[pstart : fm.end()]
                            if (
                                name in trait_entry_roots
                                or re.search(
                                    r"\b(?:no_mangle|export_name|panic_handler|alloc_error_handler|extern)\b",
                                    hdr_ctx,
                                )
                            ):
                                entry_root_names.add(name)
                            next_start = fn_matches[idx + 1].start() if idx + 1 < len(fn_matches) else len(seg)
                            exec_bodies_by_name.setdefault(name, []).append(seg[fm.end() : next_start])
                    st["const"] += len(CONST_RE.findall(seg))
                    st["ensures"] += len(ENSURES_RE.findall(seg))
                    st["requires"] += len(REQUIRES_RE.findall(seg))
                st["outside_fn"] += len(FN_RE.findall(out_txt))
        per_crate[crate_rel] = st
        if st["external_body"] > max_eb:
            violations.append(f"{crate_rel}: external_body count {st['external_body']} exceeds policy max {max_eb}")
        if st["outside_fn"] > max_out:
            violations.append(f"{crate_rel}: outside_verus_fn count {st['outside_fn']} exceeds ratchet max {max_out}")

    manifest_items, manifest_classes = parse_tcb_manifest()
    if actual_eb != manifest_items:
        for k in sorted((actual_eb - manifest_items).keys()):
            violations.append(f"unlisted #[verifier::external_body]: {k[0]} {k[1]} {k[2]} {k[3]}")
        for k in sorted((manifest_items - actual_eb).keys()):
            violations.append(f"stale entry in tcb-manifest.policy (missing in source): {k[0]} {k[1]} {k[2]} {k[3]}")

    outside_idents = set()
    for chunk in outside_chunks:
        outside_idents.update(IDENT_RE.findall(chunk))

    direct_uncalled = []
    called_exec_names = set()
    for crate_rel, rel_p, name in exec_items:
        if name in outside_idents or name in entry_root_names:
            called_exec_names.add(name)
        else:
            direct_uncalled.append((crate_rel, rel_p, name))

    reach = set(called_exec_names)
    frontier = list(called_exec_names)
    while frontier:
        cur = frontier.pop()
        for body in exec_bodies_by_name.get(cur, ()):
            for tok in IDENT_RE.findall(body):
                if tok in exec_bodies_by_name and tok not in reach:
                    reach.add(tok)
                    frontier.append(tok)
    transitive_uncalled = [(c, p, n) for (c, p, n) in exec_items if n not in reach]

    totals = {k: sum(st[k] for st in per_crate.values()) for k in ("exec", "proof", "spec", "const", "ensures", "requires", "external_body", "outside_fn", "no_decreases", "cfg_not_ghost", "exec_no_ensures")}
    totals["tcb_eb"] = sum(actual_eb[k] for k in actual_eb if manifest_classes.get(k) == "tcb")
    totals["debt_eb"] = sum(actual_eb[k] for k in actual_eb if manifest_classes.get(k) == "debt")

    crate_mins, named_contracts = parse_contracts_policy()
    totals["contracts_total"] = len(named_contracts)
    totals["contracts_by_cat"] = Counter(cat for cat, _, _, _ in named_contracts)
    for cr, (min_e, min_p, min_s) in crate_mins.items():
        if cr not in per_crate:
            violations.append(f"contracts.policy references unknown crate {cr}")
            continue
        st = per_crate[cr]
        if st["ensures"] < min_e:
            violations.append(f"{cr}: ensures count {st['ensures']} < contracts.policy min_ensures={min_e}")
        if st["proof"] < min_p:
            violations.append(f"{cr}: proof fn count {st['proof']} < contracts.policy min_proof={min_p}")
        if st["spec"] < min_s:
            violations.append(f"{cr}: spec fn count {st['spec']} < contracts.policy min_spec={min_s}")
    for cat, cr, rel_f, fn_name in named_contracts:
        cerr = verify_named_contract(rk, cr, rel_f, fn_name)
        if cerr:
            violations.append(f"[{cat}] {cerr}")

    if totals["external_body"] > EXTERNAL_BODY_MAX:
        violations.append(f"#[verifier::external_body] count {totals['external_body']} exceeds global ceiling {EXTERNAL_BODY_MAX}")
    if CFG_NOT_GHOST_MAX is not None and totals["cfg_not_ghost"] > CFG_NOT_GHOST_MAX:
        violations.append(f"cfg(not(verus_keep_ghost)) unverified bodies {totals['cfg_not_ghost']} exceeds ratchet {CFG_NOT_GHOST_MAX}")
    if EXEC_NO_ENSURES_MAX is not None and totals["exec_no_ensures"] > EXEC_NO_ENSURES_MAX:
        violations.append(f"verus! exec fns without ensures {totals['exec_no_ensures']} exceeds ratchet {EXEC_NO_ENSURES_MAX}")
    if totals["no_decreases"] > NO_DECREASES_MAX:
        violations.append(f"#[verifier::exec_allows_no_decreases_clause] count {totals['no_decreases']} exceeds global ceiling {NO_DECREASES_MAX}")
    if len(transitive_uncalled) > UNCALLED_TRANSITIVE_MAX:
        violations.append(f"uncalled verus! exec fns {len(transitive_uncalled)} exceeds ratchet ceiling {UNCALLED_TRANSITIVE_MAX}")

    return per_crate, totals, direct_uncalled, transitive_uncalled, violations


def find_verus():
    env = os.environ.get("VERUS_BIN")
    if env and os.path.isfile(env) and os.access(env, os.X_OK):
        return env
    if os.path.isfile(DEFAULT_VERUS) and os.access(DEFAULT_VERUS, os.X_OK):
        return DEFAULT_VERUS
    return shutil.which("verus")


def crate_name_for(crate_rel, args):
    for a in args:
        if a.startswith("--crate-name="):
            return a.split("=", 1)[1]
    base = os.path.basename(crate_rel.rstrip("/"))
    return "avos_image" if base == "image" else base.replace("-", "_")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def toolchain_fingerprint(verus_bin):
    real = os.path.realpath(verus_bin)
    vdir = os.path.dirname(real)
    h = hashlib.sha256()
    h.update(f"schema={CACHE_SCHEMA_VERSION}\n".encode())
    h.update(f"verus={real}\n".encode())
    for fname in (
        "version.json",
        "verus",
        "rust_verify",
        "z3",
        "vstd.vir",
        "libvstd.rlib",
        "libverus_builtin.rlib",
    ):
        p = os.path.join(vdir, fname)
        if os.path.isfile(p):
            st = os.stat(p)
            h.update(f"{fname}:{st.st_size}:{st.st_mtime_ns}\n".encode())
            if fname == "version.json":
                h.update(open(p, "rb").read())
    return h.hexdigest()


def crate_input_digest(rk, crate_rel, entry_rel, cname, is_lib, extra_args, env_overrides, dep_hashes, tc_fp):
    h = hashlib.sha256()
    h.update(f"tc={tc_fp}\ncrate={crate_rel}\nentry={entry_rel}\ncname={cname}\nis_lib={is_lib}\n".encode())
    h.update(f"args={json.dumps(extra_args)}\n".encode())
    for k in sorted(env_overrides):
        v = env_overrides[k]
        if v and os.path.isfile(v):
            h.update(f"envfile:{k}={sha256_file(v)}\n".encode())
        else:
            h.update(f"env:{k}={v}\n".encode())
    for d in sorted(dep_hashes):
        h.update(f"dep:{d}={dep_hashes[d]}\n".encode())
    cdir = os.path.join(rk, crate_rel)
    for dp, dns, fns in os.walk(cdir):
        dns[:] = sorted(d for d in dns if d != "target")
        for fn in sorted(fns):
            if not fn.endswith(".rs") or fn == "tests.rs":
                continue
            p = os.path.join(dp, fn)
            rel = os.path.relpath(p, cdir)
            h.update(f"src:{rel}\n".encode())
            h.update(sha256_file(p).encode())
            h.update(b"\n")
    return h.hexdigest()


def parse_entry_spec(rk, entry):
    crate_rel, entry_rel, min_v, max_eb, max_out, raw_args = entry
    deps = []
    extra_args = []
    no_export = False
    env_overrides = {}
    for a in raw_args:
        if a.startswith("--deps="):
            deps.extend([d for d in a.split("=", 1)[1].split(",") if d])
        elif a == "--no-export":
            no_export = True
        elif a.startswith("--env="):
            kv = a.split("=", 1)[1]
            k, v = kv.split("=", 1)
            env_overrides[k] = v.replace("$ROOT", ROOT)
        else:
            extra_args.append(a)
    if crate_rel == "image" and "AVOS_VDSO_SO" not in env_overrides:
        env_overrides["AVOS_VDSO_SO"] = os.path.join(ROOT, "bazel-bin/levia_kernel/vdso/vdso.so")
    cname = crate_name_for(crate_rel, extra_args)
    is_lib = (not no_export) and any(a == "--crate-type=lib" or a == "--crate-type=rlib" for a in extra_args)
    return {
        "crate_rel": crate_rel,
        "entry_rel": entry_rel,
        "entry_path": os.path.join(rk, crate_rel, entry_rel),
        "min_v": min_v,
        "max_eb": max_eb,
        "max_out": max_out,
        "deps": deps,
        "extra_args": extra_args,
        "env_overrides": env_overrides,
        "cname": cname,
        "is_lib": is_lib,
    }


def select_target_closure(specs, target_crate):
    by_key = {}
    for sp in specs:
        by_key[sp["crate_rel"]] = sp
        by_key[sp["cname"]] = sp
        by_key[os.path.basename(sp["crate_rel"].rstrip("/"))] = sp
    if target_crate not in by_key:
        raise ValueError(f"unknown crate {target_crate!r}; valid: {[s['crate_rel'] for s in specs]}")
    need = set()
    stack = [by_key[target_crate]["cname"]]
    while stack:
        c = stack.pop()
        if c in need:
            continue
        need.add(c)
        for d in by_key[c]["deps"]:
            stack.append(d)
    return [sp for sp in specs if sp["cname"] in need], by_key[target_crate]["cname"]


def verify_one_crate(
    sp,
    rk,
    verus,
    tmpdir,
    tc_fp,
    exported,
    dep_digests,
    num_threads,
    use_cache,
    cache_dir,
    verify_module=None,
    verify_only_module=None,
    verify_function=None,
    show_time=False,
    time_expanded=False,
    verbose=False,
    short_errors=False,
    full_errors=False,
):
    crate_rel = sp["crate_rel"]
    cname = sp["cname"]
    entry_path = sp["entry_path"]
    is_lib = sp["is_lib"]
    if not os.path.exists(entry_path):
        return (crate_rel, cname, None, f"{crate_rel}: missing entry {entry_path}", 0.0, False, None)

    env = os.environ.copy()
    for k, v in sp["env_overrides"].items():
        if k == "AVOS_VDSO_SO" and not os.path.exists(v):
            return (
                crate_rel,
                cname,
                None,
                f"{crate_rel}: missing {v} (run bazel build //levia_kernel/vdso:vdso_so)",
                0.0,
                False,
                None,
            )
        env[k] = v

    partial_mod = bool(verify_module or verify_only_module or verify_function)
    digest = crate_input_digest(
        rk,
        crate_rel,
        sp["entry_rel"],
        cname,
        is_lib,
        sp["extra_args"],
        sp["env_overrides"],
        {d: dep_digests[d] for d in sp["deps"]},
        tc_fp,
    )
    c_entry_dir = os.path.join(cache_dir, f"{cname}-{digest[:24]}")
    vir_out = os.path.join(tmpdir, f"{cname}.vir")
    rmeta_out = os.path.join(tmpdir, f"lib{cname}.rlib")

    t0 = time.monotonic()
    if use_cache and not partial_mod and os.path.isdir(c_entry_dir):
        meta_path = os.path.join(c_entry_dir, "meta.json")
        c_vir = os.path.join(c_entry_dir, f"{cname}.vir")
        c_rlib = os.path.join(c_entry_dir, f"lib{cname}.rlib")
        if os.path.isfile(meta_path) and (not is_lib or (os.path.isfile(c_vir) and os.path.isfile(c_rlib))):
            try:
                meta = json.load(open(meta_path, encoding="utf-8"))
                verified = int(meta["verified"])
                if verified >= sp["min_v"]:
                    if is_lib:
                        shutil.copy2(c_vir, vir_out)
                        shutil.copy2(c_rlib, rmeta_out)
                    dep_sig = f"{digest}:{sha256_file(vir_out)}:{sha256_file(rmeta_out)}" if is_lib else None
                    return (crate_rel, cname, verified, None, time.monotonic() - t0, True, (vir_out, rmeta_out, dep_sig) if is_lib else None)
            except Exception:
                pass

    cmd = [verus, "--triggers-mode=silent", "-L", f"dependency={tmpdir}"]
    if short_errors:
        cmd.append("--error-format=short")
    if num_threads and num_threads > 1:
        cmd.append(f"--num-threads={num_threads}")
    if show_time:
        cmd.append("--time")
    if time_expanded:
        cmd.append("--time-expanded")
    if verify_module:
        cmd.extend(["--verify-module", verify_module])
    if verify_only_module:
        cmd.extend(["--verify-only-module", verify_only_module])
    if verify_function:
        if not verify_module and not verify_only_module:
            cmd.append("--verify-root")
        cmd.extend(["--verify-function", verify_function])
    if not any(a.startswith("--crate-name=") for a in sp["extra_args"]):
        cmd.append(f"--crate-name={cname}")
    cmd.extend([a for a in sp["extra_args"] if not (partial_mod and a == "--no-cheating")])

    for d in sp["deps"]:
        if d not in exported:
            return (crate_rel, cname, None, f"{crate_rel}: dependency {d!r} not built earlier", 0.0, False, None)
        vir_path, rmeta_path = exported[d]
        cmd.extend(["--import", f"{d}={vir_path}", "--extern", f"{d}={rmeta_path}"])

    if is_lib:
        cmd.extend(["--export", vir_out, "--compile", "-o", rmeta_out])

    cmd.append(entry_path)
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    elapsed = time.monotonic() - t0
    combined = (p.stdout or "") + "\n" + (p.stderr or "")
    m = re.search(r"verification results::\s*(\d+)\s+verified,\s*(\d+)\s+errors", combined)
    if p.returncode != 0 or not m:
        if short_errors or full_errors:
            tail = combined.strip()
        else:
            tail_n = 120 if verbose else 24
            tail = "\n".join(combined.strip().splitlines()[-tail_n:])
        return (crate_rel, cname, None, f"{crate_rel}: verus failed (rc={p.returncode}):\n{tail}", elapsed, False, None)
    verified, nerr = int(m.group(1)), int(m.group(2))
    if nerr != 0:
        if short_errors or full_errors:
            tail = combined.strip()
            return (crate_rel, cname, None, f"{crate_rel}: {nerr} verification error(s):\n{tail}", elapsed, False, None)
        if verbose:
            tail = "\n".join(combined.strip().splitlines()[-120:])
            return (crate_rel, cname, None, f"{crate_rel}: {nerr} verification error(s):\n{tail}", elapsed, False, None)
        return (crate_rel, cname, None, f"{crate_rel}: {nerr} verification error(s)", elapsed, False, None)
    if not partial_mod and verified < sp["min_v"]:
        return (crate_rel, cname, None, f"{crate_rel}: verified={verified} < min_verified={sp['min_v']}", elapsed, False, None)

    if not partial_mod and cache_dir:
        try:
            os.makedirs(cache_dir, exist_ok=True)
            stage = os.path.join(cache_dir, f".tmp-{cname}-{os.getpid()}-{int(time.time()*1e6)}")
            os.makedirs(stage, exist_ok=True)
            if is_lib:
                shutil.copy2(vir_out, os.path.join(stage, f"{cname}.vir"))
                shutil.copy2(rmeta_out, os.path.join(stage, f"lib{cname}.rlib"))
            with open(os.path.join(stage, "meta.json"), "w", encoding="utf-8") as mf:
                json.dump({"verified": verified, "crate_rel": crate_rel, "elapsed_s": round(elapsed, 3)}, mf)
            old_dir = None
            if os.path.exists(c_entry_dir):
                old_dir = os.path.join(cache_dir, f".old-{cname}-{os.getpid()}-{int(time.time()*1e6)}")
                try:
                    os.replace(c_entry_dir, old_dir)
                except OSError:
                    old_dir = None
            try:
                os.replace(stage, c_entry_dir)
            except OSError:
                if old_dir and os.path.exists(old_dir) and not os.path.exists(c_entry_dir):
                    try:
                        os.replace(old_dir, c_entry_dir)
                    except OSError:
                        pass
                shutil.rmtree(stage, ignore_errors=True)
            else:
                if old_dir:
                    shutil.rmtree(old_dir, ignore_errors=True)
        except OSError:
            pass

    if show_time or time_expanded:
        tlines = [
            ln
            for ln in combined.splitlines()
            if "time" in ln.lower() or "verification results::" in ln or "smt-" in ln.lower() or "function " in ln.lower() or ln.strip().endswith("ms")
        ]
        if tlines:
            tail_n = 30 if time_expanded else 3
            sep = "\n  " if time_expanded else " | "
            sys.stderr.write(f"[verus-time {crate_rel}]{sep}" + sep.join(tlines[-tail_n:]) + "\n")

    dep_sig = f"{digest}:{sha256_file(vir_out)}:{sha256_file(rmeta_out)}" if is_lib else None
    return (crate_rel, cname, verified, None, elapsed, False, (vir_out, rmeta_out, dep_sig) if is_lib else None)


def main():
    import tempfile

    default_threads = min(8, max(1, (os.cpu_count() or 4) - 2))
    ap = argparse.ArgumentParser()
    ap.add_argument("--verbose", action="store_true", help="Print per-crate counts, timings, and uncalled Verus exec functions")
    ap.add_argument("--no-cache", action="store_true", help="Disable content-hash cache reads (force fresh Z3 verification)")
    ap.add_argument("--cache-dir", default=os.environ.get("LEVIA_VERUS_CACHE_DIR", os.environ.get("AVOS_VERUS_CACHE_DIR", DEFAULT_CACHE_DIR)), help="Verus content cache directory")
    ap.add_argument("--threads", type=int, default=int(os.environ.get("AVOS_VERUS_THREADS", default_threads)), help="Max concurrent Z3/Verus threads")
    ap.add_argument("--crate", default=None, help="Verify only this crate (and load/verify its dependencies)")
    ap.add_argument("--verify-module", default=None, help="Pass --verify-module=<MOD> to target crate (implies --crate, bypasses cache)")
    ap.add_argument("--verify-only-module", default=None, help="Pass --verify-only-module=<MOD> to target crate (implies --crate, bypasses cache)")
    ap.add_argument("--verify-function", default=None, help="Pass --verify-function=<FN> to target crate (implies --crate, bypasses cache)")
    ap.add_argument("--time", action="store_true", help="Pass --time to Verus and print per-crate elapsed times")
    ap.add_argument("--time-expanded", action="store_true", help="Pass --time-expanded to Verus and print detailed timing breakdown")
    ap.add_argument("--short-errors", action="store_true", help="Pass --error-format=short to Verus and print full diagnostic output on failure")
    ap.add_argument("--full-errors", action="store_true", help="Print full Verus diagnostic output on failure without tail truncation")
    ap.add_argument("--contract-report", action="store_true", help="Print per-crate and per-category contract-coverage summary")
    ap.add_argument("--static-only", action="store_true",
                    help="Run only the source audit and ratchets (counts, contracts.policy floors, named contracts); no Verus/Z3. Not a verification result.")
    args = ap.parse_args()

    if not os.path.exists(POLICY):
        print(f"FAIL - missing {POLICY}")
        return 1

    entries = parse_policy()
    if not entries:
        print("FAIL - empty verus policy")
        return 1

    rk = os.path.join(ROOT, "levia_kernel")
    if args.static_only:
        per_crate, totals, _direct_uncalled, transitive_uncalled, violations = audit_sources(rk, entries)
        for cr in sorted(per_crate):
            st = per_crate[cr]
            print(f"  {cr:28s} exec={st['exec']:5d} ensures={st['ensures']:5d} proof={st['proof']:4d} spec={st['spec']:4d} "
                  f"cfg_not_ghost={st['cfg_not_ghost']:4d} exec_no_ensures={st['exec_no_ensures']:5d} no_dec={st['no_decreases']:3d}")
        print(f"STATIC exec={totals['exec']} ensures={totals['ensures']} cfg_not_ghost={totals['cfg_not_ghost']}/{CFG_NOT_GHOST_MAX} "
              f"exec_no_ensures={totals['exec_no_ensures']}/{EXEC_NO_ENSURES_MAX} no_decreases={totals['no_decreases']}/{NO_DECREASES_MAX} "
              f"external_body={totals['external_body']}/{EXTERNAL_BODY_MAX} uncalled={len(transitive_uncalled)}/{UNCALLED_TRANSITIVE_MAX} "
              f"contracts={totals['contracts_total']}")
        for v in violations:
            print(f"  VIOLATION: {v}")
        print("STATIC " + ("FAIL" if violations else "CLEAN") + " (source audit only; Verus was not run)")
        return 1 if violations else 0

    # Only verification needs the binary; --static-only above runs without one.
    verus = find_verus()
    if not verus:
        print("FAIL - verus binary not found (install at ~/.local/verus/verus-arm64-macos/verus or set VERUS_BIN)")
        return 1
    specs = [parse_entry_spec(rk, e) for e in entries]
    targeted = bool(args.crate or args.verify_module or args.verify_only_module or args.verify_function)
    target_cname = None
    if targeted:
        target = args.crate or "image"
        try:
            specs, target_cname = select_target_closure(specs, target)
        except ValueError as e:
            print(f"FAIL - {e}")
            return 1

    t_start = time.monotonic()
    if targeted:
        per_crate, totals, direct_uncalled, transitive_uncalled, violations = {}, {}, [], [], []
    else:
        per_crate, totals, direct_uncalled, transitive_uncalled, violations = audit_sources(rk, entries)
    total_verified = 0
    verified_by_crate = {}
    timings_by_crate = {}
    cached_by_crate = {}
    errs = list(violations)
    exported = {}
    dep_digests = {}

    use_cache = (not args.no_cache) and (os.environ.get("AVOS_VERUS_NO_CACHE") != "1")
    tc_fp = toolchain_fingerprint(verus)
    max_threads = max(1, args.threads)

    with tempfile.TemporaryDirectory(prefix="avos_verus_") as tmpdir:
        pending = {sp["cname"]: sp for sp in specs}
        done = set()
        failed = set()

        with concurrent.futures.ThreadPoolExecutor(max_workers=max_threads) as pool:
            inflight = {}
            while pending or inflight:
                ready = [
                    sp
                    for sp in pending.values()
                    if all(d in done for d in sp["deps"]) and not any(d in failed for d in sp["deps"])
                ]
                blocked = [sp for sp in pending.values() if any(d in failed for d in sp["deps"])]
                for sp in blocked:
                    errs.append(f"{sp['crate_rel']}: skipped because dependency failed")
                    failed.add(sp["cname"])
                    del pending[sp["cname"]]

                if ready:
                    ready.sort(key=lambda s: (0 if s["crate_rel"] == "crates/ext4" else 1, -s["min_v"]))
                    active_total = len(inflight) + len(ready)
                    for sp in ready:
                        del pending[sp["cname"]]
                        if active_total == 1:
                            per_job_threads = max_threads
                        elif sp["min_v"] >= 400:
                            per_job_threads = max(4, max_threads // 2)
                        else:
                            per_job_threads = max(1, max_threads // max(1, active_total))
                        is_target = (target_cname is None) or (sp["cname"] == target_cname)
                        fut = pool.submit(
                            verify_one_crate,
                            sp,
                            rk,
                            verus,
                            tmpdir,
                            tc_fp,
                            dict(exported),
                            dict(dep_digests),
                            per_job_threads,
                            use_cache,
                            args.cache_dir,
                            args.verify_module if is_target else None,
                            args.verify_only_module if is_target else None,
                            args.verify_function if is_target else None,
                            args.time,
                            args.time_expanded,
                            args.verbose,
                            args.short_errors,
                            args.full_errors,
                        )
                        inflight[fut] = sp

                if not inflight:
                    if pending:
                        for sp in pending.values():
                            errs.append(f"{sp['crate_rel']}: cyclic or missing deps {sp['deps']}")
                    break

                finished, _ = concurrent.futures.wait(inflight, return_when=concurrent.futures.FIRST_COMPLETED)
                for fut in finished:
                    sp = inflight.pop(fut)
                    crate_rel, cname, verified, err, elapsed, was_cached, exp = fut.result()
                    timings_by_crate[crate_rel] = elapsed
                    cached_by_crate[crate_rel] = was_cached
                    if err:
                        errs.append(err)
                        failed.add(cname)
                    else:
                        done.add(cname)
                        verified_by_crate[crate_rel] = verified
                        total_verified += verified
                        if exp is not None:
                            vir_out, rmeta_out, dig = exp
                            exported[cname] = (vir_out, rmeta_out)
                            dep_digests[cname] = dig

    wall_s = time.monotonic() - t_start
    if errs:
        print("FAIL - Verus verification check failed:")
        for e in errs:
            print(f"  {e}")
        return 1

    n_cached = sum(1 for v in cached_by_crate.values() if v)
    if targeted:
        mod_note = f" module={args.verify_module or args.verify_only_module}" if (args.verify_module or args.verify_only_module) else ""
        fn_note = f" fn={args.verify_function}" if args.verify_function else ""
        print(
            f"CLEAN (targeted: {args.crate or 'image'}{mod_note}{fn_note}) - "
            f"{len(specs)} crate(s), 0 errors, verified={total_verified} "
            f"(cached={n_cached}/{len(specs)}, wall={wall_s:.2f}s)"
        )
        if args.verbose or args.time or args.time_expanded:
            for sp in specs:
                cr = sp["crate_rel"]
                tag = "cached" if cached_by_crate.get(cr) else f"{timings_by_crate.get(cr, 0.0):.2f}s"
                print(f"  {cr:12s} verified={verified_by_crate.get(cr, 0):4d} [{tag}]")
        return 0

    print(
        f"CLEAN - {len(entries)} crates, 0 errors: "
        f"exec_inside={totals['exec']} (uncalled_trans={len(transitive_uncalled)}/{UNCALLED_TRANSITIVE_MAX}) "
        f"outside_fn={totals['outside_fn']} "
        f"eb={totals['external_body']}/{EXTERNAL_BODY_MAX} (tcb={totals['tcb_eb']}, debt={totals['debt_eb']}) "
        f"no_decreases={totals['no_decreases']}/{NO_DECREASES_MAX} "
        f"cfg_not_ghost={totals['cfg_not_ghost']}/{CFG_NOT_GHOST_MAX} exec_without_ensures={totals['exec_no_ensures']}/{totals['exec']} (max {EXEC_NO_ENSURES_MAX}) "
        f"assume/admit=0 contracts={totals['contracts_total']} (ens={totals['ensures']} req={totals['requires']}) "
        f"[verus_items={total_verified}: proof={totals['proof']} spec={totals['spec']} const={totals['const']}] "
        f"(cached={n_cached}/{len(entries)}, wall={wall_s:.2f}s)"
    )
    if args.contract_report:
        cats = totals.get("contracts_by_cat", {})
        print(
            "Contract coverage report "
            f"(security={cats.get('security', 0)}, abi={cats.get('abi', 0)}, "
            f"correctness={cats.get('correctness', 0)}, speed={cats.get('speed', 0)}, "
            f"total_named={totals['contracts_total']}):"
        )
        for crate_rel, _, _, _, _, _ in entries:
            st = per_crate[crate_rel]
            print(
                f"  {crate_rel:22s} ensures={st['ensures']:4d} requires={st['requires']:4d} "
                f"proof={st['proof']:3d} spec={st['spec']:3d} exec={st['exec']:4d}"
            )
    if args.verbose or args.time:
        print("Per-crate breakdown:")
        for crate_rel, _, _, _, _, _ in entries:
            st = per_crate[crate_rel]
            v = verified_by_crate.get(crate_rel, 0)
            tag = "cached" if cached_by_crate.get(crate_rel) else f"{timings_by_crate.get(crate_rel, 0.0):.2f}s"
            print(
                f"  {crate_rel:12s} verified={v:4d} exec={st['exec']:4d} proof={st['proof']:3d} "
                f"spec={st['spec']:3d} const={st['const']:4d} eb={st['external_body']:2d}/{st['max_eb']:2d} "
                f"no_dec={st['no_decreases']:3d} outside_fn={st['outside_fn']:4d}/{st['max_outside']:4d} [{tag}]"
            )
        print(
            f"Uncalled verus! exec fns: direct_outside_0={len(direct_uncalled)}/{totals['exec']}, "
            f"transitive_outside_0={len(transitive_uncalled)}/{totals['exec']}"
        )
        for crate_rel, rel_p, name in transitive_uncalled:
            print(f"  uncalled-transitive [{crate_rel}] {rel_p}: {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
