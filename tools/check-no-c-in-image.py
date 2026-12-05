#!/usr/bin/env python3
"""Invariant: //levia_kernel/image contains ZERO C code or C object files.

Checks:
1. Static BUILD dependency closure of //levia_kernel/image stays inside
   //levia_kernel/ (only //bazel:* and @... external toolchains allowed),
   with zero .c sources or cc_library/kernel_library targets.
2. Link map bazel-bin/levia_kernel/image/image.map: every input object/archive
   under bazel-out/ belongs to libavos_image.a (exit 2 SKIP, or 1 in --strict mode).
3. Archive member check on bazel-bin/levia_kernel/image/libavos_image.a via llvm-ar t:
   every member must be a Rust *.rcgu.o or expected rustc compiler_builtins intrinsic object.
4. Pure-Rust vDSO bazel-bin/levia_kernel/vdso/vdso.so: ELF64 AArch64 DYN, zero
   relocations, and exports all 5 LINUX_2.6.39 symbols.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ALLOWED_BUILTINS_RE = re.compile(
    r"^[0-9a-f]{16}-(?:lse_|aarch64\.o$|absv|addv|cmp|div|ffsti2|fp_mode|int_util|mul|neg|parity|popcount|subv|ucmp)"
)


def find_llvm_tool(name):
    for cand in (
        f"/opt/homebrew/opt/llvm/bin/{name}",
        shutil.which(name) or "",
    ):
        if cand and os.path.exists(cand):
            return cand
    return None


def parse_labels_in_pkg(pkg):
    bpath = os.path.join(ROOT, pkg, "BUILD.bazel")
    if not os.path.exists(bpath):
        return [], []
    txt = open(bpath, encoding="utf-8").read()
    c_rules = re.findall(r"\b(cc_library|cc_binary|kernel_library|kernel_archive)\s*\(", txt)
    stripped = re.sub(r"#.*", "", txt)
    stripped = re.sub(r"\bdefault_visibility\s*=\s*\[[^\]]*\]", "", stripped, flags=re.S)
    stripped = re.sub(r"\bvisibility\s*=\s*\[[^\]]*\]", "", stripped, flags=re.S)
    stripped = re.sub(r"\bload\s*\([^)]*\)", "", stripped, flags=re.S)
    labels = re.findall(r'"(//[A-Za-z0-9_./:-]+|:[^"]+)"', stripped)
    deps = []
    for lbl in labels:
        if lbl == "//conditions:default" or lbl.startswith("//visibility:") or lbl.endswith((":__pkg__", ":__subpackages__")):
            continue
        if lbl.startswith("//"):
            p = lbl[2:].split(":", 1)[0]
        else:
            p = pkg
        if p and p != pkg:
            deps.append((lbl, p))
    c_srcs = re.findall(r'"([^"]+\.(?:c|cc|cpp|h|S))"', stripped)
    return (c_rules, c_srcs), deps


def check_static_graph():
    visited = set()
    queue = ["levia_kernel/image"]
    bad = []
    while queue:
        pkg = queue.pop(0)
        if pkg in visited:
            continue
        visited.add(pkg)
        (c_rules, c_srcs), deps = parse_labels_in_pkg(pkg)
        if c_rules:
            bad.append(f"{pkg}/BUILD.bazel uses C rules: {c_rules}")
        if c_srcs:
            bad.append(f"{pkg}/BUILD.bazel references C/asm files: {c_srcs}")
        for lbl, dst in deps:
            if lbl.startswith("//bazel:") or dst == "bazel":
                continue
            if not dst.startswith("levia_kernel/"):
                bad.append(f"{pkg} depends on non-levia_kernel target {lbl}")
                continue
            if dst not in visited:
                queue.append(dst)
    return bad, sorted(visited)


def check_image_map(map_path):
    txt = open(map_path, encoding="utf-8", errors="replace").read()
    entries = sorted(set(re.findall(r"bazel-out/\S+", txt)))
    if not entries:
        return [f"no bazel-out inputs found in {map_path}"]
    return [e for e in entries if "levia_kernel/image/libavos_image.a" not in e]


def check_archive_members(ar_path):
    llvm_ar = find_llvm_tool("llvm-ar")
    if not llvm_ar:
        return ["llvm-ar not found"]
    p = subprocess.run([llvm_ar, "t", ar_path], capture_output=True, text=True)
    if p.returncode != 0:
        return [f"llvm-ar failed on {ar_path}: {p.stderr.strip()}"]
    members = [m.strip() for m in p.stdout.splitlines() if m.strip()]
    if not members:
        return [f"empty archive {ar_path}"]
    bad = []
    for m in members:
        if m.endswith(".rcgu.o") or ALLOWED_BUILTINS_RE.match(m):
            continue
        bad.append(m)
    return bad


def check_vdso_elf(vdso_path):
    readelf = find_llvm_tool("llvm-readelf")
    if not readelf:
        return ["llvm-readelf not found"]
    p = subprocess.run([readelf, "-h", "--dyn-syms", "-r", vdso_path], capture_output=True, text=True)
    if p.returncode != 0:
        return [f"llvm-readelf failed on {vdso_path}: {p.stderr.strip()}"]
    out = p.stdout
    errs = []
    if "AArch64" not in out or "DYN" not in out:
        errs.append("vdso.so is not ELF64 AArch64 DYN")
    if "There are no relocations in this file." not in out:
        errs.append("vdso.so contains unexpected dynamic relocations")
    for sym in (
        "__kernel_rt_sigreturn@@LINUX_2.6.39",
        "__kernel_clock_gettime@@LINUX_2.6.39",
        "__kernel_gettimeofday@@LINUX_2.6.39",
        "__kernel_clock_getres@@LINUX_2.6.39",
        "__kernel_getrandom@@LINUX_2.6.39",
    ):
        if sym not in out:
            errs.append(f"vdso.so missing exported symbol {sym}")
    return errs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict", action="store_true", help="Fail instead of SKIP when image artifacts are missing")
    args = ap.parse_args()
    strict = args.strict or os.environ.get("AVOS_STRICT_INVARIANTS") == "1"

    bad_graph, pkgs = check_static_graph()
    if bad_graph:
        print("FAIL - C/non-Rust dependency reachable from //levia_kernel/image:")
        for b in bad_graph:
            print(f"  {b}")
        return 1

    map_path = os.path.join(ROOT, "bazel-bin/levia_kernel/image/image.map")
    ar_path = os.path.join(ROOT, "bazel-bin/levia_kernel/image/libavos_image.a")
    vdso_path = os.path.join(ROOT, "bazel-bin/levia_kernel/vdso/vdso.so")
    if not os.path.exists(map_path) or not os.path.exists(ar_path) or not os.path.exists(vdso_path):
        msg = "no Rust image build at bazel-bin/levia_kernel/image/ -- build //levia_kernel:image first"
        print(f"{'FAIL' if strict else 'SKIP'} - {msg}")
        return 1 if strict else 2

    bad_map = check_image_map(map_path)
    if bad_map:
        print("FAIL - non-libavos_image object in image.map:")
        for b in bad_map[:20]:
            print(f"  {b}")
        return 1

    bad_ar = check_archive_members(ar_path)
    if bad_ar:
        print("FAIL - unexpected object member inside libavos_image.a:")
        for b in bad_ar[:20]:
            print(f"  {b}")
        return 1

    bad_vdso = check_vdso_elf(vdso_path)
    if bad_vdso:
        print("FAIL - vdso.so ELF verification failed:")
        for b in bad_vdso:
            print(f"  {b}")
        return 1

    print(f"CLEAN - zero C in //levia_kernel/image (packages: {', '.join(pkgs)}; libavos_image.a + pure-Rust vdso.so verified)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
