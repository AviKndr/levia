#!/usr/bin/env python3
"""Invariant: levia_kernel crate dependency graph matches levia_kernel/crate-graph.policy."""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POLICY = os.path.join(ROOT, "levia_kernel/crate-graph.policy")

TEST_RULE_SKIP = re.compile(r'name\s*=\s*"(?:[^"]*_(?:host|test)|vdso_test|dt_test|ext4_test|klib_test|mm_test|sync_test|uapi_test|vfs_test)"')


def crate_packages():
    rk = os.path.join(ROOT, "levia_kernel")
    pkgs = []
    for d in sorted(glob.glob(os.path.join(rk, "crates/*"))) + [os.path.join(rk, "vdso"), os.path.join(rk, "image")]:
        if os.path.isfile(os.path.join(d, "BUILD.bazel")):
            pkgs.append(os.path.relpath(d, rk))
    return sorted(pkgs)


def parse_edges(pkgs):
    rk = os.path.join(ROOT, "levia_kernel")
    edges = set()
    for pkg in pkgs:
        bpath = os.path.join(rk, pkg, "BUILD.bazel")
        txt = open(bpath, encoding="utf-8").read()
        # Drop host-only / rust_test rule blocks so only kernel-target edges are checked
        filtered_blocks = []
        pos = 0
        for m in re.finditer(r"^(rust_library|rust_static_library|rust_test|avos_rust_rlib|avos_rust_crate|alias|genrule|rust_image|rust_vdso|cc_library)\s*\(", txt, re.M):
            if pos < m.start():
                filtered_blocks.append(txt[pos:m.start()])
            # find matching closing paren
            depth, i = 0, m.end() - 1
            while i < len(txt):
                if txt[i] == "(":
                    depth += 1
                elif txt[i] == ")":
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                i += 1
            blk = txt[m.start():i]
            if not TEST_RULE_SKIP.search(blk):
                filtered_blocks.append(blk)
            pos = i
        filtered_blocks.append(txt[pos:])
        clean_txt = "".join(filtered_blocks)
        clean_txt = re.sub(r"#.*", "", clean_txt)
        clean_txt = re.sub(r"\bdefault_visibility\s*=\s*\[[^\]]*\]", "", clean_txt, flags=re.S)
        clean_txt = re.sub(r"\bvisibility\s*=\s*\[[^\]]*\]", "", clean_txt, flags=re.S)
        for lbl in re.findall(r'"(//levia_kernel/[^"]+)"', clean_txt):
            if lbl.endswith((":__pkg__", ":__subpackages__")):
                continue
            target_pkg = lbl[len("//levia_kernel/"):].split(":", 1)[0]
            if target_pkg in pkgs and target_pkg != pkg:
                edges.add((pkg, target_pkg))
    return edges


def read_policy():
    pol = set()
    for ln in open(POLICY, encoding="utf-8"):
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        m = re.match(r"^(\S+)\s*->\s*(\S+)\s+", ln)
        if not m:
            raise ValueError(f"bad policy line: {ln}")
        pol.add((m.group(1), m.group(2)))
    return pol


def has_cycle(pkgs, edges):
    adj = {p: [] for p in pkgs}
    for a, b in edges:
        adj[a].append(b)
    state = {}  # 0=visiting, 1=done
    def dfs(u):
        state[u] = 0
        for v in adj[u]:
            if state.get(v) == 0:
                return True
            if v not in state and dfs(v):
                return True
        state[u] = 1
        return False
    return any(dfs(p) for p in pkgs if p not in state)


def main():
    if not os.path.exists(POLICY):
        print(f"FAIL - missing {POLICY}")
        return 1
    pkgs = crate_packages()
    actual = parse_edges(pkgs)
    pol = read_policy()

    unsanctioned = sorted(actual - pol)
    stale = sorted(pol - actual)
    forbidden = sorted((a, b) for (a, b) in actual if a == "image" and b in ("crates/klib", "crates/knet", "crates/kstore", "crates/layout_check", "oracle"))

    if unsanctioned or stale or forbidden or has_cycle(pkgs, actual):
        print("FAIL - crate dependency graph violates layering policy:")
        for a, b in unsanctioned:
            print(f"  UNSANCTIONED: {a} -> {b}")
        for a, b in stale:
            print(f"  STALE: {a} -> {b}")
        for a, b in forbidden:
            print(f"  FORBIDDEN: {a} -> {b}")
        if has_cycle(pkgs, actual):
            print("  CYCLE detected in crate graph")
        return 1

    print(f"CLEAN - {len(actual)} levia_kernel crate edges match layering policy, acyclic")
    return 0


if __name__ == "__main__":
    sys.exit(main())
