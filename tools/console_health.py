#!/usr/bin/env python3
"""Canonical QEMU serial console health scanner for Levia.

Detects kernel panics, Oops, EL1 unhandled exceptions, BUGs, lockdep
warnings (circular/recursive locking, bad unlock balance, sleeping in atomic),
soft/hard lockups, and RCU stalls while avoiding false positives on benign
userland messages such as Android linker's `WARNING: linker: ...`.
"""

import re
import sys
from typing import List, Tuple

DANGER_PATTERNS = (
    r"avos-rust:\s*PANIC",
    r"Kernel panic",
    r"Oops:",
    r"Internal error:",
    r"Unable to handle kernel",
    r"\bUnhandled\s+(?:EL[01]|sync|abort|exception)",
    r"\bBUG:",
    r"WARNING:\s*possible circular locking dependency detected",
    r"WARNING:\s*possible recursive locking detected",
    r"WARNING:\s*bad unlock balance detected",
    r"WARNING:\s*CPU:",
    r"---\[ cut here \]---",
    r"\blockdep:",
    r"\bCircularDependency\b",
    r"\bRecursiveLocking\b",
    r"\bSleepingInAtomic\b",
    r"\bBadUnlock\b",
    r"soft lockup",
    r"hard lockup",
    r"RCU stall",
    r"rcu_sched self-detected stall",
    r"INFO:\s*rcu_",
)

DANGER_RE = re.compile("|".join(DANGER_PATTERNS))


def scan_text(text: str) -> List[Tuple[int, str]]:
    """Return list of `(1-based line number, line)` for all console danger hits."""
    hits: List[Tuple[int, str]] = []
    if not text:
        return hits
    for idx, raw in enumerate(text.replace("\r", "").splitlines(), start=1):
        if DANGER_RE.search(raw):
            hits.append((idx, raw.strip()))
    return hits


def scan_file(path: str) -> List[Tuple[int, str]]:
    """Scan a log file on disk and return `(line_no, line)` danger hits."""
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        return scan_text(f.read())


def format_findings(findings: List[Tuple[int, str]], label: str = "", limit: int = 20) -> str:
    """Format console danger findings into a compact human-readable block."""
    if not findings:
        return f"CLEAN{f' ({label})' if label else ''}"
    prefix = f"[{label}] " if label else ""
    lines = [f"{prefix}{len(findings)} kernel console danger line(s) detected:"]
    for line_no, text in findings[:limit]:
        lines.append(f"  L{line_no}: {text[:220]}")
    if len(findings) > limit:
        lines.append(f"  ... and {len(findings) - limit} more")
    return "\n".join(lines)


def main(argv: List[str]) -> int:
    if not argv:
        print("usage: console_health.py <log_file> [<log_file> ...]", file=sys.stderr)
        return 2
    bad = False
    for path in argv:
        try:
            findings = scan_file(path)
        except OSError as exc:
            print(f"ERROR reading {path}: {exc}", file=sys.stderr)
            bad = True
            continue
        if findings:
            bad = True
            print(format_findings(findings, label=path), file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
