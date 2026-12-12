#!/usr/bin/env python3
"""Compare Levia with Stock Linux (stock73 / stock618) and Android GKI (android17 / android15)
across Tiers 1-4 and fail on any apples-to-apples LOSS.

Every comparison is classified WIN, TIE or LOSS (PLAN A9.1.2):
  * with >= 5 per-run samples on both sides: WIN/LOSS needs a relative delta of
    at least --margin (default 2%) in that direction AND a two-sided
    Mann-Whitney U p < --alpha (default 0.05); anything else is TIE;
  * with only medians (unreplicated): WIN/LOSS needs |delta| >= --margin, and
    the row is flagged "unreplicated" so it cannot be cited as a measured win.
Equal or within-noise results are TIE, never WIN. Every comparison is printed.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from typing import Any


HIGHER_IS_BETTER = {
    "ops_s",
    "req_s",
    "early_req_s",
    "late_req_s",
    "mb_s",
    "MemFree",
    "MemAvailable",
}

LOWER_IS_BETTER = {
    "median_ns",
    "median_us",
    "p50",
    "p95",
    "p99",
    "early_p99",
    "late_p99",
    "mean_ns",
    "p50_ms",
    "p95_ms",
    "p99_ms",
    "early_p99_ms",
    "late_p99_ms",
    "p50_us",
    "p95_us",
    "p99_us",
    "p95_us",
    "boot_wall_s",
    "guest_uptime_s",
    "wall_s",
    "total_ms",
    "Slab",
    "idle_ctxt_per_s",
    "idle_intr_per_s",
    "errs",
}


def load_json(path: str) -> dict[str, Any]:
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def fmt_pct(levia: float, opp: float, higher: bool) -> str:
    if opp == 0:
        if levia == 0:
            return "equal"
        return "+inf" if higher else "worse"
    if higher:
        delta = (levia - opp) / abs(opp) * 100.0
    else:
        delta = (opp - levia) / abs(opp) * 100.0
    return f"{delta:+.1f}%"


def rel_gain(levia: float, opp: float, higher: bool) -> float:
    """Fractional improvement of levia over opp (positive = levia better)."""
    if opp == 0:
        if levia == 0:
            return 0.0
        return math.inf if (levia > 0) == higher else -math.inf
    d = (levia - opp) / abs(opp)
    return d if higher else -d


def mann_whitney_p(a: list[float], b: list[float]) -> float:
    """Two-sided Mann-Whitney U p-value: exact enumeration when n1+n2 <= 20,
    otherwise the normal approximation with tie correction."""
    n1, n2 = len(a), len(b)
    pooled = [(v, 0) for v in a] + [(v, 1) for v in b]
    pooled.sort(key=lambda t: t[0])
    ranks = [0.0] * len(pooled)
    i = 0
    tie_term = 0.0
    while i < len(pooled):
        j = i
        while j + 1 < len(pooled) and pooled[j + 1][0] == pooled[i][0]:
            j += 1
        r = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            ranks[k] = r
        t = j - i + 1
        tie_term += t ** 3 - t
        i = j + 1
    r1 = sum(ranks[k] for k in range(len(pooled)) if pooled[k][1] == 0)
    u1 = r1 - n1 * (n1 + 1) / 2.0
    mu = n1 * n2 / 2.0
    obs = abs(u1 - mu)
    if n1 + n2 <= 20:
        total = 0
        extreme = 0
        for idx in itertools.combinations(range(n1 + n2), n1):
            u = sum(ranks[k] for k in idx) - n1 * (n1 + 1) / 2.0
            total += 1
            if abs(u - mu) >= obs - 1e-9:
                extreme += 1
        return extreme / total
    n = n1 + n2
    var = n1 * n2 / 12.0 * ((n + 1) - tie_term / (n * (n - 1)))
    if var <= 0:
        return 1.0
    z = obs / math.sqrt(var)
    return math.erfc(z / math.sqrt(2.0))


def classify(levia: float, opp: float, higher: bool, l_runs, o_runs, margin: float, alpha: float):
    """Return (verdict, p_value or None, replicated)."""
    g = rel_gain(levia, opp, higher)
    replicated = (
        isinstance(l_runs, list) and isinstance(o_runs, list)
        and len(l_runs) >= 5 and len(o_runs) >= 5
        and all(isinstance(x, (int, float)) for x in l_runs + o_runs)
    )
    p = mann_whitney_p([float(x) for x in l_runs], [float(x) for x in o_runs]) if replicated else None
    if g >= margin and (p is None or p < alpha):
        return "WIN", p, replicated
    if g <= -margin and (p is None or p < alpha):
        return "LOSS", p, replicated
    return "TIE", p, replicated


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify zero losses vs Stock Linux and Android GKI.")
    ap.add_argument("--levia", required=True, help="JSON path containing levia results")
    ap.add_argument("--baseline", default="", help="JSON path containing stock/android baselines (defaults to --levia)")
    ap.add_argument("--opponents", default="", help="Comma-separated opponent kernel keys (auto-detected if omitted)")
    ap.add_argument(
        "--strict-all-android",
        action="store_true",
        help="Treat non-systemd fallback_nixos_root android Tier 2/3/4b metrics as failures too.",
    )
    ap.add_argument("--margin", type=float, default=0.02, help="minimum relative delta for WIN/LOSS (default 0.02)")
    ap.add_argument("--alpha", type=float, default=0.05, help="Mann-Whitney significance level (default 0.05)")
    ap.add_argument("--json-out", default="", help="write every classified comparison to this JSON file")
    args = ap.parse_args()

    lev_doc = load_json(args.levia)
    base_doc = load_json(args.baseline) if args.baseline else lev_doc

    if args.opponents:
        opponents = tuple(x.strip() for x in args.opponents.split(",") if x.strip())
    else:
        avail = set(base_doc.get("tier1", {}).keys()) | set(base_doc.get("tier2", {}).keys())
        avail.discard("levia")
        if "stock73" in avail or "android17" in avail:
            opponents = tuple(k for k in ("stock73", "android17") if k in avail)
        else:
            opponents = tuple(k for k in ("stock618", "android15") if k in avail) or ("stock618", "android15")

    non_systemd_opps = {}
    for opp in opponents:
        if opp.startswith("android"):
            init_mode = base_doc.get("tier2", {}).get(opp, {}).get("init_mode", "unknown")
            if init_mode != "systemd":
                non_systemd_opps[opp] = init_mode

    checks: list[dict[str, Any]] = []

    def rec(tier: str, metric: str, opp: str, lval: Any, oval: Any, higher: bool, apples_to_apples: bool = True,
            note: str = "", l_runs: Any = None, o_runs: Any = None) -> None:
        if lval is None or oval is None:
            return
        if isinstance(lval, bool) or isinstance(oval, bool):
            return
        if not isinstance(lval, (int, float)) or not isinstance(oval, (int, float)):
            return
        verdict, p, replicated = classify(float(lval), float(oval), higher, l_runs, o_runs, args.margin, args.alpha)
        checks.append({
            "tier": tier,
            "metric": metric,
            "opp": opp,
            "levia": float(lval),
            "other": float(oval),
            "higher": higher,
            "verdict": verdict,
            "win": verdict == "WIN",
            "p": p,
            "replicated": replicated,
            "apples": apples_to_apples,
            "pct": fmt_pct(float(lval), float(oval), higher),
            "note": note,
        })

    def runs_of(d: Any, key: str) -> Any:
        return d.get(f"{key}_runs") if isinstance(d, dict) else None

    # Tier 1
    t1_l = lev_doc.get("tier1", {}).get("levia", {})
    for opp in opponents:
        t1_o = base_doc.get("tier1", {}).get(opp, {})
        if not t1_o:
            continue
        for sname, sdata in t1_l.get("suites", {}).items():
            odata = t1_o.get("suites", {}).get(sname, {}).get("metrics", {})
            for mname, mval in sdata.get("metrics", {}).items():
                if mname in odata:
                    rec(f"T1.{sname}", mname, opp, mval.get("median_ns"), odata[mname].get("median_ns"), higher=False,
                        l_runs=mval.get("runs"), o_runs=odata[mname].get("runs"))
        lb = t1_l.get("binder", {})
        ob = t1_o.get("binder", {})
        for bk in ("median_us", "p95_us", "p99_us"):
            if bk in lb and bk in ob:
                rec("T1.binder", bk, opp, lb.get(bk), ob.get(bk), higher=False, l_runs=runs_of(lb, bk), o_runs=runs_of(ob, bk))

    # Tier 2
    t2_l = lev_doc.get("tier2", {}).get("levia", {})
    for opp in opponents:
        t2_o = base_doc.get("tier2", {}).get(opp, {})
        if not t2_o:
            continue
        apples = opp not in non_systemd_opps
        note = f"{non_systemd_opps.get(opp, '')} (non-systemd)" if not apples else ""
        for k in ("boot_wall_s", "guest_uptime_s", "idle_ctxt_per_s", "idle_intr_per_s"):
            if k in t2_l and k in t2_o:
                rec("T2.distro", k, opp, t2_l.get(k), t2_o.get(k), higher=False, apples_to_apples=apples, note=note,
                    l_runs=runs_of(t2_l, k), o_runs=runs_of(t2_o, k))
        lm = t2_l.get("meminfo_kb", {})
        om = t2_o.get("meminfo_kb", {})
        for mk, high in (("MemFree", True), ("MemAvailable", True), ("Slab", False)):
            if mk in lm and mk in om:
                rec("T2.meminfo", mk, opp, lm.get(mk), om.get(mk), higher=high, apples_to_apples=apples, note=note,
                    l_runs=runs_of(lm, mk), o_runs=runs_of(om, mk))
        lw = t2_l.get("distro_bench_workload_ns", {})
        ow = t2_o.get("distro_bench_workload_ns", {})
        for wk in lw:
            # Skip the per-run arrays and the run count _aggregate_runs adds.
            if wk == "n_runs" or wk.endswith("_runs"):
                continue
            if wk in ow:
                rec("T2.workload", wk, opp, lw.get(wk), ow.get(wk), higher=False, apples_to_apples=apples, note=note,
                    l_runs=runs_of(lw, wk), o_runs=runs_of(ow, wk))

    # Tier 3
    t3_l = lev_doc.get("tier3", {}).get("levia", {})
    for opp in opponents:
        t3_o = base_doc.get("tier3", {}).get(opp, {})
        if not t3_o:
            continue
        apples = opp not in non_systemd_opps
        note = f"{non_systemd_opps.get(opp, '')} (non-systemd)" if not apples else ""
        # App A
        la, oa = t3_l.get("app_a", {}), t3_o.get("app_a", {})
        for ak in ("req_s", "early_req_s", "late_req_s", "p50_ms", "p95_ms", "p99_ms", "early_p99_ms", "late_p99_ms", "errs"):
            if ak in la and ak in oa:
                rec("T3.app_a", ak, opp, la.get(ak), oa.get(ak), higher=(ak in HIGHER_IS_BETTER), apples_to_apples=apples, note=note,
                    l_runs=runs_of(la, ak), o_runs=runs_of(oa, ak))
        # App B
        lb, ob = t3_l.get("app_b", {}), t3_o.get("app_b", {})
        for bk in ("wall_s", "mb_s"):
            if bk in lb and bk in ob:
                rec("T3.app_b", bk, opp, lb.get(bk), ob.get(bk), higher=(bk in HIGHER_IS_BETTER), apples_to_apples=apples, note=note,
                    l_runs=runs_of(lb, bk), o_runs=runs_of(ob, bk))
        # App C
        lc, oc = t3_l.get("app_c", {}), t3_o.get("app_c", {})
        for ck in ("ops_s", "p50_us", "p95_us", "p99_us", "total_ms"):
            if ck in lc and ck in oc:
                rec("T3.app_c", ck, opp, lc.get(ck), oc.get(ck), higher=(ck in HIGHER_IS_BETTER), apples_to_apples=apples, note=note,
                    l_runs=runs_of(lc, ck), o_runs=runs_of(oc, ck))
        lcb, ocb = lc.get("binder", {}), oc.get("binder", {})
        for bk in ("median_us", "p95_us", "p99_us"):
            if bk in lcb and bk in ocb:
                rec("T3.app_c.binder", bk, opp, lcb.get(bk), ocb.get(bk), higher=False, apples_to_apples=apples, note=note,
                    l_runs=runs_of(lcb, bk), o_runs=runs_of(ocb, bk))

    # Tier 4a
    t4a_l = lev_doc.get("tier4a", {}).get("levia", {}).get("workloads", {})
    for opp in opponents:
        t4a_o = base_doc.get("tier4a", {}).get(opp, {}).get("workloads", {})
        if not t4a_o:
            continue
        for wname, lw in t4a_l.items():
            # _aggregate_runs also stores the run count ("n_runs") here.
            if not isinstance(lw, dict):
                continue
            ow = t4a_o.get(wname, {})
            for wk in ("ops_s", "mean_ns", "p50", "p95", "p99", "early_p99", "late_p99"):
                if wk in lw and wk in ow:
                    rec(f"T4a.{wname}", wk, opp, lw.get(wk), ow.get(wk), higher=(wk in HIGHER_IS_BETTER),
                        l_runs=runs_of(lw, wk), o_runs=runs_of(ow, wk))

    # Tier 4b
    t4b_l = lev_doc.get("tier4b", {}).get("levia", {})
    for opp in opponents:
        t4b_o = base_doc.get("tier4b", {}).get(opp, {})
        if not t4b_o:
            continue
        apples = opp not in non_systemd_opps
        note = f"{non_systemd_opps.get(opp, '')} (non-systemd)" if not apples else ""
        for fk in ("req_s", "early_req_s", "late_req_s", "p50_ms", "p95_ms", "p99_ms", "early_p99_ms", "late_p99_ms", "errs"):
            if fk in t4b_l and fk in t4b_o:
                rec("T4b.distro_sust", fk, opp, t4b_l.get(fk), t4b_o.get(fk), higher=(fk in HIGHER_IS_BETTER), apples_to_apples=apples, note=note,
                    l_runs=runs_of(t4b_l, fk), o_runs=runs_of(t4b_o, fk))

    def is_loss(c: dict) -> bool:
        return c["verdict"] == "LOSS"

    hard_losses = [c for c in checks if is_loss(c) and (c["apples"] or args.strict_all_android)]
    non_apples_losses = [c for c in checks if is_loss(c) and not c["apples"] and not args.strict_all_android]
    apples = [c for c in checks if c["apples"]]
    n = {v: sum(1 for c in apples if c["verdict"] == v) for v in ("WIN", "TIE", "LOSS")}
    unrep = sum(1 for c in apples if not c["replicated"])

    print(
        f"Bench comparison ({', '.join(opponents)}): {len(apples)} apples-to-apples comparisons: "
        f"{n['WIN']} WIN, {n['TIE']} TIE, {n['LOSS']} LOSS "
        f"(margin {args.margin:.0%}, alpha {args.alpha}; {unrep} unreplicated, scored on medians only); "
        f"{len(checks) - len(apples)} non-apples comparisons"
    )
    for opp, imode in non_systemd_opps.items():
        print(f"Note: {opp} Tier 2 init_mode={imode!r}; Tier 2/3/4b {opp} comparisons marked non-apples-to-apples.")

    print("\nALL COMPARISONS:")
    for c in checks:
        ptxt = f" p={c['p']:.3f}" if c["p"] is not None else " unreplicated"
        tag = "" if c["apples"] else " [non-apples]"
        print(f"  [{c['verdict']:4s}] {c['tier']}.{c['metric']} vs {c['opp']}: levia={c['levia']} {c['opp']}={c['other']} ({c['pct']}{ptxt}){tag}")

    if hard_losses:
        print("\nHARD LOSSES (must fix):")
        for c in hard_losses:
            print(f"  [LOSS] {c['tier']}.{c['metric']} vs {c['opp']}: levia={c['levia']} vs {c['opp']}={c['other']} ({c['pct']})")

    if non_apples_losses:
        print("\nNON-APPLES ANDROID LOSSES (fallback_nixos_root without systemd):")
        for c in non_apples_losses:
            print(f"  [INFO] {c['tier']}.{c['metric']} vs {c['opp']}: levia={c['levia']} vs {c['opp']}={c['other']} ({c['pct']})")

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump({"margin": args.margin, "alpha": args.alpha, "counts": n, "unreplicated": unrep, "checks": checks}, f, indent=2)

    return 0 if not hard_losses else 1


if __name__ == "__main__":
    sys.exit(main())
