#!/usr/bin/env python3
"""Check whether Levia beats Stock Linux (stock73 / stock618) and Android GKI (android17 / android15)
across all Tiers 1-4 benchmarks with zero apples-to-apples losses.
"""

from __future__ import annotations

import argparse
import json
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


def is_win(levia: float, opp: float, higher: bool) -> bool:
    if higher:
        return levia >= opp
    return levia <= opp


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

    def rec(tier: str, metric: str, opp: str, lval: Any, oval: Any, higher: bool, apples_to_apples: bool = True, note: str = "") -> None:
        if lval is None or oval is None:
            return
        if isinstance(lval, bool) or isinstance(oval, bool):
            return
        if not isinstance(lval, (int, float)) or not isinstance(oval, (int, float)):
            return
        win = is_win(float(lval), float(oval), higher)
        checks.append({
            "tier": tier,
            "metric": metric,
            "opp": opp,
            "levia": float(lval),
            "other": float(oval),
            "higher": higher,
            "win": win,
            "apples": apples_to_apples,
            "pct": fmt_pct(float(lval), float(oval), higher),
            "note": note,
        })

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
                    rec(f"T1.{sname}", mname, opp, mval.get("median_ns"), odata[mname].get("median_ns"), higher=False)
        lb = t1_l.get("binder", {})
        ob = t1_o.get("binder", {})
        for bk in ("median_us", "p95_us", "p99_us"):
            if bk in lb and bk in ob:
                rec("T1.binder", bk, opp, lb.get(bk), ob.get(bk), higher=False)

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
                rec("T2.distro", k, opp, t2_l.get(k), t2_o.get(k), higher=False, apples_to_apples=apples, note=note)
        lm = t2_l.get("meminfo_kb", {})
        om = t2_o.get("meminfo_kb", {})
        for mk, high in (("MemFree", True), ("MemAvailable", True), ("Slab", False)):
            if mk in lm and mk in om:
                rec("T2.meminfo", mk, opp, lm.get(mk), om.get(mk), higher=high, apples_to_apples=apples, note=note)
        lw = t2_l.get("distro_bench_workload_ns", {})
        ow = t2_o.get("distro_bench_workload_ns", {})
        for wk in lw:
            if wk in ow:
                rec("T2.workload", wk, opp, lw.get(wk), ow.get(wk), higher=False, apples_to_apples=apples, note=note)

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
                rec("T3.app_a", ak, opp, la.get(ak), oa.get(ak), higher=(ak in HIGHER_IS_BETTER), apples_to_apples=apples, note=note)
        # App B
        lb, ob = t3_l.get("app_b", {}), t3_o.get("app_b", {})
        for bk in ("wall_s", "mb_s"):
            if bk in lb and bk in ob:
                rec("T3.app_b", bk, opp, lb.get(bk), ob.get(bk), higher=(bk in HIGHER_IS_BETTER), apples_to_apples=apples, note=note)
        # App C
        lc, oc = t3_l.get("app_c", {}), t3_o.get("app_c", {})
        for ck in ("ops_s", "p50_us", "p95_us", "p99_us", "total_ms"):
            if ck in lc and ck in oc:
                rec("T3.app_c", ck, opp, lc.get(ck), oc.get(ck), higher=(ck in HIGHER_IS_BETTER), apples_to_apples=apples, note=note)
        lcb, ocb = lc.get("binder", {}), oc.get("binder", {})
        for bk in ("median_us", "p95_us", "p99_us"):
            if bk in lcb and bk in ocb:
                rec("T3.app_c.binder", bk, opp, lcb.get(bk), ocb.get(bk), higher=False, apples_to_apples=apples, note=note)

    # Tier 4a
    t4a_l = lev_doc.get("tier4a", {}).get("levia", {}).get("workloads", {})
    for opp in opponents:
        t4a_o = base_doc.get("tier4a", {}).get(opp, {}).get("workloads", {})
        if not t4a_o:
            continue
        for wname, lw in t4a_l.items():
            ow = t4a_o.get(wname, {})
            for wk in ("ops_s", "mean_ns", "p50", "p95", "p99", "early_p99", "late_p99"):
                if wk in lw and wk in ow:
                    rec(f"T4a.{wname}", wk, opp, lw.get(wk), ow.get(wk), higher=(wk in HIGHER_IS_BETTER))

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
                rec("T4b.distro_sust", fk, opp, t4b_l.get(fk), t4b_o.get(fk), higher=(fk in HIGHER_IS_BETTER), apples_to_apples=apples, note=note)

    hard_losses = [c for c in checks if not c["win"] and (c["apples"] or args.strict_all_android)]
    non_apples_losses = [c for c in checks if not c["win"] and not c["apples"] and not args.strict_all_android]
    total_apples = sum(1 for c in checks if c["apples"])
    total_wins_apples = sum(1 for c in checks if c["apples"] and c["win"])

    print(f"Bench Victory Check ({', '.join(opponents)}): {total_wins_apples}/{total_apples} apples-to-apples checks WON ({len(hard_losses)} hard losses)")
    for opp, imode in non_systemd_opps.items():
        print(f"Note: {opp} Tier 2 init_mode={imode!r}; Tier 2/3/4b {opp} comparisons marked non-apples-to-apples.")

    if hard_losses:
        print("\nHARD LOSSES (must fix):")
        for c in hard_losses:
            print(f"  [LOSS] {c['tier']}.{c['metric']} vs {c['opp']}: levia={c['levia']} vs {c['opp']}={c['other']} ({c['pct']})")

    if non_apples_losses:
        print("\nNON-APPLES ANDROID DELTAS (fallback_nixos_root without systemd):")
        for c in non_apples_losses:
            print(f"  [INFO] {c['tier']}.{c['metric']} vs {c['opp']}: levia={c['levia']} vs {c['opp']}={c['other']} ({c['pct']})")

    return 0 if not hard_losses else 1


if __name__ == "__main__":
    sys.exit(main())
