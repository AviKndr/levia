#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools/check-bench-victory.py on results shaped like
bench_full_matrix.py's: _aggregate_runs adds an "n_runs" count and
"<metric>_runs" arrays next to every metric.

Run: python3 tools/test_bench_victory.py
"""
import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SCORER = os.path.join(HERE, "check-bench-victory.py")


def metric(vals):
    vals = list(vals)
    return sorted(vals)[len(vals) // 2], vals


def kernel_doc(scale):
    """One kernel's results; latencies are multiplied by `scale`."""
    wl_med, wl_runs = metric(100.0 * scale + i for i in range(5))
    p95_med, p95_runs = metric(1000.0 * scale + i for i in range(5))
    return {
        "tier2": {
            "boot_wall_s": 4.0, "boot_wall_s_runs": [4.0] * 5,
            "distro_bench_workload_ns": {
                "stat_tmp": wl_med, "stat_tmp_runs": wl_runs,
                "n_runs": 5,
            },
        },
        "tier4a": {
            "workloads": {
                "sust_demo": {"p95": p95_med, "p95_runs": p95_runs, "n_runs": 5},
                "n_runs": 5,
            },
        },
    }


class ScorerRunCountTest(unittest.TestCase):
    def run_scorer(self, doc):
        with tempfile.TemporaryDirectory() as d:
            src = os.path.join(d, "results.json")
            out = os.path.join(d, "victory.json")
            with open(src, "w", encoding="utf-8") as f:
                json.dump(doc, f)
            p = subprocess.run([sys.executable, SCORER, "--levia", src, "--opponents", "stock73",
                                "--json-out", out], capture_output=True, text=True)
            self.assertNotIn("Traceback", p.stderr + p.stdout, p.stderr + p.stdout)
            with open(out, encoding="utf-8") as f:
                return p.returncode, json.load(f)

    def doc(self):
        lev, stock = kernel_doc(1.0), kernel_doc(2.0)
        return {
            "kernels": ["levia", "stock73"],
            "tier2": {"levia": lev["tier2"], "stock73": stock["tier2"]},
            "tier4a": {"levia": lev["tier4a"], "stock73": stock["tier4a"]},
        }

    def test_run_count_is_not_a_metric(self):
        _, res = self.run_scorer(self.doc())
        metrics = {(c["tier"], c["metric"]) for c in res["checks"]}
        self.assertNotIn(("T2.workload", "n_runs"), metrics)
        self.assertFalse(any(m.endswith("_runs") for _, m in metrics), metrics)
        self.assertIn(("T2.workload", "stat_tmp"), metrics)
        self.assertIn(("T4a.sust_demo", "p95"), metrics)

    def test_half_the_latency_wins_equal_is_tie(self):
        # stat_tmp and p95 are half of stock's: WIN. boot_wall_s is equal: TIE.
        rc, res = self.run_scorer(self.doc())
        self.assertEqual(rc, 0)
        self.assertEqual(res["counts"], {"WIN": 2, "TIE": 1, "LOSS": 0})
        self.assertEqual(res["unreplicated"], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
