#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for the serial-console exit-code parser in bench_full_matrix.py.

Run: python3 tools/test_bench_console.py
"""
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bench_full_matrix as bfm  # noqa: E402

MARKER = "__MX_RC_1796976039118__"
PROMPT = "__MX_PROMPT__# "

# Console tail from the stock 7.3 run that timed out on 2026-12-11: a binder
# printk followed the exit code with no newline in between.
INTERLEAVED = (
    "APP_C_RESULT frames=400 ops_s=16802.0 ok=1\n"
    "BINDER_RTT_US median=4.04 p95=4.17 p99=8.38 iters=500 ok=1\n"
    "\n"
    f"{MARKER}:0[   21.126702] binder: 20873:20873 unknown command 1074815750\n"
    "\n"
    "[   21.126710] binder: 20873:20873 unknown command 1074815751\n"
    f"{PROMPT}"
)

CLEAN = f"line one\nline two\n\n{MARKER}:3\n{PROMPT}"


class RcMarkerTest(unittest.TestCase):
    def full_pattern(self):
        return re.compile(bfm.rc_marker_pattern(MARKER) + rf".*{re.escape(PROMPT)}", re.DOTALL)

    def test_old_pattern_missed_interleaved_printk(self):
        old = re.compile(rf"(?:^|\n){MARKER}:(-?\d+)\n.*{re.escape(PROMPT)}", re.DOTALL)
        self.assertIsNone(old.search(INTERLEAVED))

    def test_interleaved_printk(self):
        self.assertIsNotNone(self.full_pattern().search(INTERLEAVED))
        rc, body = bfm.parse_rc_marker(INTERLEAVED, MARKER)
        self.assertEqual(rc, 0)
        self.assertTrue(body.endswith("iters=500 ok=1"))

    def test_clean_output(self):
        self.assertIsNotNone(self.full_pattern().search(CLEAN))
        self.assertEqual(bfm.parse_rc_marker(CLEAN, MARKER), (3, "line one\nline two"))

    def test_negative_and_multi_digit(self):
        self.assertEqual(bfm.parse_rc_marker(f"x\n{MARKER}:-1\n", MARKER)[0], -1)
        self.assertEqual(bfm.parse_rc_marker(f"x\n{MARKER}:127[ 1.0] oops\n", MARKER)[0], 127)

    def test_marker_echo_without_code_is_not_a_match(self):
        # The echoed command line contains the marker followed by a quote.
        echoed = f"printf '\\n%s:%s\\n' '{MARKER}' \"$_mx_rc\"\n"
        self.assertEqual(bfm.parse_rc_marker(echoed, MARKER), (-1, echoed))

    def test_init_marker_requires_zero(self):
        pat = re.compile(bfm.rc_marker_pattern("__MX_INIT_1__", "0"), re.DOTALL)
        self.assertIsNotNone(pat.search("\n__MX_INIT_1__:0[ 3.1] msg\n"))
        self.assertIsNone(pat.search("\n__MX_INIT_1__:01\n"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
