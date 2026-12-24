#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools/check-verus.py --static-only on a machine with no Verus.

The CI job "static-and-host-tests" installs no Verus. --static-only runs the
source audit and ratchets only, so it must not need a Verus binary.

Run: python3 tools/test_check_verus_static.py
"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
CHECK = os.path.join(HERE, "check-verus.py")


class StaticOnlyWithoutVerus(unittest.TestCase):
    def run_check(self, *args):
        with tempfile.TemporaryDirectory() as home:
            env = {
                "HOME": home,
                "PATH": "/usr/bin:/bin",
                "LANG": os.environ.get("LANG", "C.UTF-8"),
            }
            return subprocess.run(
                [sys.executable, CHECK, *args],
                capture_output=True,
                text=True,
                env=env,
                timeout=600,
            )

    def test_static_only_needs_no_verus_binary(self):
        p = self.run_check("--static-only")
        out = p.stdout + p.stderr
        self.assertNotIn("verus binary not found", out)
        self.assertIn("STATIC ", out)
        self.assertIn("Verus was not run", out)
        self.assertEqual(p.returncode, 0, out[-2000:])

    def test_verification_still_needs_verus_binary(self):
        p = self.run_check("--no-cache")
        out = p.stdout + p.stderr
        self.assertIn("verus binary not found", out)
        self.assertEqual(p.returncode, 1, out[-2000:])


if __name__ == "__main__":
    unittest.main()
