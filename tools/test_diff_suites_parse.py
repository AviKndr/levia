#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Tests for tools/diff-suites.py's console-log parser.

Run: python3 tools/test_diff_suites_parse.py
"""
import importlib.util
import os
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("diff_suites", os.path.join(HERE, "diff-suites.py"))
diff_suites = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(diff_suites)

BIN = "kselftest:seccomp/seccomp/seccomp_bpf"


def shard(*lines, rc=0):
    return "\n".join([f"=== SUITE_BEGIN {BIN} ===", *lines, f"=== SUITE_END {BIN} rc={rc} ==="]) + "\n"


class KernelLogOnTapLine(unittest.TestCase):
    def test_printk_tail_is_not_part_of_the_case_name(self):
        # The stock kernel's kauditd line landed on the same console line as the
        # TAP result (seen in b84's stock shard log).
        log = shard(
            "ok 17 global.KILL_one[   81.145088] audit: type=1326 audit(1797115128.416:8): "
            "auid=4294967295 uid=0 gid=0 ses=4294967295 pid=976 comm=\"seccomp_bpf\" "
            "sig=31 arch=c00000b7 syscall=172 compat=0 ip=0xffff97314228 code=0x0",
            "not ok 18 global.KILL_one_arg_one[ 1234.567890] audit: type=1326",
        )
        _, cases = diff_suites.parse_shard_log(log)
        self.assertEqual(cases, {
            f"{BIN}::global.KILL_one": "PASS",
            f"{BIN}::global.KILL_one_arg_one": "FAIL",
        })

    def test_names_with_brackets_stay_whole(self):
        # resolve_test names start with "[in_root]"; a bracket that is not a
        # printk timestamp stays in the name.
        log = shard(
            "ok 50 [in_root] O_CREAT of tricky symlink outside root gives path 'newfile3'",
            "ok 51 check [1.5] stays",
        )
        _, cases = diff_suites.parse_shard_log(log)
        self.assertIn(f"{BIN}::[in_root] O_CREAT of tricky symlink outside root gives path 'newfile3'", cases)
        self.assertIn(f"{BIN}::check [1.5] stays", cases)

    def test_skip_and_exit_status_unchanged(self):
        log = shard("ok 1 global.thing # SKIP no support")
        _, cases = diff_suites.parse_shard_log(log)
        self.assertEqual(cases, {f"{BIN}::global.thing # SKIP no support": "SKIP"})
        _, cases = diff_suites.parse_shard_log(shard(rc=1))
        self.assertEqual(cases, {f"{BIN}::__exit__": "FAIL"})


class NamesAcrossRuns(unittest.TestCase):
    def test_pid_in_a_proc_path_is_not_part_of_the_name(self):
        # resolve_test prints the opener's pid (b86: 2477 on Levia, 2537 on
        # stock); a failure keeps the same name, so it still counts.
        name = "[no_magiclinks] normal path to magic-link with O_NOFOLLOW gives path '/proc/N/exe'"
        _, ok = diff_suites.parse_shard_log(shard(
            "ok 69 [no_magiclinks] normal path to magic-link with O_NOFOLLOW gives path '/proc/2477/exe'"))
        _, bad = diff_suites.parse_shard_log(shard(
            "not ok 69 [no_magiclinks] normal path to magic-link with O_NOFOLLOW gives path '/proc/2537/exe'"))
        self.assertEqual(ok, {f"{BIN}::{name}": "PASS"})
        self.assertEqual(bad, {f"{BIN}::{name}": "FAIL"})

    def test_gtest_failed_summary_line_is_not_a_case(self):
        gbin = "gvisor:chown"
        log = "\n".join([
            f"=== SUITE_BEGIN {gbin} ===",
            "[       OK ] ChownTest.A (0 ms)",
            "[  FAILED  ] ChownTest.B (1 ms)",
            "[  FAILED  ] 1 test, listed below:",
            "[  FAILED  ] ChownTest.B",
            f"=== SUITE_END {gbin} rc=1 ===",
        ]) + "\n"
        _, cases = diff_suites.parse_shard_log(log)
        self.assertEqual(cases, {f"{gbin}::ChownTest.A": "PASS", f"{gbin}::ChownTest.B": "FAIL"})



class PerBinaryTimeout(unittest.TestCase):
    def test_alarm_gets_sixty_seconds_others_keep_the_default(self):
        script = diff_suites.shard_script(
            [("gvisor:alarm", "gvisor/alarm_test"), ("gvisor:dup", "gvisor/dup_test")], 20)
        self.assertIn('timeout 60 "/mnt/suites/gvisor/alarm_test" --gtest_color=no', script)
        self.assertIn('timeout 20 "/mnt/suites/gvisor/dup_test" --gtest_color=no', script)

    def test_an_override_never_shortens_a_longer_default(self):
        self.assertEqual(diff_suites.binary_timeout("gvisor:alarm", 90), 90)
        self.assertEqual(diff_suites.binary_timeout("kselftest:x", 20), 20)


if __name__ == "__main__":
    unittest.main()
