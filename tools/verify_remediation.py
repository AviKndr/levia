#!/usr/bin/env python3
"""Regression harness for the defects found by the 2026-12-10 progress check.

Boots a kernel with tools/test_remediation.c and checks:
  * every RM_CASE passes,
  * the boot-time W^X audit line reports rwx=0 and all sections correct,
  * the console has no lockdep/BUG/WARN/Oops/panic lines.

--kernel picks another image, e.g. the pre-fix baseline
(.build/a7-inherited-snapshot/Image.baseline-0637) to see each case fail, or
.build/vm/stock-linux-7.3-arm64.Image as a Linux oracle (with --oracle, which
skips the Levia-only W^X audit line and the cases Linux cannot run here).
--json writes the per-case results to a file.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
sys.path.insert(0, os.path.join(REPO_ROOT, "tools"))
from console_health import format_findings, scan_text  # noqa: E402

CASE_RE = re.compile(r"^RM_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")
WX_RE = re.compile(r"kernel W\^X\+PXN verified: rwx=0 text_rx=1 ro_pxn=1 data_pxn=1")

EXPECTED_CASES = [
    "xt_udp_loopback_no_raw_socket",
    "xt_unsolicited_ack_not_established",
    "xt_policy_match",
    "xt_policy_ipsec_loopback",
    "tcp_ingress_filter_before_copy",
    "mountpoint_ebusy_is_namespace_local",
    "sticky_unlink_needs_cap_fowner",
    "cpu_weight_high_cgroup_ids",
    "pty_slot_release_race",
    "protected_hardlinks",
    "iouring_nop_read_batch",
    "waitid_nowexited_zombie",
    "kill_sigcont_same_session",
    "seccomp_listener_recv_poll",
    "seccomp_actions_and_flags",
    "unix_shutdown_pollhup",
    "errno_table",
    "openat2_rename_attack",
    "keyring_session_inherited_at_fork",
    "keyring_systemd_exec_flow",
    "keyring_join_session_parallel",
    "rename_file_onto_own_ancestor",
    "killpriv_write_and_chown",
    "securebits_per_thread",
    "linkat_empty_path_opener_creds",
    "setfsuid_drops_cap_fs_set",
    "pidfd_thread_exit_record",
    "linkat_empty_path_flag_relative_name",
    "linkat_empty_path_thread_creds",
    "dotdot_from_deleted_dir",
    "symlink_follow_updates_atime",
    "mremap_shared_anon_sigbus",
    "seccomp_filters_per_thread",
    "seccomp_addfd_send_interrupted",
    "pidfd_bind_mount",
    "nr_open_raised",
    "ppoll_efault_restores_sigmask",
    "exec_names",
    "fd_path_resolved",
    "nofile_hard_within_nr_open",
    "clock_tai_abs_sleep",
    "ptrace_tracee_exit_reported",
    "seccomp_notif_closed_listener",
    "seccomp_notif_recv_pid_ns",
    "seccomp_notif_reply_then_close",
    "exit_robust_owner_died_at_join",
    "seccomp_tsync_after_leader_exit",
    "ptrace_event_exit_before_join",
    "seccomp_notif_recv_thread_id",
    "sched_moved_task_runs",
    "pipe_poll_sees_1byte_write",
    "readlink_bufsiz_einval",
    "sigaltstack_mode_and_size",
    "setgroups_order",
    "memfd_trunc_write_sealed",
    "select_sticky_timeouts",
    "mempolicy_masks",
    "keyctl_session_to_parent",
    "threads_max_sysctl",
    "unix_dgram_sender_wakes_on_close",
    "ppoll_writes_back_time_left",
    "removed_paths_deleted",
    "unix_dgram_qlen",
    "unix_dgram_sender_wakes_on_drain",
    "unix_dgram_pollout",
    "proc_map_files",
    "fd_link_follows_rename",
    "proc_pid_entries",
    "proc_clear_refs",
    "prctl_mm_map_and_stat",
    "so_buf_lock",
    "sigcont_at_send",
    "ptrace_group_stop",
    "ptrace_tracer_exit",
    "orphaned_pgrp",
    "task_children",
    "ptrace_gstop_exit",
    "proc_timers",
    "pac_regsets",
    "vmsplice_large_iov",
    "prctl_tid_thp",
    "unix_dgram_peek_fds",
    "ptrace_kill_wait",
    "ptrace_exec_leader_wait",
    "cputime_monotonic",
    "cputime_thread_exit",
    "rlimit_cpu_threads",
    "cpu_timer_target",
    "itimer_cpu_time",
    "proc_syscall_args",
    "ebpf_checker_refusals",
    "ebpf_program_results",
    "ebpf_atomics",
    "meminfo_busy_cache",
    "cache_refaults",
    "oom_reclaimable",
    "proc_status_mem",
    "xattr_error_order",
    "binder_oneway_read",
    "binder_death_read",
    "binder_dead_handle",
    "big_io_fragmented",
    "coarse_clock_fresh",
]


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_rm_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "test_remediation"))
        os.chmod(os.path.join(td, "bin", "test_remediation"), 0o755)
        ap = os.path.join(td, "autorun.sh")
        with open(ap, "w", encoding="utf-8") as f:
            f.write(autorun_script)
        os.chmod(ap, 0o755)
        ovl_gz = os.path.join(td, "ovl.cpio.gz")
        subprocess.run(
            f"(cd '{td}' && find bin autorun.sh | cpio -o -H newc --quiet | gzip -1) > '{ovl_gz}'",
            shell=True,
            check=True,
        )
        with open(out_initrd, "wb") as out_f:
            with open(base_initrd, "rb") as bf:
                shutil.copyfileobj(bf, out_f)
            with open(ovl_gz, "rb") as of:
                shutil.copyfileobj(of, out_f)


def make_data_disk(path):
    """An empty 768 MB ext4 disk (sparse) for the cases that need a file system with a device under it."""
    mke2fs = shutil.which("mke2fs") or "/opt/homebrew/opt/e2fsprogs/sbin/mke2fs"
    if os.path.exists(path):
        os.unlink(path)
    subprocess.run([mke2fs, "-q", "-t", "ext4", "-F", path, "768M"], check=True)
    return ["-drive", f"file={path},format=raw,if=none,id=rmd0,discard=unmap", "-device", "virtio-blk-pci,drive=rmd0"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kernel", default=os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image"))
    ap.add_argument("--oracle", action="store_true", help="Kernel is stock Linux: skip the Levia W^X audit line")
    ap.add_argument("--only", default="", help="Comma-free substring filter passed to the probe")
    ap.add_argument("--tcg", action="store_true")
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--json", default="")
    args = ap.parse_args()

    base_initrd = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    for p in (args.kernel, base_initrd):
        if not os.path.isfile(p):
            sys.exit(f"missing: {p}")

    bin_path = os.path.join(VM_OUT, "test_remediation")
    subprocess.run(
        [os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh"), os.path.join(REPO_ROOT, "tools", "test_remediation.c"),
         "-O2", "-pthread", "-Wall", "-o", bin_path],
        check=True,
    )
    autorun = (
        "#!/bin/sh\n"
        f"/bin/test_remediation {args.only}\n"
        "echo RM_RC=$?\n"
        "poweroff -f\n"
    )
    initrd_path = os.path.join(VM_OUT, "remediation-initramfs.cpio.gz")
    make_overlay_initrd(base_initrd, bin_path, autorun, initrd_path)

    accel = ["-accel", "tcg", "-cpu", "max"] if args.tcg else ["-accel", "hvf", "-cpu", "host"]
    qemu_cmd = [
        "qemu-system-aarch64", "-M", "virt", *accel, "-smp", "4", "-m", "4096", "-nographic",
        "-kernel", args.kernel, "-initrd", initrd_path,
        "-append", "console=ttyAMA0 root=/dev/ram0 rw rdinit=/init panic=-1",
        *make_data_disk(os.path.join(VM_OUT, "remediation-data.ext4")),
    ]
    t0 = time.time()
    try:
        proc = subprocess.run(qemu_cmd, capture_output=True, text=True, timeout=args.timeout)
        out = proc.stdout + "\n" + proc.stderr
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode(errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        print(out)
        sys.exit(f"FAIL: QEMU timed out after {args.timeout}s")

    results = {}
    for line in out.splitlines():
        m = CASE_RE.match(line.strip())
        if m:
            results[m.group(1)] = (m.group(2), m.group(3))

    failed = False
    expected = [c for c in EXPECTED_CASES if not args.only or args.only in c]
    for name in expected:
        if name not in results:
            print(f"MISSING {name}")
            failed = True
        else:
            st, det = results[name]
            print(f"{st:4s} {name}: {det}")
            failed |= st != "PASS"

    wx_ok = True
    if not args.oracle:
        wx_ok = bool(WX_RE.search(out))
        print(f"{'PASS' if wx_ok else 'FAIL'} boot_wx_audit: {'rwx=0 and every section correct' if wx_ok else 'audit line missing or not clean'}")
        failed |= not wx_ok

    findings = scan_text(out)
    if findings:
        print(f"FAIL console_health: {format_findings(findings, label='verify_remediation')}")
        failed = True

    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump({
                "kernel": os.path.abspath(args.kernel),
                "oracle": args.oracle,
                "elapsed_s": round(time.time() - t0, 1),
                "cases": {k: {"status": v[0], "detail": v[1]} for k, v in results.items()},
                "boot_wx_audit": None if args.oracle else wx_ok,
                "console_findings": [str(x) for x in findings] if findings else [],
                "pass": not failed,
            }, f, indent=2)

    if failed:
        print("\n--- VM OUTPUT (tail) ---")
        print("\n".join(out.splitlines()[-80:]))
        sys.exit(1)
    print(f"\nRemediation regression suite PASSED ({len(expected)} cases + W^X audit + console)")


if __name__ == "__main__":
    main()
