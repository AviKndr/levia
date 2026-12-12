#!/usr/bin/env python3
"""Standalone differential networking runner (stock-linux-6.18-arm64.Image vs levia_kernel).

Runs identical compiled netdiff_probe binaries under HVF-accelerated QEMU:
  1. Single-guest socket/protocol/netns/netlink ABI parity suite (stock vs levia).
  2. Two-guest virtio-net (-netdev dgram) interoperability matrix:
     - stock <-> stock, levia <-> levia, stock <-> levia, levia <-> stock.
"""
import argparse
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
sys.path.insert(0, os.path.join(REPO_ROOT, "tools"))
from console_health import DANGER_RE, format_findings, scan_text  # noqa: E402
CASE_RE = re.compile(r"^NETDIFF_CASE\s+(\S+)\s+(PASS|FAIL|SKIP)\s+rc=(-?\d+)\s+errno=(-?\d+)\s+detail=(.*)$")


def free_udp_port_pair():
    s1 = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s2 = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s1.bind(("127.0.0.1", 0))
    s2.bind(("127.0.0.1", 0))
    p1 = s1.getsockname()[1]
    p2 = s2.getsockname()[1]
    s1.close()
    s2.close()
    return p1, p2


def build_probe(out_bin):
    src = os.path.join(REPO_ROOT, "tools", "netdiff_probe.c")
    cc = os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh")
    subprocess.run([cc, "-O2", "-Wall", "-Wextra", src, "-o", out_bin], check=True)


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_nd_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "netdiff_probe"))
        os.chmod(os.path.join(td, "bin", "netdiff_probe"), 0o755)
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


def parse_cases(log_text):
    cases = {}
    for raw_line in log_text.replace("\r", "").splitlines():
        m = CASE_RE.match(raw_line.strip())
        if m:
            cases[m.group(1)] = {
                "status": m.group(2),
                "rc": int(m.group(3)),
                "errno": int(m.group(4)),
                "detail": m.group(5).strip(),
            }
    return cases


def run_single_guest(kernel_img, initrd, timeout_s, log_path):
    cmd = [
        "qemu-system-aarch64",
        "-M", "virt,accel=hvf",
        "-cpu", "host",
        "-smp", "2",
        "-m", "512",
        "-kernel", kernel_img,
        "-initrd", initrd,
        "-append", "console=ttyAMA0 rdinit=/init panic=-1",
        "-nographic",
        "-no-reboot",
    ]
    with open(log_path, "wb") as lf:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT)
        try:
            rc = p.wait(timeout=timeout_s)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
            rc = -99
    txt = open(log_path, encoding="utf-8", errors="replace").read()
    panic = bool(DANGER_RE.search(txt))
    return rc, panic, parse_cases(txt)


def run_two_guest(srv_img, cli_img, srv_initrd, cli_initrd, timeout_s, log_dir, label):
    p_srv, p_cli = free_udp_port_pair()
    srv_log = os.path.join(log_dir, f"{label}_server.log")
    cli_log = os.path.join(log_dir, f"{label}_client.log")
    base_args = ["-M", "virt,accel=hvf", "-cpu", "host", "-smp", "2", "-m", "512", "-nographic", "-no-reboot"]
    srv_cmd = [
        "qemu-system-aarch64", *base_args,
        "-kernel", srv_img, "-initrd", srv_initrd,
        "-append", "console=ttyAMA0 rdinit=/init panic=-1",
        "-netdev", f"dgram,id=n0,local.type=inet,local.host=127.0.0.1,local.port={p_srv},remote.type=inet,remote.host=127.0.0.1,remote.port={p_cli}",
        "-device", "virtio-net-pci,netdev=n0,mac=52:54:00:12:34:01",
    ]
    cli_cmd = [
        "qemu-system-aarch64", *base_args,
        "-kernel", cli_img, "-initrd", cli_initrd,
        "-append", "console=ttyAMA0 rdinit=/init panic=-1",
        "-netdev", f"dgram,id=n0,local.type=inet,local.host=127.0.0.1,local.port={p_cli},remote.type=inet,remote.host=127.0.0.1,remote.port={p_srv}",
        "-device", "virtio-net-pci,netdev=n0,mac=52:54:00:12:34:02",
    ]
    with open(srv_log, "wb") as slf, open(cli_log, "wb") as clf:
        ps = subprocess.Popen(srv_cmd, stdin=subprocess.DEVNULL, stdout=slf, stderr=subprocess.STDOUT)
        pc = None
        try:
            # Wait briefly for server readiness marker
            deadline = time.monotonic() + min(30, timeout_s)
            ready = False
            while time.monotonic() < deadline:
                if ps.poll() is not None:
                    break
                if os.path.exists(srv_log):
                    if "NETDIFF_SERVER_READY" in open(srv_log, encoding="utf-8", errors="replace").read():
                        ready = True
                        break
                time.sleep(0.1)
            pc = subprocess.Popen(cli_cmd, stdin=subprocess.DEVNULL, stdout=clf, stderr=subprocess.STDOUT)
            c_rc = pc.wait(timeout=timeout_s)
            s_rc = ps.wait(timeout=20)
        except subprocess.TimeoutExpired:
            for proc in (pc, ps):
                if proc and proc.poll() is None:
                    proc.kill()
                    proc.wait()
            s_rc = -99
            c_rc = -99
        finally:
            for proc in (pc, ps):
                if proc and proc.poll() is None:
                    proc.kill()
                    proc.wait()
    stxt = open(srv_log, encoding="utf-8", errors="replace").read()
    ctxt = open(cli_log, encoding="utf-8", errors="replace").read()
    panic = bool(DANGER_RE.search(stxt) or DANGER_RE.search(ctxt))
    return {
        "label": label,
        "server_rc": s_rc,
        "client_rc": c_rc,
        "panic": panic,
        "server_cases": parse_cases(stxt),
        "client_cases": parse_cases(ctxt),
    }


def main():
    ap = argparse.ArgumentParser(description="Differential networking runner (stock vs levia)")
    _def_73 = os.path.join(VM_OUT, "stock-linux-7.3-arm64.Image")
    _def_618 = os.path.join(VM_OUT, "stock-linux-6.18-arm64.Image")
    ap.add_argument("--stock-image", default=_def_73 if os.path.exists(_def_73) else _def_618)
    ap.add_argument("--rust-image", default=os.path.join(REPO_ROOT, "bazel-bin/levia_kernel/image/Image"))
    ap.add_argument("--initrd", default=os.path.join(VM_OUT, "test-initramfs.cpio.gz"))
    ap.add_argument("--out-dir", default=os.path.join(VM_OUT, "netdiff"))
    ap.add_argument("--skip-two-guest", action="store_true")
    ap.add_argument("--timeout", type=int, default=90)
    args = ap.parse_args()

    for p in (args.stock_image, args.rust_image, args.initrd):
        if not os.path.exists(p):
            print(f"ERROR: missing required file: {p}", file=sys.stderr)
            return 2

    os.makedirs(args.out_dir, exist_ok=True)
    probe_bin = os.path.join(args.out_dir, "netdiff_probe")
    print("[netdiff] Compiling netdiff_probe via tools/aarch64-cc.sh...")
    build_probe(probe_bin)

    single_initrd = os.path.join(args.out_dir, "single.cpio.gz")
    make_overlay_initrd(
        args.initrd,
        probe_bin,
        "#!/bin/sh\n/sbin/ip link set lo up 2>/dev/null || true\n/bin/netdiff_probe --mode single\n",
        single_initrd,
    )

    print(f"[netdiff] Running single-guest suite on {os.path.basename(args.stock_image)}...")
    s_rc, s_panic, s_cases = run_single_guest(
        args.stock_image, single_initrd, args.timeout, os.path.join(args.out_dir, "single_stock.log")
    )
    print("[netdiff] Running single-guest suite on levia_kernel...")
    l_rc, l_panic, l_cases = run_single_guest(
        args.rust_image, single_initrd, args.timeout, os.path.join(args.out_dir, "single_levia.log")
    )

    all_names = sorted(set(s_cases) | set(l_cases))
    regressions = []
    print("\n=== Single-Guest Differential Networking Results ===")
    print(f"{'Case':<28} {'Stock':<8} {'Levia':<8} {'Detail'}")
    print("-" * 76)
    for name in all_names:
        sc = s_cases.get(name, {"status": "MISSING", "detail": "-"})
        lc = l_cases.get(name, {"status": "MISSING", "detail": "-"})
        mark = ""
        if sc["status"] == "PASS" and lc["status"] != "PASS":
            regressions.append(name)
            mark = "  <-- REGRESSION"
        print(f"{name:<28} {sc['status']:<8} {lc['status']:<8} stock={sc['detail']} levia={lc['detail']}{mark}")

    two_guest_results = []
    if not args.skip_two_guest:
        srv_initrd = os.path.join(args.out_dir, "two_srv.cpio.gz")
        cli_initrd = os.path.join(args.out_dir, "two_cli.cpio.gz")
        make_overlay_initrd(
            args.initrd,
            probe_bin,
            "#!/bin/sh\n"
            "/sbin/ip link set lo up\n"
            "/sbin/ip link set eth0 up\n"
            "/sbin/ip addr add 192.0.2.1/24 dev eth0\n"
            "/bin/netdiff_probe --mode server --port 5001 --bytes 524288\n",
            srv_initrd,
        )
        make_overlay_initrd(
            args.initrd,
            probe_bin,
            "#!/bin/sh\n"
            "/sbin/ip link set lo up\n"
            "/sbin/ip link set eth0 up\n"
            "/sbin/ip addr add 192.0.2.2/24 dev eth0\n"
            "/bin/netdiff_probe --mode client --peer 192.0.2.1 --port 5001 --bytes 524288\n",
            cli_initrd,
        )
        matrix = [
            ("stock_to_stock", args.stock_image, args.stock_image),
            ("levia_to_levia", args.rust_image, args.rust_image),
            ("stock_to_levia", args.stock_image, args.rust_image),
            ("levia_to_stock", args.rust_image, args.stock_image),
        ]
        print("\n=== Two-Guest VirtIO-Net Interoperability Matrix ===")
        for label, simg, cimg in matrix:
            res = run_two_guest(simg, cimg, srv_initrd, cli_initrd, args.timeout, args.out_dir, label)
            two_guest_results.append(res)
            tcp_st = res["client_cases"].get("two_guest_tcp_stream", {}).get("status", "MISSING")
            udp_st = res["client_cases"].get("two_guest_udp_burst", {}).get("status", "MISSING")
            print(f"  {label:<16} tcp={tcp_st:<8} udp={udp_st:<8} panic={res['panic']}")
            if tcp_st != "PASS" or udp_st != "PASS" or res["panic"]:
                regressions.append(f"{label}:tcp={tcp_st},udp={udp_st},panic={res['panic']}")

    report = {
        "single_guest": {
            "stock_rc": s_rc,
            "stock_panic": s_panic,
            "levia_rc": l_rc,
            "levia_panic": l_panic,
            "stock": s_cases,
            "levia": l_cases,
        },
        "two_guest": two_guest_results,
        "regressions": regressions,
    }
    rep_path = os.path.join(args.out_dir, "netdiff-report.json")
    with open(rep_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"\n[netdiff] Report written to {rep_path}")
    if s_panic or l_panic or regressions or not all_names:
        print(f"NETDIFF: FAIL (regressions={regressions}, stock_panic={s_panic}, levia_panic={l_panic})")
        return 1
    print(f"NETDIFF: PASS ({len(all_names)}/{len(all_names)} single-guest + {len(two_guest_results)} two-guest pairs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
