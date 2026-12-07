#!/usr/bin/env python3
"""Shared QEMU virt ARM64 runner + ADB controller for Levia Android 17 distros."""
from __future__ import annotations

import json
import os
import re
import shutil
import socket
import subprocess
import time

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DISTROS_DIR = os.path.join(REPO_ROOT, ".build", "android17", "distros")

DANGER_RE = re.compile(
    r"Kernel panic|Oops:|Internal error:|Unable to handle kernel|BUG:|avos-rust: PANIC|"
    r"CircularDependency|possible circular locking|possible recursive locking|RecursiveLocking|SleepingInAtomic|BadUnlock"
)


def free_tcp_port() -> int:
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
    s.close()
    return port


class AndroidVM:
    def __init__(
        self,
        distro: str,
        log_path: str,
        kernel_override: str | None = None,
        initrd_override: str | None = None,
        adb_port: int | None = None,
        smp: int = 4,
        mem_mb: int = 4096,
        snapshot_rw: bool = True,
        extra_append: str = "",
    ):
        spec_path = os.path.join(DISTROS_DIR, distro, "launch_spec.json")
        with open(spec_path, "r", encoding="utf-8") as f:
            self.spec = json.load(f)
        self.distro = distro
        self.log_path = log_path
        self.kernel = kernel_override or self.spec["kernel"]
        self.initrd = initrd_override or self.spec["initrd"]
        self.adb_port = adb_port or free_tcp_port()
        self.adb_serial = f"127.0.0.1:{self.adb_port}"
        self.adb_bin = shutil.which("adb") or os.path.expanduser("~/Library/Android/sdk/platform-tools/adb")

        append = self.spec["append"]
        if extra_append:
            append = f"{append} {extra_append}"

        cmd = [
            "qemu-system-aarch64",
            "-L", "/opt/homebrew/share/qemu",
            "-M", "virt,accel=hvf",
            "-cpu", "host",
            "-smp", str(smp),
            "-m", str(mem_mb),
            "-kernel", self.kernel,
            "-initrd", self.initrd,
            "-append", append,
            "-netdev", f"user,id=n0,hostfwd=tcp:127.0.0.1:{self.adb_port}-:5555",
            "-device", "virtio-net-pci,netdev=n0",
            "-device", "virtio-rng-pci",
            "-device", "virtio-gpu-pci",
            "-display", "none",
            "-device", "virtio-keyboard-pci",
            "-device", "virtio-multitouch-pci",
            "-audiodev", "none,id=snd0",
            "-device", "virtio-sound-pci,audiodev=snd0",
            "-nographic",
            "-no-reboot",
        ]

        for d in self.spec["drives"]:
            did = d["id"]
            if d["ro"]:
                opts = f"file={d['file']},format=raw,if=none,id={did},readonly=on"
            else:
                snap = ",snapshot=on" if snapshot_rw else ""
                opts = f"file={d['file']},format=raw,if=none,id={did}{snap}"
            cmd += ["-drive", opts, "-device", f"virtio-blk-pci,drive={did}"]

        os.makedirs(os.path.dirname(os.path.abspath(log_path)), exist_ok=True)
        self.log_f = open(log_path, "wb")
        self.t0 = time.monotonic()
        self.proc = subprocess.Popen(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=self.log_f,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )

    def read_log(self) -> str:
        try:
            with open(self.log_path, "r", encoding="utf-8", errors="replace") as f:
                return f.read()
        except FileNotFoundError:
            return ""

    def has_kernel_danger(self) -> bool:
        return bool(DANGER_RE.search(self.read_log()))

    def adb(self, *args: str, timeout: float = 30.0) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [self.adb_bin, "-s", self.adb_serial, *args],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout,
        )

    def wait_adb_boot(self, timeout_s: float = 180.0) -> float:
        deadline = self.t0 + timeout_s
        last_connect = 0.0
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError(f"QEMU exited early rc={self.proc.returncode}:\n{self.read_log()[-2000:]}")
            if self.has_kernel_danger():
                raise RuntimeError(f"Kernel panic / lockdep danger in log:\n{self.read_log()[-2500:]}")
            log_now = self.read_log()
            if "FATAL:" in log_now or "/bin/sh: can't access tty" in log_now:
                raise RuntimeError(f"Stage-1 init failed:\n{log_now[-2500:]}")
            now = time.monotonic()
            if now - last_connect >= 1.5:
                last_connect = now
                try:
                    subprocess.run(
                        [self.adb_bin, "connect", self.adb_serial],
                        stdin=subprocess.DEVNULL,
                        capture_output=True,
                        text=True,
                        timeout=4.0,
                    )
                    r = self.adb("shell", "getprop", "sys.boot_completed", timeout=4.0)
                    if r.returncode == 0 and r.stdout.strip() == "1":
                        return time.monotonic() - self.t0
                except subprocess.TimeoutExpired:
                    pass
            time.sleep(0.5)
        raise TimeoutError(f"Timed out waiting for sys.boot_completed=1 after {timeout_s}s;\nLog tail:\n{self.read_log()[-2500:]}")

    def close(self) -> None:
        try:
            if self.proc.poll() is None:
                try:
                    self.adb("shell", "reboot -p", timeout=3.0)
                except Exception:
                    pass
                try:
                    self.proc.wait(timeout=5.0)
                except subprocess.TimeoutExpired:
                    self.proc.terminate()
                    try:
                        self.proc.wait(timeout=3.0)
                    except subprocess.TimeoutExpired:
                        self.proc.kill()
                        self.proc.wait(timeout=2.0)
        finally:
            try:
                subprocess.run([self.adb_bin, "disconnect", self.adb_serial], stdin=subprocess.DEVNULL, capture_output=True, timeout=3.0)
            except Exception:
                pass
            self.log_f.close()
