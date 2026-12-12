#!/usr/bin/env python3
"""Boot NixOS QEMU image under pure-Rust or C reference kernel and verify phase checks."""

import argparse
import os
import pty
import re
import select
import shutil
import subprocess
import sys
import time

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(REPO_ROOT, "tools"))
import console_health  # noqa: E402
_DEFAULT_VM_DIR = os.path.join(REPO_ROOT, ".build", "vm")
_LEGACY_VM_DIR = "/Users/avikndr/avos/build/distro-nix"
OUT_DIR = os.environ.get(
    "LEVIA_OUT_DIR",
    _DEFAULT_VM_DIR if (os.path.isdir(_DEFAULT_VM_DIR) or not os.path.isdir(_LEGACY_VM_DIR)) else _LEGACY_VM_DIR,
)
QEMU_DEFAULT = "/Users/avikndr/avos/kernel/avos/distro/qemu/.build/qemu-gpu-runtime/bin/qemu-system-aarch64"
ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)|\r")


def clean_text(raw: str) -> str:
    return ANSI_RE.sub("", raw)


class QemuConsole:
    def __init__(self, cmd: list[str], log_path: str):
        self.master_fd, slave_fd = pty.openpty()
        self.log_f = open(log_path, "w", encoding="utf-8", errors="replace")
        self.buf = ""
        self.prompt_pat = r"__AVOS_PROMPT__# "
        self.proc = subprocess.Popen(
            cmd,
            stdin=slave_fd,
            stdout=slave_fd,
            stderr=slave_fd,
            close_fds=True,
            start_new_session=True,
        )
        os.close(slave_fd)

    def pump(self, timeout: float = 0.2) -> str:
        r, _, _ = select.select([self.master_fd], [], [], timeout)
        if not r:
            return ""
        try:
            data = os.read(self.master_fd, 65536).decode("utf-8", errors="replace")
        except OSError:
            return ""
        if data:
            self.log_f.write(clean_text(data))
            self.log_f.flush()
            self.buf += data
            if len(self.buf) > 512 * 1024:
                self.buf = self.buf[-256 * 1024 :]
        return data

    def wait_for(self, pattern: str, timeout: float = 90.0) -> str:
        rx = re.compile(pattern, re.DOTALL)
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError(f"QEMU exited early with code {self.proc.returncode}")
            self.pump(0.25)
            cleaned = clean_text(self.buf)
            m = rx.search(cleaned)
            if m:
                return cleaned
        raise TimeoutError(f"Timed out after {timeout}s waiting for /{pattern}/")

    def send_slow(self, data: bytes) -> None:
        # PL011 RX in QEMU has no flow control; pace 1 byte / 10ms and drain output so PTY never stalls.
        for i, b in enumerate(data):
            os.write(self.master_fd, bytes([b]))
            time.sleep(0.01)
            if (i + 1) % 16 == 0:
                self.pump(0.0)

    def wait_prompt(self, timeout: float = 120.0) -> None:
        # Serial ttyAMA0 auto-logs in as root; look for shell prompt after boot.
        deadline = time.monotonic() + timeout
        sent_enter = False
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError(f"QEMU exited early with code {self.proc.returncode}")
            self.pump(0.25)
            cleaned = clean_text(self.buf)
            if re.search(r"root@avos[^\n]*#", cleaned):
                time.sleep(0.5)
                # Set deterministic prompt and disable readline bracketed paste before sending commands.
                init_cmd = (
                    "stty -echo 2>/dev/null || true; "
                    "PROMPT_COMMAND=''; PS1='__AVOS_PROMPT__# '; PS2=''; "
                    "bind 'set enable-bracketed-paste off' 2>/dev/null || true; "
                    "export SYSTEMD_PAGER=cat SYSTEMD_COLORS=0 SYSTEMD_URLIFY=0"
                )
                self.prompt_pat = r"__AVOS_PROMPT__# "
                self.buf = ""
                marker = f"__AVOS_INIT_{int(time.time() * 1000)}__"
                payload = f"{init_cmd}; printf '\\n%s:0\\n' '{marker}'\n".encode("utf-8")
                self.send_slow(payload)
                self.wait_for(rf"{marker}:0\n.*{self.prompt_pat}", timeout=30.0)
                time.sleep(0.2)
                return
            if not sent_enter and (
                "Reached target Graphical Interface" in cleaned
                or "Reached target Multi-User System" in cleaned
                or "avos login:" in cleaned
            ):
                os.write(self.master_fd, b"\n")
                sent_enter = True
        raise TimeoutError("Timed out waiting for root@avos shell prompt")

    def run_cmd(self, cmd: str, timeout: float = 60.0) -> tuple[int, str]:
        marker = f"__AVOS_RC_{int(time.time() * 1000)}__"
        self.buf = ""
        cmd_clean = cmd.strip().rstrip(";")
        payload = (
            f"( {cmd_clean}; ); _avos_rc=$?; printf '\\n%s:%s\\n' '{marker}' \"$_avos_rc\"\n"
        ).encode("utf-8")
        self.send_slow(payload)
        text = self.wait_for(
            rf"(?:^|\n){marker}:(-?\d+)\n.*{self.prompt_pat}",
            timeout=timeout,
        )
        m = re.search(rf"(?:^|\n){marker}:(-?\d+)\n", text)
        rc = int(m.group(1)) if m else -1
        body = text[: m.start()].strip() if m else text
        time.sleep(0.05)
        return rc, body

    def close(self) -> None:
        try:
            if self.proc.poll() is None:
                try:
                    os.write(self.master_fd, b"poweroff -f\n")
                except OSError:
                    pass
                try:
                    self.proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    self.proc.terminate()
                    try:
                        self.proc.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        self.proc.kill()
                        self.proc.wait(timeout=3)
        finally:
            try:
                os.close(self.master_fd)
            except OSError:
                pass
            self.log_f.close()


def phase_checks(phase: str) -> list[tuple[str, str]]:
    n1 = [
        ("virt_detect", "systemd-detect-virt; stat -L /proc/1/ns/pid"),
        ("systemd_running", "st=$(systemctl is-system-running --wait); echo \"$st\"; [ \"$st\" = running ] || { systemctl --failed --no-pager; exit 1; }"),
        # The journal of each failed unit says why it failed (e.g. the errno
        # behind an exit status like 237/KEYRING).
        ("failed_units", "systemctl --failed --no-pager; "
         "for u in $(systemctl --failed --plain --no-legend | awk '{print $1}'); do "
         "echo \"--- journal $u\"; journalctl -b -u \"$u\" --no-pager -o short-monotonic | tail -n 25; done"),
        ("dbus_status", "systemctl is-active dbus-broker.service && systemctl status dbus-broker.service --no-pager"),
        ("proc_sub_test", "bash -c 'cat <(echo AVOS_PROC_SUB_OK)'"),
        ("modprobe_sysctl", "cat /proc/sys/kernel/modprobe"),
        ("core_services", "systemctl is-active systemd-udevd systemd-journald systemd-logind dbus-broker nix-daemon"),
        ("seats", "loginctl list-seats --no-pager"),
        ("home_manager_service", "systemctl is-active home-manager-avos.service && ls -la /home/avos"),
        ("nix_store_verify", "nix-store --verify && nix --version"),
        ("nix_sandbox_build", "res=$(nix-build --no-out-link --option sandbox true /etc/avos-sandbox-test/default.nix) && test -n \"$res\" && cat \"$res\""),
        ("network_if", "ip -br addr"),
        ("filesystems_proc", "cat /proc/filesystems"),
        ("dmesg_errors", "dmesg -T | tail -n 40"),
    ]
    hw_checks = [
        ("drm_nodes", "ls -la /dev/dri /dev/dri/by-path"),
        ("input_nodes", "ls -la /dev/input /dev/input/by-path"),
        ("virgl_sysfs", "cat /sys/class/drm/card0/device/virgl 2>&1 || true; cat /sys/class/drm/card0-Virtual-1/modes 2>&1 || true"),
        ("egl_info", "su - avos -c 'WLR_RENDERER=gles2 eglinfo -B 2>&1 || es2_info 2>&1'"),
    ]
    niri_checks = [
        (
            "niri_outputs",
            "su - avos -c 'export XDG_RUNTIME_DIR=/run/user/1000; export NIRI_SOCKET=$(ls /run/user/1000/niri*.sock 2>/dev/null | head -n1); "
            "if [ -n \"$NIRI_SOCKET\" ]; then niri msg outputs; else echo NO_NIRI_SOCKET; exit 1; fi'",
        ),
        (
            "niri_clients",
            "su - avos -c 'export XDG_RUNTIME_DIR=/run/user/1000; export NIRI_SOCKET=$(ls /run/user/1000/niri*.sock 2>/dev/null | head -n1); "
            "export WAYLAND_DISPLAY=$(ls /run/user/1000/wayland-* 2>/dev/null | grep -v lock | head -n1 | xargs -r basename); "
            "if [ -n \"$NIRI_SOCKET\" ] && [ -n \"$WAYLAND_DISPLAY\" ]; then "
            "foot >/tmp/foot.log 2>&1 & P1=$!; "
            "P2=\"\"; "
            "if command -v weston-simple-egl >/dev/null 2>&1; then weston-simple-egl >/tmp/wseg.log 2>&1 & P2=$!; "
            "elif command -v es2gears_wayland >/dev/null 2>&1; then es2gears_wayland >/tmp/wseg.log 2>&1 & P2=$!; fi; "
            "sleep 3; niri msg windows; ps -p \"$P1\" -o pid,comm; rc=$?; kill $P1 $P2 2>/dev/null || true; wait $P1 $P2 2>/dev/null || true; cat /tmp/wseg.log /tmp/foot.log 2>/dev/null | head -n 20; exit $rc; "
            "else echo NO_NIRI_WAYLAND; exit 1; fi'",
        ),
    ]
    n2 = n1 + hw_checks + [
        ("niri_session_or_svc", "loginctl list-sessions --no-pager && systemctl status 'greetd.service' --no-pager"),
    ] + niri_checks
    n3 = n1 + hw_checks + [
        (
            "dms_greeter_status",
            "systemctl is-active greetd.service && loginctl list-sessions --no-pager; "
            "ps -ef | grep -E 'greetd|niri|dms-greeter|quickshell' | grep -v grep; "
            "ls -la /var/log/dms* /tmp/dms* /run/user/*/wayland* 2>&1 || true",
        ),
        (
            "start_avos_session",
            "systemctl stop greetd.service; sleep 1; "
            "systemd-run --unit=avos-desktop-session --property=User=avos --property=PAMName=login "
            "--property=TTYPath=/dev/tty1 --property=StandardInput=tty --property=StandardOutput=journal "
            "--property=StandardError=journal --setenv=XDG_SESSION_TYPE=wayland --setenv=XDG_CURRENT_DESKTOP=niri "
            "/run/current-system/sw/bin/niri-session; "
            "for i in $(seq 1 30); do "
            "if ls /run/user/1000/niri*.sock >/dev/null 2>&1 && ls /run/user/1000/wayland-* >/dev/null 2>&1; then break; fi; "
            "sleep 0.5; done; sleep 2; loginctl list-sessions --no-pager; ls -la /run/user/1000 2>&1",
        ),
    ] + niri_checks + [
        (
            "dms_user_services",
            "su - avos -c 'export XDG_RUNTIME_DIR=/run/user/1000 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus; "
            "for i in $(seq 1 35); do [ \"$(systemctl --user is-active dms.service 2>/dev/null)\" = active ] && break; sleep 1; done; "
            "systemctl --user is-active dms.service pipewire.service wireplumber.service xdg-desktop-portal.service xdg-document-portal.service'",
        ),
        ("dux_files_bin", "command -v dfiles && dfiles --version 2>&1 | head -n 5"),
        ("dms_writable_cfg", "su - avos -c 'ls -ld ~/.config/DankMaterialShell ~/.config/dms && touch ~/.config/DankMaterialShell/.write-test && rm ~/.config/DankMaterialShell/.write-test && echo DMS_WRITABLE_OK'"),
        ("wpctl_status", "su - avos -c 'export XDG_RUNTIME_DIR=/run/user/1000 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus; wpctl status 2>&1'"),
    ]
    n4 = n3 + [
        ("asound_proc", "cat /proc/asound/cards && cat /proc/asound/pcm && ls -la /dev/snd /sys/class/sound"),
        ("aplay_list", "aplay -l"),
        ("aplay_tone", "python3 -c 'import math,struct,sys; sys.stdout.buffer.write(b\"\".join(struct.pack(\"<hh\", int(12000*math.sin(2*math.pi*440*i/48000)), int(12000*math.sin(2*math.pi*440*i/48000))) for i in range(24000)))' | aplay -D hw:0,0 -f S16_LE -r 48000 -c 2 -t raw 2>&1"),
        ("wpctl_audio_check", "su - avos -c 'export XDG_RUNTIME_DIR=/run/user/1000 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1000/bus; wpctl status 2>&1'"),
    ]
    return {"n1": n1, "n2": n2, "n3": n3, "n4": n4}[phase]


def check_output_ok(name: str, rc: int, out: str) -> tuple[bool, str]:
    if rc != 0:
        return False, f"rc={rc} != 0"
    if name == "systemd_running" and "running" not in out:
        return False, "systemd not running"
    if name == "failed_units" and "0 loaded units listed" not in out:
        return False, "failed systemd units present"
    if name == "proc_sub_test" and "AVOS_PROC_SUB_OK" not in out:
        return False, "missing AVOS_PROC_SUB_OK"
    if name == "niri_outputs" and "NO_NIRI_SOCKET" in out:
        return False, "NO_NIRI_SOCKET"
    if name == "niri_clients" and "NO_NIRI_WAYLAND" in out:
        return False, "NO_NIRI_WAYLAND"
    if name == "dms_writable_cfg" and "DMS_WRITABLE_OK" not in out:
        return False, "missing DMS_WRITABLE_OK"
    if name == "dmesg_errors":
        hits = console_health.scan_text(out)
        if hits:
            return False, console_health.format_findings(hits, label="dmesg")
    return True, "ok"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", choices=["n1", "n2", "n3", "n4"], required=True)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--rust", action="store_true", default=False)
    group.add_argument("--stock-kernel", "--c-kernel", action="store_true", default=False)
    ap.add_argument("--kernel", default="")
    ap.add_argument("--graphics", action="store_true")
    ap.add_argument("--audio", action="store_true")
    ap.add_argument("--image", default="")
    ap.add_argument("--log", default="")
    args = ap.parse_args()

    mode = "stock" if args.stock_kernel else "rust"
    # The harness logs in through serial root autologin, which only the
    # test-VM images have (nixos/dev-vm.nix; build-image.sh <phase>-dev).
    # Release images built since the dev/release split ask for a password.
    img_map = {
        "n1": "avos-nixos-base-dev.ext4",
        "n2": "avos-nixos-niri-dev.ext4",
        "n3": "avos-nixos-desktop-dev.ext4",
        "n4": "avos-nixos-desktop-dev.ext4",
    }
    legacy_map = {k: v.replace("-dev.ext4", ".ext4") for k, v in img_map.items()}
    default_img = os.path.join(OUT_DIR, img_map[args.phase])
    desktop_img = os.path.join(OUT_DIR, "avos-nixos-desktop-dev.ext4")
    legacy_img = os.path.join(OUT_DIR, legacy_map[args.phase])
    legacy_desktop = os.path.join(OUT_DIR, "avos-nixos-desktop.ext4")
    if args.image:
        image = args.image
    elif os.path.exists(default_img):
        image = default_img
    elif os.path.exists(desktop_img):
        print(f"[verify-phase] note: {img_map[args.phase]} absent; using {desktop_img}")
        image = desktop_img
    elif os.path.exists(legacy_img) or os.path.exists(legacy_desktop):
        image = legacy_img if os.path.exists(legacy_img) else legacy_desktop
        print(f"[verify-phase] WARNING: no -dev image; using release image {image}. "
              "It logs in unattended only if it was built before the dev/release split "
              "(build one with: levia_os/build-image.sh desktop-dev)")
    else:
        image = default_img

    stock_73 = os.path.join(OUT_DIR, "stock-linux-7.3-arm64.Image")
    stock_618 = os.path.join(OUT_DIR, "stock-linux-6.18-arm64.Image")
    default_stock = stock_73 if os.path.exists(stock_73) else stock_618
    kernel = args.kernel or (
        default_stock if mode == "stock" else (os.environ.get("LEVIA_KERNEL_IMAGE") or os.path.join(REPO_ROOT, "bazel-bin/levia_kernel/image/Image"))
    )
    qemu_bin = QEMU_DEFAULT if os.path.exists(QEMU_DEFAULT) else shutil.which("qemu-system-aarch64")
    log_path = args.log or os.path.join(OUT_DIR, f"verify-{args.phase}-{mode}.log")

    cmd = [
        qemu_bin,
        "-L", "/opt/homebrew/share/qemu",
        "-M", "virt,accel=hvf",
        "-cpu", "host",
        "-smp", "4",
        "-m", "2048",
        "-kernel", kernel,
        "-append",
        "root=/dev/vda rw rootwait init=/nix/var/nix/profiles/system/init "
        "console=ttyAMA0 earlycon=pl011,0x9000000 loglevel=6 systemd.log_level=info",
        "-drive", f"file={image},format=raw,if=none,id=d0,snapshot=on",
        "-device", "virtio-blk-pci,drive=d0",
        "-netdev", "user,id=n0",
        "-device", "virtio-net-pci,netdev=n0",
        "-device", "virtio-rng-pci",
        "-device", "virtio-keyboard-pci",
        "-device", "virtio-tablet-pci",
        "-serial", "stdio",
    ]
    if args.graphics:
        cmd += [
            "-device", "virtio-gpu-gl-pci,xres=1920,yres=1200",
            "-display", "cocoa,gl=es,immersive=off",
        ]
    else:
        cmd += ["-device", "virtio-gpu-pci", "-display", "none"]

    if args.audio:
        audiodev = "coreaudio,id=snd0"
        probe = subprocess.run([qemu_bin, "-audiodev", "help"], capture_output=True, text=True)
        if "coreaudio" not in probe.stdout:
            audiodev = "none,id=snd0"
        cmd += ["-audiodev", audiodev, "-device", "virtio-sound-pci,audiodev=snd0"]

    print(f"[verify-phase] phase={args.phase} kernel={mode} image={image} log={log_path}")
    con = QemuConsole(cmd, log_path)
    checks = phase_checks(args.phase)
    failed_checks: list[tuple[str, str]] = []
    passed_checks = 0
    try:
        con.wait_prompt(timeout=150.0)
        print("[verify-phase] Root serial shell ready!")
        for name, c in checks:
            rc, out = con.run_cmd(c, timeout=90.0)
            ok, reason = check_output_ok(name, rc, out)
            status = "PASS" if ok else "FAIL"
            print(f"\n=== CHECK {name} {status} (rc={rc}, reason={reason}) ===")
            print(out)
            if ok:
                passed_checks += 1
            else:
                failed_checks.append((name, reason))
    finally:
        con.close()

    danger_findings = console_health.scan_file(log_path)
    print(
        f"\n[verify-phase] SUMMARY phase={args.phase} kernel={mode}: "
        f"{passed_checks}/{len(checks)} passed, {len(failed_checks)} failed"
    )
    for name, reason in failed_checks:
        print(f"  FAIL {name}: {reason}")
    if danger_findings:
        print(console_health.format_findings(danger_findings, label=log_path), file=sys.stderr)
        return 1
    return 1 if failed_checks else 0


if __name__ == "__main__":
    sys.exit(main())
