#!/usr/bin/env python3
"""Track 2 benchmark and profiling harness for Android 17 distros.

Compares `levia-android17-cocoon` (levia_kernel + Android 17 + CocoonFE + Cromite)
against `lineage24-android17` (LineageOS 24.0 Odin3 on Android 17 GKI 6.18 + CocoonFE + Cromite)
across boot, memory footprint, Binder/BufferQueue microbenchmarks, CocoonFE shell,
Cromite browser workloads + kernel profile deltas, and sustained multi-app cycles.
"""
from __future__ import annotations

import argparse
import glob
import http.server
import json
import os
import re
import socketserver
import statistics
import struct
import subprocess
import sys
import threading
import time
import urllib.parse
import zlib

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_ROOT)
from levia_android.vm_runner import AndroidVM  # noqa: E402

NDK_CLANG_GLOB = os.path.expanduser(
    "~/Library/Android/sdk/ndk/*/toolchains/llvm/prebuilt/*/bin/aarch64-linux-android35-clang"
)
BIN_DIR = os.path.join(REPO_ROOT, ".build", "android17", "bin")


def find_ndk_clang() -> str:
    cands = sorted(glob.glob(NDK_CLANG_GLOB))
    if not cands:
        raise FileNotFoundError(f"aarch64-linux-android35-clang not found under {NDK_CLANG_GLOB}")
    return cands[-1]


def ensure_ndk_bins() -> tuple[str, str]:
    os.makedirs(BIN_DIR, exist_ok=True)
    cc = find_ndk_clang()
    specs = [
        ("bench_binder_ping", os.path.join(REPO_ROOT, "levia_android", "bench_binder_ping.c"), ["-O2", "-Wall"]),
        ("bench_app_android", os.path.join(REPO_ROOT, "tools", "bench_app_android.c"), ["-O2", "-Wall", "-pthread"]),
    ]
    outs = []
    for name, src, flags in specs:
        out = os.path.join(BIN_DIR, name)
        if not os.path.isfile(out) or os.path.getmtime(src) > os.path.getmtime(out):
            subprocess.run([cc, *flags, src, "-o", out], check=True)
        outs.append(out)
    return outs[0], outs[1]


def safe_adb(vm: AndroidVM, args: list[str], timeout: float = 20.0) -> subprocess.CompletedProcess[str]:
    try:
        return vm.adb(*args, timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            subprocess.run([vm.adb_bin, "disconnect", vm.adb_serial], stdin=subprocess.DEVNULL, capture_output=True, timeout=5)
            subprocess.run([vm.adb_bin, "connect", vm.adb_serial], stdin=subprocess.DEVNULL, capture_output=True, timeout=8)
        except Exception:
            pass
        return vm.adb(*args, timeout=timeout)


def screencap_stats(vm: AndroidVM, save_path: str | None = None) -> dict:
    r = subprocess.run(
        [vm.adb_bin, "-s", vm.adb_serial, "exec-out", "screencap", "-p"],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=False,
        timeout=20.0,
    )
    data = r.stdout
    if save_path:
        with open(save_path, "wb") as f:
            f.write(data)
    if r.returncode != 0 or not data.startswith(b"\x89PNG\r\n\x1a\n"):
        return {"ok": False, "reason": "not_png", "rc": r.returncode, "bytes": len(data)}
    pos = 8
    w = h = color_type = 0
    idat = bytearray()
    while pos + 8 <= len(data):
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        chunk = data[pos + 8 : pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            w, h, _bd, color_type = struct.unpack(">IIBB", chunk[:10])
        elif ctype == b"IDAT":
            idat.extend(chunk)
        elif ctype == b"IEND":
            break
    raw = zlib.decompress(bytes(idat))
    bpp = 4 if color_type == 6 else (3 if color_type == 2 else 1)
    stride = 1 + w * bpp
    recon = bytearray(h * w * bpp)
    for y in range(h):
        ftype = raw[y * stride]
        row = raw[y * stride + 1 : (y + 1) * stride]
        out_off = y * w * bpp
        prev_off = (y - 1) * w * bpp
        for i in range(w * bpp):
            a = recon[out_off + i - bpp] if i >= bpp else 0
            b = recon[prev_off + i] if y > 0 else 0
            c = recon[prev_off + i - bpp] if (y > 0 and i >= bpp) else 0
            x = row[i]
            if ftype == 0:
                v = x
            elif ftype == 1:
                v = (x + a) & 0xFF
            elif ftype == 2:
                v = (x + b) & 0xFF
            elif ftype == 3:
                v = (x + ((a + b) >> 1)) & 0xFF
            elif ftype == 4:
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                v = (x + pr) & 0xFF
            else:
                v = x
            recon[out_off + i] = v
    samples = set()
    non_black = 0
    total = 0
    for y in range(0, h, 8):
        for x in range(0, w, 8):
            off = (y * w + x) * bpp
            px = tuple(recon[off : off + bpp])
            samples.add(px)
            total += 1
            if any(ch > 8 for ch in px[:3]):
                non_black += 1
    return {
        "ok": len(samples) >= 8 and non_black > 0,
        "w": w,
        "h": h,
        "bytes": len(data),
        "unique_sampled_colors": len(samples),
        "non_black_samples": non_black,
        "total_samples": total,
    }


def parse_uart_phases(log_text: str) -> dict:
    phases: dict[str, float] = {}
    patterns = {
        "stage1_switch_s": r"\[\s*(\d+\.\d+)\].*LEVIA_ANDROID_STAGE1_SWITCH|LEVIA_ANDROID_STAGE1_SWITCH",
        "init_first_stage_s": r"\[\s*(\d+\.\d+)\]\s+init:\s+init first stage started",
        "zygote_start_s": r"\[\s*(\d+\.\d+)\]\s+init:\s+starting service 'zygote'",
        "surfaceflinger_start_s": r"\[\s*(\d+\.\d+)\]\s+init:\s+starting service 'surfaceflinger'",
        "boot_completed_prop_s": r"\[\s*(\d+\.\d+)\].*sys\.boot_completed",
    }
    for k, pat in patterns.items():
        m = re.search(pat, log_text)
        if m and m.lastindex:
            try:
                phases[k] = float(m.group(1))
            except ValueError:
                pass
    return phases


def parse_meminfo(txt: str) -> dict[str, int]:
    want = {
        "MemTotal",
        "MemFree",
        "MemAvailable",
        "Buffers",
        "Cached",
        "Slab",
        "SReclaimable",
        "SUnreclaim",
    }
    out: dict[str, int] = {}
    for line in txt.splitlines():
        parts = line.split(":")
        if len(parts) != 2:
            continue
        key = parts[0].strip()
        if key in want:
            m = re.search(r"(\d+)", parts[1])
            if m:
                out[key] = int(m.group(1))
    return out


def parse_dumpsys_pss_kb(txt: str) -> int | None:
    m = re.search(r"TOTAL PSS:\s*(\d+)", txt)
    if m:
        return int(m.group(1))
    m = re.search(r"^\s*TOTAL\s+(\d+)\s+\d+", txt, re.M)
    if m:
        return int(m.group(1))
    return None


def parse_am_start(txt: str) -> dict:
    res: dict[str, object] = {}
    for key in ("Status", "LaunchState", "Activity", "TotalTime", "WaitTime"):
        m = re.search(rf"^{key}:\s*(.+)$", txt, re.M)
        if m:
            val = m.group(1).strip()
            if key in ("TotalTime", "WaitTime"):
                try:
                    res[key] = int(val)
                except ValueError:
                    res[key] = val
            else:
                res[key] = val
    return res


def parse_gfxinfo(txt: str) -> dict:
    out: dict[str, object] = {}
    patterns = {
        "total_frames": (r"Total frames rendered:\s*(\d+)", int),
        "janky_frames": (r"Janky frames:\s*(\d+)\s*\(", int),
        "janky_pct": (r"Janky frames:\s*\d+\s*\(([0-9.]+)%\)", float),
        "p50_ms": (r"50th percentile:\s*(\d+)ms", int),
        "p90_ms": (r"90th percentile:\s*(\d+)ms", int),
        "p95_ms": (r"95th percentile:\s*(\d+)ms", int),
        "p99_ms": (r"99th percentile:\s*(\d+)ms", int),
        "gpu_p50_ms": (r"50th gpu percentile:\s*(\d+)ms", int),
        "gpu_p90_ms": (r"90th gpu percentile:\s*(\d+)ms", int),
    }
    for k, (pat, conv) in patterns.items():
        m = re.search(pat, txt)
        if m:
            out[k] = conv(m.group(1))
    if out.get("total_frames") == 0:
        for pk in ("p50_ms", "p90_ms", "p95_ms", "p99_ms", "gpu_p50_ms", "gpu_p90_ms"):
            out.pop(pk, None)
    return out


def parse_proc_snapshot(vm: AndroidVM) -> dict:
    sep = "===SEP==="
    cmd = f"cat /proc/stat; echo '{sep}'; cat /proc/vmstat; echo '{sep}'; cat /proc/interrupts"
    txt = safe_adb(vm, ["shell", cmd], timeout=15.0).stdout
    parts = txt.split(sep)
    stat_txt = parts[0] if len(parts) > 0 else ""
    vmstat_txt = parts[1] if len(parts) > 1 else ""
    irq_txt = parts[2] if len(parts) > 2 else ""

    cpu_agg: list[int] = []
    ctxt = 0
    processes = 0
    for line in stat_txt.splitlines():
        ps = line.split()
        if not ps:
            continue
        if ps[0] == "cpu":
            cpu_agg = [int(x) for x in ps[1:]]
        elif ps[0] == "ctxt" and len(ps) >= 2:
            ctxt = int(ps[1])
        elif ps[0] == "processes" and len(ps) >= 2:
            processes = int(ps[1])

    vmstat: dict[str, int] = {}
    for line in vmstat_txt.splitlines():
        ps = line.split()
        if len(ps) == 2:
            try:
                vmstat[ps[0]] = int(ps[1])
            except ValueError:
                pass

    irqs: dict[str, int] = {}
    for line in irq_txt.splitlines():
        if ":" not in line:
            continue
        head, rest = line.split(":", 1)
        iid = head.strip()
        toks = rest.split()
        cnt = 0
        desc_parts = []
        seen_non_num = False
        for t in toks:
            if not seen_non_num and re.fullmatch(r"\d+", t):
                cnt += int(t)
            else:
                seen_non_num = True
                desc_parts.append(t)
        label = f"{iid}:{' '.join(desc_parts[:3])}".strip(":")
        irqs[label] = cnt

    return {"cpu": cpu_agg, "ctxt": ctxt, "processes": processes, "vmstat": vmstat, "irqs": irqs}


def compute_proc_delta(before: dict, after: dict) -> dict:
    c0 = before.get("cpu", [])
    c1 = after.get("cpu", [])
    n = min(len(c0), len(c1))
    d = [max(0, c1[i] - c0[i]) for i in range(n)]
    tot = sum(d) or 1
    # Linux /proc/stat fields: user nice system idle iowait irq softirq steal
    def field(idx: int) -> int:
        return d[idx] if idx < len(d) else 0

    user_pct = 100.0 * (field(0) + field(1)) / tot
    sys_pct = 100.0 * (field(2) + field(5) + field(6)) / tot
    idle_pct = 100.0 * field(3) / tot
    iowait_pct = 100.0 * field(4) / tot
    irq_pct = 100.0 * (field(5) + field(6)) / tot

    vm0 = before.get("vmstat", {})
    vm1 = after.get("vmstat", {})
    pgfault_delta = vm1.get("pgfault", 0) - vm0.get("pgfault", 0)
    pgmajfault_delta = vm1.get("pgmajfault", 0) - vm0.get("pgmajfault", 0)

    irq0 = before.get("irqs", {})
    irq1 = after.get("irqs", {})
    irq_deltas = {}
    for k, v1 in irq1.items():
        dv = v1 - irq0.get(k, 0)
        if dv > 0:
            irq_deltas[k] = dv
    top_irqs = dict(sorted(irq_deltas.items(), key=lambda kv: -kv[1])[:10])

    return {
        "cpu_user_pct": round(user_pct, 2),
        "cpu_sys_pct": round(sys_pct, 2),
        "cpu_idle_pct": round(idle_pct, 2),
        "cpu_iowait_pct": round(iowait_pct, 2),
        "cpu_irq_pct": round(irq_pct, 2),
        "ctxt_delta": after.get("ctxt", 0) - before.get("ctxt", 0),
        "processes_delta": after.get("processes", 0) - before.get("processes", 0),
        "pgfault_delta": pgfault_delta,
        "pgmajfault_delta": pgmajfault_delta,
        "top_irq_deltas": top_irqs,
    }


BENCH_HEAVY_HTML = """<!doctype html>
<html>
<head>
<meta charset="utf-8">
<title>Levia Cromite Heavy Bench</title>
<style>
  body { margin: 0; font-family: sans-serif; background: #10253f; color: #eef5ff; }
  #hdr { padding: 14px 18px; background: #193b63; font-size: 20px; font-weight: 700; }
  #cv { display: block; width: 100%; height: 140px; background: #0c1c30; }
  #grid { display: grid; grid-template-columns: repeat(4, 1fr); gap: 6px; padding: 8px; }
  .card { background: #1e4675; border: 1px solid #356aa8; border-radius: 6px; padding: 8px; font-size: 12px; }
</style>
</head>
<body>
<div id="hdr">Levia Browser Heavy Workload Benchmark</div>
<canvas id="cv" width="960" height="140"></canvas>
<div id="grid"></div>
<script>
(function() {
  const navStart = performance.now();
  const pathParts = location.pathname.split('/').filter(Boolean);
  let tag = 'run';
  if (pathParts.length >= 3 && pathParts[0] === 'bench_heavy') {
    tag = pathParts[1] + ':' + pathParts[2];
  } else {
    const params = new URLSearchParams(location.search);
    tag = params.get('cold') ? ('cold:' + params.get('cold')) :
          params.get('warm') ? ('warm:' + params.get('warm')) :
          params.get('sustained') ? ('sustained:' + params.get('sustained')) : 'run';
  }

  // 1. DOM creation + forced layout across 1,200 styled cards
  const tDom0 = performance.now();
  const grid = document.getElementById('grid');
  const frag = document.createDocumentFragment();
  for (let i = 0; i < 1200; i++) {
    const d = document.createElement('div');
    d.className = 'card';
    d.textContent = 'Card #' + i + ' [' + tag + ']';
    frag.appendChild(d);
  }
  grid.appendChild(frag);
  let layoutSum = 0;
  for (let i = 0; i < 120; i++) {
    layoutSum += grid.children[i * 10].getBoundingClientRect().height;
  }
  const domLayoutMs = performance.now() - tDom0;

  // 2. Deterministic JS compute: sieve(100000) + sort(8000) + JSON roundtrip
  const tJs0 = performance.now();
  const limit = 100000;
  const isPrime = new Uint8Array(limit + 1);
  isPrime.fill(1, 2);
  for (let p = 2; p * p <= limit; p++) {
    if (isPrime[p]) {
      for (let m = p * p; m <= limit; m += p) isPrime[m] = 0;
    }
  }
  let primeCount = 0;
  for (let i = 2; i <= limit; i++) if (isPrime[i]) primeCount++;

  const arr = [];
  let seed = 0x12345678;
  for (let i = 0; i < 8000; i++) {
    seed = (seed * 1664525 + 1013904223) >>> 0;
    arr.push(seed);
  }
  arr.sort((a, b) => a - b);
  const jsonCopy = JSON.parse(JSON.stringify({ primeCount, head: arr.slice(0, 64), layoutSum }));
  const jsComputeMs = performance.now() - tJs0;

  // 3. 45 rAF frames scrolling + animating 2D canvas
  const cv = document.getElementById('cv');
  const ctx = cv.getContext('2d');
  const frameDeltas = [];
  let frameIdx = 0;
  let lastT = performance.now();
  function step(now) {
    if (frameIdx > 0) frameDeltas.push(now - lastT);
    lastT = now;
    ctx.fillStyle = '#0c1c30';
    ctx.fillRect(0, 0, cv.width, cv.height);
    for (let k = 0; k < 40; k++) {
      ctx.fillStyle = 'hsl(' + ((frameIdx * 9 + k * 7) % 360) + ',75%,55%)';
      ctx.fillRect((k * 24 + frameIdx * 6) % cv.width, 16 + (k % 5) * 22, 18, 16);
    }
    window.scrollTo(0, (frameIdx * 24) % 900);
    frameIdx++;
    if (frameIdx <= 45) {
      requestAnimationFrame(step);
    } else {
      const sorted = frameDeltas.slice().sort((a, b) => a - b);
      const p50 = sorted[Math.floor(sorted.length * 0.5)] || 0;
      const p95 = sorted[Math.min(sorted.length - 1, Math.floor(sorted.length * 0.95))] || 0;
      const totalJsMs = performance.now() - navStart;
      const payload = {
        tag: tag,
        prime_count: jsonCopy.primeCount,
        dom_layout_ms: +domLayoutMs.toFixed(2),
        js_compute_ms: +jsComputeMs.toFixed(2),
        raf_frames: sorted.length,
        raf_p50_ms: +p50.toFixed(2),
        raf_p95_ms: +p95.toFixed(2),
        page_load_ms: +(domLayoutMs + jsComputeMs).toFixed(2),
        total_js_ms: +totalJsMs.toFixed(2)
      };
      document.getElementById('hdr').textContent = 'Browser Bench OK: ' + payload.total_js_ms + ' ms';
      fetch('/beacon', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(payload),
        keepalive: true
      }).catch(() => {});
    }
  }
  requestAnimationFrame(step);
})();
</script>
</body>
</html>
"""


class BenchServer:
    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.get_times: dict[str, float] = {}
        self.beacons: list[tuple[float, dict]] = []
        self.event = threading.Event()

        parent = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                t_now = time.monotonic()
                parsed = urllib.parse.urlparse(self.path)
                if parsed.path == "/favicon.ico":
                    self.send_response(204)
                    self.end_headers()
                    return
                parts = [p for p in parsed.path.split("/") if p]
                tag = "run"
                if len(parts) >= 3 and parts[0] == "bench_heavy":
                    tag = f"{parts[1]}:{parts[2]}"
                else:
                    qs = urllib.parse.parse_qs(parsed.query)
                    for k in ("cold", "warm", "sustained"):
                        if k in qs and qs[k]:
                            tag = f"{k}:{qs[k][0]}"
                            break
                with parent.lock:
                    parent.get_times[tag] = t_now
                body = BENCH_HEAVY_HTML.encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def do_POST(self):
                t_now = time.monotonic()
                cl = int(self.headers.get("Content-Length", "0") or 0)
                raw = self.rfile.read(cl) if cl > 0 else b"{}"
                try:
                    data = json.loads(raw.decode("utf-8", errors="replace"))
                except Exception:
                    data = {"raw": raw.decode("utf-8", errors="replace")}
                with parent.lock:
                    parent.beacons.append((t_now, data))
                    parent.event.set()
                self.send_response(204)
                self.end_headers()

            def log_message(self, fmt, *args):
                pass

        class ReuseTCPServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
            allow_reuse_address = True
            daemon_threads = True

        self.httpd = ReuseTCPServer(("127.0.0.1", 0), Handler)
        self.port = self.httpd.server_address[1]
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
        self.thread.start()

    def reset_beacon(self) -> None:
        with self.lock:
            self.beacons.clear()
            self.event.clear()

    def wait_beacon(self, expected_tag: str | None = None, timeout_s: float = 25.0) -> tuple[float | None, dict | None]:
        deadline = time.monotonic() + timeout_s
        while time.monotonic() < deadline:
            with self.lock:
                for ts, data in reversed(self.beacons):
                    if expected_tag is None or data.get("tag") == expected_tag:
                        t_get = self.get_times.get(str(data.get("tag")))
                        return t_get, data
                self.event.clear()
            rem = deadline - time.monotonic()
            if rem <= 0:
                break
            self.event.wait(timeout=min(0.5, rem))
        return None, None

    def close(self) -> None:
        self.httpd.shutdown()
        self.httpd.server_close()


# The QEMU virt machine has no Bluetooth controller, so the Bluetooth HAL and
# com.android.bluetooth crash-loop on every kernel, stock Linux included. Only
# crashes of those processes are excluded, and they are counted and reported
# (excluded_bt_crash_lines), never dropped silently. Crashes of any other
# android.hardware.* HAL count: a kernel bug can crash a HAL.
_BT_PROC_RE = re.compile(r"(^|[/.@_-])(bluetooth|droid\.bluetooth)([/.@_-]|$)|com\.android\.bluetooth", re.I)
_CRASH_MARKERS = ("FATAL EXCEPTION", "Fatal signal", "backtrace:")


def check_bad_crash_lines(crash_txt: str) -> tuple[int, list[str], int]:
    """Return (bad crash lines, sample, excluded Bluetooth crash lines).

    Lines are grouped by the logging pid (logcat threadtime column 3). A
    tombstone group is attributed to the process named after ">>>"; a Java crash
    to the "Process:" line that follows "FATAL EXCEPTION"; a libc "Fatal signal"
    line to the "(name)" it reports."""
    lines = [l.strip() for l in crash_txt.splitlines()]
    bt_pids: set[str] = set()
    # crashed pid -> executable, from the tombstone header crash_dump logs:
    # "pid: 313, ppid: 1, tid: 1008, name: android.hardwar  >>> /vendor/bin/hw/... <<<".
    # The libc "Fatal signal ... pid 313 (android.hardwar)" line carries only
    # the 15-byte comm, which cannot tell one android.hardware.* HAL from another.
    crashed_exe: dict[str, str] = {}
    for i, ls in enumerate(lines):
        parts = ls.split()
        pid = parts[2] if len(parts) >= 3 else None
        m = re.search(r">>>\s*([^\s<]+)", ls)
        if m and pid and _BT_PROC_RE.search(m.group(1)):
            bt_pids.add(pid)
        m2 = re.search(r"\bpid:\s*(\d+),(?:\s*ppid:\s*\d+,)?\s*tid:\s*\d+,\s*name:.*?>>>\s*([^\s<]+)", ls)
        if m2:
            crashed_exe[m2.group(1)] = m2.group(2)
        m = re.search(r"Process:\s*([^\s,]+)", ls)
        if m and pid and _BT_PROC_RE.search(m.group(1)):
            bt_pids.add(pid)
    bad: list[str] = []
    excluded = 0
    for ls in lines:
        if not ls or ls.startswith("---------"):
            continue
        if not any(k in ls for k in _CRASH_MARKERS):
            continue
        parts = ls.split()
        pid = parts[2] if len(parts) >= 3 else None
        fs = re.search(r"pid (\d+) \(([^)]+)\)", ls)
        exe = crashed_exe.get(fs.group(1)) if fs else None
        is_bt = (pid in bt_pids) or bool(fs and _BT_PROC_RE.search(fs.group(2))) or bool(exe and _BT_PROC_RE.search(exe))
        if is_bt:
            excluded += 1
        else:
            bad.append(f"{ls} [exe={exe}]" if exe else ls)
    return len(bad), bad[:10], excluded


def med(vals: list[float | int]) -> float | None:
    return round(float(statistics.median(vals)), 2) if vals else None


def resolve_target(target: str) -> tuple[str, str | None, str | None]:
    if target == "levia-on-lineage24":
        return (
            "lineage24-android17",
            os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image"),
            os.path.join(REPO_ROOT, ".build", "android17", "distros", "_shared", "stage1-initrd-levia.cpio.gz"),
        )
    return (target, None, None)


def benchmark_distro(distro: str, boot_runs: int, ui_trials: int, binder_bin: str, app_c_bin: str) -> dict:
    print(f"\n==================== BENCHMARKING {distro} ====================")
    base_distro, kernel_override, initrd_override = resolve_target(distro)
    boot_times: list[float] = []
    stage1_phases: dict[str, float] = {}
    vm: AndroidVM | None = None

    # Suite 1: Boots (keep final boot VM open)
    for r_idx in range(1, boot_runs + 1):
        log_path = f"/tmp/levia_a17_bench_{distro}_boot{r_idx}.log"
        vm = AndroidVM(
            base_distro,
            log_path,
            kernel_override=kernel_override,
            initrd_override=initrd_override,
            snapshot_rw=True,
        )
        try:
            dt = vm.wait_adb_boot(timeout_s=120.0)
            boot_times.append(round(dt, 3))
            print(f"  [{distro}] Boot {r_idx}/{boot_runs}: {dt:.2f}s (danger={vm.has_kernel_danger()})")
            if r_idx == boot_runs:
                stage1_phases = parse_uart_phases(vm.read_log())
            else:
                vm.close()
                vm = None
        except Exception:
            vm.close()
            raise

    assert vm is not None
    srv = BenchServer()
    try:
        time.sleep(2.0)

        # Memory footprint
        mem_txt = safe_adb(vm, ["shell", "cat /proc/meminfo"], timeout=10.0).stdout
        meminfo = parse_meminfo(mem_txt)
        pss = {}
        for proc in ("system_server", "surfaceflinger", "rip.moth.cocoonshell"):
            out = safe_adb(vm, ["shell", f"dumpsys meminfo {proc}"], timeout=15.0).stdout
            pss[proc] = parse_dumpsys_pss_kb(out)

        suite1 = {
            "boot_times_s": boot_times,
            "boot_median_s": med(boot_times),
            "uart_phases_s": stage1_phases,
            "meminfo_kb": meminfo,
            "pss_kb": pss,
        }
        print(f"  [{distro}] MemAvailable={meminfo.get('MemAvailable')} kB, PSS={pss}")

        # Suite 2: Native Android kernel / Binder / BufferQueue
        safe_adb(vm, ["push", binder_bin, "/data/local/tmp/bench_binder_ping"], timeout=20.0)
        safe_adb(vm, ["push", app_c_bin, "/data/local/tmp/bench_app_android"], timeout=20.0)
        safe_adb(vm, ["shell", "chmod", "755", "/data/local/tmp/bench_binder_ping", "/data/local/tmp/bench_app_android"], timeout=10.0)

        b_out = safe_adb(vm, ["shell", "/data/local/tmp/bench_binder_ping", "500"], timeout=30.0).stdout.strip()
        binder_res: dict[str, object] = {"raw": b_out}
        m_b = re.search(r"BINDER_RTT_US\s+median=([0-9.]+)\s+p95=([0-9.]+)\s+p99=([0-9.]+)\s+iters=(\d+)\s+ok=(\d+)", b_out)
        if m_b:
            binder_res.update({
                "median_us": float(m_b.group(1)),
                "p95_us": float(m_b.group(2)),
                "p99_us": float(m_b.group(3)),
                "iters": int(m_b.group(4)),
                "ok": int(m_b.group(5)) == 1,
            })

        ac_out = safe_adb(vm, ["shell", "/data/local/tmp/bench_app_android /data/local/tmp 400"], timeout=30.0).stdout.strip()
        app_c_res: dict[str, object] = {"raw": ac_out}
        m_c = re.search(
            r"APP_C_RESULT\s+frames=(\d+)\s+ops_s=([0-9.]+)\s+p50_us=([0-9.]+)\s+p95_us=([0-9.]+)\s+p99_us=([0-9.]+)\s+total_ms=([0-9.]+)\s+ok=(\d+)",
            ac_out,
        )
        if m_c:
            app_c_res.update({
                "frames": int(m_c.group(1)),
                "ops_s": float(m_c.group(2)),
                "p50_us": float(m_c.group(3)),
                "p95_us": float(m_c.group(4)),
                "p99_us": float(m_c.group(5)),
                "total_ms": float(m_c.group(6)),
                "ok": int(m_c.group(7)) == 1,
            })

        # 10x live Android `service check activity` timed inside guest
        svc_script = (
            "i=0; while [ $i -lt 10 ]; do "
            "t0=$(date +%s%N); service check activity >/dev/null 2>&1; t1=$(date +%s%N); "
            "echo $((t1 - t0)); i=$((i + 1)); done"
        )
        svc_out = safe_adb(vm, ["shell", svc_script], timeout=20.0).stdout
        svc_ms = []
        for line in svc_out.splitlines():
            ls = line.strip()
            if ls.isdigit():
                svc_ms.append(int(ls) / 1e6)
        suite2 = {
            "bench_binder": binder_res,
            "bench_app_android": app_c_res,
            "service_check_activity_ms": {
                "samples_ms": [round(x, 2) for x in svc_ms],
                "median_ms": med(svc_ms),
                "mean_ms": round(statistics.mean(svc_ms), 2) if svc_ms else None,
            },
        }
        print(f"  [{distro}] binder_rtt_med={binder_res.get('median_us')}us app_c_p50={app_c_res.get('p50_us')}us svc_check={suite2['service_check_activity_ms']['median_ms']}ms")

        # Suite 3: CocoonFE Shell/Launcher
        cocoon_png = screencap_stats(vm, f"/tmp/levia_a17_bench_{distro}_cocoon.png")
        cocoon_cold: list[int] = []
        cocoon_warm: list[int] = []
        for _ in range(ui_trials):
            safe_adb(vm, ["shell", "am start -W -a android.settings.SETTINGS"], timeout=20.0)
            time.sleep(0.4)
            safe_adb(vm, ["shell", "am force-stop rip.moth.cocoonshell"], timeout=10.0)
            time.sleep(0.8)
            r = safe_adb(vm, ["shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity"], timeout=25.0)
            p = parse_am_start(r.stdout)
            if isinstance(p.get("TotalTime"), int):
                cocoon_cold.append(int(p["TotalTime"]))
        for _ in range(ui_trials):
            r_set = safe_adb(vm, ["shell", "am start -W -a android.settings.SETTINGS"], timeout=20.0)
            time.sleep(0.6)
            r = safe_adb(vm, ["shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity"], timeout=25.0)
            p = parse_am_start(r.stdout)
            if isinstance(p.get("TotalTime"), int):
                cocoon_warm.append(int(p["TotalTime"]))
            else:
                print(f"  [{distro}] WARM_MISS: set_rc={r_set.returncode} coc_rc={r.returncode} coc_out={r.stdout[:120]!r}")
                dl = safe_adb(vm, ["shell", "logcat -b main -b system -b crash -d -t 4000 | grep -iE 'ANR in|Watchdog|SWT|Blocked| F |Abort|RefBase|libbinder.*dead|SurfaceFlinger.*died|ActivityTaskManager.*Timeout' | grep -vi bluetooth | tail -n 35"], timeout=15.0).stdout
                for dln in dl.splitlines():
                    print(f"  [{distro}] WARM_LOG: {dln.strip()}")

        safe_adb(vm, ["shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity"], timeout=20.0)
        time.sleep(0.3)
        safe_adb(vm, ["shell", "dumpsys gfxinfo rip.moth.cocoonshell reset"], timeout=10.0)
        for s in range(6):
            if s % 2 == 0:
                safe_adb(vm, ["shell", "input swipe 640 600 640 200 220"], timeout=10.0)
            else:
                safe_adb(vm, ["shell", "input swipe 640 200 640 600 220"], timeout=10.0)
            time.sleep(0.3)
        time.sleep(0.5)
        cocoon_gfx = parse_gfxinfo(safe_adb(vm, ["shell", "dumpsys gfxinfo rip.moth.cocoonshell"], timeout=15.0).stdout)

        lineage_ref = None
        pkgs = safe_adb(vm, ["shell", "pm list packages com.android.launcher3"], timeout=10.0).stdout
        if "com.android.launcher3" in pkgs:
            comp = "com.android.launcher3/com.android.launcher3.uioverrides.QuickstepLauncher"
            comp_probe = safe_adb(vm, ["shell", "cmd package resolve-activity --brief -a android.intent.action.MAIN -c android.intent.category.LAUNCHER com.android.launcher3"], timeout=10.0).stdout.strip().splitlines()
            for ln in comp_probe:
                if "com.android.launcher3/" in ln:
                    comp = ln.strip()
            l_cold = []
            for _ in range(2):
                safe_adb(vm, ["shell", "am force-stop com.android.launcher3"], timeout=10.0)
                time.sleep(0.4)
                r = safe_adb(vm, ["shell", f"am start -W -n {comp}"], timeout=25.0)
                p = parse_am_start(r.stdout)
                if isinstance(p.get("TotalTime"), int):
                    l_cold.append(int(p["TotalTime"]))
            lineage_ref = {"component": comp, "cold_ms": l_cold, "cold_median_ms": med(l_cold)}

        suite3 = {
            "screenshot": cocoon_png,
            "cold_launch_ms": cocoon_cold,
            "cold_median_ms": med(cocoon_cold),
            "warm_launch_ms": cocoon_warm,
            "warm_median_ms": med(cocoon_warm),
            "gfxinfo": cocoon_gfx,
            "lineage_stock_launcher_ref": lineage_ref,
        }
        print(f"  [{distro}] CocoonFE cold={suite3['cold_median_ms']}ms warm={suite3['warm_median_ms']}ms gfx={cocoon_gfx} png_ok={cocoon_png['ok']}")

        # Suite 4a (Jelly WebView, apples-to-apples) + Suite 4b (Cromite)
        safe_adb(vm, ["reverse", f"tcp:{srv.port}", f"tcp:{srv.port}"], timeout=10.0)

        def agg_beacons(bs: list[dict], key: str) -> float | None:
            vals = [float(b[key]) for b in bs if isinstance(b.get(key), (int, float))]
            return med(vals)

        def run_browser_suite(
            pkg: str,
            tag_prefix: str,
            trials: int,
            beacon_timeout_s: float,
            shot_name: str,
            collect_profile: bool,
        ) -> dict:
            safe_adb(vm, ["reverse", f"tcp:{srv.port}", f"tcp:{srv.port}"], timeout=10.0)
            prof_before = parse_proc_snapshot(vm) if collect_profile else None
            cold_total: list[int] = []
            cold_ttfb: list[float] = []
            cold_beacons: list[dict] = []
            shot_png: dict = {"ok": False}

            for idx in range(trials):
                safe_adb(vm, ["shell", "am", "force-stop", pkg], timeout=10.0)
                time.sleep(0.8)
                srv.reset_beacon()
                tag = f"{tag_prefix}_cold:{idx}"
                t_launch = time.monotonic()
                r = safe_adb(
                    vm,
                    [
                        "shell", "am", "start", "-W",
                        "-a", "android.intent.action.VIEW",
                        "-d", f"http://127.0.0.1:{srv.port}/bench_heavy/{tag_prefix}_cold/{idx}",
                        pkg,
                    ],
                    timeout=30.0,
                )
                p = parse_am_start(r.stdout)
                if isinstance(p.get("TotalTime"), int) and int(p["TotalTime"]) > 0:
                    cold_total.append(int(p["TotalTime"]))
                t_get, beacon = srv.wait_beacon(expected_tag=tag, timeout_s=beacon_timeout_s)
                if t_get is not None:
                    cold_ttfb.append(round((t_get - t_launch) * 1000.0, 2))
                if beacon:
                    cold_beacons.append(beacon)
                if idx == trials - 1:
                    time.sleep(0.5)
                    shot_png = screencap_stats(vm, f"/tmp/levia_a17_bench_{distro}_{shot_name}.png")

            warm_total: list[int] = []
            warm_beacons: list[dict] = []
            for idx in range(trials):
                safe_adb(vm, ["shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity"], timeout=20.0)
                time.sleep(0.4)
                srv.reset_beacon()
                tag = f"{tag_prefix}_warm:{idx}"
                r = safe_adb(
                    vm,
                    [
                        "shell", "am", "start", "-W",
                        "-a", "android.intent.action.VIEW",
                        "-d", f"http://127.0.0.1:{srv.port}/bench_heavy/{tag_prefix}_warm/{idx}",
                        pkg,
                    ],
                    timeout=30.0,
                )
                p = parse_am_start(r.stdout)
                if isinstance(p.get("TotalTime"), int) and int(p["TotalTime"]) > 0:
                    warm_total.append(int(p["TotalTime"]))
                _tg, beacon = srv.wait_beacon(expected_tag=tag, timeout_s=beacon_timeout_s)
                if beacon:
                    warm_beacons.append(beacon)

            time.sleep(0.5)
            safe_adb(vm, ["shell", "dumpsys", "gfxinfo", pkg, "reset"], timeout=10.0)
            for s in range(6):
                if s % 2 == 0:
                    safe_adb(vm, ["shell", "input swipe 640 650 640 180 250"], timeout=10.0)
                else:
                    safe_adb(vm, ["shell", "input swipe 640 180 640 650 250"], timeout=10.0)
                time.sleep(0.2)
            time.sleep(0.5)
            gfx = parse_gfxinfo(safe_adb(vm, ["shell", "dumpsys", "gfxinfo", pkg], timeout=15.0).stdout)

            prof_delta = compute_proc_delta(prof_before, parse_proc_snapshot(vm)) if prof_before is not None else None
            all_beacons = cold_beacons + warm_beacons
            res = {
                "package": pkg,
                "screenshot": shot_png,
                "cold_launch_ms": cold_total,
                "cold_median_ms": med(cold_total),
                "cold_http_ttfb_ms": cold_ttfb,
                "cold_http_ttfb_median_ms": med(cold_ttfb),
                "warm_launch_ms": warm_total,
                "warm_median_ms": med(warm_total),
                "cold_beacons": cold_beacons,
                "warm_beacons": warm_beacons,
                "beacon_count": len(all_beacons),
                "beacon_medians": {
                    "dom_layout_ms": agg_beacons(all_beacons, "dom_layout_ms"),
                    "js_compute_ms": agg_beacons(all_beacons, "js_compute_ms"),
                    "raf_p50_ms": agg_beacons(all_beacons, "raf_p50_ms"),
                    "raf_p95_ms": agg_beacons(all_beacons, "raf_p95_ms"),
                    "page_load_ms": agg_beacons(all_beacons, "page_load_ms"),
                    "total_js_ms": agg_beacons(all_beacons, "total_js_ms"),
                },
                "gfxinfo": gfx,
            }
            if prof_delta is not None:
                res["kernel_profile_delta"] = prof_delta
            return res

        suite4a = run_browser_suite("org.lineageos.jelly", "jelly", ui_trials, 25.0, "jelly", True)
        pd_a = suite4a.get("kernel_profile_delta") or {}
        print(
            f"  [{distro}] Jelly cold={suite4a['cold_median_ms']}ms warm={suite4a['warm_median_ms']}ms "
            f"beacons={suite4a['beacon_count']} js={suite4a['beacon_medians']['total_js_ms']}ms "
            f"gfx={suite4a['gfxinfo']} sys_cpu={pd_a.get('cpu_sys_pct')}%"
        )

        safe_adb(vm, ["shell", "am", "force-stop", "org.lineageos.jelly"], timeout=10.0)
        cromite_trials = min(2, ui_trials)
        suite4b = run_browser_suite("org.cromite.cromite", "cromite", cromite_trials, 25.0, "cromite", False)
        print(
            f"  [{distro}] Cromite cold={suite4b['cold_median_ms']}ms warm={suite4b['warm_median_ms']}ms "
            f"beacons={suite4b['beacon_count']} js={suite4b['beacon_medians']['total_js_ms']}ms "
            f"gfx={suite4b['gfxinfo']} png_ok={suite4b['screenshot'].get('ok')}"
        )

        # Suite 5: Sustained Multi-App Load & Health (4 cycles: CocoonFE <-> Jelly + native C)
        cycles = []
        for c in range(4):
            safe_adb(vm, ["shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity"], timeout=20.0)
            time.sleep(0.5)
            srv.reset_beacon()
            tag = f"sustained:{c}"
            r = safe_adb(
                vm,
                ["shell", "am", "start", "-W", "-a", "android.intent.action.VIEW", "-d", f"http://127.0.0.1:{srv.port}/bench_heavy/sustained/{c}", "org.lineageos.jelly"],
                timeout=30.0,
            )
            p = parse_am_start(r.stdout)
            _tg, beacon = srv.wait_beacon(expected_tag=tag, timeout_s=20.0)
            safe_adb(vm, ["shell", "input swipe 640 650 640 180 220; input swipe 640 180 640 650 220"], timeout=10.0)
            ac_cyc = safe_adb(vm, ["shell", "/data/local/tmp/bench_app_android /data/local/tmp 200"], timeout=25.0).stdout
            mc = re.search(r"p50_us=([0-9.]+)\s+p95_us=([0-9.]+)\s+p99_us=([0-9.]+)", ac_cyc)
            cycles.append({
                "cycle": c,
                "reload_total_ms": p.get("TotalTime"),
                "beacon_total_js_ms": beacon.get("total_js_ms") if beacon else None,
                "app_c_p50_us": float(mc.group(1)) if mc else None,
                "app_c_p99_us": float(mc.group(3)) if mc else None,
            })

        final_mem = parse_meminfo(safe_adb(vm, ["shell", "cat /proc/meminfo"], timeout=10.0).stdout)
        cpuinfo_top = safe_adb(vm, ["shell", "dumpsys cpuinfo | head -n 12"], timeout=15.0).stdout.splitlines()
        crash_txt = safe_adb(vm, ["shell", "logcat -b crash -d -t 1500"], timeout=15.0).stdout
        bad_n, bad_lines, bt_excluded = check_bad_crash_lines(crash_txt)
        tombstone_sample = ""
        if bad_n > 0:
            shown = 0
            for cl in crash_txt.splitlines():
                cls = cl.strip()
                if cls and "bluetooth" not in cls.lower():
                    if any(tok in cls for tok in (" F ", "Abort message:", "FORTIFY", "Fatal", "FATAL", "Cmdline:", "pid:", "Cause:", "backtrace:", "#00 ", "#01 ", "#02 ", "#03 ", "#04 ")):
                        print(f"  [{distro}] CRASH_CTX: {cls}")
                        shown += 1
                        if shown >= 90:
                            break
            main_f = safe_adb(vm, ["shell", "logcat -b main -b system -d -t 8000 | grep -E ' F |Check failed|Watchdog|HWComposer|AidlComposer|SurfaceFlinger.*(died|crash|abort|fail)|OutOfMemory|EMFILE|Too many open files|Failed to dup|RenderThread|HeapTaskDaemon' | grep -vi bluetooth | head -n 60"], timeout=15.0).stdout
            for ml in main_f.splitlines():
                print(f"  [{distro}] MAIN_FATAL: {ml.strip()}")
            ts_cmd = "for f in $(ls -tr /data/tombstones/tombstone_* 2>/dev/null); do grep -qi bluetooth \"$f\" || { echo \"=== $f ===\"; head -n 45 \"$f\"; break; }; done"
            tombstone_sample = safe_adb(vm, ["shell", ts_cmd], timeout=15.0).stdout
            for tl in tombstone_sample.splitlines():
                if "Abort message:" in tl or "signal " in tl or "Cmdline:" in tl or "#00 " in tl:
                    print(f"  [{distro}] TOMBSTONE: {tl.strip()}")
        danger = vm.has_kernel_danger()
        suite5 = {
            "cycles": cycles,
            "reload_median_ms": med([c["reload_total_ms"] for c in cycles if isinstance(c.get("reload_total_ms"), (int, float))]),
            "beacon_js_median_ms": med([c["beacon_total_js_ms"] for c in cycles if isinstance(c.get("beacon_total_js_ms"), (int, float))]),
            "app_c_p50_median_us": med([c["app_c_p50_us"] for c in cycles if isinstance(c.get("app_c_p50_us"), (int, float))]),
            "app_c_p99_median_us": med([c["app_c_p99_us"] for c in cycles if isinstance(c.get("app_c_p99_us"), (int, float))]),
            "final_meminfo_kb": final_mem,
            "dumpsys_cpuinfo_top12": cpuinfo_top,
            "bad_crash_lines": bad_n,
            "bad_crash_sample": bad_lines,
            "excluded_bt_crash_lines": bt_excluded,
            "tombstone_sample": tombstone_sample,
            "has_kernel_danger": danger,
        }
        print(f"  [{distro}] Sustained: danger={danger} bad_crash={bad_n} excluded_bt_crash={bt_excluded} final_MemAvail={final_mem.get('MemAvailable')} kB")

        return {
            "distro": distro,
            "kernel": vm.kernel,
            "suite1_boot_mem": suite1,
            "suite2_native_ipc": suite2,
            "suite3_cocoonfe": suite3,
            "suite4a_jelly": suite4a,
            "suite4b_cromite": suite4b,
            "suite5_sustained": suite5,
        }
    finally:
        srv.close()
        vm.close()


def extract_metric(res: dict, path: tuple[str, ...]) -> float | None:
    cur: object = res
    for p in path:
        if not isinstance(cur, dict) or p not in cur:
            return None
        cur = cur[p]
    return float(cur) if isinstance(cur, (int, float)) else None


def print_comparison_pair(results: dict[str, dict], left_key: str, right_key: str, left_hdr: str, right_hdr: str) -> list[dict]:
    if left_key not in results or right_key not in results:
        return []
    a = results[left_key]
    b = results[right_key]
    # (label, path, lower_is_better)
    rows_spec = [
        ("boot_median_s", ("suite1_boot_mem", "boot_median_s"), True),
        ("mem_available_kb", ("suite1_boot_mem", "meminfo_kb", "MemAvailable"), False),
        ("mem_free_kb", ("suite1_boot_mem", "meminfo_kb", "MemFree"), False),
        ("binder_rtt_median_us", ("suite2_native_ipc", "bench_binder", "median_us"), True),
        ("binder_rtt_p99_us", ("suite2_native_ipc", "bench_binder", "p99_us"), True),
        ("app_c_ops_s", ("suite2_native_ipc", "bench_app_android", "ops_s"), False),
        ("app_c_p50_us", ("suite2_native_ipc", "bench_app_android", "p50_us"), True),
        ("app_c_p99_us", ("suite2_native_ipc", "bench_app_android", "p99_us"), True),
        ("service_check_activity_ms", ("suite2_native_ipc", "service_check_activity_ms", "median_ms"), True),
        ("cocoon_cold_ms", ("suite3_cocoonfe", "cold_median_ms"), True),
        ("cocoon_warm_ms", ("suite3_cocoonfe", "warm_median_ms"), True),
        ("cocoon_gfx_p50_ms", ("suite3_cocoonfe", "gfxinfo", "p50_ms"), True),
        ("cocoon_gfx_p90_ms", ("suite3_cocoonfe", "gfxinfo", "p90_ms"), True),
        ("jelly_cold_ms", ("suite4a_jelly", "cold_median_ms"), True),
        ("jelly_warm_ms", ("suite4a_jelly", "warm_median_ms"), True),
        ("jelly_ttfb_ms", ("suite4a_jelly", "cold_http_ttfb_median_ms"), True),
        ("jelly_dom_layout_ms", ("suite4a_jelly", "beacon_medians", "dom_layout_ms"), True),
        ("jelly_js_compute_ms", ("suite4a_jelly", "beacon_medians", "js_compute_ms"), True),
        ("jelly_raf_p50_ms", ("suite4a_jelly", "beacon_medians", "raf_p50_ms"), True),
        ("jelly_total_js_ms", ("suite4a_jelly", "beacon_medians", "total_js_ms"), True),
        ("jelly_gfx_p50_ms", ("suite4a_jelly", "gfxinfo", "p50_ms"), True),
        ("jelly_gfx_p90_ms", ("suite4a_jelly", "gfxinfo", "p90_ms"), True),
        ("jelly_sys_cpu_pct", ("suite4a_jelly", "kernel_profile_delta", "cpu_sys_pct"), True),
        ("jelly_pgfault_delta", ("suite4a_jelly", "kernel_profile_delta", "pgfault_delta"), True),
        ("cromite_cold_ms", ("suite4b_cromite", "cold_median_ms"), True),
        ("cromite_warm_ms", ("suite4b_cromite", "warm_median_ms"), True),
        ("cromite_ttfb_ms", ("suite4b_cromite", "cold_http_ttfb_median_ms"), True),
        ("cromite_dom_layout_ms", ("suite4b_cromite", "beacon_medians", "dom_layout_ms"), True),
        ("cromite_js_compute_ms", ("suite4b_cromite", "beacon_medians", "js_compute_ms"), True),
        ("cromite_raf_p50_ms", ("suite4b_cromite", "beacon_medians", "raf_p50_ms"), True),
        ("cromite_total_js_ms", ("suite4b_cromite", "beacon_medians", "total_js_ms"), True),
        ("cromite_gfx_p50_ms", ("suite4b_cromite", "gfxinfo", "p50_ms"), True),
        ("cromite_gfx_p90_ms", ("suite4b_cromite", "gfxinfo", "p90_ms"), True),
        ("sustained_reload_ms", ("suite5_sustained", "reload_median_ms"), True),
        ("sustained_beacon_js_ms", ("suite5_sustained", "beacon_js_median_ms"), True),
        ("sustained_app_c_p50_us", ("suite5_sustained", "app_c_p50_median_us"), True),
        ("sustained_app_c_p99_us", ("suite5_sustained", "app_c_p99_median_us"), True),
    ]
    print(f"\n================ TRACK 2 COMPARISON: {left_key} vs {right_key} ================")
    print(f"{'Metric':<28} {left_hdr:>12} {right_hdr:>12} {'Win%':>9}  {'Outcome'}")
    print("-" * 76)
    summary = []
    wins = losses = 0
    for name, path, lower_better in rows_spec:
        va = extract_metric(a, path)
        vb = extract_metric(b, path)
        if va is None or vb is None or vb == 0:
            print(f"{name:<28} {str(va):>12} {str(vb):>12} {'n/a':>9}  SKIP")
            continue
        if lower_better:
            adv_pct = (vb - va) / vb * 100.0
            win = va <= vb
        else:
            adv_pct = (va - vb) / vb * 100.0
            win = va >= vb
        if win:
            wins += 1
        else:
            losses += 1
        tag = "WIN" if win else "LOSS"
        print(f"{name:<28} {va:>12.2f} {vb:>12.2f} {adv_pct:>+8.1f}%  {tag}")
        summary.append({"metric": name, "levia": va, "lineage": vb, "adv_pct": round(adv_pct, 2), "win": win})
    print("-" * 76)
    print(f"SUMMARY: {wins}/{wins + losses} wins ({losses} losses)")
    for dname, dres in ((left_key, a), (right_key, b)):
        cb = dres.get("suite4b_cromite", {})
        bm = cb.get("beacon_medians", {})
        print(
            f"CROMITE_SUMMARY[{dname}]: cold={cb.get('cold_median_ms')}ms warm={cb.get('warm_median_ms')}ms "
            f"beacons={cb.get('beacon_count')} ttfb={cb.get('cold_http_ttfb_median_ms')}ms "
            f"total_js={bm.get('total_js_ms')}ms"
        )
    return summary


def print_comparison(results: dict[str, dict]) -> list[dict]:
    return print_comparison_pair(results, "levia-android17-cocoon", "lineage24-android17", "Levia-A17", "Lineage-GKI")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--distros", default="levia-android17-cocoon,lineage24-android17")
    ap.add_argument("--out", default=os.path.join(REPO_ROOT, ".build", "android17_bench_baseline.json"))
    ap.add_argument("--boot-runs", type=int, default=2)
    ap.add_argument("--ui-trials", type=int, default=3)
    args = ap.parse_args()

    binder_bin, app_c_bin = ensure_ndk_bins()
    distros = [d.strip() for d in args.distros.split(",") if d.strip()]
    results = {}
    for d in distros:
        results[d] = benchmark_distro(d, args.boot_runs, args.ui_trials, binder_bin, app_c_bin)

    comparison = print_comparison(results)
    comparison_pure_kernel = print_comparison_pair(
        results, "levia-on-lineage24", "lineage24-android17", "Levia-Lin24", "Lineage-GKI"
    )
    payload = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "distros": results,
        "comparison": comparison,
        "comparison_pure_kernel": comparison_pure_kernel,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"\nSaved Track 2 results to {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
