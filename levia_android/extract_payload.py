#!/usr/bin/env python3
"""Pure-Python Android OTA payload.bin partition extractor for LineageOS 24 (odin3).

Reads payload.bin directly (either from disk or streamed out of an OTA .zip) and
writes requested partitions (default: system,system_ext,product) as raw filesystem images.
Supports REPLACE (0), REPLACE_BZ (1), ZERO (6), REPLACE_XZ (8), and ZSTD (14).
"""
from __future__ import annotations

import argparse
import bz2
import lzma
import os
import shutil
import struct
import subprocess
import sys
import zipfile


def read_varint(buf: memoryview, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7


def iter_proto(data: bytes | memoryview):
    mv = memoryview(data)
    pos = 0
    n = len(mv)
    while pos < n:
        tag, pos = read_varint(mv, pos)
        field = tag >> 3
        wtype = tag & 7
        if wtype == 0:
            val, pos = read_varint(mv, pos)
            yield field, 0, val
        elif wtype == 1:
            val = struct.unpack_from("<Q", mv, pos)[0]
            pos += 8
            yield field, 1, val
        elif wtype == 2:
            ln, pos = read_varint(mv, pos)
            sub = mv[pos : pos + ln]
            pos += ln
            yield field, 2, sub
        elif wtype == 5:
            val = struct.unpack_from("<I", mv, pos)[0]
            pos += 4
            yield field, 5, val
        else:
            raise ValueError(f"Unsupported protobuf wire type {wtype}")


def parse_extent(data: memoryview) -> tuple[int, int]:
    start_block = 0
    num_blocks = 0
    for f, _w, v in iter_proto(data):
        if f == 1:
            start_block = int(v)
        elif f == 2:
            num_blocks = int(v)
    return start_block, num_blocks


def parse_operation(data: memoryview) -> dict:
    op = {"type": 0, "data_offset": 0, "data_length": 0, "dst_extents": []}
    for f, _w, v in iter_proto(data):
        if f == 1:
            op["type"] = int(v)
        elif f == 2:
            op["data_offset"] = int(v)
        elif f == 3:
            op["data_length"] = int(v)
        elif f == 6:
            op["dst_extents"].append(parse_extent(v))
    return op


def parse_partition(data: memoryview) -> dict:
    part = {"name": "", "size": 0, "ops": []}
    for f, _w, v in iter_proto(data):
        if f == 1:
            part["name"] = bytes(v).decode("utf-8", "replace")
        elif f == 7:
            for pf, _pw, pv in iter_proto(v):
                if pf == 1:
                    part["size"] = int(pv)
        elif f == 8:
            part["ops"].append(parse_operation(v))
    return part


def parse_manifest(data: memoryview) -> tuple[int, list[dict]]:
    block_size = 4096
    parts = []
    for f, _w, v in iter_proto(data):
        if f == 3:
            block_size = int(v)
        elif f == 13:
            parts.append(parse_partition(v))
    return block_size, parts


def decompress_zstd(raw: bytes) -> bytes:
    try:
        from compression import zstd as py_zstd  # Python 3.14+
        return py_zstd.decompress(raw)
    except Exception:
        pass
    zstd_bin = shutil.which("zstd")
    if zstd_bin:
        p = subprocess.run([zstd_bin, "-dc"], input=raw, capture_output=True, check=True)
        return p.stdout
    # Fall back to avos-nix-builder nix zstd if needed
    p = subprocess.run(
        ["docker", "exec", "-i", "avos-nix-builder", "sh", "-c", "nix --extra-experimental-features 'nix-command flakes' shell nixpkgs#zstd -c zstd -dc"],
        input=raw,
        capture_output=True,
        check=True,
    )
    return p.stdout


def extract_from_payload_stream(pf, out_dir: str, wanted: set[str]) -> list[str]:
    magic = pf.read(4)
    if magic != b"CrAU":
        raise RuntimeError(f"Bad payload magic: {magic!r}")
    fmt_ver, manifest_sz = struct.unpack(">QQ", pf.read(16))
    if fmt_ver != 2:
        raise RuntimeError(f"Unsupported payload format version: {fmt_ver}")
    meta_sig_sz = struct.unpack(">I", pf.read(4))[0]
    manifest_raw = pf.read(manifest_sz)
    _meta_sig = pf.read(meta_sig_sz)
    blobs_base = pf.tell()

    block_size, parts = parse_manifest(memoryview(manifest_raw))
    extracted = []
    for part in parts:
        name = part["name"]
        if wanted and name not in wanted:
            continue
        out_path = os.path.join(out_dir, f"{name}.img")
        tmp_path = out_path + ".tmp"
        print(f"[extract_payload] Extracting {name}.img ({part['size'] / (1024*1024):.1f} MiB, {len(part['ops'])} ops)...")
        with open(tmp_path, "wb") as out_f:
            if part["size"] > 0:
                out_f.truncate(part["size"])
            for op in part["ops"]:
                otype = op["type"]
                raw = b""
                if op["data_length"] > 0:
                    pf.seek(blobs_base + op["data_offset"])
                    raw = pf.read(op["data_length"])
                if otype == 0:  # REPLACE
                    plain = raw
                elif otype == 1:  # REPLACE_BZ
                    plain = bz2.decompress(raw)
                elif otype == 6:  # ZERO
                    plain = None
                elif otype == 8:  # REPLACE_XZ
                    plain = lzma.decompress(raw)
                elif otype == 14:  # ZSTD
                    plain = decompress_zstd(raw)
                else:
                    raise RuntimeError(f"Unsupported InstallOperation type={otype} in partition {name}")

                if plain is None:
                    zeros = b"\x00" * block_size
                    for sb, nb in op["dst_extents"]:
                        out_f.seek(sb * block_size)
                        for _ in range(nb):
                            out_f.write(zeros)
                else:
                    pos = 0
                    for sb, nb in op["dst_extents"]:
                        nbytes = nb * block_size
                        out_f.seek(sb * block_size)
                        out_f.write(plain[pos : pos + nbytes])
                        pos += nbytes
            if part["size"] > 0:
                out_f.truncate(part["size"])
        os.replace(tmp_path, out_path)
        extracted.append(out_path)
    return extracted


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", required=True, help="Path to LineageOS OTA .zip or payload.bin")
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--partitions", default="system,system_ext,product")
    args = ap.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    wanted = {p.strip() for p in args.partitions.split(",") if p.strip()}

    if zipfile.is_zipfile(args.input):
        with zipfile.ZipFile(args.input, "r") as zf:
            info = zf.getinfo("payload.bin")
            # Check compression: Android OTA zips store payload.bin uncompressed (ZIP_STORED) so seek() works on a slice or extract payload.bin temporarily if needed.
            if info.compress_type == zipfile.ZIP_STORED:
                # Extract payload.bin to a temp file? No, we can find its offset or read via ZipExtFile if sequential, or extract payload.bin -> remove.
                tmp_payload = os.path.join(args.out_dir, "payload.bin.tmp")
                with zf.open(info, "r") as src, open(tmp_payload, "wb") as dst:
                    shutil.copyfileobj(src, dst, 4 * 1024 * 1024)
                try:
                    with open(tmp_payload, "rb") as pf:
                        extract_from_payload_stream(pf, args.out_dir, wanted)
                finally:
                    if os.path.exists(tmp_payload):
                        os.remove(tmp_payload)
            else:
                tmp_payload = os.path.join(args.out_dir, "payload.bin.tmp")
                with zf.open(info, "r") as src, open(tmp_payload, "wb") as dst:
                    shutil.copyfileobj(src, dst, 4 * 1024 * 1024)
                try:
                    with open(tmp_payload, "rb") as pf:
                        extract_from_payload_stream(pf, args.out_dir, wanted)
                finally:
                    if os.path.exists(tmp_payload):
                        os.remove(tmp_payload)
    else:
        with open(args.input, "rb") as pf:
            extract_from_payload_stream(pf, args.out_dir, wanted)
    return 0


if __name__ == "__main__":
    sys.exit(main())
