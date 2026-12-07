#!/usr/bin/env python3
"""Extract Android 17 dynamic LP partitions and vendor partition from Android SDK images.

Reads ~/Library/Android/sdk/system-images/android-37.0/default/arm64-v8a/{system,vendor}.img
and extracts clean partition images into .build/android17/aosp17/.
"""
from __future__ import annotations

import argparse
import os
import struct
import sys

LP_HEADER_MAGIC = 0x414C5030


def find_gpt_partition(f, name: str) -> tuple[int, int]:
    f.seek(512)
    hdr = f.read(92)
    sig, _rev, _hsz, _crc, _res, _cur, _bak, _first, _last, _guid, part_lba, nparts, psz, _pcrc = struct.unpack(
        "<8sIIIIQQQQ16sQIII", hdr
    )
    if sig != b"EFI PART":
        raise RuntimeError(f"Not a GPT image (sig={sig!r})")
    f.seek(part_lba * 512)
    for _ in range(nparts):
        ent = f.read(psz)
        _pt, _ug, flba, llba, _attr = struct.unpack("<16s16sQQQ", ent[:56])
        if flba == 0 and llba == 0:
            continue
        pname = ent[56:128].decode("utf-16-le", errors="replace").rstrip("\x00")
        if pname == name:
            return flba * 512, (llba - flba + 1) * 512
    raise KeyError(f"GPT partition {name!r} not found")


def copy_range(src_f, src_off: int, dst_path: str, total_bytes: int, chunk: int = 4 * 1024 * 1024) -> None:
    tmp_path = dst_path + ".tmp"
    src_f.seek(src_off)
    rem = total_bytes
    with open(tmp_path, "wb") as out_f:
        while rem > 0:
            buf = src_f.read(min(chunk, rem))
            if not buf:
                raise EOFError(f"Unexpected EOF extracting {dst_path}, remaining={rem}")
            out_f.write(buf)
            rem -= len(buf)
    os.replace(tmp_path, dst_path)


def extract_super(system_img: str, out_dir: str, wanted: set[str] | None) -> list[str]:
    extracted = []
    with open(system_img, "rb") as f:
        super_off, _super_sz = find_gpt_partition(f, "super")
        f.seek(super_off + 12288)
        hdr = f.read(256)
        magic, _maj, _min, hdr_sz = struct.unpack("<IHHI", hdr[:12])
        if magic != LP_HEADER_MAGIC:
            raise RuntimeError(f"Unexpected LP metadata magic={hex(magic)}")
        tables_off = super_off + 12288 + hdr_sz
        p_off, p_num, p_esize = struct.unpack("<III", hdr[80:92])
        e_off, e_num, e_esize = struct.unpack("<III", hdr[92:104])

        extents = []
        f.seek(tables_off + e_off)
        for _ in range(e_num):
            eb = f.read(e_esize)
            num_sec, ttype, tdata, tsrc = struct.unpack("<QIQI", eb[:24])
            extents.append((num_sec, ttype, tdata, tsrc))

        f.seek(tables_off + p_off)
        parts = []
        for _ in range(p_num):
            pb = f.read(p_esize)
            name = pb[:36].split(b"\x00", 1)[0].decode("utf-8", "replace")
            _attrs, fe, ne, _grp = struct.unpack("<IIII", pb[36:52])
            parts.append((name, fe, ne))

        for name, fe, ne in parts:
            if wanted is not None and name not in wanted:
                continue
            if ne == 0:
                continue
            out_path = os.path.join(out_dir, f"{name}.img")
            tmp_path = out_path + ".tmp"
            with open(tmp_path, "wb") as out_f:
                for idx in range(fe, fe + ne):
                    num_sec, ttype, tdata, _tsrc = extents[idx]
                    nbytes = num_sec * 512
                    if ttype == 0:  # TARGET_TYPE_LINEAR
                        f.seek(super_off + tdata * 512)
                        rem = nbytes
                        while rem > 0:
                            buf = f.read(min(4 * 1024 * 1024, rem))
                            if not buf:
                                raise EOFError(f"Unexpected EOF in LP extent for {name}")
                            out_f.write(buf)
                            rem -= len(buf)
                    else:  # TARGET_TYPE_ZERO
                        out_f.truncate(out_f.tell() + nbytes)
                        out_f.seek(nbytes, os.SEEK_CUR)
            os.replace(tmp_path, out_path)
            sz_mb = os.path.getsize(out_path) / (1024 * 1024)
            print(f"[extract_super] Extracted {name}.img ({sz_mb:.1f} MiB)")
            extracted.append(out_path)
    return extracted


def main() -> int:
    ap = argparse.ArgumentParser()
    default_sdk = os.path.expanduser("~/Library/Android/sdk/system-images/android-37.0/default/arm64-v8a")
    ap.add_argument("--sdk-dir", default=default_sdk)
    ap.add_argument("--out-dir", default=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), ".build", "android17", "aosp17"))
    ap.add_argument("--partitions", default="system,system_ext,product,system_dlkm,vendor")
    args = ap.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    wanted = {p.strip() for p in args.partitions.split(",") if p.strip()}

    extract_super(os.path.join(args.sdk_dir, "system.img"), args.out_dir, wanted)
    if "vendor" in wanted:
        vp = os.path.join(args.sdk_dir, "vendor.img")
        with open(vp, "rb") as vf:
            off, sz = find_gpt_partition(vf, "vendor")
            dst = os.path.join(args.out_dir, "vendor.img")
            copy_range(vf, off, dst, sz)
            print(f"[extract_super] Extracted vendor.img ({sz / (1024 * 1024):.1f} MiB from vendor GPT)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
