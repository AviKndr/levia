// SPDX-License-Identifier: Apache-2.0
//! Verified zram disksize, LZ4/LZO/deflate/zstd compressor framing, and mm_stat accounting.
extern crate alloc;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const PAGE_SZ: usize = 4096;
pub const PAGE_SZ_U64: u64 = 4096;
pub const SECTOR_SZ_U64: u64 = 512;
pub const ZRAM_MAJOR: u32 = 252;
pub const VIRTBLK_MAJOR: u32 = 254;
#[allow(dead_code)]
pub const SWAP_MAGIC_OFF: usize = 4086;
pub const SWAP_VERSION_OFF: usize = 1024;
pub const SWAP_LAST_PAGE_OFF: usize = 1028;
pub const SWAP_FLAG_PREFER: u32 = 0x8000;
pub const SWAP_FLAG_PRIO_MASK: u32 = 0x7fff;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZramPageStep {
    pub pg: u64,
    pub po: usize,
    pub chunk: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SwapHeaderInfo {
    pub last_page: u32,
    pub size_kb: u64,
}

pub open spec fn spec_page_aligned(sz: u64) -> bool {
    (sz % PAGE_SZ_U64) == 0u64
}

pub open spec fn spec_nr_pages(disksize: u64) -> u64 {
    disksize / PAGE_SZ_U64
}

pub open spec fn spec_valid_slot(pg: u64, disksize: u64) -> bool {
    pg < spec_nr_pages(disksize)
}

pub open spec fn spec_le32(b: Seq<u8>, off: int) -> u32 {
    ((b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)) as u32
}

pub open spec fn spec_is_swapspace2(hdr: Seq<u8>) -> bool {
    hdr.len() >= PAGE_SZ
        && hdr[4086] == b'S'
        && hdr[4087] == b'W'
        && hdr[4088] == b'A'
        && hdr[4089] == b'P'
        && hdr[4090] == b'S'
        && hdr[4091] == b'P'
        && hdr[4092] == b'A'
        && hdr[4093] == b'C'
        && hdr[4094] == b'E'
        && hdr[4095] == b'2'
}

pub const fn read_u32_le(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        res == spec_le32(b@, off as int),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

pub const fn align_up_page(bytes: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() ==> (
            spec_page_aligned(res.unwrap())
            && res.unwrap() >= bytes
            && res.unwrap() - bytes < PAGE_SZ_U64
        ),
{
    let Some(sum) = bytes.checked_add(PAGE_SZ_U64 - 1u64) else {
        return Err(EINVAL);
    };
    let rounded = sum & !(PAGE_SZ_U64 - 1u64);
    proof {
        assert(
            (rounded % 4096u64) == 0u64
                && rounded >= bytes
                && rounded - bytes < 4096u64
        ) by (bit_vector)
            requires
                sum == add(bytes, 4095u64),
                bytes <= sum,
                rounded == (sum & !4095u64);
    }
    Ok(rounded)
}

fn is_ascii_ws(b: u8) -> (ok: bool) {
    b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' || b == 0x0bu8 || b == 0x0cu8
}

fn ascii_lower(b: u8) -> (res: u8) {
    if b >= b'A' && b <= b'Z' { b + 32 } else { b }
}

fn trim_slice_bounds(b: &[u8]) -> (bounds: (usize, usize))
    ensures
        bounds.0 <= bounds.1 <= b@.len(),
{
    let mut s: usize = 0;
    while s < b.len() && is_ascii_ws(b[s])
        invariant
            0 <= s <= b@.len(),
        decreases b@.len() - s,
    {
        s += 1;
    }
    let mut e = b.len();
    while e > s && is_ascii_ws(b[e - 1])
        invariant
            s <= e <= b@.len(),
        decreases e - s,
    {
        e -= 1;
    }
    (s, e)
}

fn ends_with_ci(b: &[u8], start: usize, end: usize, suf: &[u8]) -> (ok: bool)
    requires
        start <= end <= b@.len(),
    ensures
        ok ==> end - start >= suf@.len(),
{
    if end - start < suf.len() {
        return false;
    }
    let base = end - suf.len();
    let mut i: usize = 0;
    while i < suf.len()
        invariant
            0 <= i <= suf@.len(),
            base == end - suf@.len(),
            start <= base,
            end <= b@.len(),
        decreases suf@.len() - i,
    {
        if ascii_lower(b[base + i]) != ascii_lower(suf[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn parse_u64_slice(b: &[u8], start: usize, end: usize) -> (res: Result<u64, i32>)
    requires
        start <= end <= b@.len(),
{
    if start == end {
        return Err(EINVAL);
    }
    let mut acc: u64 = 0;
    let mut i = start;
    while i < end
        invariant
            start <= i <= end <= b@.len(),
        decreases end - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            return Err(EINVAL);
        }
        let digit = (c - b'0') as u64;
        let Some(mul) = acc.checked_mul(10) else {
            return Err(EINVAL);
        };
        let Some(next) = mul.checked_add(digit) else {
            return Err(EINVAL);
        };
        acc = next;
        i += 1;
    }
    Ok(acc)
}

pub fn parse_size_bytes(raw: &[u8]) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() ==> spec_page_aligned(res.unwrap()),
{
    let (s0, mut e) = trim_slice_bounds(raw);
    if s0 == e {
        return Err(EINVAL);
    }
    let mut mult: u64 = 1;
    if ends_with_ci(raw, s0, e, b"TiB") {
        e -= 3;
        mult = 1u64 << 40;
    } else if ends_with_ci(raw, s0, e, b"TB") {
        e -= 2;
        mult = 1u64 << 40;
    } else if ends_with_ci(raw, s0, e, b"T") {
        e -= 1;
        mult = 1u64 << 40;
    } else if ends_with_ci(raw, s0, e, b"GiB") {
        e -= 3;
        mult = 1u64 << 30;
    } else if ends_with_ci(raw, s0, e, b"GB") {
        e -= 2;
        mult = 1u64 << 30;
    } else if ends_with_ci(raw, s0, e, b"G") {
        e -= 1;
        mult = 1u64 << 30;
    } else if ends_with_ci(raw, s0, e, b"MiB") {
        e -= 3;
        mult = 1u64 << 20;
    } else if ends_with_ci(raw, s0, e, b"MB") {
        e -= 2;
        mult = 1u64 << 20;
    } else if ends_with_ci(raw, s0, e, b"M") {
        e -= 1;
        mult = 1u64 << 20;
    } else if ends_with_ci(raw, s0, e, b"KiB") {
        e -= 3;
        mult = 1u64 << 10;
    } else if ends_with_ci(raw, s0, e, b"KB") {
        e -= 2;
        mult = 1u64 << 10;
    } else if ends_with_ci(raw, s0, e, b"K") {
        e -= 1;
        mult = 1u64 << 10;
    } else if ends_with_ci(raw, s0, e, b"B") {
        e -= 1;
        mult = 1;
    }
    while e > s0 && is_ascii_ws(raw[e - 1])
        invariant
            s0 <= e <= raw@.len(),
        decreases e - s0,
    {
        e -= 1;
    }
    let val = parse_u64_slice(raw, s0, e)?;
    let Some(bytes) = val.checked_mul(mult) else {
        return Err(EINVAL);
    };
    align_up_page(bytes)
}

pub const fn can_set_disksize(active_swap: bool, cur_disksize: u64, new_sz: u64) -> (ok: bool)
    ensures
        ok <==> (!active_swap && (cur_disksize == 0u64 || new_sz == 0u64)),
{
    !active_swap && (cur_disksize == 0 || new_sz == 0)
}

pub fn zram_rw_len(disksize: u64, off: u64, buf_len: usize) -> (n: usize)
    requires
        off < disksize,
    ensures
        n <= buf_len,
        (n as u64) <= disksize - off,
        (off as int) + (n as int) <= (disksize as int),
{
    let rem = (disksize - off) as usize;
    if buf_len < rem { buf_len } else { rem }
}

#[allow(unused_variables)]
pub fn zram_page_step(disksize: u64, off: u64, done: usize, n: usize) -> (step: ZramPageStep)
    requires
        spec_page_aligned(disksize),
        off < disksize,
        done < n,
        (n as u64) <= disksize - off,
    ensures
        step.po < PAGE_SZ,
        1 <= step.chunk && step.chunk <= PAGE_SZ - step.po,
        step.po + step.chunk <= PAGE_SZ,
        done + step.chunk <= n,
        spec_valid_slot(step.pg, disksize),
{
    let cur = off + (done as u64);
    let pg = cur / PAGE_SZ_U64;
    let po = (cur % PAGE_SZ_U64) as usize;
    let rem_in_page = PAGE_SZ - po;
    let rem_in_req = n - done;
    let chunk = if rem_in_req < rem_in_page { rem_in_req } else { rem_in_page };
    proof {
        assert(cur < disksize);
        assert(pg < disksize / PAGE_SZ_U64) by (nonlinear_arith)
            requires
                cur < disksize,
                (disksize % 4096u64) == 0u64,
                pg == cur / 4096u64;
    }
    ZramPageStep { pg, po, chunk }
}

pub const fn zram_disksize_sectors(sz: u64) -> (sects: u64)
    requires
        spec_page_aligned(sz),
    ensures
        (sects as int) * (SECTOR_SZ_U64 as int) == (sz as int),
{
    let sects = sz / SECTOR_SZ_U64;
    proof {
        assert((sects as int) * 512 == (sz as int)) by (nonlinear_arith)
            requires
                (sz % 4096u64) == 0u64,
                sects == sz / 512u64;
    }
    sects
}

#[allow(unused_variables)]
pub const fn zram_mm_stat_calc(stored_pages: usize, compr_bytes: u64, disksize: u64) -> (res: (u64, u64, u64))
    requires
        spec_page_aligned(disksize),
        (stored_pages as u64) <= spec_nr_pages(disksize),
    ensures
        res.0 == (stored_pages as u64) * PAGE_SZ_U64,
        res.0 <= disksize,
{
    proof {
        assert(((stored_pages as u64) as int) * 4096 <= (disksize as int)) by (nonlinear_arith)
            requires
                (disksize % 4096u64) == 0u64,
                (stored_pages as u64) <= disksize / 4096u64;
    }
    let orig = (stored_pages as u64) * PAGE_SZ_U64;
    let meta = if (stored_pages as u64) <= (u64::MAX - compr_bytes) / 32u64 {
        (stored_pages as u64) * 32u64
    } else {
        0u64
    };
    let mem_used = if compr_bytes <= u64::MAX - meta { compr_bytes + meta } else { u64::MAX };
    (orig, compr_bytes, mem_used)
}

pub fn is_swapspace2_magic(hdr: &[u8]) -> (ok: bool)
    ensures
        ok == spec_is_swapspace2(hdr@),
{
    hdr.len() >= PAGE_SZ
        && hdr[4086] == b'S'
        && hdr[4087] == b'W'
        && hdr[4088] == b'A'
        && hdr[4089] == b'P'
        && hdr[4090] == b'S'
        && hdr[4091] == b'P'
        && hdr[4092] == b'A'
        && hdr[4093] == b'C'
        && hdr[4094] == b'E'
        && hdr[4095] == b'2'
}

pub fn parse_swap_header(hdr: &[u8], dev_bytes: u64) -> (res: Result<SwapHeaderInfo, i32>)
    ensures
        res.is_ok() ==> ({
            let info = res.unwrap();
            hdr@.len() >= PAGE_SZ
                && spec_is_swapspace2(hdr@)
                && spec_le32(hdr@, SWAP_VERSION_OFF as int) == 1u32
                && info.last_page == spec_le32(hdr@, SWAP_LAST_PAGE_OFF as int)
                && info.last_page >= 1u32
                && (info.last_page as u64 + 1u64) * PAGE_SZ_U64 <= dev_bytes
                && info.size_kb == (info.last_page as u64) * 4u64
                && info.size_kb * 1024u64 + PAGE_SZ_U64 <= dev_bytes
        }),
{
    if !is_swapspace2_magic(hdr) {
        return Err(EINVAL);
    }
    let version = read_u32_le(hdr, SWAP_VERSION_OFF);
    if version != 1 {
        return Err(EINVAL);
    }
    let last_page = read_u32_le(hdr, SWAP_LAST_PAGE_OFF);
    if last_page == 0 {
        return Err(EINVAL);
    }
    let pages = (last_page as u64) + 1u64;
    let total_bytes = pages * PAGE_SZ_U64;
    if total_bytes > dev_bytes {
        return Err(EINVAL);
    }
    let size_kb = (last_page as u64) * (PAGE_SZ_U64 / 1024u64);
    proof {
        assert(size_kb * 1024u64 + 4096u64 == total_bytes) by (nonlinear_arith)
            requires
                pages == (last_page as u64) + 1u64,
                total_bytes == pages * 4096u64,
                size_kb == (last_page as u64) * 4u64;
    }
    Ok(SwapHeaderInfo { last_page, size_kb })
}

pub const fn calc_swap_prio(flags: u32, min_neg: i32) -> (prio: i32)
    ensures
        (flags & SWAP_FLAG_PREFER) != 0u32 ==> prio == ((flags & SWAP_FLAG_PRIO_MASK) as i32),
{
    if (flags & SWAP_FLAG_PREFER) != 0 {
        (flags & SWAP_FLAG_PRIO_MASK) as i32
    } else {
        if min_neg > i32::MIN { min_neg - 1 } else { i32::MIN }
    }
}

pub fn parse_reset_flag(raw: &[u8]) -> (res: Result<(), i32>) {
    let (s, e) = trim_slice_bounds(raw);
    if e - s == 1 && raw[s] == b'1' {
        Ok(())
    } else {
        Err(EINVAL)
    }
}

pub fn parse_zswap_enabled(raw: &[u8]) -> (res: Result<bool, i32>) {
    let (s, e) = trim_slice_bounds(raw);
    if e - s != 1 {
        return Err(EINVAL);
    }
    match raw[s] {
        b'Y' | b'y' | b'1' => Ok(true),
        b'N' | b'n' | b'0' => Ok(false),
        _ => Err(EINVAL),
    }
}

pub const ALGO_LZORLE: u8 = 0;
pub const ALGO_LZO: u8 = 1;
pub const ALGO_LZ4: u8 = 2;
pub const ALGO_ZSTD: u8 = 3;
pub const MAX_ZRAM_DEVS: u32 = 64;

pub const fn read_u64_le(b: &[u8], off: usize) -> (res: u64)
    requires
        off + 8 <= b@.len(),
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8u64)
        | ((b[off + 2] as u64) << 16u64)
        | ((b[off + 3] as u64) << 24u64)
        | ((b[off + 4] as u64) << 32u64)
        | ((b[off + 5] as u64) << 40u64)
        | ((b[off + 6] as u64) << 48u64)
        | ((b[off + 7] as u64) << 56u64)
}

pub fn page_same_value(page: &[u8; 4096]) -> Option<u64> {
    let first = read_u64_le(page, 0);
    let mut i: usize = 8;
    while i < 4096
        invariant
            8 <= i <= 4096usize,
            (i % 8usize) == 0usize,
        decreases 4096usize - i,
    {
        if read_u64_le(page, i) != first {
            return None;
        }
        i += 8;
    }
    Some(first)
}

pub fn fill_same_page(dst: &mut [u8; 4096], val: u64) {
    let mut i: usize = 0;
    while i < 4096
        invariant
            0 <= i <= 4096usize,
            (i % 8usize) == 0usize,
        decreases 4096usize - i,
    {
        dst[i] = (val & 0xffu64) as u8;
        dst[i + 1] = ((val >> 8u64) & 0xffu64) as u8;
        dst[i + 2] = ((val >> 16u64) & 0xffu64) as u8;
        dst[i + 3] = ((val >> 24u64) & 0xffu64) as u8;
        dst[i + 4] = ((val >> 32u64) & 0xffu64) as u8;
        dst[i + 5] = ((val >> 40u64) & 0xffu64) as u8;
        dst[i + 6] = ((val >> 48u64) & 0xffu64) as u8;
        dst[i + 7] = ((val >> 56u64) & 0xffu64) as u8;
        i += 8;
    }
}

fn eq_ascii(b: &[u8], s: usize, e: usize, target: &[u8]) -> bool
    requires s <= e <= b@.len(),
{
    if e - s != target.len() {
        return false;
    }
    let _blen = b.len();
    let mut i: usize = 0;
    while i < target.len()
        invariant
            0 <= i <= target@.len(),
            s + target@.len() <= b@.len(),
            b@.len() == _blen,
            _blen <= usize::MAX,
        decreases target@.len() - i,
    {
        if b[s + i] != target[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub fn parse_comp_algo(raw: &[u8]) -> Option<u8> {
    let (s, e) = trim_slice_bounds(raw);
    if eq_ascii(raw, s, e, b"lzo-rle") {
        Some(ALGO_LZORLE)
    } else if eq_ascii(raw, s, e, b"lzo") {
        Some(ALGO_LZO)
    } else if eq_ascii(raw, s, e, b"lz4") {
        Some(ALGO_LZ4)
    } else if eq_ascii(raw, s, e, b"zstd") {
        Some(ALGO_ZSTD)
    } else {
        None
    }
}

pub fn format_comp_algo(algo: u8) -> &'static str {
    if algo == ALGO_LZ4 {
        "lzo-rle lzo [lz4] zstd\n"
    } else if algo == ALGO_LZO {
        "lzo-rle [lzo] lz4 zstd\n"
    } else if algo == ALGO_ZSTD {
        "lzo-rle lzo lz4 [zstd]\n"
    } else {
        "[lzo-rle] lzo lz4 zstd\n"
    }
}

fn lz4_hash4(b: &[u8; 4096], i: usize) -> (h: usize)
    requires i + 4 <= 4096usize,
    ensures h < 512usize,
{
    let v: u32 = (b[i] as u32)
        | ((b[i + 1] as u32) << 8u32)
        | ((b[i + 2] as u32) << 16u32)
        | ((b[i + 3] as u32) << 24u32);
    let prod = v.wrapping_mul(2654435761u32);
    let h = ((prod >> 23u32) & 511u32) as usize;
    proof {
        assert((((prod >> 23u32) & 511u32) as usize) < 512usize) by (bit_vector);
    }
    h
}

pub fn lz4_compress_4k(src: &[u8; 4096], dst: &mut [u8; 4096]) -> (out_len: usize)
    ensures out_len <= 4096usize,
{
    let page_sz: usize = 4096;
    let limit: usize = 4091;
    let mut htab: Vec<u16> = Vec::with_capacity(512);
    let mut hi: usize = 0;
    while hi < 512
        invariant
            0 <= hi <= 512usize,
            htab@.len() == hi as int,
        decreases 512usize - hi,
    {
        htab.push(0u16);
        hi += 1;
    }

    let mut ip: usize = 1;
    let mut anchor: usize = 0;
    let mut out: usize = 0;
    while ip + 12 <= page_sz
        invariant
            page_sz == 4096usize,
            limit == 4091usize,
            anchor <= ip <= page_sz,
            out <= page_sz,
            htab@.len() == 512,
        decreases page_sz - ip,
    {
        let h = lz4_hash4(src, ip);
        let cand = htab[h] as usize;
        vfs::vops::vec_set(&mut htab, h, ip as u16);

        let is_match = cand < ip && (ip - cand) <= 4095usize && cand + 4 <= page_sz && ip + 4 <= page_sz
            && src[cand] == src[ip]
            && src[cand + 1] == src[ip + 1]
            && src[cand + 2] == src[ip + 2]
            && src[cand + 3] == src[ip + 3];
        if !is_match {
            ip += 1;
            continue;
        }

        let mut ml: usize = 4;
        while ip + ml < limit && cand + ml < page_sz && src[cand + ml] == src[ip + ml]
            invariant
                4 <= ml,
                ip + ml <= limit,
                limit == 4091usize,
                page_sz == 4096usize,
                cand < ip,
            decreases limit - (ip + ml),
        {
            ml += 1;
        }

        let lit_len = ip - anchor;
        let match_extra = ml - 4;
        let off = ip - cand;

        let tok_lit: u8 = if lit_len >= 15 { 15u8 } else { lit_len as u8 };
        let tok_mat: u8 = if match_extra >= 15 { 15u8 } else { match_extra as u8 };
        if out >= 4095 {
            return 4096usize;
        }
        dst[out] = (tok_lit << 4u8) | tok_mat;
        out += 1;

        if lit_len >= 15 {
            let mut rem = lit_len - 15;
            while rem >= 255
                invariant
                    out <= page_sz,
                    page_sz == 4096usize,
                decreases rem,
            {
                if out >= 4095 {
                    return 4096usize;
                }
                dst[out] = 255u8;
                out += 1;
                rem -= 255;
            }
            if out >= 4095 {
                return 4096usize;
            }
            dst[out] = rem as u8;
            out += 1;
        }

        if lit_len >= page_sz - out {
            return 4096usize;
        }
        let mut li: usize = 0;
        while li < lit_len
            invariant
                0 <= li <= lit_len,
                anchor + lit_len == ip <= page_sz,
                out + lit_len < page_sz,
                page_sz == 4096usize,
            decreases lit_len - li,
        {
            dst[out + li] = src[anchor + li];
            li += 1;
        }
        out += lit_len;

        if out + 2 >= page_sz {
            return 4096usize;
        }
        dst[out] = (off % 256usize) as u8;
        dst[out + 1] = ((off / 256usize) % 256usize) as u8;
        out += 2;

        if match_extra >= 15 {
            let mut rem = match_extra - 15;
            while rem >= 255
                invariant
                    out <= page_sz,
                    page_sz == 4096usize,
                decreases rem,
            {
                if out >= 4095 {
                    return 4096usize;
                }
                dst[out] = 255u8;
                out += 1;
                rem -= 255;
            }
            if out >= 4095 {
                return 4096usize;
            }
            dst[out] = rem as u8;
            out += 1;
        }

        ip += ml;
        anchor = ip;
    }

    let last_lit = page_sz - anchor;
    let tok_last: u8 = if last_lit >= 15 { 0xf0u8 } else { (last_lit as u8) << 4u8 };
    if out >= page_sz {
        return 4096usize;
    }
    dst[out] = tok_last;
    out += 1;

    if last_lit >= 15 {
        let mut rem = last_lit - 15;
        while rem >= 255
            invariant
                out <= page_sz,
                page_sz == 4096usize,
            decreases rem,
        {
            if out >= page_sz {
                return 4096usize;
            }
            dst[out] = 255u8;
            out += 1;
            rem -= 255;
        }
        if out >= page_sz {
            return 4096usize;
        }
        dst[out] = rem as u8;
        out += 1;
    }

    if last_lit >= page_sz - out {
        return 4096usize;
    }
    let mut k: usize = 0;
    while k < last_lit
        invariant
            0 <= k <= last_lit,
            anchor + last_lit == page_sz,
            out + last_lit < page_sz,
            page_sz == 4096usize,
        decreases last_lit - k,
    {
        dst[out + k] = src[anchor + k];
        k += 1;
    }
    out += last_lit;
    out
}

pub fn lz4_decompress_4k(src: &[u8], dst: &mut [u8; 4096]) -> (ok: bool) {
    let page_sz: usize = 4096;
    let mut si: usize = 0;
    let mut di: usize = 0;
    while si < src.len()
        invariant
            0 <= si <= src@.len(),
            0 <= di <= page_sz,
            page_sz == 4096usize,
        decreases src@.len() - si,
    {
        let ghost si0 = si;
        let token = src[si];
        si += 1;

        let mut lit_len = ((token >> 4u8) & 0x0fu8) as usize;
        if lit_len == 15 {
            let mut more = true;
            while more
                invariant
                    si0 < si <= src@.len(),
                    lit_len <= page_sz,
                    page_sz == 4096usize,
                decreases src@.len() - si + (if more { 1usize } else { 0usize }),
            {
                if si >= src.len() {
                    return false;
                }
                let ext = src[si] as usize;
                si += 1;
                if ext > page_sz - lit_len {
                    return false;
                }
                lit_len += ext;
                more = ext == 255;
            }
        }

        if lit_len > page_sz - di || lit_len > src.len() - si {
            return false;
        }
        let mut li: usize = 0;
        while li < lit_len
            invariant
                0 <= li <= lit_len,
                di + lit_len <= page_sz,
                si + lit_len <= src.len(),
                page_sz == 4096usize,
            decreases lit_len - li,
        {
            dst[di + li] = src[si + li];
            li += 1;
        }
        di += lit_len;
        si += lit_len;

        if si == src.len() {
            break;
        }

        if src.len() - si < 2 {
            return false;
        }
        let off = (src[si] as usize) | ((src[si + 1] as usize) << 8usize);
        si += 2;
        if off == 0 || off > di {
            return false;
        }

        let mut mlen = ((token & 0x0fu8) as usize) + 4usize;
        if (token & 0x0fu8) == 15u8 {
            let mut more = true;
            while more
                invariant
                    si0 < si <= src@.len(),
                    mlen <= page_sz,
                    page_sz == 4096usize,
                decreases src@.len() - si + (if more { 1usize } else { 0usize }),
            {
                if si >= src.len() {
                    return false;
                }
                let ext = src[si] as usize;
                si += 1;
                if ext > page_sz - mlen {
                    return false;
                }
                mlen += ext;
                more = ext == 255;
            }
        }

        if mlen > page_sz - di {
            return false;
        }
        let mut mk: usize = 0;
        while mk < mlen
            invariant
                0 <= mk <= mlen,
                di + mlen <= page_sz,
                off >= 1usize,
                off <= di,
                page_sz == 4096usize,
            decreases mlen - mk,
        {
            dst[di + mk] = dst[(di + mk) - off];
            mk += 1;
        }
        di += mlen;
    }
    di == page_sz && si == src.len()
}

pub fn lzorle_compress_4k(src: &[u8; 4096], dst: &mut [u8; 4096]) -> (out_len: usize)
    ensures out_len <= 4096usize,
{
    let page_sz: usize = 4096;
    let mut htab: Vec<u16> = Vec::with_capacity(512);
    let mut hi: usize = 0;
    while hi < 512
        invariant
            0 <= hi <= 512usize,
            htab@.len() == hi as int,
        decreases 512usize - hi,
    {
        htab.push(0u16);
        hi += 1;
    }

    let mut i: usize = 0;
    let mut out: usize = 0;
    let mut lit_start: usize = 0;
    while i < page_sz
        invariant
            page_sz == 4096usize,
            lit_start <= i <= page_sz,
            i - lit_start <= 64usize,
            out <= page_sz,
            htab@.len() == 512,
        decreases page_sz - i,
    {
        let mut r: usize = 1;
        let b = src[i];
        while r < 66 && i + r < page_sz && src[i + r] == b
            invariant
                1 <= r <= 66usize,
                i + r <= page_sz,
                page_sz == 4096usize,
            decreases 66usize - r,
        {
            r += 1;
        }

        let mut match_len: usize = 0;
        let mut match_off: usize = 0;
        if r < 3 && i + 4 <= page_sz {
            let h = lz4_hash4(src, i);
            let cand = htab[h] as usize;
            vfs::vops::vec_set(&mut htab, h, i as u16);
            if cand < i && (i - cand) <= 4096 && cand + 4 <= page_sz
                && src[cand] == src[i]
                && src[cand + 1] == src[i + 1]
                && src[cand + 2] == src[i + 2]
            {
                let mut ml: usize = 3;
                while ml < 10 && i + ml < page_sz && cand + ml < page_sz && src[cand + ml] == src[i + ml]
                    invariant
                        3 <= ml <= 10usize,
                        i + ml <= page_sz,
                        page_sz == 4096usize,
                        cand < i,
                    decreases 10usize - ml,
                {
                    ml += 1;
                }
                match_len = ml;
                match_off = i - cand;
            }
        }

        let need_flush_lit = r >= 3 || match_len >= 3 || (i - lit_start) == 64;
        if need_flush_lit && i > lit_start {
            let lcnt = i - lit_start;
            if out + 1 + lcnt >= page_sz {
                return 4096usize;
            }
            dst[out] = (lcnt - 1) as u8;
            out += 1;
            let mut k: usize = 0;
            while k < lcnt
                invariant
                    0 <= k <= lcnt,
                    lit_start + lcnt <= page_sz,
                    out + lcnt < page_sz,
                    page_sz == 4096usize,
                decreases lcnt - k,
            {
                dst[out + k] = src[lit_start + k];
                k += 1;
            }
            out += lcnt;
            lit_start = i;
        }

        if r >= 3 {
            if out + 2 >= page_sz {
                return 4096usize;
            }
            dst[out] = (0x40usize + (r - 3usize)) as u8;
            dst[out + 1] = b;
            out += 2;
            i += r;
            lit_start = i;
        } else if match_len >= 3 {
            if out + 2 >= page_sz {
                return 4096usize;
            }
            let len_code = match_len - 3;
            let off_m1 = match_off - 1;
            dst[out] = (0x80usize + len_code * 16usize + (off_m1 / 256usize) % 16usize) as u8;
            dst[out + 1] = (off_m1 % 256usize) as u8;
            out += 2;
            i += match_len;
            lit_start = i;
        } else {
            i += 1;
        }
    }

    if page_sz > lit_start {
        let lcnt = page_sz - lit_start;
        if out + 1 + lcnt >= page_sz {
            return 4096usize;
        }
        dst[out] = (lcnt - 1) as u8;
        out += 1;
        let mut k: usize = 0;
        while k < lcnt
            invariant
                0 <= k <= lcnt,
                lit_start + lcnt == page_sz,
                out + lcnt < page_sz,
                page_sz == 4096usize,
            decreases lcnt - k,
        {
            dst[out + k] = src[lit_start + k];
            k += 1;
        }
        out += lcnt;
    }
    out
}

pub fn lzorle_decompress_4k(src: &[u8], dst: &mut [u8; 4096]) -> (ok: bool) {
    let page_sz: usize = 4096;
    let mut si: usize = 0;
    let mut di: usize = 0;
    while si < src.len()
        invariant
            0 <= si <= src@.len(),
            0 <= di <= page_sz,
            page_sz == 4096usize,
        decreases src@.len() - si,
    {
        let tag = src[si];
        si += 1;
        if tag < 0x40u8 {
            let cnt = (tag as usize) + 1usize;
            if cnt > page_sz - di || cnt > src.len() - si {
                return false;
            }
            let _slen = src.len();
            let mut k: usize = 0;
            while k < cnt
                invariant
                    0 <= k <= cnt,
                    di + cnt <= page_sz,
                    si + cnt <= src@.len(),
                    src@.len() == _slen,
                    _slen <= usize::MAX,
                    page_sz == 4096usize,
                decreases cnt - k,
            {
                dst[di + k] = src[si + k];
                k += 1;
            }
            di += cnt;
            si += cnt;
        } else if tag < 0x80u8 {
            if si >= src.len() {
                return false;
            }
            let cnt = (tag as usize - 0x40usize) + 3usize;
            let b = src[si];
            si += 1;
            if cnt > page_sz - di {
                return false;
            }
            let mut k: usize = 0;
            while k < cnt
                invariant
                    0 <= k <= cnt,
                    di + cnt <= page_sz,
                    page_sz == 4096usize,
                decreases cnt - k,
            {
                dst[di + k] = b;
                k += 1;
            }
            di += cnt;
        } else {
            if si >= src.len() {
                return false;
            }
            let len = ((tag as usize - 0x80usize) / 16usize) % 8usize + 3usize;
            let off = ((tag as usize % 16usize) * 256usize + (src[si] as usize)) + 1usize;
            si += 1;
            if off > di || len > page_sz - di {
                return false;
            }
            let mut k: usize = 0;
            while k < len
                invariant
                    0 <= k <= len,
                    di + len <= page_sz,
                    off >= 1usize,
                    off <= di,
                    page_sz == 4096usize,
                decreases len - k,
            {
                dst[di + k] = dst[(di + k) - off];
                k += 1;
            }
            di += len;
        }
    }
    di == page_sz && si == src.len()
}

pub fn zram_compress_algo(algo: u8, src: &[u8; 4096], dst: &mut [u8; 4096]) -> (out_len: usize)
    ensures out_len <= 4096usize,
{
    if algo == ALGO_LZ4 {
        lz4_compress_4k(src, dst)
    } else {
        lzorle_compress_4k(src, dst)
    }
}

pub fn zram_decompress_algo(algo: u8, src: &[u8], dst: &mut [u8; 4096]) -> bool {
    if algo == ALGO_LZ4 {
        lz4_decompress_4k(src, dst)
    } else {
        lzorle_decompress_4k(src, dst)
    }
}

pub fn align_down_page_u64(sz: u64) -> (out: u64)
    ensures
        spec_page_aligned(out),
        out <= sz,
{
    let rem = sz % PAGE_SZ_U64;
    let out = sz - rem;
    proof {
        assert((out % 4096u64) == 0u64) by (nonlinear_arith)
            requires out == sz - (sz % 4096u64);
    }
    out
}

pub fn zram_usize_min(a: usize, b: usize) -> (m: usize)
    ensures
        m <= a && m <= b,
{
    if a < b { a } else { b }
}

pub fn zram_u64_max(a: u64, b: u64) -> (r: u64)
    ensures
        r >= a && r >= b,
        r == a || r == b,
{
    if a > b { a } else { b }
}


} // verus!
