// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified ARM64 Image header parser, kexec segment validator, FDT `/chosen` patcher,
//! and ELF64 `/proc/vmcore` header builder (`kernel/kexec_core.c`).
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const ARM64_IMAGE_MAGIC: u32 = 0x644d_5241;
pub const ARM64_IMAGE_HDR_SIZE: usize = 64;
pub const KEXEC_SEGMENT_MAX: usize = 16;
pub const KEXEC_PAGE_SIZE: u64 = 4096;

pub const FDT_MAGIC_BE: u32 = 0xd00d_feed;
pub const FDT_HEADER_LEN: usize = 40;
pub const FDT_BEGIN_NODE: u32 = 1;
pub const FDT_END_NODE: u32 = 2;
pub const FDT_PROP: u32 = 3;
pub const FDT_NOP: u32 = 4;
pub const FDT_END: u32 = 9;
pub const FDT_MAX_TOTALSIZE: usize = 16 * 1024 * 1024;
pub const FDT_MAX_STRINGS_TOTAL: usize = 32 * 1024 * 1024;
pub const FDT_MAX_STRUCT_TOTAL: usize = 32 * 1024 * 1024;

pub const ET_CORE_64: u16 = 4;
pub const EM_AARCH64_CORE: u16 = 183;
pub const ENOEXEC_KEXEC: i32 = 8;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Arm64ImageHdr {
    pub code0: u32,
    pub code1: u32,
    pub text_offset: u64,
    pub image_size: u64,
    pub flags: u64,
    pub res2: u64,
    pub res3: u64,
    pub res4: u64,
    pub magic: u32,
    pub pe_offset: u32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KexecSeg {
    pub buf_len: u64,
    pub mem_pa: u64,
    pub memsz: u64,
}

pub open spec fn spec_le32_k(b: Seq<u8>, o: int) -> u32 {
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8u32)
        | ((b[o + 2] as u32) << 16u32)
        | ((b[o + 3] as u32) << 24u32)
}

pub open spec fn spec_le64_k(b: Seq<u8>, o: int) -> u64 {
    (spec_le32_k(b, o) as u64) | ((spec_le32_k(b, o + 4) as u64) << 32u64)
}

pub open spec fn spec_be32(b: Seq<u8>, o: int) -> u32 {
    ((b[o] as u32) << 24u32)
        | ((b[o + 1] as u32) << 16u32)
        | ((b[o + 2] as u32) << 8u32)
        | (b[o + 3] as u32)
}

pub open spec fn spec_be64(b: Seq<u8>, o: int) -> u64 {
    ((spec_be32(b, o) as u64) << 32u64) | (spec_be32(b, o + 4) as u64)
}

fn le32_k(b: &[u8], o: usize) -> (v: u32)
    requires
        o + 4 <= b@.len(),
    ensures
        v == spec_le32_k(b@, o as int),
{
    let _len = b.len();
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8u32)
        | ((b[o + 2] as u32) << 16u32)
        | ((b[o + 3] as u32) << 24u32)
}

fn le64_k(b: &[u8], o: usize) -> (v: u64)
    requires
        o + 8 <= b@.len(),
    ensures
        v == spec_le64_k(b@, o as int),
{
    let _len = b.len();
    (le32_k(b, o) as u64) | ((le32_k(b, o + 4) as u64) << 32u64)
}

fn be32_k(b: &[u8], o: usize) -> (v: u32)
    requires
        o + 4 <= b@.len(),
    ensures
        v == spec_be32(b@, o as int),
{
    let _len = b.len();
    ((b[o] as u32) << 24u32)
        | ((b[o + 1] as u32) << 16u32)
        | ((b[o + 2] as u32) << 8u32)
        | (b[o + 3] as u32)
}

fn be64_k(b: &[u8], o: usize) -> (v: u64)
    requires
        o + 8 <= b@.len(),
    ensures
        v == spec_be64(b@, o as int),
{
    let _len = b.len();
    ((be32_k(b, o) as u64) << 32u64) | (be32_k(b, o + 4) as u64)
}

fn push_be32(out: &mut Vec<u8>, v: u32)
    ensures
        final(out)@.len() == old(out)@.len() + 4,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
        spec_be32(final(out)@, old(out)@.len() as int) == v,
{
    let ghost n0 = out@.len() as int;
    #[verifier::truncate]
    let b0 = (v >> 24u32) as u8;
    #[verifier::truncate]
    let b1 = (v >> 16u32) as u8;
    #[verifier::truncate]
    let b2 = (v >> 8u32) as u8;
    #[verifier::truncate]
    let b3 = v as u8;
    out.push(b0);
    out.push(b1);
    out.push(b2);
    out.push(b3);
    proof {
        assert(
            (((b0 as u32) << 24u32)
                | ((b1 as u32) << 16u32)
                | ((b2 as u32) << 8u32)
                | (b3 as u32)) == v
        ) by (bit_vector)
            requires
                b0 == ((v >> 24u32) as u8),
                b1 == ((v >> 16u32) as u8),
                b2 == ((v >> 8u32) as u8),
                b3 == (v as u8);
        assert(out@[n0] == b0 && out@[n0 + 1] == b1 && out@[n0 + 2] == b2 && out@[n0 + 3] == b3);
    }
}

fn push_be64(out: &mut Vec<u8>, v: u64)
    ensures
        final(out)@.len() == old(out)@.len() + 8,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[verifier::truncate]
    let hi = (v >> 32u64) as u32;
    #[verifier::truncate]
    let lo = v as u32;
    push_be32(out, hi);
    push_be32(out, lo);
}

fn push_le16(out: &mut Vec<u8>, v: u16)
    ensures
        final(out)@.len() == old(out)@.len() + 2,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8u16) as u8;
    out.push(b0);
    out.push(b1);
}

fn push_le32(out: &mut Vec<u8>, v: u32)
    ensures
        final(out)@.len() == old(out)@.len() + 4,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8u32) as u8;
    #[verifier::truncate]
    let b2 = (v >> 16u32) as u8;
    #[verifier::truncate]
    let b3 = (v >> 24u32) as u8;
    out.push(b0);
    out.push(b1);
    out.push(b2);
    out.push(b3);
}

fn push_le64(out: &mut Vec<u8>, v: u64)
    ensures
        final(out)@.len() == old(out)@.len() + 8,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[verifier::truncate]
    let lo = v as u32;
    #[verifier::truncate]
    let hi = (v >> 32u64) as u32;
    push_le32(out, lo);
    push_le32(out, hi);
}

fn vec_extend_slice(out: &mut Vec<u8>, s: &[u8])
    ensures
        final(out)@.len() == old(out)@.len() + s@.len(),
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    let n = s.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == s@.len(),
            out@.len() == old(out)@.len() + i,
            forall|k: int| 0 <= k < old(out)@.len() ==> out@[k] == old(out)@[k],
        decreases n - i,
    {
        out.push(s[i]);
        i += 1;
    }
}

fn vec_extend_subslice(out: &mut Vec<u8>, src: &[u8], start: usize, end: usize)
    requires
        start <= end,
        end <= src@.len(),
    ensures
        final(out)@.len() == old(out)@.len() + (end - start),
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    let mut i: usize = start;
    while i < end
        invariant
            start <= i <= end,
            end <= src@.len(),
            out@.len() == old(out)@.len() + (i - start),
            forall|k: int| 0 <= k < old(out)@.len() ==> out@[k] == old(out)@[k],
        decreases end - i,
    {
        out.push(src[i]);
        i += 1;
    }
}

pub fn parse_arm64_image_hdr(bytes: &[u8]) -> (res: Result<Arm64ImageHdr, i32>)
    ensures
        res.is_ok() ==> (
            bytes@.len() >= ARM64_IMAGE_HDR_SIZE
                && res.unwrap().magic == ARM64_IMAGE_MAGIC
        ),
{
    if bytes.len() < ARM64_IMAGE_HDR_SIZE {
        return Err(EINVAL);
    }
    let magic = le32_k(bytes, 56);
    if magic != ARM64_IMAGE_MAGIC {
        return Err(ENOEXEC_KEXEC);
    }
    Ok(Arm64ImageHdr {
        code0: le32_k(bytes, 0),
        code1: le32_k(bytes, 4),
        text_offset: le64_k(bytes, 8),
        image_size: le64_k(bytes, 16),
        flags: le64_k(bytes, 24),
        res2: le64_k(bytes, 32),
        res3: le64_k(bytes, 40),
        res4: le64_k(bytes, 48),
        magic,
        pe_offset: le32_k(bytes, 60),
    })
}

pub open spec fn spec_kexec_seg_ok(s: KexecSeg, ram_base: u64, ram_end: u64) -> bool {
    (s.mem_pa % KEXEC_PAGE_SIZE) == 0u64
        && (s.memsz % KEXEC_PAGE_SIZE) == 0u64
        && s.memsz > 0u64
        && s.buf_len <= s.memsz
        && s.mem_pa >= ram_base
        && (s.mem_pa as int) + (s.memsz as int) <= (ram_end as int)
}

pub open spec fn spec_kexec_segs_disjoint(a: KexecSeg, b: KexecSeg) -> bool {
    (a.mem_pa as int) + (a.memsz as int) <= (b.mem_pa as int)
        || (b.mem_pa as int) + (b.memsz as int) <= (a.mem_pa as int)
}

pub fn validate_kexec_segments(segs: &[KexecSeg], ram_base: u64, ram_end: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() ==> (
            segs@.len() <= KEXEC_SEGMENT_MAX
                && ram_base <= ram_end
                && (forall|i: int| 0 <= i < segs@.len() ==> spec_kexec_seg_ok(segs@[i], ram_base, ram_end))
                && (forall|i: int, j: int|
                    0 <= i < segs@.len() && 0 <= j < segs@.len() && i != j ==>
                    spec_kexec_segs_disjoint(segs@[i], segs@[j]))
        ),
{
    if ram_base > ram_end {
        return Err(EINVAL);
    }
    if segs.len() > KEXEC_SEGMENT_MAX {
        return Err(EINVAL);
    }
    let n = segs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == segs@.len(),
            n <= KEXEC_SEGMENT_MAX,
            ram_base <= ram_end,
            forall|k: int| 0 <= k < i ==> spec_kexec_seg_ok(segs@[k], ram_base, ram_end),
            forall|a: int, b: int|
                0 <= a < i && 0 <= b < i && a != b ==>
                spec_kexec_segs_disjoint(segs@[a], segs@[b]),
        decreases n - i,
    {
        let s = segs[i];
        let mem_pa = s.mem_pa;
        let memsz = s.memsz;
        if (mem_pa & (KEXEC_PAGE_SIZE - 1u64)) != 0u64
            || (memsz & (KEXEC_PAGE_SIZE - 1u64)) != 0u64
        {
            return Err(EINVAL);
        }
        proof {
            assert((mem_pa & 4095u64) == 0u64 ==> (mem_pa % 4096u64) == 0u64) by (bit_vector);
            assert((memsz & 4095u64) == 0u64 ==> (memsz % 4096u64) == 0u64) by (bit_vector);
        }
        if s.memsz == 0u64 || s.buf_len > s.memsz || s.mem_pa < ram_base {
            return Err(EINVAL);
        }
        let end_i = match s.mem_pa.checked_add(s.memsz) {
            Some(e) => e,
            None => return Err(EINVAL),
        };
        if end_i > ram_end {
            return Err(EINVAL);
        }
        let mut j: usize = 0;
        while j < i
            invariant
                0 <= j <= i < n,
                n == segs@.len(),
                s == segs@[i as int],
                end_i == s.mem_pa + s.memsz,
                spec_kexec_seg_ok(s, ram_base, ram_end),
                forall|k: int| 0 <= k < i ==> spec_kexec_seg_ok(segs@[k], ram_base, ram_end),
                forall|a: int, b: int|
                    0 <= a < i && 0 <= b < i && a != b ==>
                    spec_kexec_segs_disjoint(segs@[a], segs@[b]),
                forall|k: int| 0 <= k < j ==> spec_kexec_segs_disjoint(segs@[k], s),
            decreases i - j,
        {
            let prev = segs[j];
            let end_j = prev.mem_pa + prev.memsz;
            if !(end_i <= prev.mem_pa || end_j <= s.mem_pa) {
                return Err(EINVAL);
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

fn align4_usize(x: usize) -> (r: Option<usize>)
    ensures
        r.is_some() ==> (
            r.unwrap() >= x
                && (r.unwrap() % 4usize) == 0usize
                && r.unwrap() - x < 4usize
        ),
{
    let sum = match x.checked_add(3usize) {
        Some(v) => v,
        None => return None,
    };
    let r = sum & !3usize;
    proof {
        assert(r >= x && (r % 4usize) == 0usize && r - x < 4usize) by (bit_vector)
            requires
                x <= usize::MAX - 3usize,
                sum == (x + 3usize) as usize,
                r == (sum & !3usize);
    }
    Some(r)
}

fn bytes_equal_slices(a: &[u8], a_lo: usize, a_hi: usize, b: &[u8]) -> (eq: bool)
    requires
        a_lo <= a_hi <= a@.len(),
{
    let _alen = a.len();
    let len = a_hi - a_lo;
    if len != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            _alen == a@.len(),
            _alen <= usize::MAX,
            a_lo + len <= a@.len(),
            b@.len() == len,
        decreases len - i,
    {
        if a[a_lo + i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn find_cstr_range(buf: &[u8], start: usize, end: usize) -> (range: (usize, usize))
    requires
        start <= end <= buf@.len(),
    ensures
        range.0 == start,
        start <= range.1 <= end,
{
    let mut i: usize = start;
    while i < end
        invariant
            start <= i <= end,
            end <= buf@.len(),
        decreases end - i,
    {
        if buf[i] == 0u8 {
            return (start, i);
        }
        i += 1;
    }
    (start, end)
}

fn intern_fdt_string(strings: &mut Vec<u8>, target: &[u8]) -> (res: Result<u32, i32>)
    requires
        target@.len() > 0,
        target@.len() <= 256,
        old(strings)@.len() <= FDT_MAX_STRINGS_TOTAL,
    ensures
        final(strings)@.len() <= FDT_MAX_STRINGS_TOTAL,
{
    let slen = strings.len();
    let mut pos: usize = 0;
    while pos < slen
        invariant
            0 <= pos <= slen,
            slen == strings@.len(),
            slen <= FDT_MAX_STRINGS_TOTAL,
            target@.len() <= 256,
        decreases slen - pos,
    {
        let (lo, hi) = find_cstr_range(strings.as_slice(), pos, slen);
        if bytes_equal_slices(strings.as_slice(), lo, hi, target) {
            if pos > (u32::MAX as usize) {
                return Err(ENOMEM);
            }
            return Ok(pos as u32);
        }
        if hi >= slen {
            break;
        }
        pos = hi + 1;
    }
    let new_off = strings.len();
    if target.len() + 1usize > FDT_MAX_STRINGS_TOTAL - new_off {
        return Err(ENOMEM);
    }
    vec_extend_slice(strings, target);
    strings.push(0u8);
    #[verifier::truncate]
    let off32 = new_off as u32;
    Ok(off32)
}

fn emit_fdt_prop_slice(out: &mut Vec<u8>, nameoff: u32, data: &[u8], append_nul: bool) -> (res: Result<(), i32>)
    requires
        data@.len() <= 1024 * 1024,
        old(out)@.len() <= FDT_MAX_STRUCT_TOTAL,
        ((old(out)@.len() as int) % 4int) == 0int,
    ensures
        ((final(out)@.len() as int) % 4int) == 0int,
        res.is_ok() ==> final(out)@.len() <= FDT_MAX_STRUCT_TOTAL,
{
    let raw_len = data.len() + if append_nul && (data.len() == 0 || data[data.len() - 1] != 0u8) { 1usize } else { 0usize };
    let padded = match align4_usize(raw_len) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if out.len() + 12usize + padded > FDT_MAX_STRUCT_TOTAL {
        return Err(ENOMEM);
    }
    let ghost pre_len = out@.len() as int;
    push_be32(out, FDT_PROP);
    push_be32(out, raw_len as u32);
    push_be32(out, nameoff);
    vec_extend_slice(out, data);
    if raw_len > data.len() {
        out.push(0u8);
    }
    let mut rem = padded - raw_len;
    proof {
        assert(out@.len() as int == pre_len + 12int + (raw_len as int));
        assert((pre_len % 4int) == 0int);
        assert(((padded as int) % 4int) == 0int);
        assert((padded as int) == (raw_len as int) + (rem as int));
        assert(((out@.len() as int) + (rem as int)) % 4int == 0int);
    }
    while rem > 0
        invariant
            0 <= rem < 4,
            out@.len() + rem == pre_len + 12int + padded,
            ((out@.len() as int) + (rem as int)) % 4int == 0int,
        decreases rem,
    {
        out.push(0u8);
        rem -= 1;
    }
    Ok(())
}

fn emit_fdt_prop_u64(out: &mut Vec<u8>, nameoff: u32, val: u64) -> (res: Result<(), i32>)
    requires
        old(out)@.len() <= FDT_MAX_STRUCT_TOTAL,
        ((old(out)@.len() as int) % 4int) == 0int,
    ensures
        ((final(out)@.len() as int) % 4int) == 0int,
        res.is_ok() ==> final(out)@.len() <= FDT_MAX_STRUCT_TOTAL,
{
    if out.len() + 20usize > FDT_MAX_STRUCT_TOTAL {
        return Err(ENOMEM);
    }
    push_be32(out, FDT_PROP);
    push_be32(out, 8u32);
    push_be32(out, nameoff);
    push_be64(out, val);
    Ok(())
}

fn emit_fdt_begin_node_slice(out: &mut Vec<u8>, src: &[u8], lo: usize, hi: usize) -> (res: Result<(), i32>)
    requires
        lo <= hi <= src@.len(),
        hi - lo <= 1024 * 1024,
        old(out)@.len() <= FDT_MAX_STRUCT_TOTAL,
        ((old(out)@.len() as int) % 4int) == 0int,
    ensures
        res.is_ok() ==> (final(out)@.len() <= FDT_MAX_STRUCT_TOTAL && ((final(out)@.len() as int) % 4int) == 0int),
{
    let nlen = hi - lo + 1;
    let padded = match align4_usize(nlen) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if out.len() + 4usize + padded > FDT_MAX_STRUCT_TOTAL {
        return Err(ENOMEM);
    }
    let ghost pre_len = out@.len() as int;
    push_be32(out, FDT_BEGIN_NODE);
    vec_extend_subslice(out, src, lo, hi);
    out.push(0u8);
    let mut rem = padded - nlen;
    proof {
        assert(out@.len() as int == pre_len + 4int + (nlen as int));
        assert((pre_len % 4int) == 0int);
        assert(((padded as int) % 4int) == 0int);
        assert((padded as int) == (nlen as int) + (rem as int));
        assert(((out@.len() as int) + (rem as int)) % 4int == 0int);
    }
    while rem > 0
        invariant
            0 <= rem < 4,
            out@.len() + rem == pre_len + 4int + padded,
            ((out@.len() as int) + (rem as int)) % 4int == 0int,
        decreases rem,
    {
        out.push(0u8);
        rem -= 1;
    }
    Ok(())
}

fn emit_chosen_patches(
    out: &mut Vec<u8>,
    bootargs: Option<&[u8]>,
    bootargs_off: u32,
    initrd_start: Option<u64>,
    initrd_start_off: u32,
    initrd_end: Option<u64>,
    initrd_end_off: u32,
) -> (res: Result<(), i32>)
    requires
        old(out)@.len() <= FDT_MAX_STRUCT_TOTAL,
        ((old(out)@.len() as int) % 4int) == 0int,
    ensures
        res.is_ok() ==> (final(out)@.len() <= FDT_MAX_STRUCT_TOTAL && ((final(out)@.len() as int) % 4int) == 0int),
{
    if let Some(ba) = bootargs {
        if ba.len() > 1024 * 1024 {
            return Err(E2BIG);
        }
        emit_fdt_prop_slice(out, bootargs_off, ba, true)?;
    }
    if let Some(s) = initrd_start {
        emit_fdt_prop_u64(out, initrd_start_off, s)?;
    }
    if let Some(e) = initrd_end {
        emit_fdt_prop_u64(out, initrd_end_off, e)?;
    }
    Ok(())
}

pub fn patch_fdt_chosen(
    dtb: &[u8],
    bootargs: Option<&[u8]>,
    initrd_start: Option<u64>,
    initrd_end: Option<u64>,
) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> ({
            let out = res.unwrap();
            out@.len() >= FDT_HEADER_LEN
                && spec_be32(out@, 0) == FDT_MAGIC_BE
                && (spec_be32(out@, 4) as int) == out@.len()
        }),
{
    if dtb.len() < FDT_HEADER_LEN {
        return Err(EINVAL);
    }
    let magic = be32_k(dtb, 0);
    if magic != FDT_MAGIC_BE {
        return Err(EINVAL);
    }
    let totalsize = be32_k(dtb, 4) as usize;
    if totalsize < FDT_HEADER_LEN || totalsize > dtb.len() || totalsize > FDT_MAX_TOTALSIZE {
        return Err(EINVAL);
    }
    let off_struct = be32_k(dtb, 8) as usize;
    let off_strings = be32_k(dtb, 12) as usize;
    let off_rsv = be32_k(dtb, 16) as usize;
    let version = be32_k(dtb, 20);
    let _last_comp = be32_k(dtb, 24);
    let boot_cpuid = be32_k(dtb, 28);
    let size_strings = be32_k(dtb, 32) as usize;
    let size_struct = be32_k(dtb, 36) as usize;

    if version < 17u32 {
        return Err(EINVAL);
    }
    if off_rsv < FDT_HEADER_LEN || off_rsv > totalsize {
        return Err(EINVAL);
    }
    if off_struct < FDT_HEADER_LEN || (off_struct & 3usize) != 0usize || off_struct > totalsize {
        return Err(EINVAL);
    }
    if size_struct > totalsize - off_struct {
        return Err(EINVAL);
    }
    if off_strings < FDT_HEADER_LEN || off_strings > totalsize {
        return Err(EINVAL);
    }
    if size_strings > totalsize - off_strings {
        return Err(EINVAL);
    }

    // Extract memory reservation map including the terminating (0, 0) entry.
    let mut rsv_pos: usize = off_rsv;
    let mut rsv_bytes: Vec<u8> = Vec::new();
    let mut rsv_found_end = false;
    while rsv_pos + 16usize <= totalsize
        invariant
            off_rsv <= rsv_pos <= totalsize,
            totalsize <= FDT_MAX_TOTALSIZE,
            totalsize <= dtb@.len(),
            rsv_bytes@.len() == rsv_pos - off_rsv,
            ((rsv_bytes@.len() as int) % 8int) == 0int,
        decreases totalsize - rsv_pos,
    {
        let addr = be64_k(dtb, rsv_pos);
        let size = be64_k(dtb, rsv_pos + 8);
        push_be64(&mut rsv_bytes, addr);
        push_be64(&mut rsv_bytes, size);
        rsv_pos += 16usize;
        if addr == 0u64 && size == 0u64 {
            rsv_found_end = true;
            break;
        }
    }
    if !rsv_found_end {
        return Err(EINVAL);
    }

    // Copy original strings block and intern required property names.
    let mut new_strings: Vec<u8> = Vec::with_capacity(size_strings + 64usize);
    vec_extend_subslice(&mut new_strings, dtb, off_strings, off_strings + size_strings);

    let bootargs_off = if bootargs.is_some() {
        intern_fdt_string(&mut new_strings, b"bootargs")?
    } else {
        0u32
    };
    let initrd_start_off = if initrd_start.is_some() {
        intern_fdt_string(&mut new_strings, b"linux,initrd-start")?
    } else {
        0u32
    };
    let initrd_end_off = if initrd_end.is_some() {
        intern_fdt_string(&mut new_strings, b"linux,initrd-end")?
    } else {
        0u32
    };

    let mut new_struct: Vec<u8> = Vec::with_capacity(size_struct + 256usize);
    let struct_end = off_struct + size_struct;
    let mut pos: usize = off_struct;
    let mut depth: usize = 0;
    let mut in_chosen = false;
    let mut saw_chosen = false;
    let mut emitted_chosen = false;
    let mut saw_end = false;

    while pos + 4usize <= struct_end
        invariant
            off_struct <= pos <= struct_end,
            struct_end == off_struct + size_struct,
            struct_end <= totalsize <= FDT_MAX_TOTALSIZE,
            off_strings <= totalsize,
            off_strings + size_strings <= totalsize,
            totalsize <= dtb@.len(),
            new_struct@.len() <= FDT_MAX_STRUCT_TOTAL,
            ((new_struct@.len() as int) % 4int) == 0int,
            new_strings@.len() <= FDT_MAX_STRINGS_TOTAL + 512,
        decreases struct_end - pos,
    {
        let tok = be32_k(dtb, pos);
        pos += 4usize;
        if tok == FDT_BEGIN_NODE {
            if in_chosen && depth == 2usize && !emitted_chosen {
                emit_chosen_patches(
                    &mut new_struct,
                    bootargs,
                    bootargs_off,
                    initrd_start,
                    initrd_start_off,
                    initrd_end,
                    initrd_end_off,
                )?;
                emitted_chosen = true;
            }
            let (nlo, nhi) = find_cstr_range(dtb, pos, struct_end);
            if nhi >= struct_end || (nhi - nlo) > 1024 * 1024usize {
                return Err(EINVAL);
            }
            let next_pos = match align4_usize((nhi - pos) + 1usize) {
                Some(p) => match pos.checked_add(p) {
                    Some(v) if v <= struct_end => v,
                    _ => return Err(EINVAL),
                },
                None => return Err(EINVAL),
            };
            if depth >= 64usize {
                return Err(EINVAL);
            }
            depth += 1usize;
            if depth == 2usize && bytes_equal_slices(dtb, nlo, nhi, b"chosen") {
                in_chosen = true;
                saw_chosen = true;
                emitted_chosen = false;
            } else if depth > 2usize {
                // Keep nested child state distinct from /chosen itself
            }
            emit_fdt_begin_node_slice(&mut new_struct, dtb, nlo, nhi)?;
            pos = next_pos;
        } else if tok == FDT_END_NODE {
            if depth == 0usize {
                return Err(EINVAL);
            }
            if in_chosen && depth == 2usize {
                if !emitted_chosen {
                    emit_chosen_patches(
                        &mut new_struct,
                        bootargs,
                        bootargs_off,
                        initrd_start,
                        initrd_start_off,
                        initrd_end,
                        initrd_end_off,
                    )?;
                    emitted_chosen = true;
                }
                in_chosen = false;
            }
            if depth == 1usize && !saw_chosen {
                if bootargs.is_some() || initrd_start.is_some() || initrd_end.is_some() {
                    emit_fdt_begin_node_slice(&mut new_struct, b"chosen", 0usize, 6usize)?;
                    emit_chosen_patches(
                        &mut new_struct,
                        bootargs,
                        bootargs_off,
                        initrd_start,
                        initrd_start_off,
                        initrd_end,
                        initrd_end_off,
                    )?;
                    if new_struct.len() + 4usize > FDT_MAX_STRUCT_TOTAL {
                        return Err(ENOMEM);
                    }
                    push_be32(&mut new_struct, FDT_END_NODE);
                }
                saw_chosen = true;
            }
            if new_struct.len() + 4usize > FDT_MAX_STRUCT_TOTAL {
                return Err(ENOMEM);
            }
            push_be32(&mut new_struct, FDT_END_NODE);
            depth -= 1usize;
        } else if tok == FDT_PROP {
            if pos + 8usize > struct_end {
                return Err(EINVAL);
            }
            let plen = be32_k(dtb, pos) as usize;
            let pnameoff = be32_k(dtb, pos + 4usize) as usize;
            pos += 8usize;
            let ppad = match align4_usize(plen) {
                Some(p) => p,
                None => return Err(EINVAL),
            };
            if ppad > struct_end - pos || plen > struct_end - pos {
                return Err(EINVAL);
            }
            let mut skip = false;
            if in_chosen && depth == 2usize && pnameoff < size_strings {
                let sstart = off_strings + pnameoff;
                let (slo, shi) = find_cstr_range(dtb, sstart, off_strings + size_strings);
                if bootargs.is_some() && bytes_equal_slices(dtb, slo, shi, b"bootargs") {
                    skip = true;
                } else if initrd_start.is_some()
                    && bytes_equal_slices(dtb, slo, shi, b"linux,initrd-start")
                {
                    skip = true;
                } else if initrd_end.is_some()
                    && bytes_equal_slices(dtb, slo, shi, b"linux,initrd-end")
                {
                    skip = true;
                }
            }
            if !skip {
                if plen > 1024 * 1024usize {
                    return Err(EINVAL);
                }
                let mut copied: Vec<u8> = Vec::with_capacity(plen);
                vec_extend_subslice(&mut copied, dtb, pos, pos + plen);
                let out_nameoff = match intern_fdt_string_raw(&mut new_strings, dtb, off_strings, size_strings, pnameoff) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                emit_fdt_prop_slice(&mut new_struct, out_nameoff, copied.as_slice(), false)?;
            }
            pos += ppad;
        } else if tok == FDT_NOP {
            if new_struct.len() + 4usize > FDT_MAX_STRUCT_TOTAL {
                return Err(ENOMEM);
            }
            push_be32(&mut new_struct, FDT_NOP);
        } else if tok == FDT_END {
            if depth != 0usize {
                return Err(EINVAL);
            }
            if new_struct.len() + 4usize > FDT_MAX_STRUCT_TOTAL {
                return Err(ENOMEM);
            }
            push_be32(&mut new_struct, FDT_END);
            saw_end = true;
            break;
        } else {
            return Err(EINVAL);
        }
    }

    if !saw_end || depth != 0usize {
        return Err(EINVAL);
    }

    let off_rsv_out = FDT_HEADER_LEN;
    let off_struct_out = off_rsv_out + rsv_bytes.len();
    let size_struct_out = new_struct.len();
    let off_strings_out = off_struct_out + size_struct_out;
    let size_strings_out = new_strings.len();
    let total_out = off_strings_out + size_strings_out;
    if total_out > FDT_MAX_TOTALSIZE + FDT_MAX_STRINGS_TOTAL {
        return Err(ENOMEM);
    }

    let mut out: Vec<u8> = Vec::with_capacity(total_out);
    push_be32(&mut out, FDT_MAGIC_BE);
    push_be32(&mut out, total_out as u32);
    push_be32(&mut out, off_struct_out as u32);
    push_be32(&mut out, off_strings_out as u32);
    push_be32(&mut out, off_rsv_out as u32);
    push_be32(&mut out, 17u32);
    push_be32(&mut out, 16u32);
    push_be32(&mut out, boot_cpuid);
    push_be32(&mut out, size_strings_out as u32);
    push_be32(&mut out, size_struct_out as u32);

    vec_extend_slice(&mut out, rsv_bytes.as_slice());
    vec_extend_slice(&mut out, new_struct.as_slice());
    vec_extend_slice(&mut out, new_strings.as_slice());

    proof {
        assert(out@.len() == total_out as int);
        assert(total_out <= FDT_MAX_TOTALSIZE + FDT_MAX_STRINGS_TOTAL);
        assert(total_out <= u32::MAX as usize);
        assert(spec_be32(out@, 0) == FDT_MAGIC_BE);
        assert(spec_be32(out@, 4) == (total_out as u32));
        assert((spec_be32(out@, 4) as int) == out@.len());
    }
    Ok(out)
}

#[allow(unused_variables)]
fn intern_fdt_string_raw(
    new_strings: &mut Vec<u8>,
    dtb: &[u8],
    off_strings: usize,
    size_strings: usize,
    nameoff: usize,
) -> (res: Result<u32, i32>)
    requires
        off_strings + size_strings <= dtb@.len(),
        old(new_strings)@.len() <= FDT_MAX_STRINGS_TOTAL + 512,
    ensures
        final(new_strings)@.len() <= FDT_MAX_STRINGS_TOTAL + 512,
{
    if nameoff < size_strings {
        // Original strings block was copied verbatim to the start of `new_strings`,
        // so `nameoff` remains valid identically as long as it fits in u32.
        if nameoff <= (u32::MAX as usize) {
            return Ok(nameoff as u32);
        }
    }
    Err(EINVAL)
}

pub fn build_vmcore_elf64(ram_base: u64, ram_size: u64) -> (out: Vec<u8>)
    ensures
        out@.len() == 200usize,
        out@[0] == 0x7fu8 && out@[1] == b'E' && out@[2] == b'L' && out@[3] == b'F',
{
    let mut out: Vec<u8> = Vec::with_capacity(200);
    // e_ident (16 bytes): ELF64, LE, version 1
    out.push(0x7fu8);
    out.push(b'E');
    out.push(b'L');
    out.push(b'F');
    out.push(2u8); // ELFCLASS64
    out.push(1u8); // ELFDATA2LSB
    out.push(1u8); // EV_CURRENT
    out.push(0u8); // ELFOSABI_NONE
    let mut pi: usize = 0;
    while pi < 8
        invariant
            0 <= pi <= 8,
            out@.len() == 8 + pi,
            out@[0] == 0x7fu8 && out@[1] == b'E' && out@[2] == b'L' && out@[3] == b'F',
        decreases 8 - pi,
    {
        out.push(0u8);
        pi += 1;
    }
    push_le16(&mut out, ET_CORE_64);       // e_type = ET_CORE
    push_le16(&mut out, EM_AARCH64_CORE);  // e_machine = EM_AARCH64
    push_le32(&mut out, 1u32);             // e_version
    push_le64(&mut out, 0u64);             // e_entry
    push_le64(&mut out, 64u64);            // e_phoff = 64
    push_le64(&mut out, 0u64);             // e_shoff
    push_le32(&mut out, 0u32);             // e_flags
    push_le16(&mut out, 64u16);            // e_ehsize
    push_le16(&mut out, 56u16);            // e_phentsize
    push_le16(&mut out, 2u16);             // e_phnum (PT_NOTE + PT_LOAD)
    push_le16(&mut out, 0u16);             // e_shentsize
    push_le16(&mut out, 0u16);             // e_shnum
    push_le16(&mut out, 0u16);             // e_shstrndx

    // Phdr 0: PT_NOTE (type=4, offset=176, filesz=24)
    push_le32(&mut out, 4u32);             // p_type = PT_NOTE
    push_le32(&mut out, 0u32);             // p_flags
    push_le64(&mut out, 176u64);           // p_offset = 64 + 2*56
    push_le64(&mut out, 0u64);             // p_vaddr
    push_le64(&mut out, 0u64);             // p_paddr
    push_le64(&mut out, 24u64);            // p_filesz
    push_le64(&mut out, 0u64);             // p_memsz
    push_le64(&mut out, 4u64);             // p_align

    // Phdr 1: PT_LOAD (type=1, offset=200, maps [ram_base, ram_base + ram_size))
    let linear_vaddr = 0xffff_0000_0000_0000u64.wrapping_add(ram_base);
    push_le32(&mut out, 1u32);             // p_type = PT_LOAD
    push_le32(&mut out, 7u32);             // p_flags = PF_R | PF_W | PF_X
    push_le64(&mut out, 200u64);           // p_offset = 176 + 24
    push_le64(&mut out, linear_vaddr);     // p_vaddr
    push_le64(&mut out, ram_base);         // p_paddr
    push_le64(&mut out, ram_size);         // p_filesz
    push_le64(&mut out, ram_size);         // p_memsz
    push_le64(&mut out, KEXEC_PAGE_SIZE);  // p_align

    // Minimal 24-byte ELF64 CORE note at offset 176: n_namesz=5 ("CORE\0\0\0\0"), n_descsz=4, n_type=1
    push_le32(&mut out, 5u32);
    push_le32(&mut out, 4u32);
    push_le32(&mut out, 1u32);
    out.push(b'C');
    out.push(b'O');
    out.push(b'R');
    out.push(b'E');
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
    push_le32(&mut out, 0u32);

    out
}

} // verus!
