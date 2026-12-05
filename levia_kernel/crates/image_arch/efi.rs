// SPDX-License-Identifier: Apache-2.0 OR MIT
//! UEFI stub (runs PIC before high-half relocation) and post-boot `/sys/firmware/efi` state.
extern crate alloc;

use alloc::string::String;
use core::ffi::c_void;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::synthfs::SynthFs;
use vfs::vops::{bytes_slice_to_utf8_string, push_hex_u64};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const EFI_BOOT_INFO_MAGIC: u64 = 0x4156_4f53_4546_4931; // "AVOSEFI1"

pub const EFI_SYSTEM_TABLE_SIGNATURE: u64 = 0x5453_5953_2049_4249; // "IBI SYST"
pub const EFI_BUFFER_TOO_SMALL: u64 = 5 | (1u64 << 63);
pub const EFI_LOAD_ERROR: u64 = 1 | (1u64 << 63);
pub const EFI_ALLOCATE_MAX_ADDRESS: i32 = 1;
pub const EFI_LOADER_CODE: i32 = 1;
pub const EFI_LOADER_DATA: i32 = 2;
pub const EFI_MEMORY_WB: u64 = 1 << 3;

pub const EFI_MEM_DESC_MIN_SIZE: usize = 40;
pub const EFI_RAM_BASE_MIN: u64 = 0x4000_0000;
pub const EFI_LINEAR_RAM_CAP: u64 = 0x1_4000_0000;
pub const EFI_KERNEL_DST_BASE: u64 = 0x4020_0000;
pub const EFI_BOOT_INFO_MIN_SIZE: usize = 216;
pub const EFI_MAX_FW_VENDOR_LEN: usize = 64;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EfiGuid {
    pub data1: u32,
    pub data2: u16,
    pub data3: u16,
    pub data4: [u8; 8],
}

#[inline(always)]
pub fn guid(d1: u32, d2: u16, d3: u16, d4: [u8; 8]) -> (g: EfiGuid)
    ensures
        g.data1 == d1 && g.data2 == d2 && g.data3 == d3 && g.data4 == d4,
{
    EfiGuid { data1: d1, data2: d2, data3: d3, data4: d4 }
}

pub open spec fn spec_guid_eq(a: EfiGuid, b: EfiGuid) -> bool {
    a.data1 == b.data1
        && a.data2 == b.data2
        && a.data3 == b.data3
        && a.data4[0] == b.data4[0]
        && a.data4[1] == b.data4[1]
        && a.data4[2] == b.data4[2]
        && a.data4[3] == b.data4[3]
        && a.data4[4] == b.data4[4]
        && a.data4[5] == b.data4[5]
        && a.data4[6] == b.data4[6]
        && a.data4[7] == b.data4[7]
}

pub fn guid_eq(a: &EfiGuid, b: &EfiGuid) -> (eq: bool)
    ensures
        eq <==> spec_guid_eq(*a, *b),
{
    if a.data1 != b.data1 || a.data2 != b.data2 || a.data3 != b.data3 {
        return false;
    }
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            a.data1 == b.data1 && a.data2 == b.data2 && a.data3 == b.data3,
            forall|k: int| 0 <= k < i ==> a.data4[k] == b.data4[k],
        decreases 8 - i,
    {
        if a.data4[i] != b.data4[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub proof fn lemma_guid_eq_equiv(a: EfiGuid, b: EfiGuid, c: EfiGuid)
    ensures
        spec_guid_eq(a, a),
        spec_guid_eq(a, b) == spec_guid_eq(b, a),
        (spec_guid_eq(a, b) && spec_guid_eq(b, c)) ==> spec_guid_eq(a, c),
{
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct EfiTableHdr {
    pub signature: u64,
    pub revision: u32,
    pub headersize: u32,
    pub crc32: u32,
    pub reserved: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct EfiMemoryDesc {
    pub mem_type: u32,
    pub pad: u32,
    pub phys_addr: u64,
    pub virt_addr: u64,
    pub num_pages: u64,
    pub attribute: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct LaunchPlan {
    pub boot_info_pa: u64,
    pub trampoline_pa: u64,
}

/// Physical handoff block prepared by the UEFI stub and read by `rust_start` after relocation.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct EfiBootInfo {
    pub magic: u64,
    pub version: u32,
    pub total_size: u32,
    pub acpi20_pa: u64,
    pub acpi10_pa: u64,
    pub dtb_pa: u64,
    pub smbios3_pa: u64,
    pub smbios_pa: u64,
    pub runtime_services_pa: u64,
    pub fw_vendor_pa: u64,
    pub fw_revision: u32,
    pub st_revision: u32,
    pub systab_pa: u64,
    pub initrd_pa: u64,
    pub initrd_size: u64,
    pub cmdline_off: u32,
    pub cmdline_len: u32,
    pub mmap_off: u32,
    pub mmap_size: u32,
    pub mmap_desc_size: u32,
    pub mmap_desc_version: u32,
    pub ram_base: u64,
    pub usable_ram_end: u64,
    pub nr_tables: u32,
    pub fw_vendor_len: u32,
    pub fw_vendor_utf8: [u8; 64],
}

#[inline(always)]
pub fn align8(v: usize) -> (res: usize)
    requires
        v <= usize::MAX - 7usize,
    ensures
        res >= v,
        res < v + 8usize,
        (res & 7usize) == 0usize,
{
    let r = (v + 7) & !7;
    proof {
        assert(((((v + 7usize) as usize) & !7usize) >= v)
            && ((((v + 7usize) as usize) & !7usize) < v + 8usize)
            && (((((v + 7usize) as usize) & !7usize) & 7usize) == 0usize)) by (bit_vector)
            requires v <= usize::MAX - 7usize;
    }
    r
}

#[inline(always)]
pub fn overlaps(a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> (ov: bool)
    ensures
        (a_len == 0u64 || b_len == 0u64) ==> !ov,
        ((a_len > 0u64 && b_len > 0u64)
            && ((a_start as int) + (a_len as int) <= (b_start as int)
                || (b_start as int) + (b_len as int) <= (a_start as int))) ==> !ov,
{
    if a_len == 0 || b_len == 0 {
        return false;
    }
    let a_end = a_start.saturating_add(a_len);
    let b_end = b_start.saturating_add(b_len);
    a_start < b_end && b_start < a_end
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CopyDir {
    None,
    Forward,
    Backward,
}

/// Choose overlap-safe relocation copy direction for copying `len` bytes from `src` to `dst`.
pub fn relocation_copy_dir(src: u64, dst: u64, len: u64) -> (dir: CopyDir)
    ensures
        (src == dst || len == 0u64) <==> (dir == CopyDir::None),
        (src != dst && len > 0u64 && src > dst) <==> (dir == CopyDir::Forward),
        (src != dst && len > 0u64 && src < dst) <==> (dir == CopyDir::Backward),
{
    if src == dst || len == 0 {
        CopyDir::None
    } else if src > dst {
        CopyDir::Forward
    } else {
        CopyDir::Backward
    }
}

#[inline(always)]
pub fn is_usable_wb(d: &EfiMemoryDesc) -> (ok: bool)
    ensures
        ok <==> (
            (d.attribute & EFI_MEMORY_WB) != 0u64
            && d.num_pages > 0u64
            && (d.mem_type == 1u32 || d.mem_type == 2u32 || d.mem_type == 3u32 || d.mem_type == 4u32 || d.mem_type == 7u32)
        ),
{
    if (d.attribute & EFI_MEMORY_WB) == 0 || d.num_pages == 0 {
        return false;
    }
    d.mem_type == 1 || d.mem_type == 2 || d.mem_type == 3 || d.mem_type == 4 || d.mem_type == 7
}

pub fn is_wb_ram_desc(d: &EfiMemoryDesc) -> (ok: bool)
    ensures
        ok <==> (
            (d.attribute & EFI_MEMORY_WB) != 0u64
            && d.mem_type != 11u32
            && d.mem_type != 12u32
            && d.num_pages > 0u64
        ),
{
    (d.attribute & EFI_MEMORY_WB) != 0 && d.mem_type != 11 && d.mem_type != 12 && d.num_pages > 0
}

pub fn mmap_desc_count(mmap_size: usize, desc_size: usize) -> (count: usize)
    ensures
        desc_size < EFI_MEM_DESC_MIN_SIZE ==> count == 0usize,
        desc_size >= EFI_MEM_DESC_MIN_SIZE ==> (
            count == mmap_size / desc_size
            && (count as int) * (desc_size as int) <= (mmap_size as int)
        ),
{
    if desc_size < EFI_MEM_DESC_MIN_SIZE {
        return 0;
    }
    let cnt = mmap_size / desc_size;
    proof {
        assert((cnt as int) * (desc_size as int) <= (mmap_size as int)) by (nonlinear_arith)
            requires desc_size >= 40usize, cnt == mmap_size / desc_size;
    }
    cnt
}

pub fn mmap_desc_offset(idx: usize, desc_size: usize, mmap_size: usize) -> (off: Option<usize>)
    requires
        desc_size >= EFI_MEM_DESC_MIN_SIZE,
        idx < mmap_size / desc_size,
    ensures
        off.is_some(),
        off.unwrap() + EFI_MEM_DESC_MIN_SIZE <= mmap_size,
{
    let _cnt = mmap_size / desc_size;
    proof {
        assert((_cnt as int) * (desc_size as int) <= (mmap_size as int)) by (nonlinear_arith)
            requires desc_size >= 40usize, _cnt == mmap_size / desc_size;
        assert(((idx + 1) as int) * (desc_size as int) <= (_cnt as int) * (desc_size as int))
            by (nonlinear_arith)
            requires idx < _cnt, desc_size >= 40usize;
        assert((idx as int) * (desc_size as int) + 40 <= ((idx + 1) as int) * (desc_size as int))
            by (nonlinear_arith)
            requires desc_size >= 40usize;
    }
    Some(idx * desc_size)
}

pub fn desc_phys_end_clamped(phys_addr: u64, num_pages: u64) -> (end: u64)
    ensures
        end >= phys_addr,
{
    phys_addr.saturating_add(num_pages.saturating_mul(4096))
}

pub fn clamp_usable_ram_end(ram_base: u64, contig_end: u64) -> (clamped: u64)
    ensures
        clamped <= EFI_LINEAR_RAM_CAP,
        ram_base <= EFI_LINEAR_RAM_CAP ==> (
            clamped >= ram_base
            && clamped == (if contig_end > EFI_LINEAR_RAM_CAP {
                EFI_LINEAR_RAM_CAP
            } else if contig_end < ram_base {
                ram_base
            } else {
                contig_end
            })
        ),
{
    let cap = if contig_end > EFI_LINEAR_RAM_CAP { EFI_LINEAR_RAM_CAP } else { contig_end };
    if ram_base > EFI_LINEAR_RAM_CAP {
        EFI_LINEAR_RAM_CAP
    } else if cap < ram_base {
        ram_base
    } else {
        cap
    }
}

pub fn clamp_reserved_wb_hole(ram_base: u64, contig_end: u64, hole_pa: u64) -> (new_end: u64)
    ensures
        new_end <= contig_end,
        ram_base <= contig_end ==> new_end >= ram_base,
{
    let floor = ram_base.saturating_add(0x0400_0000);
    if hole_pa >= floor && hole_pa < contig_end {
        hole_pa
    } else {
        contig_end
    }
}

pub fn utf16_max_words(byte_len: u32, max_out: usize) -> (words: usize)
    ensures
        byte_len == 0u32 ==> words == max_out,
        byte_len > 0u32 ==> words == (byte_len as usize) / 2usize,
{
    if byte_len == 0 {
        max_out
    } else {
        (byte_len as usize) / 2
    }
}

pub fn utf16_unit_to_ascii(ch: u16) -> (b: u8)
    ensures
        b <= 0x7fu8,
        ch < 0x80u16 ==> b == ch as u8,
        ch >= 0x80u16 ==> b == b'?',
{
    if ch < 0x80 { ch as u8 } else { b'?' }
}

/// Decode UTF-16LE code units into `dst`, stopping at NUL or `dst.len()`.
pub fn decode_utf16le_units_to_ascii(units: &[u16], dst: &mut [u8]) -> (written: usize)
    requires
        old(dst)@.len() > 0,
    ensures
        final(dst)@.len() == old(dst)@.len(),
        written <= units@.len(),
        written <= old(dst)@.len(),
        forall|k: int| 0 <= k < written ==> (final(dst)@[k] != 0u8 && final(dst)@[k] <= 0x7fu8),
{
    let max_out = dst.len();
    let limit = if units.len() < max_out { units.len() } else { max_out };
    let mut i: usize = 0;
    while i < limit
        invariant
            0 <= i <= limit,
            limit <= units@.len(),
            limit <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            forall|k: int| 0 <= k < i ==> (dst@[k] != 0u8 && dst@[k] <= 0x7fu8),
        decreases limit - i,
    {
        let ch = units[i];
        if ch == 0 {
            return i;
        }
        let b = utf16_unit_to_ascii(ch);
        dst[i] = b;
        i += 1;
    }
    i
}

/// Decode raw UTF-16LE bytes into `dst`, stopping at NUL, odd tail byte, or `dst.len()`.
pub fn decode_utf16le_bytes_to_ascii(src: &[u8], dst: &mut [u8]) -> (written: usize)
    ensures
        final(dst)@.len() == old(dst)@.len(),
        written * 2 <= src@.len(),
        written <= old(dst)@.len(),
        forall|k: int| 0 <= k < written ==> (final(dst)@[k] != 0u8 && final(dst)@[k] <= 0x7fu8),
{
    let src_len = src.len();
    let words = src_len / 2;
    let limit = if words < dst.len() { words } else { dst.len() };
    let mut i: usize = 0;
    while i < limit
        invariant
            0 <= i <= limit,
            limit <= words,
            src_len == src@.len(),
            words == src_len / 2,
            limit <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            forall|k: int| 0 <= k < i ==> (dst@[k] != 0u8 && dst@[k] <= 0x7fu8),
        decreases limit - i,
    {
        let idx = i * 2;
        proof {
            assert(idx + 1 < src@.len()) by (nonlinear_arith)
                requires i < words, words == src_len / 2, src_len == src@.len(), idx == i * 2;
        }
        let ch = (src[idx] as u16) | ((src[idx + 1] as u16) << 8);
        if ch == 0 {
            return i;
        }
        dst[i] = utf16_unit_to_ascii(ch);
        i += 1;
    }
    i
}

/// Strip trailing CR/LF characters from a decoded command line length.
pub fn trim_cmdline_crlf_len(buf: &[u8], len: usize) -> (new_len: usize)
    requires
        len <= buf@.len(),
    ensures
        new_len <= len,
        new_len > 0usize ==> (buf@[new_len - 1] != b'\n' && buf@[new_len - 1] != b'\r'),
{
    let mut n = len;
    while n > 0 && (buf[n - 1] == b'\n' || buf[n - 1] == b'\r')
        invariant
            n <= len <= buf@.len(),
        decreases n,
    {
        n -= 1;
    }
    n
}

pub fn clamp_fw_vendor_len(len: u32) -> (clamped: usize)
    ensures
        clamped <= EFI_MAX_FW_VENDOR_LEN,
{
    let l = len as usize;
    if l <= EFI_MAX_FW_VENDOR_LEN { l } else { EFI_MAX_FW_VENDOR_LEN }
}

pub fn cmdline_range_valid(info: &EfiBootInfo) -> (ok: bool)
    ensures
        ok <==> (
            info.cmdline_len > 0u32
            && (info.cmdline_off as usize) + (info.cmdline_len as usize) <= (info.total_size as usize)
        ),
{
    info.cmdline_len > 0
        && (info.cmdline_off as usize) + (info.cmdline_len as usize) <= (info.total_size as usize)
}

/// Validate `EfiBootInfo` magic, header size, subrange bounds, and RAM window invariants.
pub fn validate_boot_info(info: &EfiBootInfo) -> (ok: bool)
    ensures
        ok ==> (
            info.magic == EFI_BOOT_INFO_MAGIC
            && info.version == 1u32
            && (info.total_size as usize) >= EFI_BOOT_INFO_MIN_SIZE
            && (info.cmdline_off as usize) + (info.cmdline_len as usize) <= (info.total_size as usize)
            && (info.mmap_off as usize) + (info.mmap_size as usize) <= (info.total_size as usize)
            && (info.mmap_size == 0u32 || (info.mmap_desc_size as usize) >= EFI_MEM_DESC_MIN_SIZE)
            && info.usable_ram_end >= info.ram_base
            && (info.fw_vendor_len as usize) <= EFI_MAX_FW_VENDOR_LEN
        ),
{
    if info.magic != EFI_BOOT_INFO_MAGIC || info.version != 1 {
        return false;
    }
    let total = info.total_size as usize;
    if total < EFI_BOOT_INFO_MIN_SIZE {
        return false;
    }
    if (info.cmdline_off as usize) + (info.cmdline_len as usize) > total {
        return false;
    }
    if (info.mmap_off as usize) + (info.mmap_size as usize) > total {
        return false;
    }
    if info.mmap_size > 0 && (info.mmap_desc_size as usize) < EFI_MEM_DESC_MIN_SIZE {
        return false;
    }
    if info.usable_ram_end < info.ram_base {
        return false;
    }
    if (info.fw_vendor_len as usize) > EFI_MAX_FW_VENDOR_LEN {
        return false;
    }
    true
}

pub fn alloc_window_ok(addr: u64, bytes: u64, dst_base: u64, load_pa: u64, kspan: u64) -> (ok: bool)
    ensures
        ok ==> (addr >= EFI_RAM_BASE_MIN && addr.saturating_add(bytes) <= 0x1_0000_0000u64),
{
    let in_ram_window = addr >= EFI_RAM_BASE_MIN && addr.saturating_add(bytes) <= 0x1_0000_0000;
    let bad_dst = overlaps(addr, bytes, dst_base, kspan);
    let bad_src = overlaps(addr, bytes, load_pa, kspan);
    in_ram_window && !bad_dst && !bad_src
}

pub fn next_alloc_ceiling(addr: u64, dst_base: u64, bad_dst: bool) -> (ceiling: u64)
    requires
        addr > 0u64,
    ensures
        ceiling < addr || (bad_dst && addr == dst_base && dst_base == 0u64),
{
    if bad_dst && addr >= dst_base {
        dst_base.saturating_sub(1)
    } else {
        addr - 1
    }
}

fn read_u32_le_slice(b: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn read_u64_le_slice(b: &[u8], off: usize) -> (v: u64)
    requires
        off + 8 <= b@.len(),
{
    let _blen = b.len();
    proof { assert(off + 8 <= _blen); }
    let lo = read_u32_le_slice(b, off) as u64;
    let hi = read_u32_le_slice(b, off + 4) as u64;
    lo | (hi << 32)
}

fn read_mem_desc_slice(mmap: &[u8], off: usize) -> (d: EfiMemoryDesc)
    requires
        off + EFI_MEM_DESC_MIN_SIZE <= mmap@.len(),
{
    let _mlen = mmap.len();
    proof { assert(off + EFI_MEM_DESC_MIN_SIZE <= _mlen); }
    EfiMemoryDesc {
        mem_type: read_u32_le_slice(mmap, off),
        pad: read_u32_le_slice(mmap, off + 4),
        phys_addr: read_u64_le_slice(mmap, off + 8),
        virt_addr: read_u64_le_slice(mmap, off + 16),
        num_pages: read_u64_le_slice(mmap, off + 24),
        attribute: read_u64_le_slice(mmap, off + 32),
    }
}

/// Pure slice-based EFI memory map parser computing clamped `[ram_base, usable_ram_end]`.
pub fn compute_ram_bounds_slice(mmap: &[u8], desc_size: usize) -> (bounds: Option<(u64, u64)>)
    ensures
        desc_size < EFI_MEM_DESC_MIN_SIZE ==> bounds.is_none(),
        bounds.is_some() ==> ({
            let (base, end) = bounds.unwrap();
            base >= EFI_RAM_BASE_MIN && end <= EFI_LINEAR_RAM_CAP
                && (base <= EFI_LINEAR_RAM_CAP ==> end >= base)
        }),
{
    let count = mmap_desc_count(mmap.len(), desc_size);
    if count == 0 {
        return None;
    }
    let mut ram_base = u64::MAX;
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            desc_size >= EFI_MEM_DESC_MIN_SIZE,
            count == (mmap@.len() as usize) / desc_size,
            ram_base == u64::MAX || ram_base >= EFI_RAM_BASE_MIN,
        decreases count - i,
    {
        if let Some(off) = mmap_desc_offset(i, desc_size, mmap.len()) {
            let d = read_mem_desc_slice(mmap, off);
            if is_wb_ram_desc(&d) && d.phys_addr >= EFI_RAM_BASE_MIN && d.phys_addr < ram_base {
                ram_base = d.phys_addr;
            }
        }
        i += 1;
    }
    if ram_base == u64::MAX {
        return None;
    }
    let mut contig_end = ram_base;
    let mut round: usize = 0;
    while round < count
        invariant
            0 <= round <= count,
            desc_size >= EFI_MEM_DESC_MIN_SIZE,
            count == (mmap@.len() as usize) / desc_size,
            contig_end >= ram_base,
        decreases count - round,
    {
        let mut advanced = false;
        let mut j: usize = 0;
        while j < count
            invariant
                0 <= j <= count,
                desc_size >= EFI_MEM_DESC_MIN_SIZE,
                count == (mmap@.len() as usize) / desc_size,
                contig_end >= ram_base,
            decreases count - j,
        {
            if let Some(off) = mmap_desc_offset(j, desc_size, mmap.len()) {
                let d = read_mem_desc_slice(mmap, off);
                if is_usable_wb(&d) {
                    let end = desc_phys_end_clamped(d.phys_addr, d.num_pages);
                    if d.phys_addr <= contig_end && end > contig_end {
                        contig_end = end;
                        advanced = true;
                    }
                }
            }
            j += 1;
        }
        if !advanced {
            break;
        }
        round += 1;
    }
    let mut clamped_end = clamp_usable_ram_end(ram_base, contig_end);
    let mut k: usize = 0;
    while k < count
        invariant
            0 <= k <= count,
            desc_size >= EFI_MEM_DESC_MIN_SIZE,
            count == (mmap@.len() as usize) / desc_size,
            clamped_end <= EFI_LINEAR_RAM_CAP,
            ram_base <= EFI_LINEAR_RAM_CAP ==> clamped_end >= ram_base,
        decreases count - k,
    {
        if let Some(off) = mmap_desc_offset(k, desc_size, mmap.len()) {
            let d = read_mem_desc_slice(mmap, off);
            if is_wb_ram_desc(&d) && !is_usable_wb(&d) {
                clamped_end = clamp_reserved_wb_hole(ram_base, clamped_end, d.phys_addr);
            }
        }
        k += 1;
    }
    Some((ram_base, clamped_end))
}

#[derive(Clone, Copy)]
struct EfiSysTabMeta {
    signature: u64,
    st_revision: u32,
    fw_vendor: u64,
    fw_revision: u32,
    runtime: u64,
    boottime: u64,
    nr_tables: u64,
    tables: u64,
}

#[derive(Clone, Copy)]
struct EfiMemMapOut {
    status: u64,
    size: u64,
    map_key: u64,
    desc_size: u64,
    desc_ver: u32,
}

enum EfiFwOp<'a> {
    ReadSystemTable(u64),
    ReadConfigTable { tables: u64, idx: usize },
    ReadLoadedImage { boottime: u64, image_handle: u64, loaded_image_guid: EfiGuid },
    ReadUtf16Unit { ptr: u64, idx: usize },
    AllocPages { boottime: u64, alloc_type: i32, mem_type: i32, pages: u64, addr: u64 },
    FreePages { boottime: u64, addr: u64, pages: u64 },
    Lf2QuerySize { boottime: u64, lf2_guid: EfiGuid, initrd_guid: EfiGuid },
    Lf2Load { boottime: u64, lf2_guid: EfiGuid, initrd_guid: EfiGuid, size: u64, dst_pa: u64 },
    GetMemoryMap { boottime: u64, buf_pa: u64, buf_cap: u64 },
    ExitBootServices { boottime: u64, image_handle: u64, map_key: u64 },
    ZeroPhys { dst_pa: u64, len: usize },
    CopyPhys { dst_pa: u64, src_pa: u64, len: usize },
    CopySliceToPhys { dst_pa: u64, src: &'a [u8] },
    WriteBootInfo { dst_pa: u64, info: EfiBootInfo },
    ComputeRamBounds { mmap_pa: u64, mmap_size: usize, desc_size: usize },
    WriteLaunchPlan { plan_out: u64, boot_info_pa: u64, trampoline_pa: u64 },
    FlushDcache { start: u64, size: u64 },
    ReadHandoffMagic(u64),
    ReadHandoffBootInfo(u64),
    ReadHandoffCmdline { boot_info_va: u64, off: usize, len: usize },
}

enum EfiFwRet {
    Unit,
    U16(u16),
    U64(u64),
    StatusAddr(u64, u64),
    SysTab(EfiSysTabMeta),
    ConfigTable(EfiGuid, u64),
    LoadedImage(bool, u64, u32),
    MemMap(EfiMemMapOut),
    RamBounds(Option<(u64, u64)>),
    BootInfo(EfiBootInfo),
    StaticStr(Option<&'static str>),
}

/// Consolidated UEFI Boot Services FFI, pre-MMU physical pointer, dcache flush,
/// and post-relocation handoff boundary (stack/register only — PIC-safe pre-MMU).
#[verifier::external_body]
fn efi_fw_op<'a>(op: EfiFwOp<'a>) -> EfiFwRet {
    // SAFETY: invoked only by verified UEFI stub helpers with firmware-provided
    // SystemTable/BootServices pointers pre-ExitBootServices, or valid linear-mapped
    // handoff VA after relocation.
    unsafe {
        match op {
            EfiFwOp::ReadSystemTable(system_table) => {
                let st = &*(system_table as *const EfiSystemTable);
                EfiFwRet::SysTab(EfiSysTabMeta {
                    signature: st.hdr.signature,
                    st_revision: st.hdr.revision,
                    fw_vendor: st.fw_vendor,
                    fw_revision: st.fw_revision,
                    runtime: st.runtime,
                    boottime: st.boottime,
                    nr_tables: st.nr_tables,
                    tables: st.tables,
                })
            }
            EfiFwOp::ReadConfigTable { tables, idx } => {
                let tbls = tables as *const EfiConfigTable;
                let entry = tbls.add(idx).read_unaligned();
                EfiFwRet::ConfigTable(entry.guid, entry.table)
            }
            EfiFwOp::ReadLoadedImage { boottime, image_handle, loaded_image_guid } => {
                let bs = &*(boottime as *const EfiBootServices);
                let mut li_ptr: *mut c_void = core::ptr::null_mut();
                if (bs.handle_protocol)(image_handle, &loaded_image_guid, &mut li_ptr) == 0 && !li_ptr.is_null() {
                    let li = &*(li_ptr as *const EfiLoadedImage);
                    EfiFwRet::LoadedImage(true, li.load_options, li.load_options_size)
                } else {
                    EfiFwRet::LoadedImage(false, 0, 0)
                }
            }
            EfiFwOp::ReadUtf16Unit { ptr, idx } => {
                let src = ptr as *const u16;
                EfiFwRet::U16(src.add(idx).read_unaligned())
            }
            EfiFwOp::AllocPages { boottime, alloc_type, mem_type, pages, addr } => {
                let bs = &*(boottime as *const EfiBootServices);
                let mut a = addr;
                let st = (bs.allocate_pages)(alloc_type, mem_type, pages, &mut a);
                EfiFwRet::StatusAddr(st, a)
            }
            EfiFwOp::FreePages { boottime, addr, pages } => {
                let bs = &*(boottime as *const EfiBootServices);
                EfiFwRet::U64((bs.free_pages)(addr, pages))
            }
            EfiFwOp::Lf2QuerySize { boottime, lf2_guid, initrd_guid } => {
                let bs = &*(boottime as *const EfiBootServices);
                let dev_path = InitrdDevPath {
                    dev_type: 0x04,
                    sub_type: 0x03,
                    length: 20,
                    vendor_guid: initrd_guid,
                    end_type: 0x7f,
                    end_sub_type: 0xff,
                    end_length: 4,
                };
                let mut dp = &dev_path as *const InitrdDevPath as *const c_void;
                let mut handle = 0u64;
                if (bs.locate_device_path)(&lf2_guid, &mut dp, &mut handle) != 0 {
                    return EfiFwRet::StatusAddr(EFI_LOAD_ERROR, 0);
                }
                let mut proto: *mut c_void = core::ptr::null_mut();
                if (bs.handle_protocol)(handle, &lf2_guid, &mut proto) != 0 || proto.is_null() {
                    return EfiFwRet::StatusAddr(EFI_LOAD_ERROR, 0);
                }
                let lf2 = &*(proto as *const EfiLoadFile2);
                let mut size = 0u64;
                let st = (lf2.load_file)(proto as *mut EfiLoadFile2, dp, 0, &mut size, core::ptr::null_mut());
                EfiFwRet::StatusAddr(st, size)
            }
            EfiFwOp::Lf2Load { boottime, lf2_guid, initrd_guid, size, dst_pa } => {
                let bs = &*(boottime as *const EfiBootServices);
                let dev_path = InitrdDevPath {
                    dev_type: 0x04,
                    sub_type: 0x03,
                    length: 20,
                    vendor_guid: initrd_guid,
                    end_type: 0x7f,
                    end_sub_type: 0xff,
                    end_length: 4,
                };
                let mut dp = &dev_path as *const InitrdDevPath as *const c_void;
                let mut handle = 0u64;
                if (bs.locate_device_path)(&lf2_guid, &mut dp, &mut handle) != 0 {
                    return EfiFwRet::StatusAddr(EFI_LOAD_ERROR, 0);
                }
                let mut proto: *mut c_void = core::ptr::null_mut();
                if (bs.handle_protocol)(handle, &lf2_guid, &mut proto) != 0 || proto.is_null() {
                    return EfiFwRet::StatusAddr(EFI_LOAD_ERROR, 0);
                }
                let lf2 = &*(proto as *const EfiLoadFile2);
                let mut got = size;
                let st = (lf2.load_file)(proto as *mut EfiLoadFile2, dp, 0, &mut got, dst_pa as *mut c_void);
                EfiFwRet::StatusAddr(st, got)
            }
            EfiFwOp::GetMemoryMap { boottime, buf_pa, buf_cap } => {
                let bs = &*(boottime as *const EfiBootServices);
                let mut size = buf_cap;
                let mut map_key = 0u64;
                let mut desc_size = 0u64;
                let mut desc_ver = 0u32;
                let dst = if buf_pa == 0 { core::ptr::null_mut() } else { buf_pa as *mut u8 };
                let status = (bs.get_memory_map)(&mut size, dst, &mut map_key, &mut desc_size, &mut desc_ver);
                EfiFwRet::MemMap(EfiMemMapOut { status, size, map_key, desc_size, desc_ver })
            }
            EfiFwOp::ExitBootServices { boottime, image_handle, map_key } => {
                let bs = &*(boottime as *const EfiBootServices);
                EfiFwRet::U64((bs.exit_boot_services)(image_handle, map_key))
            }
            EfiFwOp::ZeroPhys { dst_pa, len } => {
                let dst = dst_pa as *mut u8;
                let mut i = 0usize;
                while i < len {
                    dst.add(i).write(0);
                    i += 1;
                }
                EfiFwRet::Unit
            }
            EfiFwOp::CopyPhys { dst_pa, src_pa, len } => {
                let dst = dst_pa as *mut u8;
                let src = src_pa as *const u8;
                let mut i = 0usize;
                while i < len {
                    dst.add(i).write(src.add(i).read());
                    i += 1;
                }
                EfiFwRet::Unit
            }
            EfiFwOp::CopySliceToPhys { dst_pa, src } => {
                let dst = dst_pa as *mut u8;
                let mut i = 0usize;
                while i < src.len() {
                    dst.add(i).write(src[i]);
                    i += 1;
                }
                EfiFwRet::Unit
            }
            EfiFwOp::WriteBootInfo { dst_pa, info } => {
                (dst_pa as *mut EfiBootInfo).write(info);
                EfiFwRet::Unit
            }
            EfiFwOp::ComputeRamBounds { mmap_pa, mmap_size, desc_size } => {
                if desc_size < core::mem::size_of::<EfiMemoryDesc>() || mmap_pa == 0 {
                    EfiFwRet::RamBounds(None)
                } else {
                    let slice = core::slice::from_raw_parts(mmap_pa as *const u8, mmap_size);
                    EfiFwRet::RamBounds(compute_ram_bounds_slice(slice, desc_size))
                }
            }
            EfiFwOp::WriteLaunchPlan { plan_out, boot_info_pa, trampoline_pa } => {
                let plan = plan_out as *mut LaunchPlan;
                (*plan).boot_info_pa = boot_info_pa;
                (*plan).trampoline_pa = trampoline_pa;
                EfiFwRet::Unit
            }
            EfiFwOp::FlushDcache { start, size } => {
                extern "C" {
                    fn efi_flush_dcache_range(start: u64, size: u64);
                }
                efi_flush_dcache_range(start, size);
                EfiFwRet::Unit
            }
            EfiFwOp::ReadHandoffMagic(boot_info_va) => {
                EfiFwRet::U64((boot_info_va as *const u64).read_unaligned())
            }
            EfiFwOp::ReadHandoffBootInfo(boot_info_va) => {
                EfiFwRet::BootInfo((boot_info_va as *const EfiBootInfo).read_unaligned())
            }
            EfiFwOp::ReadHandoffCmdline { boot_info_va, off, len } => {
                let slice = core::slice::from_raw_parts((boot_info_va as *const u8).add(off), len);
                EfiFwRet::StaticStr(core::str::from_utf8(slice).ok())
            }
        }
    }
}

fn fw_status_addr(op: EfiFwOp<'_>) -> (u64, u64) {
    match efi_fw_op(op) {
        EfiFwRet::StatusAddr(st, a) => (st, a),
        _ => (EFI_LOAD_ERROR, 0),
    }
}

fn fw_u64(op: EfiFwOp<'_>) -> u64 {
    match efi_fw_op(op) {
        EfiFwRet::U64(v) => v,
        _ => EFI_LOAD_ERROR,
    }
}

/// Allocate `pages` below 4 GiB that avoid both the target kernel slot
/// `[0x4020_0000 .. 0x4020_0000 + kernel_size)` and our loaded image `[load_pa .. +kernel_size)`.
fn alloc_pages_safe(
    boottime: u64,
    mem_type: i32,
    pages: u64,
    load_pa: u64,
    kernel_size: u64,
) -> Option<u64> {
    let bytes = pages.checked_mul(4096)?;
    let dst_base = EFI_KERNEL_DST_BASE;
    let kspan = kernel_size.saturating_add(0xfff) & !0xfff;
    let mut held = [0u64; 8];
    let mut held_n: usize = 0;
    let mut ceiling = 0xffff_ffffu64;
    let mut result: Option<u64> = None;

    let mut attempt: usize = 0;
    while attempt < 8
        invariant
            0 <= attempt <= 8,
            held_n <= 8,
        decreases 8 - attempt,
    {
        let (st, addr) = fw_status_addr(EfiFwOp::AllocPages {
            boottime,
            alloc_type: EFI_ALLOCATE_MAX_ADDRESS,
            mem_type,
            pages,
            addr: ceiling,
        });
        if st != 0 {
            break;
        }
        if alloc_window_ok(addr, bytes, dst_base, load_pa, kspan) {
            result = Some(addr);
            break;
        }
        if held_n < 8 {
            held[held_n] = addr;
            held_n += 1;
        }
        if addr <= EFI_RAM_BASE_MIN {
            break;
        }
        let bad_dst = overlaps(addr, bytes, dst_base, kspan);
        ceiling = next_alloc_ceiling(addr, dst_base, bad_dst);
        attempt += 1;
    }

    let mut i: usize = 0;
    while i < held_n
        invariant
            0 <= i <= held_n <= 8,
        decreases held_n - i,
    {
        let _ = fw_u64(EfiFwOp::FreePages { boottime, addr: held[i], pages });
        i += 1;
    }
    result
}

fn utf16_to_ascii(ptr: u64, byte_len: u32, dst: &mut [u8], max_out: usize) -> (written: usize)
    requires
        max_out <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        written <= max_out,
{
    if ptr == 0 || max_out == 0 {
        return 0;
    }
    let raw_words = utf16_max_words(byte_len, max_out);
    let words = if raw_words < max_out { raw_words } else { max_out };
    let mut units = [0u16; 64];
    let mut out: usize = 0;
    while out < words
        invariant
            0 <= out <= words <= max_out <= dst@.len(),
            dst@.len() == old(dst)@.len(),
        decreases words - out,
    {
        let rem = words - out;
        let chunk = if rem < 64 { rem } else { 64 };
        let mut ci: usize = 0;
        let mut saw_nul = false;
        while ci < chunk
            invariant
                0 <= ci <= chunk <= 64,
                out + chunk <= words,
                words <= max_out <= dst@.len(),
            decreases chunk - ci,
        {
            let ch = match efi_fw_op(EfiFwOp::ReadUtf16Unit { ptr, idx: out + ci }) {
                EfiFwRet::U16(v) => v,
                _ => 0,
            };
            units[ci] = ch;
            if ch == 0 {
                saw_nul = true;
                break;
            }
            ci += 1;
        }
        let scan_len = if saw_nul && ci < chunk { ci + 1 } else { chunk };
        let mut out_chunk = [0u8; 64];
        let took = decode_utf16le_units_to_ascii(&units[..scan_len], &mut out_chunk[..chunk]);
        let mut wi: usize = 0;
        while wi < took
            invariant
                0 <= wi <= took <= chunk <= 64usize,
                out + chunk <= words <= max_out <= dst@.len(),
                dst@.len() == old(dst)@.len(),
            decreases took - wi,
        {
            dst[out + wi] = out_chunk[wi];
            wi += 1;
        }
        out += took;
        if saw_nul || took < chunk {
            break;
        }
    }
    out
}

fn load_initrd_lf2(boottime: u64, load_pa: u64, kernel_size: u64) -> (u64, u64) {
    let lf2_guid = guid(0x4006c0c1, 0xfcb3, 0x403e, [0x99, 0x6d, 0x4a, 0x6c, 0x87, 0x24, 0xe0, 0x6d]);
    let initrd_guid = guid(0x5568e427, 0x68fc, 0x4f3d, [0xac, 0x74, 0xca, 0x55, 0x52, 0x31, 0xcc, 0x68]);
    let (st, size) = fw_status_addr(EfiFwOp::Lf2QuerySize {
        boottime,
        lf2_guid,
        initrd_guid,
    });
    if st != EFI_BUFFER_TOO_SMALL || size == 0 {
        return (0, 0);
    }
    let pages = size.saturating_add(4095) / 4096;
    let pa = match alloc_pages_safe(boottime, EFI_LOADER_DATA, pages, load_pa, kernel_size) {
        Some(v) => v,
        None => return (0, 0),
    };
    let (lst, got) = fw_status_addr(EfiFwOp::Lf2Load {
        boottime,
        lf2_guid,
        initrd_guid,
        size,
        dst_pa: pa,
    });
    if lst != 0 {
        let _ = fw_u64(EfiFwOp::FreePages { boottime, addr: pa, pages });
        return (0, 0);
    }
    let _ = efi_fw_op(EfiFwOp::FlushDcache { start: pa, size: got });
    (pa, got)
}

fn run_efi_stub(
    image_handle: u64,
    system_table: u64,
    load_pa: u64,
    _copy_size: u64,
    kernel_size: u64,
    trampoline_src: u64,
    trampoline_len: u64,
    plan_out: u64,
) -> Result<(), u64> {
    if image_handle == 0 || system_table == 0 || trampoline_src == 0 || trampoline_len == 0 || plan_out == 0 {
        return Err(EFI_LOAD_ERROR);
    }
    let st = match efi_fw_op(EfiFwOp::ReadSystemTable(system_table)) {
        EfiFwRet::SysTab(v) => v,
        _ => return Err(EFI_LOAD_ERROR),
    };
    if st.signature != EFI_SYSTEM_TABLE_SIGNATURE || st.boottime == 0 {
        return Err(EFI_LOAD_ERROR);
    }

    // Scan EFI configuration tables without storing any static pointer literals.
    let g_acpi20 = guid(0x8868e871, 0xe4f1, 0x11d3, [0xbc, 0x22, 0x00, 0x80, 0xc7, 0x3c, 0x88, 0x81]);
    let g_acpi10 = guid(0xeb9d2d30, 0x2d88, 0x11d3, [0x9a, 0x16, 0x00, 0x90, 0x27, 0x3f, 0xc1, 0x4d]);
    let g_dtb = guid(0xb1b621d5, 0xf19c, 0x41a5, [0x83, 0x0b, 0xd9, 0x15, 0x2c, 0x69, 0xaa, 0xe0]);
    let g_smbios3 = guid(0xf2fd1544, 0x9794, 0x4a2c, [0x99, 0x2e, 0xe5, 0xbb, 0xcf, 0x20, 0xe3, 0x94]);
    let g_smbios = guid(0xeb9d2d31, 0x2d88, 0x11d3, [0x9a, 0x16, 0x00, 0x90, 0x27, 0x3f, 0xc1, 0x4d]);
    let g_loaded_image = guid(0x5b1b31a1, 0x9562, 0x11d2, [0x8e, 0x3f, 0x00, 0xa0, 0xc9, 0x69, 0x72, 0x3b]);

    #[verifier::truncate]
    let nr_tables_u32 = st.nr_tables as u32;
    let mut info = EfiBootInfo {
        magic: EFI_BOOT_INFO_MAGIC,
        version: 1,
        total_size: 0,
        acpi20_pa: 0,
        acpi10_pa: 0,
        dtb_pa: 0,
        smbios3_pa: 0,
        smbios_pa: 0,
        runtime_services_pa: st.runtime,
        fw_vendor_pa: st.fw_vendor,
        fw_revision: st.fw_revision,
        st_revision: st.st_revision,
        systab_pa: system_table,
        initrd_pa: 0,
        initrd_size: 0,
        cmdline_off: 0,
        cmdline_len: 0,
        mmap_off: 0,
        mmap_size: 0,
        mmap_desc_size: 0,
        mmap_desc_version: 0,
        ram_base: EFI_RAM_BASE_MIN,
        usable_ram_end: EFI_RAM_BASE_MIN,
        nr_tables: nr_tables_u32,
        fw_vendor_len: 0,
        fw_vendor_utf8: [0; 64],
    };

    if st.tables != 0 && st.nr_tables <= 512 {
        let nr = st.nr_tables as usize;
        let mut ti: usize = 0;
        while ti < nr
            invariant
                0 <= ti <= nr,
            decreases nr - ti,
        {
            if let EfiFwRet::ConfigTable(eg, etbl) =
                efi_fw_op(EfiFwOp::ReadConfigTable { tables: st.tables, idx: ti })
            {
                if guid_eq(&eg, &g_acpi20) {
                    info.acpi20_pa = etbl;
                } else if guid_eq(&eg, &g_acpi10) {
                    info.acpi10_pa = etbl;
                } else if guid_eq(&eg, &g_dtb) {
                    info.dtb_pa = etbl;
                } else if guid_eq(&eg, &g_smbios3) {
                    info.smbios3_pa = etbl;
                } else if guid_eq(&eg, &g_smbios) {
                    info.smbios_pa = etbl;
                }
            }
            ti += 1;
        }
    }

    let mut vendor_buf = [0u8; 64];
    let vendor_len = utf16_to_ascii(st.fw_vendor, 128, &mut vendor_buf, 64);
    info.fw_vendor_utf8 = vendor_buf;
    info.fw_vendor_len = vendor_len as u32;

    // Extract LoadedImage command line into a local stack scratch buffer.
    let mut cmd_buf = [0u8; 4096];
    let mut cmd_len: usize = 0;
    if let EfiFwRet::LoadedImage(true, load_opts, load_opts_sz) = efi_fw_op(EfiFwOp::ReadLoadedImage {
        boottime: st.boottime,
        image_handle,
        loaded_image_guid: g_loaded_image,
    }) {
        if load_opts != 0 && load_opts_sz > 0 {
            let raw_len = utf16_to_ascii(load_opts, load_opts_sz, &mut cmd_buf, 4095);
            cmd_len = trim_cmdline_crlf_len(&cmd_buf, raw_len);
        }
    }

    // Load initrd from LINUX_EFI_INITRD_MEDIA_GUID LoadFile2 if firmware provides it.
    let (initrd_pa, initrd_size) = load_initrd_lf2(st.boottime, load_pa, kernel_size);
    info.initrd_pa = initrd_pa;
    info.initrd_size = initrd_size;

    // Allocate an isolated 4 KiB page for the MMU-off relocation trampoline.
    if trampoline_len > 4096 {
        return Err(EFI_LOAD_ERROR);
    }
    let trampoline_pa = match alloc_pages_safe(st.boottime, EFI_LOADER_CODE, 1, load_pa, kernel_size) {
        Some(v) => v,
        None => return Err(EFI_LOAD_ERROR),
    };
    let _ = efi_fw_op(EfiFwOp::ZeroPhys { dst_pa: trampoline_pa, len: 4096 });
    let _ = efi_fw_op(EfiFwOp::CopyPhys {
        dst_pa: trampoline_pa,
        src_pa: trampoline_src,
        len: trampoline_len as usize,
    });
    let _ = efi_fw_op(EfiFwOp::FlushDcache { start: trampoline_pa, size: 4096 });

    // Probe current UEFI memory map size before allocating EfiBootInfo buffer.
    let mut probe_size: u64 = 0;
    let mut desc_size: u64 = 48;
    if let EfiFwRet::MemMap(mm) = efi_fw_op(EfiFwOp::GetMemoryMap {
        boottime: st.boottime,
        buf_pa: 0,
        buf_cap: 0,
    }) {
        probe_size = mm.size;
        if mm.desc_size >= 48 && mm.desc_size <= 4096 {
            desc_size = mm.desc_size;
        }
    }
    let probe_clamped = if probe_size > 16 * 1024 * 1024 { 16 * 1024 * 1024usize } else { probe_size as usize };
    let dsz_clamped = if desc_size > 4096 { 4096usize } else if desc_size < 48 { 48usize } else { desc_size as usize };
    let mmap_cap = probe_clamped + dsz_clamped * 16 + 4096;
    let cmdline_off = align8(EFI_BOOT_INFO_MIN_SIZE);
    let cmdline_alloc = align8(cmd_len + 1);
    let mmap_off = cmdline_off + cmdline_alloc;
    let total_size = mmap_off + mmap_cap;
    let bi_pages = ((total_size + 4095) / 4096) as u64;
    let boot_info_pa = match alloc_pages_safe(st.boottime, EFI_LOADER_DATA, bi_pages, load_pa, kernel_size) {
        Some(v) => v,
        None => return Err(EFI_LOAD_ERROR),
    };

    let _ = efi_fw_op(EfiFwOp::ZeroPhys { dst_pa: boot_info_pa, len: total_size });
    if cmd_len > 0 {
        let _ = efi_fw_op(EfiFwOp::CopySliceToPhys {
            dst_pa: boot_info_pa.wrapping_add(cmdline_off as u64),
            src: &cmd_buf[..cmd_len],
        });
    }
    info.total_size = total_size as u32;
    info.cmdline_off = cmdline_off as u32;
    info.cmdline_len = cmd_len as u32;
    info.mmap_off = mmap_off as u32;

    let mmap_pa = boot_info_pa.wrapping_add(mmap_off as u64);
    let mut attempt: usize = 0;
    while attempt < 8
        invariant
            0 <= attempt <= 8,
            mmap_cap <= 16 * 1024 * 1024 + 4096 * 17,
        decreases 8 - attempt,
    {
        let mm = match efi_fw_op(EfiFwOp::GetMemoryMap {
            boottime: st.boottime,
            buf_pa: mmap_pa,
            buf_cap: mmap_cap as u64,
        }) {
            EfiFwRet::MemMap(v) => v,
            _ => return Err(EFI_LOAD_ERROR),
        };
        if mm.status != 0 {
            return Err(mm.status);
        }
        #[verifier::truncate]
        let mm_sz32 = mm.size as u32;
        #[verifier::truncate]
        let mm_dsz32 = mm.desc_size as u32;
        info.mmap_size = mm_sz32;
        info.mmap_desc_size = mm_dsz32;
        info.mmap_desc_version = mm.desc_ver;
        let mm_sz = if mm.size > (mmap_cap as u64) { mmap_cap } else { mm.size as usize };
        let mm_dsz = if mm.desc_size > 4096 { 4096usize } else { mm.desc_size as usize };
        if let EfiFwRet::RamBounds(Some((ram_base, usable_ram_end))) = efi_fw_op(EfiFwOp::ComputeRamBounds {
            mmap_pa,
            mmap_size: mm_sz,
            desc_size: mm_dsz,
        }) {
            info.ram_base = ram_base;
            info.usable_ram_end = usable_ram_end;
        }
        let _ = efi_fw_op(EfiFwOp::WriteBootInfo { dst_pa: boot_info_pa, info });
        let _ = efi_fw_op(EfiFwOp::FlushDcache { start: boot_info_pa, size: total_size as u64 });

        let est = fw_u64(EfiFwOp::ExitBootServices {
            boottime: st.boottime,
            image_handle,
            map_key: mm.map_key,
        });
        if est == 0 {
            let _ = efi_fw_op(EfiFwOp::FlushDcache { start: boot_info_pa, size: total_size as u64 });
            let _ = efi_fw_op(EfiFwOp::WriteLaunchPlan { plan_out, boot_info_pa, trampoline_pa });
            return Ok(());
        }
        attempt += 1;
    }
    Err(EFI_LOAD_ERROR)
}

#[cfg_attr(not(verus_keep_ghost), no_mangle)]
pub extern "C" fn efi_stub_main(
    image_handle: u64,
    system_table: u64,
    load_pa: u64,
    copy_size: u64,
    kernel_size: u64,
    trampoline_src: u64,
    trampoline_len: u64,
    plan_out: u64,
) -> u64 {
    match run_efi_stub(
        image_handle,
        system_table,
        load_pa,
        copy_size,
        kernel_size,
        trampoline_src,
        trampoline_len,
        plan_out,
    ) {
        Ok(()) => 0,
        Err(code) => code,
    }
}

#[derive(Clone, Copy)]
pub struct EfiRuntimeState {
    pub acpi20_pa: u64,
    pub acpi10_pa: u64,
    pub smbios3_pa: u64,
    pub smbios_pa: u64,
    pub runtime_services_pa: u64,
    pub fw_revision: u32,
    pub fw_vendor: [u8; 64],
    pub fw_vendor_len: usize,
    pub systab_pa: u64,
}

exec static EFI_CLASS: LockClass = LockClass::new("efi");
exec static EFI_STATE: SpinLock<Option<EfiRuntimeState>> = SpinLock::new(&EFI_CLASS, None);

/// Post-relocation kernel initialization from `EfiBootInfo` (heap-free: called before `memory::init`).
pub fn parse_handoff(boot_info_va: u64) -> Option<(EfiBootInfo, Option<&'static str>)> {
    if boot_info_va == 0 {
        return None;
    }
    let magic = fw_u64(EfiFwOp::ReadHandoffMagic(boot_info_va));
    if magic != EFI_BOOT_INFO_MAGIC {
        return None;
    }
    let info = match efi_fw_op(EfiFwOp::ReadHandoffBootInfo(boot_info_va)) {
        EfiFwRet::BootInfo(v) => v,
        _ => return None,
    };
    if !validate_boot_info(&info) {
        return None;
    }
    let cmdline = if cmdline_range_valid(&info) {
        match efi_fw_op(EfiFwOp::ReadHandoffCmdline {
            boot_info_va,
            off: info.cmdline_off as usize,
            len: info.cmdline_len as usize,
        }) {
            EfiFwRet::StaticStr(s) => s,
            _ => None,
        }
    } else {
        None
    };
    let len = clamp_fw_vendor_len(info.fw_vendor_len);
    *EFI_STATE.lock_irqsave() = Some(EfiRuntimeState {
        acpi20_pa: info.acpi20_pa,
        acpi10_pa: info.acpi10_pa,
        smbios3_pa: info.smbios3_pa,
        smbios_pa: info.smbios_pa,
        runtime_services_pa: info.runtime_services_pa,
        fw_revision: info.fw_revision,
        fw_vendor: info.fw_vendor_utf8,
        fw_vendor_len: len,
        systab_pa: info.systab_pa,
    });
    Some((info, cmdline))
}

pub fn runtime_state() -> Option<EfiRuntimeState> {
    *EFI_STATE.lock_irqsave()
}

fn efi_vendor_line(vendor: &str) -> String {
    let mut s = String::new();
    s.push_str(vendor);
    s.push('\n');
    s
}

fn efi_hex_line(v: u64) -> String {
    let mut s = String::new();
    s.push_str("0x");
    push_hex_u64(&mut s, v);
    s.push('\n');
    s
}

fn efi_systab_text(a20: u64, a10: u64, s3: u64, s1: u64) -> String {
    let mut out = String::new();
    if a20 != 0 {
        out.push_str("ACPI20=0x");
        push_hex_u64(&mut out, a20);
        out.push('\n');
    }
    if a10 != 0 {
        out.push_str("ACPI=0x");
        push_hex_u64(&mut out, a10);
        out.push('\n');
    }
    if s3 != 0 {
        out.push_str("SMBIOS3=0x");
        push_hex_u64(&mut out, s3);
        out.push('\n');
    }
    if s1 != 0 {
        out.push_str("SMBIOS=0x");
        push_hex_u64(&mut out, s1);
        out.push('\n');
    }
    out
}

pub fn populate_sysfs(sys: &SynthFs) {
    let st = match runtime_state() {
        Some(v) => v,
        None => return,
    };
    sys.dir("firmware/efi");
    sys.dir("firmware/efi/efivars");
    sys.dir("firmware/efi/runtime-map");
    sys.text("firmware/efi/fw_platform_size", || String::from("64\n"));
    let vlen = if st.fw_vendor_len <= 64 { st.fw_vendor_len } else { 64 };
    let vendor = match bytes_slice_to_utf8_string(&st.fw_vendor[..vlen]) {
        Ok(s) => s,
        Err(_) => String::from("EDK II"),
    };
    sys.text("firmware/efi/fw_vendor", move || efi_vendor_line(vendor.as_str()));
    let rt = st.runtime_services_pa;
    sys.text("firmware/efi/runtime", move || efi_hex_line(rt));
    let (a20, a10, s3, s1) = (st.acpi20_pa, st.acpi10_pa, st.smbios3_pa, st.smbios_pa);
    sys.text("firmware/efi/systab", move || efi_systab_text(a20, a10, s3, s1));
}

} // verus!

const _: () = assert!(core::mem::size_of::<EfiMemoryDesc>() == EFI_MEM_DESC_MIN_SIZE);
const _: () = assert!(core::mem::size_of::<EfiBootInfo>() == EFI_BOOT_INFO_MIN_SIZE);

#[repr(C)]
#[derive(Clone, Copy)]
struct EfiSystemTable {
    hdr: EfiTableHdr,
    fw_vendor: u64,
    fw_revision: u32,
    _pad1: u32,
    con_in_handle: u64,
    con_in: u64,
    con_out_handle: u64,
    con_out: u64,
    stderr_handle: u64,
    stderr: u64,
    runtime: u64,
    boottime: u64,
    nr_tables: u64,
    tables: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct EfiConfigTable {
    guid: EfiGuid,
    table: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct EfiBootServices {
    hdr: EfiTableHdr,
    raise_tpl: u64,
    restore_tpl: u64,
    allocate_pages: extern "C" fn(i32, i32, u64, *mut u64) -> u64,
    free_pages: extern "C" fn(u64, u64) -> u64,
    get_memory_map: extern "C" fn(*mut u64, *mut u8, *mut u64, *mut u64, *mut u32) -> u64,
    allocate_pool: u64,
    free_pool: u64,
    create_event: u64,
    set_timer: u64,
    wait_for_event: u64,
    signal_event: u64,
    close_event: u64,
    check_event: u64,
    install_protocol_interface: u64,
    reinstall_protocol_interface: u64,
    uninstall_protocol_interface: u64,
    handle_protocol: extern "C" fn(u64, *const EfiGuid, *mut *mut c_void) -> u64,
    _reserved: u64,
    register_protocol_notify: u64,
    locate_handle: u64,
    locate_device_path: extern "C" fn(*const EfiGuid, *mut *const c_void, *mut u64) -> u64,
    install_configuration_table: u64,
    load_image: u64,
    start_image: u64,
    exit: u64,
    unload_image: u64,
    exit_boot_services: extern "C" fn(u64, u64) -> u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct EfiLoadedImage {
    revision: u32,
    parent_handle: u64,
    system_table: u64,
    device_handle: u64,
    file_path: u64,
    reserved: u64,
    load_options_size: u32,
    load_options: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct EfiLoadFile2 {
    load_file: extern "C" fn(*mut EfiLoadFile2, *const c_void, u8, *mut u64, *mut c_void) -> u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
struct InitrdDevPath {
    dev_type: u8,
    sub_type: u8,
    length: u16,
    vendor_guid: EfiGuid,
    end_type: u8,
    end_sub_type: u8,
    end_length: u16,
}
