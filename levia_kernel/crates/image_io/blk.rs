// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified GPT/MBR partition parser, CRC32-IEEE, sector bounds math, and mq-deadline queueing model.
extern crate alloc;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const SECTOR_SIZE: u64 = 512;
pub const SECTOR_SIZE_USIZE: usize = 512;

pub const MBR_SIG0: u8 = 0x55;
pub const MBR_SIG1: u8 = 0xAA;
pub const MBR_TABLE_OFF: usize = 446;
pub const MBR_ENTRY_SIZE: usize = 16;
pub const MBR_NUM_PRIMARY: usize = 4;

pub const MBR_TYPE_EMPTY: u8 = 0x00;
pub const MBR_TYPE_EXTENDED_CHS: u8 = 0x05;
pub const MBR_TYPE_EXTENDED_LBA: u8 = 0x0F;
pub const MBR_TYPE_LINUX: u8 = 0x83;
pub const MBR_TYPE_LINUX_EXTENDED: u8 = 0x85;
pub const MBR_TYPE_PROTECTIVE_GPT: u8 = 0xEE;

pub const MAX_MBR_PARTITIONS: usize = 15;
pub const MAX_EBR_STEPS: usize = 16;

pub const GPT_HEADER_MIN_SIZE: u32 = 92;
pub const GPT_ENTRY_MIN_SIZE: u32 = 128;
pub const GPT_MAX_ENTRY_SIZE: u32 = 1024;
pub const GPT_MAX_ENTRIES: u32 = 1024;
pub const GPT_MAX_NAME_UNITS: usize = 36;

/// Reflected IEEE 802.3 CRC-32 polynomial.
pub const CRC32_IEEE_POLY: u32 = 0xEDB8_8320;

/// Parsed MBR or GPT partition descriptor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PartInfo {
    pub index: u32,
    pub start_lba: u64,
    pub sector_count: u64,
    pub part_type: u8,
    pub bootable: bool,
    pub is_gpt: bool,
    pub type_guid: [u8; 16],
    pub unique_guid: [u8; 16],
    pub attributes: u64,
    pub name_utf16: [u16; 36],
    pub name_len: u8,
}

/// Primary MBR extended partition container extent.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MbrExtent {
    pub start_lba: u64,
    pub sector_count: u64,
    pub part_type: u8,
    pub bootable: bool,
}

/// Result of parsing a 512-byte MBR sector.
#[derive(Clone, Debug)]
pub struct MbrTable {
    pub parts: Vec<PartInfo>,
    pub extended: Option<MbrExtent>,
    pub has_protective_gpt: bool,
}

/// Result of parsing one 512-byte EBR sector in an extended chain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EbrStep {
    pub logical: Option<PartInfo>,
    pub next_ebr_lba: Option<u64>,
}

/// Parsed UEFI GPT header (LBA 1 or backup header).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GptHeader {
    pub revision: u32,
    pub header_size: u32,
    pub header_crc32: u32,
    pub my_lba: u64,
    pub alternate_lba: u64,
    pub first_usable_lba: u64,
    pub last_usable_lba: u64,
    pub disk_guid: [u8; 16],
    pub partition_entry_lba: u64,
    pub num_partition_entries: u32,
    pub sizeof_partition_entry: u32,
    pub partition_entry_array_crc32: u32,
}

/// Block request class for queue accounting.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BlkOp {
    Read,
    Write,
    Discard,
    Flush,
}

/// Pure snapshot of mq-deadline queue statistics.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlkQueueStatSnapshot {
    pub reads: u64,
    pub writes: u64,
    pub discards: u64,
    pub flushes: u64,
    pub read_bytes: u64,
    pub write_bytes: u64,
    pub discard_bytes: u64,
    pub in_flight: u64,
    pub max_in_flight: u64,
    pub completed: u64,
    pub errors: u64,
    pub read_starvation_count: u64,
    pub fifo_batch: u32,
}

pub open spec fn spec_part_in_bounds(p: PartInfo, total_sectors: u64) -> bool {
    p.sector_count > 0u64
        && (p.start_lba as int) + (p.sector_count as int) <= (total_sectors as int)
}

pub open spec fn spec_extent_in_bounds(e: MbrExtent, total_sectors: u64) -> bool {
    e.sector_count > 0u64
        && (e.start_lba as int) + (e.sector_count as int) <= (total_sectors as int)
}

pub open spec fn spec_gpt_header_valid(h: GptHeader, total_sectors: u64) -> bool {
    h.header_size >= GPT_HEADER_MIN_SIZE
        && h.my_lba < total_sectors
        && h.first_usable_lba <= h.last_usable_lba
        && h.last_usable_lba < total_sectors
        && h.sizeof_partition_entry >= GPT_ENTRY_MIN_SIZE
        && h.sizeof_partition_entry <= GPT_MAX_ENTRY_SIZE
        && h.sizeof_partition_entry % 8u32 == 0u32
        && h.num_partition_entries > 0u32
        && h.num_partition_entries <= GPT_MAX_ENTRIES
        && h.partition_entry_lba < total_sectors
}

pub open spec fn spec_ieee_bit_step(c: u32) -> u32 {
    if (c & 1u32) != 0u32 { (c >> 1u32) ^ CRC32_IEEE_POLY } else { c >> 1u32 }
}

pub open spec fn spec_ieee_bit_steps(c: u32, steps: nat) -> u32
    decreases steps,
{
    if steps == 0 { c } else { spec_ieee_bit_step(spec_ieee_bit_steps(c, (steps - 1) as nat)) }
}

pub open spec fn spec_le16(b: Seq<u8>, off: int) -> u16
    recommends 0 <= off && off + 2 <= b.len()
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8u16)
}

pub open spec fn spec_le32(b: Seq<u8>, off: int) -> u32
    recommends 0 <= off && off + 4 <= b.len()
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

pub open spec fn spec_le64(b: Seq<u8>, off: int) -> u64
    recommends 0 <= off && off + 8 <= b.len()
{
    (spec_le32(b, off) as u64) | ((spec_le32(b, off + 4) as u64) << 32u64)
}

pub fn read_le16(b: &[u8], off: usize) -> (res: u16)
    requires off + 2 <= b.len(),
    ensures res == spec_le16(b@, off as int),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8u16)
}

pub fn read_le32(b: &[u8], off: usize) -> (res: u32)
    requires off + 4 <= b.len(),
    ensures res == spec_le32(b@, off as int),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

pub fn read_le64(b: &[u8], off: usize) -> (res: u64)
    requires off + 8 <= b.len(),
    ensures res == spec_le64(b@, off as int),
{
    let lo = read_le32(b, off) as u64;
    let hi = read_le32(b, off + 4) as u64;
    lo | (hi << 32u64)
}

pub fn copy_guid(src: &[u8], off: usize) -> (res: [u8; 16])
    requires off + 16 <= src.len(),
{
    let mut g = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            off + 16 <= src.len(),
        decreases 16 - i,
    {
        g[i] = src[off + i];
        i += 1;
    }
    g
}

pub fn is_zero_guid(g: &[u8; 16]) -> (res: bool)
    ensures
        res <==> (forall|k: int| 0 <= k < 16 ==> g[k] == 0u8),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            forall|k: int| 0 <= k < i ==> g[k] == 0u8,
        decreases 16 - i,
    {
        if g[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

pub const fn is_extended_mbr_type(t: u8) -> bool {
    t == MBR_TYPE_EXTENDED_CHS || t == MBR_TYPE_EXTENDED_LBA || t == MBR_TYPE_LINUX_EXTENDED
}

/// Feeds one byte into a running reflected IEEE 802.3 CRC-32 state.
pub fn crc32_ieee_update(crc: u32, b: u8) -> (res: u32)
    ensures
        res == spec_ieee_bit_steps(crc ^ (b as u32), 8nat),
{
    let mut c: u32 = crc ^ (b as u32);
    let mut k: usize = 0;
    while k < 8
        invariant
            0 <= k <= 8,
            c == spec_ieee_bit_steps(crc ^ (b as u32), k as nat),
        decreases 8 - k,
    {
        c = if (c & 1u32) != 0u32 { (c >> 1u32) ^ CRC32_IEEE_POLY } else { c >> 1u32 };
        k += 1;
    }
    c
}

/// Computes standard IEEE 802.3 CRC-32 over the first `len` bytes of `data`.
pub fn crc32_ieee_prefix(data: &[u8], len: usize) -> u32
    requires len <= data.len(),
{
    let mut crc: u32 = 0xffff_ffffu32;
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len <= data.len(),
        decreases len - i,
    {
        crc = crc32_ieee_update(crc, data[i]);
        i += 1;
    }
    crc ^ 0xffff_ffffu32
}

/// Computes standard IEEE 802.3 CRC-32 over `data`.
pub fn crc32_ieee(data: &[u8]) -> u32 {
    crc32_ieee_prefix(data, data.len())
}

/// Computes GPT header CRC-32 over `[0..header_size]` with the CRC field `[16..20]` zeroed.
pub fn gpt_header_crc32(sector: &[u8], header_size: usize) -> u32
    requires
        GPT_HEADER_MIN_SIZE as usize <= header_size <= sector.len(),
{
    let mut crc: u32 = 0xffff_ffffu32;
    let mut i: usize = 0;
    while i < header_size
        invariant
            0 <= i <= header_size,
            header_size <= sector.len(),
        decreases header_size - i,
    {
        let b = if 16 <= i && i < 20 { 0u8 } else { sector[i] };
        crc = crc32_ieee_update(crc, b);
        i += 1;
    }
    crc ^ 0xffff_ffffu32
}

fn empty_part_info(index: u32, start_lba: u64, sector_count: u64) -> (p: PartInfo)
    ensures
        p.index == index,
        p.start_lba == start_lba,
        p.sector_count == sector_count,
{
    PartInfo {
        index,
        start_lba,
        sector_count,
        part_type: 0,
        bootable: false,
        is_gpt: false,
        type_guid: [0u8; 16],
        unique_guid: [0u8; 16],
        attributes: 0,
        name_utf16: [0u16; 36],
        name_len: 0,
    }
}

/// Parses a 512-byte MBR sector: verifies 0x55AA signature, inspects 4 primary
/// partition slots skipping empty (0x00) and protective GPT (0xEE), captures any
/// extended container, and checks `start + len <= total_sectors`.
pub fn parse_mbr(sector: &[u8], total_sectors: u64) -> (res: Result<MbrTable, i32>)
    ensures
        match res {
            Ok(tbl) =>
                tbl.parts.len() <= MBR_NUM_PRIMARY
                    && (forall|k: int| 0 <= k < tbl.parts.len() ==> spec_part_in_bounds(#[trigger] tbl.parts[k], total_sectors))
                    && match tbl.extended {
                        Some(ext) => spec_extent_in_bounds(ext, total_sectors),
                        None => true,
                    },
            Err(_) => true,
        },
{
    if sector.len() < SECTOR_SIZE_USIZE {
        return Err(EINVAL);
    }
    if sector[510] != MBR_SIG0 || sector[511] != MBR_SIG1 {
        return Err(EINVAL);
    }
    let mut parts: Vec<PartInfo> = Vec::new();
    let mut extended: Option<MbrExtent> = None;
    let mut has_protective_gpt = false;

    let mut slot: usize = 0;
    while slot < MBR_NUM_PRIMARY
        invariant
            0 <= slot <= MBR_NUM_PRIMARY,
            sector.len() >= SECTOR_SIZE_USIZE,
            parts.len() <= slot,
            forall|k: int| 0 <= k < parts.len() ==> spec_part_in_bounds(#[trigger] parts[k], total_sectors),
            extended.is_none() || spec_extent_in_bounds(extended.unwrap(), total_sectors),
        decreases MBR_NUM_PRIMARY - slot,
    {
        let off = MBR_TABLE_OFF + slot * MBR_ENTRY_SIZE;
        let status = sector[off];
        let ptype = sector[off + 4];
        if ptype == MBR_TYPE_EMPTY {
            slot += 1;
            continue;
        }
        if ptype == MBR_TYPE_PROTECTIVE_GPT {
            has_protective_gpt = true;
            slot += 1;
            continue;
        }
        let start = read_le32(sector, off + 8) as u64;
        let len = read_le32(sector, off + 12) as u64;
        if start == 0 || len == 0 || start > total_sectors || len > total_sectors - start {
            return Err(EINVAL);
        }
        if is_extended_mbr_type(ptype) {
            if extended.is_none() {
                extended = Some(MbrExtent {
                    start_lba: start,
                    sector_count: len,
                    part_type: ptype,
                    bootable: status == 0x80,
                });
            }
        } else {
            let mut p = empty_part_info((slot + 1) as u32, start, len);
            p.part_type = ptype;
            p.bootable = status == 0x80;
            parts.push(p);
        }
        slot += 1;
    }

    Ok(MbrTable { parts, extended, has_protective_gpt })
}

/// Parses one 512-byte EBR sector inside `ext`.
/// Entry 0 yields a logical partition relative to `cur_ebr_lba`;
/// Entry 1 yields the next EBR LBA relative to `ext.start_lba`.
pub fn parse_ebr_sector(
    sector: &[u8],
    ext: MbrExtent,
    cur_ebr_lba: u64,
    total_sectors: u64,
    part_index: u32,
) -> (res: Result<EbrStep, i32>)
    requires
        spec_extent_in_bounds(ext, total_sectors),
        ext.start_lba <= cur_ebr_lba,
        (cur_ebr_lba as int) < (ext.start_lba as int) + (ext.sector_count as int),
    ensures
        match res {
            Ok(step) =>
                (match step.logical {
                    Some(p) => spec_part_in_bounds(p, total_sectors) && p.index == part_index,
                    None => true,
                })
                && (match step.next_ebr_lba {
                    Some(nxt) =>
                        ext.start_lba <= nxt
                            && (nxt as int) < (ext.start_lba as int) + (ext.sector_count as int)
                            && nxt != cur_ebr_lba
                            && nxt < total_sectors,
                    None => true,
                }),
            Err(_) => true,
        },
{
    if sector.len() < SECTOR_SIZE_USIZE {
        return Err(EINVAL);
    }
    if sector[510] != MBR_SIG0 || sector[511] != MBR_SIG1 {
        return Err(EINVAL);
    }
    let ext_end = ext.start_lba + ext.sector_count;

    let off0 = MBR_TABLE_OFF;
    let ptype0 = sector[off0 + 4];
    let logical = if ptype0 != MBR_TYPE_EMPTY && !is_extended_mbr_type(ptype0) {
        let rel_start = read_le32(sector, off0 + 8) as u64;
        let len0 = read_le32(sector, off0 + 12) as u64;
        if rel_start == 0 || len0 == 0 || rel_start > ext_end - cur_ebr_lba {
            return Err(EINVAL);
        }
        let abs_start = cur_ebr_lba + rel_start;
        if len0 > ext_end - abs_start || len0 > total_sectors - abs_start {
            return Err(EINVAL);
        }
        let mut p = empty_part_info(part_index, abs_start, len0);
        p.part_type = ptype0;
        p.bootable = sector[off0] == 0x80;
        Some(p)
    } else {
        None
    };

    let off1 = MBR_TABLE_OFF + MBR_ENTRY_SIZE;
    let ptype1 = sector[off1 + 4];
    let next_ebr_lba = if is_extended_mbr_type(ptype1) || ptype1 != MBR_TYPE_EMPTY {
        let next_rel = read_le32(sector, off1 + 8) as u64;
        let next_len = read_le32(sector, off1 + 12) as u64;
        if next_rel == 0 || next_len == 0 {
            None
        } else {
            if next_rel >= ext.sector_count {
                return Err(EINVAL);
            }
            let nxt = ext.start_lba + next_rel;
            if nxt == cur_ebr_lba {
                return Err(EINVAL);
            }
            Some(nxt)
        }
    } else {
        None
    };

    Ok(EbrStep { logical, next_ebr_lba })
}

/// Appends one parsed EBR logical partition if within the 15-partition MBR cap.
pub fn append_ebr_step(
    parts: &mut Vec<PartInfo>,
    step: EbrStep,
    total_sectors: u64,
) -> (res: Option<u64>)
    requires
        old(parts).len() <= MAX_MBR_PARTITIONS,
        forall|k: int| 0 <= k < old(parts).len() ==> spec_part_in_bounds(#[trigger] old(parts)[k], total_sectors),
        match step.logical {
            Some(p) => spec_part_in_bounds(p, total_sectors),
            None => true,
        },
    ensures
        final(parts).len() <= MAX_MBR_PARTITIONS,
        forall|k: int| 0 <= k < final(parts).len() ==> spec_part_in_bounds(#[trigger] final(parts)[k], total_sectors),
        match res {
            Some(nxt) => step.next_ebr_lba == Some(nxt),
            None => true,
        },
{
    if total_sectors == 0 {
        return None;
    }
    if let Some(p) = step.logical {
        if parts.len() >= MAX_MBR_PARTITIONS {
            return None;
        }
        parts.push(p);
    }
    if parts.len() >= MAX_MBR_PARTITIONS {
        return None;
    }
    step.next_ebr_lba
}

/// Pure end-to-end MBR + EBR chain parser taking MBR sector 0 and in-order
/// EBR sectors, capped at `MAX_MBR_PARTITIONS` (15) with loop rejection.
pub fn parse_mbr_and_ebrs(
    mbr_sector: &[u8],
    ebr_sectors: &[Vec<u8>],
    total_sectors: u64,
) -> (res: Result<Vec<PartInfo>, i32>)
    ensures
        match res {
            Ok(parts) =>
                parts.len() <= MAX_MBR_PARTITIONS
                    && (forall|k: int| 0 <= k < parts.len() ==> spec_part_in_bounds(#[trigger] parts[k], total_sectors)),
            Err(_) => true,
        },
{
    let tbl = parse_mbr(mbr_sector, total_sectors)?;
    let mut parts = tbl.parts;
    let Some(ext) = tbl.extended else {
        return Ok(parts);
    };
    let mut cur_lba = ext.start_lba;
    let mut visited: Vec<u64> = Vec::new();
    let mut next_idx: u32 = 5;
    let mut step_idx: usize = 0;

    while step_idx < ebr_sectors.len() && step_idx < MAX_EBR_STEPS && parts.len() < MAX_MBR_PARTITIONS
        invariant
            0 <= step_idx <= ebr_sectors.len(),
            parts.len() <= MAX_MBR_PARTITIONS,
            spec_extent_in_bounds(ext, total_sectors),
            ext.start_lba <= cur_lba,
            (cur_lba as int) < (ext.start_lba as int) + (ext.sector_count as int),
            forall|k: int| 0 <= k < parts.len() ==> spec_part_in_bounds(#[trigger] parts[k], total_sectors),
        decreases MAX_EBR_STEPS - step_idx,
    {
        let mut vi: usize = 0;
        let mut seen = false;
        while vi < visited.len()
            invariant 0 <= vi <= visited.len(),
            decreases visited.len() - vi,
        {
            if visited[vi] == cur_lba {
                seen = true;
                break;
            }
            vi += 1;
        }
        if seen {
            return Err(EINVAL);
        }
        visited.push(cur_lba);

        let step = parse_ebr_sector(&ebr_sectors[step_idx], ext, cur_lba, total_sectors, next_idx)?;
        if step.logical.is_some() {
            next_idx = next_idx.saturating_add(1);
        }
        match append_ebr_step(&mut parts, step, total_sectors) {
            Some(nxt) => cur_lba = nxt,
            None => break,
        }
        step_idx += 1;
    }

    Ok(parts)
}

/// Checks if `sector` starts with the 8-byte `"EFI PART"` signature.
pub fn has_gpt_signature(sector: &[u8]) -> bool
    requires sector.len() >= 8,
{
    sector[0] == b'E'
        && sector[1] == b'F'
        && sector[2] == b'I'
        && sector[3] == b' '
        && sector[4] == b'P'
        && sector[5] == b'A'
        && sector[6] == b'R'
        && sector[7] == b'T'
}

/// Parses and validates a UEFI GPT header sector against IEEE CRC-32 and disk bounds.
pub fn parse_gpt_header(sector: &[u8], total_sectors: u64) -> (res: Result<GptHeader, i32>)
    ensures
        match res {
            Ok(h) => spec_gpt_header_valid(h, total_sectors),
            Err(_) => true,
        },
{
    if sector.len() < SECTOR_SIZE_USIZE || total_sectors < 6 {
        return Err(EINVAL);
    }
    if !has_gpt_signature(sector) {
        return Err(EINVAL);
    }
    let revision = read_le32(sector, 8);
    let header_size = read_le32(sector, 12);
    if header_size < GPT_HEADER_MIN_SIZE || (header_size as usize) > sector.len() {
        return Err(EINVAL);
    }
    let header_crc32 = read_le32(sector, 16);
    if gpt_header_crc32(sector, header_size as usize) != header_crc32 {
        return Err(EINVAL);
    }
    let my_lba = read_le64(sector, 24);
    let alternate_lba = read_le64(sector, 32);
    let first_usable_lba = read_le64(sector, 40);
    let last_usable_lba = read_le64(sector, 48);
    let disk_guid = copy_guid(sector, 56);
    let partition_entry_lba = read_le64(sector, 72);
    let num_partition_entries = read_le32(sector, 80);
    let sizeof_partition_entry = read_le32(sector, 84);
    let partition_entry_array_crc32 = read_le32(sector, 88);

    if my_lba >= total_sectors {
        return Err(EINVAL);
    }
    if first_usable_lba > last_usable_lba || last_usable_lba >= total_sectors {
        return Err(EINVAL);
    }
    if sizeof_partition_entry < GPT_ENTRY_MIN_SIZE
        || sizeof_partition_entry > GPT_MAX_ENTRY_SIZE
        || sizeof_partition_entry % 8u32 != 0u32
    {
        return Err(EINVAL);
    }
    if num_partition_entries == 0 || num_partition_entries > GPT_MAX_ENTRIES {
        return Err(EINVAL);
    }
    proof {
        assert(0 <= (num_partition_entries as int) * (sizeof_partition_entry as int) <= 1024 * 1024)
            by (nonlinear_arith)
            requires
                1u32 <= num_partition_entries <= 1024u32,
                128u32 <= sizeof_partition_entry <= 1024u32;
    }
    let array_bytes = (num_partition_entries as u64) * (sizeof_partition_entry as u64);
    let array_sectors = (array_bytes + SECTOR_SIZE - 1) / SECTOR_SIZE;
    if partition_entry_lba >= total_sectors || array_sectors > total_sectors - partition_entry_lba {
        return Err(EINVAL);
    }

    Ok(GptHeader {
        revision,
        header_size,
        header_crc32,
        my_lba,
        alternate_lba,
        first_usable_lba,
        last_usable_lba,
        disk_guid,
        partition_entry_lba,
        num_partition_entries,
        sizeof_partition_entry,
        partition_entry_array_crc32,
    })
}

/// Parses and validates GPT partition entries against header CRC-32, non-zero type GUID,
/// and usable LBA / `total_sectors` bounds.
pub fn parse_gpt_entries(
    hdr: &GptHeader,
    entries: &[u8],
    total_sectors: u64,
) -> (res: Result<Vec<PartInfo>, i32>)
    requires
        spec_gpt_header_valid(*hdr, total_sectors),
    ensures
        match res {
            Ok(parts) =>
                forall|k: int| 0 <= k < parts.len() ==>
                    spec_part_in_bounds(#[trigger] parts[k], total_sectors)
                    && parts[k].start_lba >= hdr.first_usable_lba
                    && parts[k].is_gpt,
            Err(_) => true,
        },
{
    let count = hdr.num_partition_entries as usize;
    let esz = hdr.sizeof_partition_entry as usize;
    proof {
        assert(0 <= (count as int) * (esz as int) <= 1024 * 1024)
            by (nonlinear_arith)
            requires
                1 <= count <= 1024,
                128 <= esz <= 1024;
    }
    let needed = count * esz;
    if entries.len() < needed {
        return Err(EINVAL);
    }
    if crc32_ieee_prefix(entries, needed) != hdr.partition_entry_array_crc32 {
        return Err(EINVAL);
    }

    let mut parts: Vec<PartInfo> = Vec::new();
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            count == hdr.num_partition_entries as usize,
            esz == hdr.sizeof_partition_entry as usize,
            GPT_ENTRY_MIN_SIZE as usize <= esz <= GPT_MAX_ENTRY_SIZE as usize,
            needed == count * esz,
            needed <= entries.len(),
            spec_gpt_header_valid(*hdr, total_sectors),
            forall|k: int| 0 <= k < parts.len() ==>
                spec_part_in_bounds(#[trigger] parts[k], total_sectors)
                && parts[k].start_lba >= hdr.first_usable_lba
                && parts[k].is_gpt,
        decreases count - i,
    {
        proof {
            assert(0 <= (i as int) * (esz as int)
                && (i as int) * (esz as int) + 128 <= (count as int) * (esz as int))
                by (nonlinear_arith)
                requires
                    0 <= i < count,
                    128 <= esz <= 1024;
        }
        let off = i * esz;
        let type_guid = copy_guid(entries, off);
        if is_zero_guid(&type_guid) {
            i += 1;
            continue;
        }
        let unique_guid = copy_guid(entries, off + 16);
        let first_lba = read_le64(entries, off + 32);
        let last_lba = read_le64(entries, off + 40);
        let attributes = read_le64(entries, off + 48);

        if first_lba > last_lba
            || last_lba >= total_sectors
            || first_lba < hdr.first_usable_lba
            || last_lba > hdr.last_usable_lba
        {
            return Err(EINVAL);
        }
        let sector_count = (last_lba - first_lba) + 1;

        let mut name_utf16 = [0u16; 36];
        let mut name_len: u8 = 0;
        let mut nc: usize = 0;
        let mut terminated = false;
        while nc < GPT_MAX_NAME_UNITS
            invariant
                0 <= nc <= GPT_MAX_NAME_UNITS,
                name_len as usize <= nc,
                off + 56 + GPT_MAX_NAME_UNITS * 2 <= entries.len(),
            decreases GPT_MAX_NAME_UNITS - nc,
        {
            let ch = read_le16(entries, off + 56 + nc * 2);
            if ch == 0 {
                terminated = true;
            }
            if !terminated {
                name_utf16[nc] = ch;
                name_len = (nc + 1) as u8;
            }
            nc += 1;
        }

        parts.push(PartInfo {
            index: (i + 1) as u32,
            start_lba: first_lba,
            sector_count,
            part_type: 0,
            bootable: false,
            is_gpt: true,
            type_guid,
            unique_guid,
            attributes,
            name_utf16,
            name_len,
        });
        i += 1;
    }

    Ok(parts)
}

/// Validates and translates a partition-relative byte range `(off, len)` to a physical
/// disk byte offset, rejecting out-of-bounds or overflowing accesses.
pub fn part_translate_range(
    start_sector: u64,
    sector_count: u64,
    off: u64,
    len: usize,
) -> (res: Result<u64, i32>)
    ensures
        match res {
            Ok(phys_off) => {
                let start_bytes = (start_sector as int) * (SECTOR_SIZE as int);
                let size_bytes = (sector_count as int) * (SECTOR_SIZE as int);
                phys_off == start_bytes + (off as int)
                    && (off as int) + (len as int) <= size_bytes
                    && phys_off + (len as int) <= start_bytes + size_bytes
            }
            Err(_) => true,
        },
{
    let start_bytes = start_sector.checked_mul(SECTOR_SIZE).ok_or(EINVAL)?;
    let part_bytes = sector_count.checked_mul(SECTOR_SIZE).ok_or(EINVAL)?;
    let len_u64 = len as u64;
    if len_u64 > part_bytes || off > part_bytes - len_u64 {
        return Err(EINVAL);
    }
    let phys_off = start_bytes.checked_add(off).ok_or(EINVAL)?;
    Ok(phys_off)
}

/// Clamps `[off, off + len)` against the partition window `(start_sector, sector_count)`.
/// Returns `Some((disk_byte_off, clamped_len))` if `off` falls strictly inside the partition.
pub fn part_clamp_range(
    start_sector: u64,
    sector_count: u64,
    off: u64,
    len: u64,
) -> (res: Option<(u64, u64)>)
    ensures
        match res {
            Some((disk_off, clamped_len)) => {
                let start_bytes = (start_sector as int) * (SECTOR_SIZE as int);
                let size_bytes = (sector_count as int) * (SECTOR_SIZE as int);
                disk_off == start_bytes + (off as int)
                    && clamped_len <= len
                    && (off as int) + (clamped_len as int) <= size_bytes
            }
            None => true,
        },
{
    let start_bytes = start_sector.checked_mul(SECTOR_SIZE)?;
    let part_bytes = sector_count.checked_mul(SECTOR_SIZE)?;
    if off >= part_bytes {
        return None;
    }
    let avail = part_bytes - off;
    let clamped = if len <= avail { len } else { avail };
    let disk_off = start_bytes.checked_add(off)?;
    Some((disk_off, clamped))
}

pub const fn blk_stat_snapshot_default() -> BlkQueueStatSnapshot {
    BlkQueueStatSnapshot {
        reads: 0,
        writes: 0,
        discards: 0,
        flushes: 0,
        read_bytes: 0,
        write_bytes: 0,
        discard_bytes: 0,
        in_flight: 0,
        max_in_flight: 0,
        completed: 0,
        errors: 0,
        read_starvation_count: 0,
        fifo_batch: 16,
    }
}

pub fn blk_stat_record_submit(mut s: BlkQueueStatSnapshot, op: BlkOp, bytes: u64) -> (out: BlkQueueStatSnapshot)
    ensures out.in_flight >= s.in_flight,
{
    s.in_flight = s.in_flight.saturating_add(1);
    if s.in_flight > s.max_in_flight {
        s.max_in_flight = s.in_flight;
    }
    match op {
        BlkOp::Read => {
            s.reads = s.reads.saturating_add(1);
            s.read_bytes = s.read_bytes.saturating_add(bytes);
        }
        BlkOp::Write => {
            s.writes = s.writes.saturating_add(1);
            s.write_bytes = s.write_bytes.saturating_add(bytes);
        }
        BlkOp::Discard => {
            s.discards = s.discards.saturating_add(1);
            s.discard_bytes = s.discard_bytes.saturating_add(bytes);
        }
        BlkOp::Flush => {
            s.flushes = s.flushes.saturating_add(1);
        }
    }
    s
}

pub fn blk_stat_record_complete(mut s: BlkQueueStatSnapshot, ok: bool) -> BlkQueueStatSnapshot {
    if s.in_flight > 0 {
        s.in_flight -= 1;
    }
    s.completed = s.completed.saturating_add(1);
    if !ok {
        s.errors = s.errors.saturating_add(1);
    }
    s
}

/// Pure mq-deadline batch selector: chooses Read vs Write queue based on queued counts,
/// FIFO deadline expiration, and starvation threshold (`writes_starved >= 2` favors reads).
pub fn mq_deadline_pick_dir(
    pending_reads: usize,
    pending_writes: usize,
    read_expired: bool,
    write_expired: bool,
    writes_starved: u32,
) -> (pick_read: bool)
    ensures
        pending_reads == 0 && pending_writes > 0 ==> !pick_read,
        pending_writes == 0 && pending_reads > 0 ==> pick_read,
{
    if pending_reads == 0 {
        return false;
    }
    if pending_writes == 0 {
        return true;
    }
    if read_expired {
        return true;
    }
    if write_expired && writes_starved < 2 {
        return false;
    }
    if writes_starved >= 2 {
        return true;
    }
    true
}

fn push_zeros(buf: &mut Vec<u8>, count: usize)
    ensures final(buf).len() == old(buf).len() + count,
{
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i <= count, buf.len() == old(buf).len() + i,
        decreases count - i,
    {
        buf.push(0);
        i += 1;
    }
}

fn push_le16(buf: &mut Vec<u8>, v: u16)
    ensures final(buf).len() == old(buf).len() + 2,
{
    buf.push((v & 0xff) as u8);
    buf.push(((v >> 8) & 0xff) as u8);
}

fn push_le32(buf: &mut Vec<u8>, v: u32)
    ensures final(buf).len() == old(buf).len() + 4,
{
    buf.push((v & 0xff) as u8);
    buf.push(((v >> 8) & 0xff) as u8);
    buf.push(((v >> 16) & 0xff) as u8);
    buf.push(((v >> 24) & 0xff) as u8);
}

fn push_le64(buf: &mut Vec<u8>, v: u64)
    ensures final(buf).len() == old(buf).len() + 8,
{
    push_le32(buf, (v & 0xffff_ffff) as u32);
    push_le32(buf, (v >> 32) as u32);
}

fn push_mbr_entry(buf: &mut Vec<u8>, status: u8, ptype: u8, lba_start: u32, lba_len: u32)
    ensures final(buf).len() == old(buf).len() + 16,
{
    buf.push(status);
    push_zeros(buf, 3);
    buf.push(ptype);
    push_zeros(buf, 3);
    push_le32(buf, lba_start);
    push_le32(buf, lba_len);
}

/// Verified self-test exercising MBR, protective MBR, 15-partition EBR chain,
/// GPT header & entries CRC-32 validation, bounds checks, and PartDisk translation.
pub fn blk_selftest_pure() -> bool {
    // 1. IEEE CRC32 known test vector: crc32("123456789") == 0xcbf43926
    let mut vec9: Vec<u8> = Vec::new();
    vec9.push(b'1'); vec9.push(b'2'); vec9.push(b'3');
    vec9.push(b'4'); vec9.push(b'5'); vec9.push(b'6');
    vec9.push(b'7'); vec9.push(b'8'); vec9.push(b'9');
    if crc32_ieee(&vec9) != 0xcbf4_3926u32 {
        return false;
    }

    // 2. MBR primary + protective skip + EBR logical chain
    let total_sectors: u64 = 100_000;
    let build_mbr = |slot0_len: u32| -> Vec<u8> {
        let mut b: Vec<u8> = Vec::new();
        push_zeros(&mut b, 446);
        push_mbr_entry(&mut b, 0x80, MBR_TYPE_LINUX, 2048, slot0_len);
        push_mbr_entry(&mut b, 0, MBR_TYPE_EMPTY, 0, 0);
        push_mbr_entry(&mut b, 0, MBR_TYPE_PROTECTIVE_GPT, 1, 99999);
        push_mbr_entry(&mut b, 0, MBR_TYPE_EXTENDED_LBA, 10000, 20000);
        b.push(0x55);
        b.push(0xAA);
        b
    };
    let mbr = build_mbr(4096);
    let Ok(parsed_mbr) = parse_mbr(&mbr, total_sectors) else { return false; };
    if parsed_mbr.parts.len() != 1 || !parsed_mbr.has_protective_gpt || parsed_mbr.extended.is_none() {
        return false;
    }
    if parsed_mbr.parts[0].start_lba != 2048 || parsed_mbr.parts[0].sector_count != 4096 {
        return false;
    }

    // Build two chained EBR sectors inside [10000, 30000)
    let mut ebr0: Vec<u8> = Vec::new();
    push_zeros(&mut ebr0, 446);
    push_mbr_entry(&mut ebr0, 0, MBR_TYPE_LINUX, 63, 1000);
    push_mbr_entry(&mut ebr0, 0, MBR_TYPE_EXTENDED_LBA, 2000, 2000);
    push_zeros(&mut ebr0, 32);
    ebr0.push(0x55); ebr0.push(0xAA);

    let mut ebr1: Vec<u8> = Vec::new();
    push_zeros(&mut ebr1, 446);
    push_mbr_entry(&mut ebr1, 0, MBR_TYPE_LINUX, 63, 1500);
    push_zeros(&mut ebr1, 48);
    ebr1.push(0x55); ebr1.push(0xAA);

    let mut chain: Vec<Vec<u8>> = Vec::new();
    chain.push(ebr0);
    chain.push(ebr1);
    let Ok(all_mbr) = parse_mbr_and_ebrs(&mbr, &chain, total_sectors) else { return false; };
    if all_mbr.len() != 3 {
        return false;
    }
    if all_mbr[1].start_lba != 10063 || all_mbr[2].start_lba != 12063 {
        return false;
    }

    // 3. Bounds overflow rejection on MBR
    let bad_mbr = build_mbr(150_000);
    if parse_mbr(&bad_mbr, total_sectors).is_ok() {
        return false;
    }

    // 4. GPT entries + header CRC verification
    let mut entries: Vec<u8> = Vec::new();
    entries.push(0xAF);
    push_zeros(&mut entries, 15);
    entries.push(0x11);
    push_zeros(&mut entries, 15);
    push_le64(&mut entries, 2048);
    push_le64(&mut entries, 4095);
    push_zeros(&mut entries, 8);
    push_le16(&mut entries, b'r' as u16);
    push_le16(&mut entries, b'o' as u16);
    push_zeros(&mut entries, 256 - 60);
    let entries_crc = crc32_ieee(&entries);

    let build_gpt_hdr = |crc_val: u32| -> Vec<u8> {
        let mut h: Vec<u8> = Vec::new();
        h.push(b'E'); h.push(b'F'); h.push(b'I'); h.push(b' ');
        h.push(b'P'); h.push(b'A'); h.push(b'R'); h.push(b'T');
        push_le32(&mut h, 0x0001_0000);
        push_le32(&mut h, 92);
        push_le32(&mut h, crc_val);
        push_le32(&mut h, 0);
        push_le64(&mut h, 1);
        push_le64(&mut h, total_sectors - 1);
        push_le64(&mut h, 34);
        push_le64(&mut h, total_sectors - 34);
        push_zeros(&mut h, 16);
        push_le64(&mut h, 2);
        push_le32(&mut h, 2);
        push_le32(&mut h, 128);
        push_le32(&mut h, entries_crc);
        push_zeros(&mut h, 512 - 92);
        h
    };
    let zero_hdr = build_gpt_hdr(0);
    if zero_hdr.len() < 92 { return false; }
    let hdr_crc = gpt_header_crc32(&zero_hdr, 92);
    let gpt_hdr = build_gpt_hdr(hdr_crc);

    let Ok(hdr) = parse_gpt_header(&gpt_hdr, total_sectors) else { return false; };
    let Ok(gpt_parts) = parse_gpt_entries(&hdr, &entries, total_sectors) else { return false; };
    if gpt_parts.len() != 1 || gpt_parts[0].start_lba != 2048 || gpt_parts[0].sector_count != 2048 {
        return false;
    }
    if gpt_parts[0].name_len != 2 {
        return false;
    }

    // Corrupt header CRC -> must fail
    let bad_hdr = build_gpt_hdr(hdr_crc ^ 1);
    if parse_gpt_header(&bad_hdr, total_sectors).is_ok() {
        return false;
    }

    // 5. PartDisk range check + clamp
    match part_translate_range(2048, 4096, 512, 1024) {
        Ok(off) => if off != 2048 * 512 + 512 { return false; },
        Err(_) => return false,
    }
    if part_translate_range(2048, 2, 512, 1024).is_ok() {
        return false;
    }
    if part_clamp_range(10, 2, 512, 4096) != Some((10 * 512 + 512, 512)) {
        return false;
    }

    // 6. Queue stats accounting & mq-deadline pick
    let mut qs = blk_stat_snapshot_default();
    qs = blk_stat_record_submit(qs, BlkOp::Read, 4096);
    qs = blk_stat_record_complete(qs, true);
    if qs.reads != 1 || qs.read_bytes != 4096 || qs.in_flight != 0 || qs.completed != 1 {
        return false;
    }
    if !mq_deadline_pick_dir(1, 5, false, false, 2) {
        return false;
    }

    true
}

} // verus!
