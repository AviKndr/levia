// SPDX-License-Identifier: Apache-2.0
//! Verified block layer core: MBR/EBR and GPT partition table parsers,
//! partition sub-disk abstraction (`PartDisk<D>`), and mq-deadline queue stats.

extern crate alloc;

use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;


pub use image_io::blk::*;

verus! {

exec static SELFTEST_DONE: AtomicBoolCell = AtomicBoolCell::new(false);

/// Atomic block queue statistics (mq-deadline accounting).
pub struct BlkQueueStats {
    pub reads: AtomicU64Cell,
    pub writes: AtomicU64Cell,
    pub discards: AtomicU64Cell,
    pub flushes: AtomicU64Cell,
    pub read_bytes: AtomicU64Cell,
    pub write_bytes: AtomicU64Cell,
    pub discard_bytes: AtomicU64Cell,
    pub in_flight: AtomicU64Cell,
    pub max_in_flight: AtomicU64Cell,
    pub completed: AtomicU64Cell,
    pub errors: AtomicU64Cell,
}

impl BlkQueueStats {
    pub const fn new() -> Self {
        BlkQueueStats {
            reads: AtomicU64Cell::new(0),
            writes: AtomicU64Cell::new(0),
            discards: AtomicU64Cell::new(0),
            flushes: AtomicU64Cell::new(0),
            read_bytes: AtomicU64Cell::new(0),
            write_bytes: AtomicU64Cell::new(0),
            discard_bytes: AtomicU64Cell::new(0),
            in_flight: AtomicU64Cell::new(0),
            max_in_flight: AtomicU64Cell::new(0),
            completed: AtomicU64Cell::new(0),
            errors: AtomicU64Cell::new(0),
        }
    }

    pub fn record(&self, op: BlkOp, bytes: u64, ok: bool) {
        match op {
            BlkOp::Read => {
                self.reads.fetch_add(1);
                self.read_bytes.fetch_add(bytes);
            }
            BlkOp::Write => {
                self.writes.fetch_add(1);
                self.write_bytes.fetch_add(bytes);
            }
            BlkOp::Discard => {
                self.discards.fetch_add(1);
                self.discard_bytes.fetch_add(bytes);
            }
            BlkOp::Flush => {
                self.flushes.fetch_add(1);
            }
        }
        self.completed.fetch_add(1);
        if !ok {
            self.errors.fetch_add(1);
        }
    }
}

/// Partition slice wrapping an underlying `ext4::Disk` with sector offset and bounds clamping.
pub struct PartDisk<D: ?Sized> {
    pub inner: Arc<D>,
    pub start_sector: u64,
    pub sector_count: u64,
    pub part_index: u32,
    pub stats: BlkQueueStats,
}

impl<D: ?Sized> PartDisk<D> {
    pub fn new(inner: Arc<D>, start_sector: u64, sector_count: u64) -> Self {
        Self {
            inner,
            start_sector,
            sector_count,
            part_index: 0,
            stats: BlkQueueStats::new(),
        }
    }
}

impl PartDisk<crate::virtio_blk::BlkDisk> {
    pub fn discard_range(&self, off: u64, len: u64) -> ext4::Result<()> {
        let Some((disk_off, clamped_len)) = part_clamp_range(self.start_sector, self.sector_count, off, len) else {
            return Err(ext4::Error::Io);
        };
        let res = self.inner.0.discard(disk_off, clamped_len);
        self.stats.record(BlkOp::Discard, clamped_len, res.is_ok());
        res
    }
}

impl<D: ext4::Disk + Send + Sync + ?Sized> ext4::Disk for PartDisk<D> {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> ext4::Result<()> {
        let phys_off = match part_translate_range(self.start_sector, self.sector_count, off, buf.len()) {
            Ok(v) => v,
            Err(_) => return Err(ext4::Error::Io),
        };
        let res = self.inner.read_at(phys_off, buf);
        self.stats.record(BlkOp::Read, buf.len() as u64, res.is_ok());
        res
    }

    fn write_at(&self, off: u64, buf: &[u8]) -> ext4::Result<()> {
        let phys_off = match part_translate_range(self.start_sector, self.sector_count, off, buf.len()) {
            Ok(v) => v,
            Err(_) => return Err(ext4::Error::Io),
        };
        let res = self.inner.write_at(phys_off, buf);
        self.stats.record(BlkOp::Write, buf.len() as u64, res.is_ok());
        res
    }

    fn flush(&self) -> ext4::Result<()> {
        let res = self.inner.flush();
        self.stats.record(BlkOp::Flush, 0, res.is_ok());
        res
    }

    fn discard(&self, off: u64, len: u64) -> ext4::Result<()> {
        let Some((phys_off, clamped_len)) = part_clamp_range(self.start_sector, self.sector_count, off, len) else {
            return Err(ext4::Error::Io);
        };
        let res = self.inner.discard(phys_off, clamped_len);
        self.stats.record(BlkOp::Discard, clamped_len, res.is_ok());
        res
    }

    fn size_bytes(&self) -> u64 {
        self.sector_count.saturating_mul(SECTOR_SIZE)
    }
}

fn try_gpt_at<D: ext4::Disk + ?Sized>(disk: &D, capacity_sectors: u64, hdr_lba: u64) -> Option<Vec<PartInfo>> {
    let mut hdr_sec = [0u8; SECTOR_SIZE_USIZE];
    let hdr_off = hdr_lba.checked_mul(SECTOR_SIZE)?;
    if disk.read_at(hdr_off, &mut hdr_sec).is_err() {
        return None;
    }
    let Ok(hdr) = parse_gpt_header(&hdr_sec, capacity_sectors) else {
        return None;
    };
    let total_bytes = (hdr.num_partition_entries as usize).checked_mul(hdr.sizeof_partition_entry as usize)?;
    if total_bytes > 1024usize * 1024usize {
        return None;
    }
    let entry_off = hdr.partition_entry_lba.checked_mul(SECTOR_SIZE)?;
    let mut buf = vfs::vops::try_vec_zeroed(total_bytes)?;
    if disk.read_at(entry_off, buf.as_mut_slice()).is_err() {
        return None;
    }
    match parse_gpt_entries(&hdr, buf.as_slice(), capacity_sectors) {
        Ok(p) => Some(p),
        Err(_) => None,
    }
}

fn vec_contains_u64(v: &Vec<u64>, target: u64) -> (hit: bool)
    ensures
        hit <==> (exists|j: int| 0 <= j < v@.len() && v@[j] == target),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != target,
        decreases v@.len() - i,
    {
        if v[i] == target {
            return true;
        }
        i += 1;
    }
    false
}

/// Scans `disk` for GPT (primary LBA 1 or backup LBA `capacity_sectors - 1`) or MBR+EBR
/// partition tables. Returns discovered partitions, or an empty vector if unpartitioned.
pub fn scan_partitions<D: ext4::Disk + ?Sized>(disk: &D, capacity_sectors: u64) -> Vec<PartInfo> {
    if SELFTEST_DONE.compare_exchange(false, true).is_ok() {
        let _ = blk_selftest_pure();
    }
    if capacity_sectors == 0 {
        return Vec::new();
    }
    let mut mbr_sec = [0u8; SECTOR_SIZE_USIZE];
    if disk.read_at(0, &mut mbr_sec).is_err() {
        return Vec::new();
    }
    let mbr = match parse_mbr(&mbr_sec, capacity_sectors) {
        Ok(m) => Some(m),
        Err(_) => None,
    };
    let has_prot = match mbr {
        Some(ref m) => m.has_protective_gpt,
        None => false,
    };
    if has_prot || capacity_sectors >= 6 {
        if let Some(parts) = try_gpt_at(disk, capacity_sectors, 1) {
            return parts;
        }
        if has_prot && capacity_sectors >= 6 {
            if let Some(parts) = try_gpt_at(disk, capacity_sectors, capacity_sectors - 1) {
                return parts;
            }
        }
    }

    let Some(tbl) = mbr else {
        return Vec::new();
    };
    let mut parts = tbl.parts;
    let Some(ext) = tbl.extended else {
        return parts;
    };

    let mut cur_lba = ext.start_lba;
    let mut visited: Vec<u64> = Vec::new();
    let mut next_idx: u32 = 5;
    let mut step_cnt: usize = 0;
    while step_cnt < MAX_EBR_STEPS
        invariant
            0 <= step_cnt <= MAX_EBR_STEPS,
            parts@.len() <= MAX_MBR_PARTITIONS,
            forall|k: int| 0 <= k < parts@.len() ==> spec_part_in_bounds(#[trigger] parts@[k], capacity_sectors),
            spec_extent_in_bounds(ext, capacity_sectors),
            ext.start_lba <= cur_lba,
            (cur_lba as int) < (ext.start_lba as int) + (ext.sector_count as int),
        decreases MAX_EBR_STEPS - step_cnt,
    {
        if parts.len() >= MAX_MBR_PARTITIONS || vec_contains_u64(&visited, cur_lba) {
            break;
        }
        visited.push(cur_lba);
        let Some(byte_off) = cur_lba.checked_mul(SECTOR_SIZE) else { break; };
        let mut ebr_sec = [0u8; SECTOR_SIZE_USIZE];
        if disk.read_at(byte_off, &mut ebr_sec).is_err() {
            break;
        }
        let Ok(step) = parse_ebr_sector(&ebr_sec, ext, cur_lba, capacity_sectors, next_idx) else {
            break;
        };
        if step.logical.is_some() {
            next_idx = next_idx.saturating_add(1);
        }
        match append_ebr_step(&mut parts, step, capacity_sectors) {
            Some(nxt) => cur_lba = nxt,
            None => break,
        }
        step_cnt += 1;
    }
    parts
}

} // verus!
