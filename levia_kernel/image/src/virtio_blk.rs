// SPDX-License-Identifier: Apache-2.0
//! virtio-blk: multi-request queued block driver with 64-slot tag table,
//! physical scatter-gather splitting up to 256 KiB, discard, and write-zeroes.

extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::blk::{BlkOp, BlkQueueStats};
use crate::sched::WaitQueue;
use crate::virtio::{Queue, Transport};
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU16Cell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};

verus! {

pub const T_IN: u32 = 0;
pub const T_OUT: u32 = 1;
pub const T_FLUSH: u32 = 4;
pub const T_DISCARD: u32 = 11;
pub const T_WRITE_ZEROES: u32 = 13;

pub const F_SEG_MAX: u64 = 1 << 2;
pub const F_RO: u64 = 1 << 5;
pub const F_BLK_SIZE: u64 = 1 << 6;
pub const F_FLUSH: u64 = 1 << 9;
pub const F_TOPOLOGY: u64 = 1 << 10;
pub const F_MQ: u64 = 1 << 12;
pub const F_DISCARD: u64 = 1 << 13;
pub const F_WRITE_ZEROES: u64 = 1 << 14;

pub const VIRTIO_BLK_WRITE_ZEROES_FLAG_UNMAP: u32 = 1;

pub const SECTOR_SIZE: u64 = 512;
pub const MAX_BYTES: usize = 256 * 1024;
pub const NUM_TAGS: usize = 64;
pub const PAGE_SZ: u64 = 4096;

pub fn blk_validate_range(off: u64, len: usize, capacity_sectors: u64) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() ==> ({
            let (sec, cnt) = res.unwrap();
            (off % SECTOR_SIZE) == 0u64
                && ((len as u64) % SECTOR_SIZE) == 0u64
                && sec * SECTOR_SIZE == off
                && cnt * SECTOR_SIZE == (len as u64)
                && (off as nat) + (len as nat) <= (u64::MAX as nat)
                && sec + cnt <= capacity_sectors
        }),
{
    if (off & 511) != 0 || ((len as u64) & 511) != 0 {
        return None;
    }
    proof {
        assert(((off % 512u64) == 0u64) <==> ((off & 511u64) == 0u64)) by (bit_vector);
        assert((((len as u64) % 512u64) == 0u64) <==> (((len as u64) & 511u64) == 0u64)) by (bit_vector);
    }
    let len64 = len as u64;
    if off.checked_add(len64).is_none() {
        return None;
    }
    let start_sector = off / SECTOR_SIZE;
    let num_sectors = len64 / SECTOR_SIZE;
    let end_sector = match start_sector.checked_add(num_sectors) {
        Some(e) => e,
        None => return None,
    };
    if end_sector > capacity_sectors {
        return None;
    }
    Some((start_sector, num_sectors))
}

pub fn blk_validate_range_u64(off: u64, len: u64, capacity_sectors: u64) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() ==> ({
            let (sec, cnt) = res.unwrap();
            (off % SECTOR_SIZE) == 0u64
                && (len % SECTOR_SIZE) == 0u64
                && sec * SECTOR_SIZE == off
                && cnt * SECTOR_SIZE == len
                && (off as nat) + (len as nat) <= (u64::MAX as nat)
                && sec + cnt <= capacity_sectors
        }),
{
    if (off & 511) != 0 || (len & 511) != 0 {
        return None;
    }
    proof {
        assert(((off % 512u64) == 0u64) <==> ((off & 511u64) == 0u64)) by (bit_vector);
        assert(((len % 512u64) == 0u64) <==> ((len & 511u64) == 0u64)) by (bit_vector);
    }
    if off.checked_add(len).is_none() {
        return None;
    }
    let start_sector = off / SECTOR_SIZE;
    let num_sectors = len / SECTOR_SIZE;
    let end_sector = match start_sector.checked_add(num_sectors) {
        Some(e) => e,
        None => return None,
    };
    if end_sector > capacity_sectors {
        return None;
    }
    Some((start_sector, num_sectors))
}

pub fn blk_chunk_step(off: u64, done: usize, total: usize, capacity_sectors: u64) -> (res: (u64, usize))
    requires
        done < total,
        (off % SECTOR_SIZE) == 0u64,
        ((done as u64) % SECTOR_SIZE) == 0u64,
        ((total as u64) % SECTOR_SIZE) == 0u64,
        (off as nat) + (total as nat) <= (u64::MAX as nat),
        (off / SECTOR_SIZE) + ((total as u64) / SECTOR_SIZE) <= capacity_sectors,
    ensures
        ({
            let (sector, n) = res;
            512usize <= n
                && n <= MAX_BYTES
                && (n % 512usize) == 0usize
                && done + n <= total
                && (((done + n) as u64) % SECTOR_SIZE) == 0u64
                && sector * SECTOR_SIZE == off + (done as u64)
                && sector + ((n as u64) / SECTOR_SIZE) <= capacity_sectors
        }),
{
    let rem = total - done;
    let n = if rem < MAX_BYTES { rem } else { MAX_BYTES };
    let sector = (off + done as u64) / SECTOR_SIZE;
    let _ = capacity_sectors;
    proof {
        let done64 = done as u64;
        let total64 = total as u64;
        let rem64 = rem as u64;
        let n64 = n as u64;
        assert(rem64 % 512u64 == 0u64 && rem64 >= 512u64);
        assert(n64 % 512u64 == 0u64 && n64 >= 512u64);
        assert(((off + done64) / 512int) == ((off / 512u64) as int) + ((done64 / 512u64) as int));
        assert(((off + done64) % 512int) == 0int);
        assert(((done64 + n64) % 512int) == 0int);
        assert((sector as int) * 512int == (off as int) + (done64 as int));
        assert(((done64 / 512u64) as int) + ((n64 / 512u64) as int) <= ((total64 / 512u64) as int));
    }
    (sector, n)
}

pub fn blk_encode_req_hdr(ty: u32, sector: u64) -> (hdr: [u8; 16])
    ensures
        hdr@.len() == 16,
{
    let ty0 = (ty & 0xff) as u8;
    let ty1 = ((ty >> 8) & 0xff) as u8;
    let ty2 = ((ty >> 16) & 0xff) as u8;
    let ty3 = ((ty >> 24) & 0xff) as u8;
    let s0 = (sector & 0xff) as u8;
    let s1 = ((sector >> 8) & 0xff) as u8;
    let s2 = ((sector >> 16) & 0xff) as u8;
    let s3 = ((sector >> 24) & 0xff) as u8;
    let s4 = ((sector >> 32) & 0xff) as u8;
    let s5 = ((sector >> 40) & 0xff) as u8;
    let s6 = ((sector >> 48) & 0xff) as u8;
    let s7 = ((sector >> 56) & 0xff) as u8;
    [ty0, ty1, ty2, ty3, 0, 0, 0, 0, s0, s1, s2, s3, s4, s5, s6, s7]
}

/// Encodes the 16-byte `virtio_blk_discard_write_zeroes` segment payload.
pub fn blk_encode_discard_write_zeroes(sector: u64, num_sectors: u32, flags: u32) -> (out: [u8; 16])
    ensures
        out@.len() == 16,
{
    let s0 = (sector & 0xff) as u8;
    let s1 = ((sector >> 8) & 0xff) as u8;
    let s2 = ((sector >> 16) & 0xff) as u8;
    let s3 = ((sector >> 24) & 0xff) as u8;
    let s4 = ((sector >> 32) & 0xff) as u8;
    let s5 = ((sector >> 40) & 0xff) as u8;
    let s6 = ((sector >> 48) & 0xff) as u8;
    let s7 = ((sector >> 56) & 0xff) as u8;
    let n0 = (num_sectors & 0xff) as u8;
    let n1 = ((num_sectors >> 8) & 0xff) as u8;
    let n2 = ((num_sectors >> 16) & 0xff) as u8;
    let n3 = ((num_sectors >> 24) & 0xff) as u8;
    let f0 = (flags & 0xff) as u8;
    let f1 = ((flags >> 8) & 0xff) as u8;
    let f2 = ((flags >> 16) & 0xff) as u8;
    let f3 = ((flags >> 24) & 0xff) as u8;
    [s0, s1, s2, s3, s4, s5, s6, s7, n0, n1, n2, n3, f0, f1, f2, f3]
}

/// Returns the byte length until the next 4 KiB page boundary (capped by `rem`).
pub fn blk_page_chunk_len(va: u64, rem: u32) -> (chunk: u32)
    requires rem > 0,
    ensures
        0 < chunk <= rem,
        chunk <= PAGE_SZ as u32,
{
    let off_in_page = (va & (PAGE_SZ - 1)) as u32;
    proof {
        assert((va & 4095u64) < 4096u64) by (bit_vector);
    }
    let till_page = (PAGE_SZ as u32) - off_in_page;
    if rem < till_page { rem } else { till_page }
}

/// Aligns a byte count down to a 512-byte sector boundary.
pub fn blk_align_down_512(n: u32) -> (res: u32)
    ensures
        res <= n,
        (res % 512u32) == 0u32,
{
    let r = n & !511u32;
    proof {
        assert((n & !511u32) <= n && ((n & !511u32) % 512u32) == 0u32) by (bit_vector);
    }
    r
}

/// Coalesces physically contiguous page chunks into up to `max_segs` VirtIO SG entries,
/// splitting at physical page discontiguity boundaries and returning `(segs, consumed_bytes)`.
pub fn blk_coalesce_sg_pages(
    pages: &[(u64, u32)],
    write: bool,
    max_segs: usize,
) -> (res: (Vec<(u64, u32, bool)>, u32))
    requires
        max_segs >= 1,
    ensures
        res.0.len() <= max_segs,
{
    let mut segs: Vec<(u64, u32, bool)> = Vec::new();
    let mut has_cur: bool = false;
    let mut cur_pa: u64 = 0;
    let mut cur_len: u32 = 0;
    let mut consumed: u32 = 0;
    let mut i: usize = 0;
    while i < pages.len()
        invariant
            0 <= i <= pages.len(),
            segs.len() <= max_segs,
            has_cur ==> segs.len() < max_segs,
            max_segs >= 1,
        decreases pages.len() - i,
    {
        let (pa, plen) = pages[i];
        if plen == 0 {
            i += 1;
            continue;
        }
        let Some(next_consumed) = consumed.checked_add(plen) else {
            break;
        };
        if has_cur {
            let prev_end = cur_pa.checked_add(cur_len as u64);
            let new_seg_len = cur_len.checked_add(plen);
            if prev_end == Some(pa) && new_seg_len.is_some() {
                cur_len = new_seg_len.unwrap();
                consumed = next_consumed;
                i += 1;
                continue;
            }
            segs.push((cur_pa, cur_len, write));
            has_cur = false;
        }
        if segs.len() >= max_segs {
            break;
        }
        cur_pa = pa;
        cur_len = plen;
        has_cur = true;
        consumed = next_consumed;
        i += 1;
    }
    if has_cur && segs.len() < max_segs {
        segs.push((cur_pa, cur_len, write));
    }
    (segs, consumed)
}

/// Computes the capped sector chunk count for DISCARD / WRITE_ZEROES requests.
pub fn blk_ctrl_chunk_sectors(rem_sectors: u64, dev_max_sectors: u32) -> (cnt: u32)
    requires rem_sectors > 0,
    ensures
        0 < cnt,
        (cnt as u64) <= rem_sectors,
{
    let cap: u64 = if dev_max_sectors == 0 { 0x10_0000u64 } else { dev_max_sectors as u64 };
    let take = if rem_sectors < cap { rem_sectors } else { cap };
    if take > u32::MAX as u64 { u32::MAX } else { take as u32 }
}

exec static VQ_CLASS: LockClass = LockClass::new("virtio_blk_vq");
exec static TAG_WQ_CLASS: LockClass = LockClass::new("virtio_blk_tag_wq");
exec static SLOT_WQ_CLASS: LockClass = LockClass::new("virtio_blk_slot_wq");
exec static DEVS_CLASS: LockClass = LockClass::new("virtio_blk_devs");

pub const MAX_VQ_RING: usize = 256;

pub(crate) struct DmaSlot {
    hdr_va: u64,
    dwz_va: u64,
    status_va: u64,
    buf_va: u64,
    done: AtomicBoolCell,
    waiting: AtomicBoolCell,
    wq: WaitQueue,
}

pub(crate) struct BlkQueueInv;
impl LockInv<Queue> for BlkQueueInv {
    open spec fn inv(q: &Queue) -> bool {
        q.spec_wf()
    }
}

pub struct VirtioBlk {
    pub t: Transport,
    pub(crate) q: SpinLock<Queue, BlkQueueInv>,
    pub(crate) tag_bitmap: AtomicU64Cell,
    pub(crate) head_to_slot: Vec<AtomicU16Cell>,
    pub(crate) event_idx_ok: bool,
    pub(crate) used_event_va: AtomicU64Cell,
    pub(crate) irq_waiters: AtomicU32Cell,
    pub(crate) slots: Vec<DmaSlot>,
    pub(crate) free_slots: AtomicU32Cell,
    pub(crate) done_seq: AtomicU64Cell,
    pub(crate) used_idx_va: AtomicU64Cell,
    pub(crate) last_used_hint: AtomicU16Cell,
    pub(crate) tag_waiters: AtomicU32Cell,
    pub(crate) needs_reset: AtomicBoolCell,
    pub(crate) tag_wq: WaitQueue,
    pub q_size: u16,
    pub(crate) using_msix: AtomicBoolCell,
    pub irq: u32,
    pub capacity: u64, // 512-byte sectors
    pub reads: AtomicU64Cell,
    pub writes: AtomicU64Cell,
    pub flushes: AtomicU64Cell,
    pub discards: AtomicU64Cell,
    pub write_zeroes_ops: AtomicU64Cell,
    pub blk_size: u32,
    pub seg_max: u32,
    pub physical_block_exp: u8,
    pub alignment_offset: u8,
    pub min_io_size: u16,
    pub opt_io_size: u32,
    pub discard_granularity: u32,
    pub num_queues: u16,
    pub max_discard_sectors: u32,
    pub max_write_zeroes_sectors: u32,
    pub read_only: bool,
    pub flush_ok: bool,
    pub discard_ok: bool,
    pub write_zeroes_ok: bool,
    pub stats: BlkQueueStats,
}

exec static DEVS: SpinLock<Vec<Arc<VirtioBlk>>> = SpinLock::new(&DEVS_CLASS, Vec::new());

/// Every disk, in probe order: vda, vdb, ...
pub fn disks() -> Vec<Arc<VirtioBlk>> {
    DEVS.lock_irqsave().clone()
}

fn write_virt_bytes_blk(va: u64, src: &[u8]) {
    let n = src.len();
    #[cfg(not(verus_keep_ghost))]
    {
        if n == 4096 {
            crate::sched::copy_frame_page(va as *mut u8, src.as_ptr());
            return;
        }
    }
    let mut i: usize = 0;
    while i < n && ((va.wrapping_add(i as u64) & 7u64) != 0u64)
        invariant
            0 <= i <= n,
            n == src@.len(),
        decreases n - i,
    {
        crate::sysreg::mmio_write8(va.wrapping_add(i as u64), src[i]);
        i += 1;
    }
    while n - i >= 8
        invariant
            0 <= i <= n,
            n == src@.len(),
        decreases n - i,
    {
        let w = (src[i] as u64)
            | ((src[i + 1] as u64) << 8u64)
            | ((src[i + 2] as u64) << 16u64)
            | ((src[i + 3] as u64) << 24u64)
            | ((src[i + 4] as u64) << 32u64)
            | ((src[i + 5] as u64) << 40u64)
            | ((src[i + 6] as u64) << 48u64)
            | ((src[i + 7] as u64) << 56u64);
        crate::sysreg::mmio_write64(va.wrapping_add(i as u64), w);
        i += 8;
    }
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
        decreases n - i,
    {
        crate::sysreg::mmio_write8(va.wrapping_add(i as u64), src[i]);
        i += 1;
    }
}

fn read_virt_bytes_blk(va: u64, dst: &mut [u8])
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    #[cfg(not(verus_keep_ghost))]
    {
        if dst.len() == 4096 {
            crate::sched::copy_frame_page(dst.as_mut_ptr(), va as *const u8);
            return;
        }
    }
    crate::memory::read_virt_bytes(va, dst);
}

fn dma_order_for_blk(n: usize) -> (ord: usize)
    ensures
        ord <= 6,
{
    let mut ord: usize = 0;
    let mut cap: usize = 4096;
    while ord < 6 && cap < n
        invariant
            0 <= ord <= 6,
            (ord == 0 ==> cap == 4096usize)
                && (ord == 1 ==> cap == 8192usize)
                && (ord == 2 ==> cap == 16384usize)
                && (ord == 3 ==> cap == 32768usize)
                && (ord == 4 ==> cap == 65536usize)
                && (ord == 5 ==> cap == 131072usize)
                && (ord == 6 ==> cap == 262144usize),
        decreases 6 - ord,
    {
        ord += 1;
        cap = cap * 2;
    }
    ord
}

impl VirtioBlk {
    pub fn probe_transport(mut t: Transport, pci_dev: Option<&crate::pci::Dev>) -> Option<Arc<VirtioBlk>> {
        let wanted = F_SEG_MAX | F_RO | F_BLK_SIZE | F_FLUSH | F_TOPOLOGY | F_MQ | F_DISCARD | F_WRITE_ZEROES | crate::virtio::F_EVENT_IDX;
        let feats = t.negotiate(wanted)?;
        let event_idx_ok = (feats & crate::virtio::F_EVENT_IDX) != 0;
        let q = Queue::new(&t, 0, MAX_VQ_RING as u16)?;
        let q_size = q.queue_size();
        let cap = t.device_read32(0) as u64 | (t.device_read32(4) as u64) << 32;
        let raw_seg_max = if feats & F_SEG_MAX != 0 { t.device_read32(12) } else { 1 };
        let seg_max = if raw_seg_max < 1 { 1 } else { raw_seg_max };
        let raw_blk_size = if feats & F_BLK_SIZE != 0 { t.device_read32(20) } else { 512 };
        let blk_size = if raw_blk_size == 0 { 512 } else { raw_blk_size };
        let (physical_block_exp, alignment_offset, min_io_size, opt_io_size) = if feats & F_TOPOLOGY != 0 {
            (
                t.device_read8(24),
                t.device_read8(25),
                t.device_read16(26),
                t.device_read32(28),
            )
        } else {
            (0, 0, 1, 0)
        };
        let discard_ok = feats & F_DISCARD != 0;
        let write_zeroes_ok = feats & F_WRITE_ZEROES != 0;
        let max_discard_sectors = if discard_ok { t.device_read32(36) } else { 0 };
        let discard_granularity = if discard_ok {
            let g = t.device_read32(40);
            if g < 1 { 1 } else { g }
        } else {
            0
        };
        let max_write_zeroes_sectors = if write_zeroes_ok { t.device_read32(48) } else { 0 };
        let num_queues = if feats & F_MQ != 0 {
            let nq = t.device_read16(56);
            if nq < 1 { 1 } else { nq }
        } else {
            1
        };

        let msix = match pci_dev {
            Some(d) => t.enable_msix(d, 0, &[0]),
            None => false,
        };
        let irq = if msix && t.msix_irqs.len() > 0 { t.msix_irqs[0] } else { t.irq };

        let slot_page = crate::memory::alloc_pages(0)?;
        let small_pool = match crate::memory::alloc_pages(6) {
            Some(va) => va,
            None => 0u64,
        };
        let mut slots: Vec<DmaSlot> = Vec::with_capacity(NUM_TAGS);
        let mut si: usize = 0;
        while si < NUM_TAGS
            invariant
                0 <= si <= NUM_TAGS,
            decreases NUM_TAGS - si,
        {
            let base = slot_page.wrapping_add((si as u64) * 64);
            let status_va = base.wrapping_add(32);
            let buf_va = if small_pool != 0u64 {
                small_pool.wrapping_add((si as u64) * 4096u64)
            } else {
                0u64
            };
            crate::sysreg::mmio_write8(status_va, 0xff);
            slots.push(DmaSlot {
                hdr_va: base,
                dwz_va: base.wrapping_add(16),
                status_va,
                buf_va,
                done: AtomicBoolCell::new(false),
                waiting: AtomicBoolCell::new(false),
                wq: WaitQueue::with_class(&SLOT_WQ_CLASS),
            });
            si += 1;
        }

        let used_idx_va = q.used_idx_addr();
        let used_event_va = q.used_event_addr();
        let last_used_init = q.last_used();
        if event_idx_ok && used_event_va != 0u64 {
            crate::sysreg::mmio_write16(used_event_va, last_used_init.wrapping_sub(1u16));
            crate::sysreg::fence_seq_cst();
        }
        let mut head_to_slot: Vec<AtomicU16Cell> = Vec::with_capacity(MAX_VQ_RING);
        let mut hi: usize = 0;
        while hi < MAX_VQ_RING
            invariant
                0 <= hi <= MAX_VQ_RING,
                head_to_slot@.len() == hi,
            decreases MAX_VQ_RING - hi,
        {
            head_to_slot.push(AtomicU16Cell::new(u16::MAX));
            hi += 1;
        }
        let dev = Arc::new(VirtioBlk {
            t,
            q: SpinLock::new_inv(&VQ_CLASS, q),
            tag_bitmap: AtomicU64Cell::new(0u64),
            head_to_slot,
            event_idx_ok,
            used_event_va: AtomicU64Cell::new(used_event_va),
            irq_waiters: AtomicU32Cell::new(0),
            slots,
            free_slots: AtomicU32Cell::new(NUM_TAGS as u32),
            done_seq: AtomicU64Cell::new(0),
            used_idx_va: AtomicU64Cell::new(used_idx_va),
            last_used_hint: AtomicU16Cell::new(last_used_init),
            tag_waiters: AtomicU32Cell::new(0),
            needs_reset: AtomicBoolCell::new(false),
            tag_wq: WaitQueue::with_class(&TAG_WQ_CLASS),
            q_size,
            using_msix: AtomicBoolCell::new(msix),
            irq,
            capacity: cap,
            reads: AtomicU64Cell::new(0),
            writes: AtomicU64Cell::new(0),
            flushes: AtomicU64Cell::new(0),
            discards: AtomicU64Cell::new(0),
            write_zeroes_ops: AtomicU64Cell::new(0),
            blk_size,
            seg_max,
            physical_block_exp,
            alignment_offset,
            min_io_size,
            opt_io_size,
            discard_granularity,
            num_queues,
            max_discard_sectors,
            max_write_zeroes_sectors,
            read_only: feats & F_RO != 0,
            flush_ok: feats & F_FLUSH != 0,
            discard_ok,
            write_zeroes_ok,
            stats: BlkQueueStats::new(),
        });
        let name_b: u8 = {
            let mut list = DEVS.lock_irqsave();
            let lv = list.borrow_mut();
            lv.push(dev.clone());
            let idx = if lv.len() > 0 { lv.len() - 1 } else { 0 };
            #[verifier::truncate]
            let off_b = idx as u8;
            b'a'.wrapping_add(off_b)
        };
        crate::gic::register_irq(irq, "virtio_blk", &BLK_IRQ);
        crate::gic::register_irq_name(irq, "virtio_blk");
        dev.t.driver_ok();
        let mut kl = crate::console::KLine::new();
        kl.push_str("virtio_blk: [vd");
        kl.push_byte(name_b);
        kl.push_str("] ");
        kl.push_dec_u64(cap);
        kl.push_str(" 512-byte logical blocks (");
        kl.push_dec_u64(cap / 2048);
        kl.push_str(" MB), q=");
        kl.push_dec_u64(q_size as u64);
        kl.push_str(", seg_max=");
        kl.push_dec_u64(seg_max as u64);
        kl.push_str(", bs=");
        kl.push_dec_u64(blk_size as u64);
        kl.push_str(", irq ");
        kl.push_dec_u64(irq as u64);
        if msix { kl.push_str(" (MSI-X)"); }
        if dev.flush_ok { kl.push_str(", flush"); }
        if dev.discard_ok { kl.push_str(", discard"); }
        kl.print_line();
        Some(dev)
    }

    fn try_recover(&self) -> bool {
        let wanted = F_SEG_MAX | F_RO | F_BLK_SIZE | F_FLUSH | F_TOPOLOGY | F_MQ | F_DISCARD | F_WRITE_ZEROES | crate::virtio::F_EVENT_IDX;
        if self.t.recover_if_needed(wanted) {
            if let Some(nq) = Queue::new(&self.t, 0, MAX_VQ_RING as u16) {
                let new_used_va = nq.used_idx_addr();
                let new_used_event_va = nq.used_event_addr();
                let new_last = nq.last_used();
                let mut qg = self.q.lock_irqsave_inv();
                *qg.borrow_mut() = nq;
                self.used_idx_va.store_relaxed(new_used_va);
                self.used_event_va.store_relaxed(new_used_event_va);
                self.last_used_hint.store_relaxed(new_last);
                let mut hi: usize = 0;
                while hi < self.head_to_slot.len()
                    invariant 0 <= hi <= self.head_to_slot@.len(),
                    decreases self.head_to_slot@.len() - hi,
                {
                    self.head_to_slot[hi].store_relaxed(u16::MAX);
                    hi += 1;
                }
                if self.event_idx_ok && new_used_event_va != 0u64 {
                    let ev = if self.irq_waiters.load_relaxed() != 0 {
                        new_last
                    } else {
                        new_last.wrapping_sub(1u16)
                    };
                    crate::sysreg::mmio_write16(new_used_event_va, ev);
                    crate::sysreg::fence_seq_cst();
                }
                qg.unlock();
                self.t.driver_ok();
                self.needs_reset.store(false);
                return true;
            }
        }
        false
    }

    fn release_blk_slot(&self, slot: usize) {
        if slot >= NUM_TAGS {
            return;
        }
        let bit = !(1u64 << (slot as u64));
        let mut cur = self.tag_bitmap.load_relaxed();
        let mut tries: u32 = 0;
        while tries < 0x1000_0000u32
            invariant 0u32 <= tries <= 0x1000_0000u32,
            decreases 0x1000_0000u32 - tries,
        {
            match self.tag_bitmap.compare_exchange(cur, cur & bit) {
                Ok(_) => break,
                Err(actual) => {
                    cur = actual;
                    tries += 1;
                }
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn alloc_blk_slot(&self) -> (res: ext4::Result<usize>)
        ensures
            res.is_ok() ==> (res.unwrap() < NUM_TAGS && res.unwrap() < self.slots@.len()),
    {
        if self.slots.len() < NUM_TAGS {
            return Err(ext4::Error::Io);
        }
        loop
            invariant
                self.slots@.len() >= NUM_TAGS,
        {
            let cur = self.tag_bitmap.load_relaxed();
            let mut found: Option<usize> = None;
            let mut idx: usize = 0;
            while idx < NUM_TAGS
                invariant
                    0 <= idx <= NUM_TAGS,
                    found.is_some() ==> found.unwrap() < NUM_TAGS,
                decreases NUM_TAGS - idx,
            {
                if ((cur >> (idx as u64)) & 1u64) == 0u64 {
                    found = Some(idx);
                    break;
                }
                idx += 1;
            }
            if let Some(fidx) = found {
                let next = cur | (1u64 << (fidx as u64));
                if self.tag_bitmap.compare_exchange(cur, next).is_ok() {
                    self.free_slots.fetch_sub(1);
                    return Ok(fidx);
                }
                continue;
            }
            self.tag_waiters.fetch_add(1);
            self.tag_wq.wait_until(|| self.free_slots.load() > 0);
            self.tag_waiters.fetch_sub(1);
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn submit_req(
        &self,
        ty: u32,
        sector: u64,
        data: Option<(u64, u32, bool)>,
        dwz: Option<[u8; 16]>,
        small_w: Option<&[u8]>,
        mut small_r: Option<&mut [u8]>,
    ) -> ext4::Result<usize> {
        if self.needs_reset.load_relaxed() && crate::virtio::status_needs_reset(self.t.status()) && !self.try_recover() {
            return Err(ext4::Error::Io);
        }
        if self.slots.len() < NUM_TAGS {
            return Err(ext4::Error::Io);
        }
        let use_small_slot = (small_w.is_some() || small_r.is_some()) && data.is_none() && dwz.is_none();
        let (sg, mut covered) = if let Some((vaddr, len, write)) = data {
            if len == 0 {
                (Vec::new(), 0)
            } else {
                let raw_cap = (self.q_size as usize).saturating_sub(2);
                let ring_cap = if raw_cap < 1 { 1 } else { raw_cap };
                let s1 = if (self.seg_max as usize) < 1 { 1 } else { self.seg_max as usize };
                let max_segs = if s1 < ring_cap { s1 } else { ring_cap };
                let mut pages: Vec<(u64, u32)> = Vec::new();
                let mut off: u32 = 0;
                while off < len
                    invariant
                        0 <= off <= len,
                        max_segs >= 1,
                        max_segs <= 65535usize,
                    decreases len - off,
                {
                    let va = vaddr.wrapping_add(off as u64);
                    let chunk = blk_page_chunk_len(va, len - off);
                    let pa_opt = if va >= crate::memory::LINEAR && va < crate::highmap::LINEAR_END {
                        Some(crate::memory::v2p(va))
                    } else if va >= crate::highmap::VMALLOC_BASE && va < crate::highmap::VMALLOC_LIMIT {
                        crate::memory::with_zone!(|zone| {
                            crate::highmap::kernel_tables().translate(zone, va)
                        })
                    } else {
                        None
                    };
                    let Some(pa) = pa_opt else {
                        return Err(ext4::Error::Io);
                    };
                    pages.push((pa, chunk));
                    off += chunk;
                    if pages.len() >= max_segs + 2 {
                        let plen = pages.len();
                        let last_two = plen >= 2
                            && pages[plen - 2].0.saturating_add(pages[plen - 2].1 as u64)
                                != pages[plen - 1].0;
                        if last_two && plen > max_segs * 2 {
                            break;
                        }
                    }
                }
                let (mut segs, mut cov) = blk_coalesce_sg_pages(pages.as_slice(), write, max_segs);
                if cov < len {
                    let aligned = blk_align_down_512(cov);
                    if aligned >= 512 && aligned != cov {
                        let mut rem = aligned;
                        let mut trimmed: Vec<(u64, u32, bool)> = Vec::new();
                        let mut si: usize = 0;
                        while si < segs.len()
                            invariant
                                0 <= si <= segs@.len(),
                            decreases segs@.len() - si,
                        {
                            if rem == 0 { break; }
                            let (pa, slen, w) = segs[si];
                            let take = if slen < rem { slen } else { rem };
                            trimmed.push((pa, take, w));
                            rem -= take;
                            si += 1;
                        }
                        segs = trimmed;
                        cov = aligned;
                    } else if aligned == 0 {
                        return Err(ext4::Error::Io);
                    }
                }
                (segs, cov as usize)
            }
        } else {
            (Vec::new(), 0)
        };
        let slot = self.alloc_blk_slot()?;

        let cur_inf = self.stats.in_flight.fetch_add(1).saturating_add(1);
        let mut prev_max = self.stats.max_in_flight.load_relaxed();
        while cur_inf > prev_max
            invariant
                slot < NUM_TAGS,
                slot < self.slots@.len(),
        {
            match self.stats.max_in_flight.compare_exchange_weak(prev_max, cur_inf) {
                Ok(_) => break,
                Err(actual) => prev_max = actual,
            }
        }
        let s = &self.slots[slot];
        let hdr = blk_encode_req_hdr(ty, sector);
        let h0 = (hdr[0] as u64)
            | ((hdr[1] as u64) << 8u64)
            | ((hdr[2] as u64) << 16u64)
            | ((hdr[3] as u64) << 24u64)
            | ((hdr[4] as u64) << 32u64)
            | ((hdr[5] as u64) << 40u64)
            | ((hdr[6] as u64) << 48u64)
            | ((hdr[7] as u64) << 56u64);
        let h1 = (hdr[8] as u64)
            | ((hdr[9] as u64) << 8u64)
            | ((hdr[10] as u64) << 16u64)
            | ((hdr[11] as u64) << 24u64)
            | ((hdr[12] as u64) << 32u64)
            | ((hdr[13] as u64) << 40u64)
            | ((hdr[14] as u64) << 48u64)
            | ((hdr[15] as u64) << 56u64);
        crate::sysreg::mmio_write64(s.hdr_va, h0);
        crate::sysreg::mmio_write64(s.hdr_va.wrapping_add(8u64), h1);

        let mut stack_chain: [(u64, u32, bool); 4] = [(0u64, 0u32, false); 4];
        let mut stack_len: usize = 0;
        let mut heap_chain: Vec<(u64, u32, bool)> = Vec::new();
        let mut small_va: u64 = 0u64;

        if use_small_slot {
            if s.buf_va == 0u64 {
                self.release_blk_slot(slot);
                self.stats.in_flight.fetch_sub(1);
                self.free_slots.fetch_add(1);
                self.tag_wq.wake_all();
                return Err(ext4::Error::Io);
            }
            small_va = s.buf_va;
            stack_chain[0] = (crate::memory::v2p(s.hdr_va), 16, false);
            if let Some(src) = small_w {
                let n = src.len();
                if n == 0 || n > 4096 {
                    self.release_blk_slot(slot);
                    self.stats.in_flight.fetch_sub(1);
                    self.free_slots.fetch_add(1);
                    self.tag_wq.wake_all();
                    return Err(ext4::Error::Io);
                }
                write_virt_bytes_blk(small_va, src);
                stack_chain[1] = (crate::memory::v2p(small_va), n as u32, false);
                stack_chain[2] = (crate::memory::v2p(s.status_va), 1, true);
                stack_len = 3;
                covered = n;
            } else if let Some(ref dst) = small_r {
                let n = dst.len();
                if n == 0 || n > 4096 {
                    self.release_blk_slot(slot);
                    self.stats.in_flight.fetch_sub(1);
                    self.free_slots.fetch_add(1);
                    self.tag_wq.wake_all();
                    return Err(ext4::Error::Io);
                }
                stack_chain[1] = (crate::memory::v2p(small_va), n as u32, true);
                stack_chain[2] = (crate::memory::v2p(s.status_va), 1, true);
                stack_len = 3;
                covered = n;
            }
        } else if sg.len() <= 1 && dwz.is_none() {
            stack_chain[0] = (crate::memory::v2p(s.hdr_va), 16, false);
            stack_len = 1;
            if sg.len() == 1 {
                stack_chain[1] = sg[0];
                stack_len = 2;
            }
            stack_chain[stack_len] = (crate::memory::v2p(s.status_va), 1, true);
            stack_len += 1;
        } else {
            heap_chain = Vec::with_capacity(sg.len().saturating_add(3));
            heap_chain.push((crate::memory::v2p(s.hdr_va), 16, false));
            if let Some(pl) = dwz {
                let mut dk: usize = 0;
                while dk < 16
                    invariant
                        0 <= dk <= 16,
                    decreases 16 - dk,
                {
                    crate::sysreg::mmio_write8(s.dwz_va.wrapping_add(dk as u64), pl[dk]);
                    dk += 1;
                }
                heap_chain.push((crate::memory::v2p(s.dwz_va), 16, false));
            }
            let mut gi: usize = 0;
            while gi < sg.len()
                invariant
                    0 <= gi <= sg@.len(),
                decreases sg@.len() - gi,
            {
                heap_chain.push(sg[gi]);
                gi += 1;
            }
            heap_chain.push((crate::memory::v2p(s.status_va), 1, true));
        }
        crate::sysreg::mmio_write8(s.status_va, 0xff);
        s.done.store(false);
        crate::sysreg::fence_seq_cst();

        loop {
            let seq = self.done_seq.load();
            {
                let mut qg = self.q.lock_irqsave_inv();
                let sub = if stack_len > 0 && stack_len <= 4 {
                    qg.borrow_mut().submit(&stack_chain[..stack_len])
                } else {
                    qg.borrow_mut().submit(heap_chain.as_slice())
                };
                if let Some(head_id) = sub {
                    if (head_id as usize) < self.head_to_slot.len() {
                        self.head_to_slot[head_id as usize].store_relaxed(slot as u16);
                    }
                    qg.unlock();
                    break;
                }
                qg.unlock();
            }
            self.tag_waiters.fetch_add(1);
            self.tag_wq.wait_until(|| self.done_seq.load() != seq);
            self.tag_waiters.fetch_sub(1);
        }

        // blk-mq style hybrid poll: inspect the VirtIO used-ring index directly in DMA RAM
        // (zero locks, zero MMIO exits) and reap completions immediately via `drain_used()`
        // without waiting for GIC IRQ + context-switch + idle/WFI latency. Yields cleanly to
        // the IRQ waitqueue for slow storage (>150 us).
        if !s.done.load_relaxed() {
            let used_va = self.used_idx_va.load_relaxed();
            let poll_limit_ns: u64 = if ty == T_FLUSH || ty == T_OUT || use_small_slot {
                350_000u64
            } else {
                250_000u64
            };
            let t0 = crate::time::now_ns();
            let mut spins: usize = 0;
            while !s.done.load_relaxed() {
                if used_va != 0u64 && crate::sysreg::mmio_read16(used_va) != self.last_used_hint.load_relaxed() {
                    self.drain_used();
                    if s.done.load_relaxed() {
                        break;
                    }
                }
                #[cfg(not(verus_keep_ghost))]
                core::hint::spin_loop();
                spins = spins.wrapping_add(1);
                if (spins & 63usize) == 0 && crate::time::now_ns().saturating_sub(t0) >= poll_limit_ns {
                    break;
                }
            }
            if !s.done.load_relaxed() {
                let io_wait_t0 = crate::time::now_ns();
                s.waiting.store(true);
                let armed_irq = self.event_idx_ok;
                if armed_irq {
                    let qg = self.q.lock_irqsave_inv();
                    self.irq_waiters.fetch_add(1);
                    let ueva = self.used_event_va.load_relaxed();
                    if ueva != 0u64 {
                        crate::sysreg::mmio_write16(ueva, qg.borrow().last_used());
                    }
                    qg.unlock();
                }
                crate::sysreg::fence_seq_cst();
                if used_va != 0u64 && crate::sysreg::mmio_read16(used_va) != self.last_used_hint.load_relaxed() {
                    self.drain_used();
                }
                if !s.done.load_relaxed() {
                    s.wq.wait_until(|| s.done.load());
                }
                s.waiting.store(false);
                if armed_irq {
                    let qg = self.q.lock_irqsave_inv();
                    if self.irq_waiters.fetch_sub(1) == 1u32 {
                        let ueva = self.used_event_va.load_relaxed();
                        if ueva != 0u64 {
                            crate::sysreg::mmio_write16(ueva, qg.borrow().last_used().wrapping_sub(1u16));
                        }
                    }
                    qg.unlock();
                }
                let io_wait_dt = crate::time::now_ns().saturating_sub(io_wait_t0);
                if io_wait_dt > 0 {
                    crate::psi::record_stall_ns(crate::psi::PsiResource::Io, 0, io_wait_dt, io_wait_dt);
                }
            }
        }
        let st = crate::sysreg::mmio_read8(s.status_va);
        if st == 0 && small_va != 0u64 {
            if let Some(ref mut dst) = small_r {
                read_virt_bytes_blk(small_va, dst);
            }
        }
        self.release_blk_slot(slot);
        self.stats.in_flight.fetch_sub(1);
        self.free_slots.fetch_add(1);
        if self.tag_waiters.load_relaxed() != 0 {
            self.tag_wq.wake_all();
        }
        if st == 0 {
            Ok(covered)
        } else {
            if crate::virtio::status_needs_reset(self.t.status()) {
                self.needs_reset.store(true);
                let _ = self.try_recover();
            }
            Err(ext4::Error::Io)
        }
    }

    pub fn discard(&self, off: u64, len: u64) -> ext4::Result<()> {
        if self.read_only || !self.discard_ok {
            return Err(ext4::Error::Io);
        }
        let Some((start_sec, mut rem_sec)) = blk_validate_range_u64(off, len, self.capacity) else {
            return Err(ext4::Error::Io);
        };
        self.discards.fetch_add(1);
        let mut cur_sec = start_sec;
        while rem_sec > 0
            invariant
                (cur_sec as nat) + (rem_sec as nat) <= (u64::MAX as nat),
            decreases rem_sec,
        {
            let chunk = blk_ctrl_chunk_sectors(rem_sec, self.max_discard_sectors);
            let pl = blk_encode_discard_write_zeroes(cur_sec, chunk, 0);
            if let Err(e) = self.submit_req(T_DISCARD, 0, None, Some(pl), None, None) {
                self.stats.record(BlkOp::Discard, len, false);
                return Err(e);
            }
            cur_sec += chunk as u64;
            rem_sec -= chunk as u64;
        }
        self.stats.record(BlkOp::Discard, len, true);
        Ok(())
    }

    pub fn write_zeroes(&self, off: u64, len: u64, unmap: bool) -> ext4::Result<()> {
        if self.read_only || !self.write_zeroes_ok {
            return Err(ext4::Error::Io);
        }
        let Some((start_sec, mut rem_sec)) = blk_validate_range_u64(off, len, self.capacity) else {
            return Err(ext4::Error::Io);
        };
        let flags = if unmap { VIRTIO_BLK_WRITE_ZEROES_FLAG_UNMAP } else { 0 };
        self.write_zeroes_ops.fetch_add(1);
        let mut cur_sec = start_sec;
        while rem_sec > 0
            invariant
                (cur_sec as nat) + (rem_sec as nat) <= (u64::MAX as nat),
            decreases rem_sec,
        {
            let chunk = blk_ctrl_chunk_sectors(rem_sec, self.max_write_zeroes_sectors);
            let pl = blk_encode_discard_write_zeroes(cur_sec, chunk, flags);
            if let Err(e) = self.submit_req(T_WRITE_ZEROES, 0, None, Some(pl), None, None) {
                self.stats.record(BlkOp::Write, len, false);
                return Err(e);
            }
            cur_sec += chunk as u64;
            rem_sec -= chunk as u64;
        }
        self.stats.record(BlkOp::Write, len, true);
        Ok(())
    }

    /// Reap completed VirtIO used-ring descriptors into `slots[*].done` with zero
    /// heap allocation. Shared by hardirq handler and `blk-mq` direct hybrid poll.
    pub(crate) fn drain_used(&self) {
        let mut wake_slots = [0usize; NUM_TAGS];
        let mut wake_cnt = 0usize;
        let mut woke_any = false;
        let mut used_buf = [(0u16, 0u32); NUM_TAGS];
        {
            let mut qg = self.q.lock_irqsave_inv();
            let n_used = qg.borrow_mut().poll_into(&mut used_buf);
            if n_used > 0 {
                let new_last = qg.borrow().last_used();
                self.last_used_hint.store_relaxed(new_last);
                woke_any = true;
                let mut ui: usize = 0;
                while ui < n_used
                    invariant
                        0 <= ui <= n_used <= NUM_TAGS,
                        wake_cnt <= NUM_TAGS,
                    decreases n_used - ui,
                {
                    let head_id = used_buf[ui].0;
                    if (head_id as usize) < self.head_to_slot.len() {
                        let raw_slot = self.head_to_slot[head_id as usize].swap(u16::MAX);
                        if raw_slot != u16::MAX {
                            let slot = raw_slot as usize;
                            if slot < self.slots.len() {
                                self.slots[slot].done.store(true);
                                if wake_cnt < NUM_TAGS {
                                    wake_slots[wake_cnt] = slot;
                                    wake_cnt += 1;
                                }
                            }
                        }
                    }
                    ui += 1;
                }
                if self.event_idx_ok && self.irq_waiters.load_relaxed() != 0 {
                    let ueva = self.used_event_va.load_relaxed();
                    if ueva != 0u64 {
                        crate::sysreg::mmio_write16(ueva, new_last);
                    }
                }
                self.done_seq.fetch_add(1);
            }
            qg.unlock();
        }
        let mut k: usize = 0;
        while k < wake_cnt
            invariant
                0 <= k <= wake_cnt,
                wake_cnt <= NUM_TAGS,
            decreases wake_cnt - k,
        {
            let sl = wake_slots[k];
            if sl < self.slots.len() && self.slots[sl].waiting.load_relaxed() {
                self.slots[sl].wq.wake_all();
            }
            k += 1;
        }
        if woke_any && self.tag_waiters.load_relaxed() != 0 {
            self.tag_wq.wake_all();
        }
    }
}

struct VirtioBlkIrq;
exec static BLK_IRQ: VirtioBlkIrq = VirtioBlkIrq;

impl crate::gic::IrqHandler for VirtioBlkIrq {
fn handle(&self) {
    let mut stack_devs: [Option<Arc<VirtioBlk>>; 8] = [None, None, None, None, None, None, None, None];
    let mut stack_cnt: usize = 0;
    let mut overflow_devs: Vec<Arc<VirtioBlk>> = Vec::new();
    {
        let dg = DEVS.lock_irqsave();
        let dref = dg.borrow();
        let n = dref.len();
        if n <= 8 {
            let mut i: usize = 0;
            while i < n
                invariant 0 <= i <= n <= 8, n == dref@.len(),
                decreases n - i,
            {
                stack_devs[i] = Some(dref[i].clone());
                i += 1;
            }
            stack_cnt = n;
        } else {
            overflow_devs = dref.clone();
        }
    }
    let total = if stack_cnt > 0 { stack_cnt } else { overflow_devs.len() };
    let mut di: usize = 0;
    while di < total
        invariant
            0 <= di <= total,
            stack_cnt <= 8,
            stack_cnt > 0 ==> total == stack_cnt,
            stack_cnt == 0 ==> total == overflow_devs@.len(),
        decreases total - di,
    {
        let d_ref_opt = if stack_cnt > 0 {
            stack_devs[di].as_ref()
        } else {
            Some(&overflow_devs[di])
        };
        let Some(d) = d_ref_opt else {
            di += 1;
            continue;
        };
        if !d.using_msix.load() {
            let _ = d.t.ack_irq();
        }
        d.drain_used();
        di += 1;
    }
}
}

/// The disk as the filesystem sees it.
pub struct BlkDisk(pub Arc<VirtioBlk>);

impl ext4::Disk for BlkDisk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> ext4::Result<()> {
        if blk_validate_range(off, buf.len(), self.0.capacity).is_none() {
            return Err(ext4::Error::Io);
        }
        if crate::cgroup::throttle_io(254, 0, false, buf.len() as u64).is_err() {
            return Err(ext4::Error::Io);
        }
        let mut done: usize = 0;
        while done < buf.len()
            invariant
                0 <= done <= buf@.len(),
                buf@.len() == old(buf)@.len(),
                (off % SECTOR_SIZE) == 0u64,
                ((done as u64) % SECTOR_SIZE) == 0u64,
                ((buf@.len() as u64) % SECTOR_SIZE) == 0u64,
                (off as nat) + (buf@.len() as nat) <= (u64::MAX as nat),
                (off / SECTOR_SIZE) + ((buf@.len() as u64) / SECTOR_SIZE) <= self.0.capacity,
            decreases buf@.len() - done,
        {
            let (sector, n) = blk_chunk_step(off, done, buf.len(), self.0.capacity);
            if n <= 4096 && !self.0.slots.is_empty() && self.0.slots[0].buf_va != 0u64 {
                match self.0.submit_req(T_IN, sector, None, None, None, Some(&mut buf[done..done + n])) {
                    Ok(0) => {
                        self.0.stats.record(BlkOp::Read, buf.len() as u64, false);
                        return Err(ext4::Error::Io);
                    }
                    Ok(covered) => {
                        if covered > n || (covered & 511) != 0 || done + covered > buf.len() {
                            self.0.stats.record(BlkOp::Read, buf.len() as u64, false);
                            return Err(ext4::Error::Io);
                        }
                        proof {
                            let c64 = covered as u64;
                            assert(((c64 % 512u64) == 0u64) <==> ((c64 & 511u64) == 0u64)) by (bit_vector);
                        }
                        done += covered;
                        continue;
                    }
                    Err(e) => {
                        self.0.stats.record(BlkOp::Read, buf.len() as u64, false);
                        return Err(e);
                    }
                }
            }
            let mut order = dma_order_for_blk(n);
            let mut take = n;
            let dma_va = match crate::memory::alloc_pages(order) {
                Some(va) => va,
                None => {
                    order = 0;
                    take = if n < 4096 { n } else { 4096 };
                    let Some(va0) = crate::memory::alloc_pages(0) else {
                        self.0.stats.record(BlkOp::Read, buf.len() as u64, false);
                        return Err(ext4::Error::Io);
                    };
                    va0
                }
            };
            match self.0.submit_req(T_IN, sector, Some((dma_va, take as u32, true)), None, None, None) {
                Ok(0) => {
                    crate::memory::free_pages(dma_va, order);
                    self.0.stats.record(BlkOp::Read, buf.len() as u64, false);
                    return Err(ext4::Error::Io);
                }
                Ok(covered) => {
                    if covered > take || (covered & 511) != 0 || done + covered > buf.len() {
                        crate::memory::free_pages(dma_va, order);
                        self.0.stats.record(BlkOp::Read, buf.len() as u64, false);
                        return Err(ext4::Error::Io);
                    }
                    read_virt_bytes_blk(dma_va, &mut buf[done..done + covered]);
                    crate::memory::free_pages(dma_va, order);
                    proof {
                        let c64 = covered as u64;
                        assert(((c64 % 512u64) == 0u64) <==> ((c64 & 511u64) == 0u64)) by (bit_vector);
                    }
                    done += covered;
                }
                Err(e) => {
                    crate::memory::free_pages(dma_va, order);
                    self.0.stats.record(BlkOp::Read, buf.len() as u64, false);
                    return Err(e);
                }
            }
        }
        self.0.reads.fetch_add(1);
        self.0.stats.record(BlkOp::Read, buf.len() as u64, true);
        if crate::sched::STARTED.load_relaxed() {
            if let Some(p) = crate::sched::current_process_fast() {
                p.inblock.fetch_add(1);
                p.read_bytes.fetch_add(buf.len() as u64);
            }
        }
        Ok(())
    }

    fn write_at(&self, off: u64, buf: &[u8]) -> ext4::Result<()> {
        if self.0.read_only || blk_validate_range(off, buf.len(), self.0.capacity).is_none() {
            return Err(ext4::Error::Io);
        }
        if crate::cgroup::throttle_io(254, 0, true, buf.len() as u64).is_err() {
            return Err(ext4::Error::Io);
        }
        let mut done: usize = 0;
        while done < buf.len()
            invariant
                0 <= done <= buf@.len(),
                (off % SECTOR_SIZE) == 0u64,
                ((done as u64) % SECTOR_SIZE) == 0u64,
                ((buf@.len() as u64) % SECTOR_SIZE) == 0u64,
                (off as nat) + (buf@.len() as nat) <= (u64::MAX as nat),
                (off / SECTOR_SIZE) + ((buf@.len() as u64) / SECTOR_SIZE) <= self.0.capacity,
            decreases buf@.len() - done,
        {
            let (sector, n) = blk_chunk_step(off, done, buf.len(), self.0.capacity);
            if n <= 4096 && !self.0.slots.is_empty() && self.0.slots[0].buf_va != 0u64 {
                match self.0.submit_req(T_OUT, sector, None, None, Some(&buf[done..done + n]), None) {
                    Ok(0) => {
                        self.0.stats.record(BlkOp::Write, buf.len() as u64, false);
                        return Err(ext4::Error::Io);
                    }
                    Ok(covered) => {
                        if covered > n || (covered & 511) != 0 || done + covered > buf.len() {
                            self.0.stats.record(BlkOp::Write, buf.len() as u64, false);
                            return Err(ext4::Error::Io);
                        }
                        proof {
                            let c64 = covered as u64;
                            assert(((c64 % 512u64) == 0u64) <==> ((c64 & 511u64) == 0u64)) by (bit_vector);
                        }
                        done += covered;
                        continue;
                    }
                    Err(e) => {
                        self.0.stats.record(BlkOp::Write, buf.len() as u64, false);
                        return Err(e);
                    }
                }
            }
            let mut order = dma_order_for_blk(n);
            let mut take = n;
            let dma_va = match crate::memory::alloc_pages(order) {
                Some(va) => va,
                None => {
                    order = 0;
                    take = if n < 4096 { n } else { 4096 };
                    let Some(va0) = crate::memory::alloc_pages(0) else {
                        self.0.stats.record(BlkOp::Write, buf.len() as u64, false);
                        return Err(ext4::Error::Io);
                    };
                    va0
                }
            };
            write_virt_bytes_blk(dma_va, &buf[done..done + take]);
            match self.0.submit_req(T_OUT, sector, Some((dma_va, take as u32, false)), None, None, None) {
                Ok(0) => {
                    crate::memory::free_pages(dma_va, order);
                    self.0.stats.record(BlkOp::Write, buf.len() as u64, false);
                    return Err(ext4::Error::Io);
                }
                Ok(covered) => {
                    crate::memory::free_pages(dma_va, order);
                    if covered > take || (covered & 511) != 0 || done + covered > buf.len() {
                        self.0.stats.record(BlkOp::Write, buf.len() as u64, false);
                        return Err(ext4::Error::Io);
                    }
                    proof {
                        let c64 = covered as u64;
                        assert(((c64 % 512u64) == 0u64) <==> ((c64 & 511u64) == 0u64)) by (bit_vector);
                    }
                    done += covered;
                }
                Err(e) => {
                    crate::memory::free_pages(dma_va, order);
                    self.0.stats.record(BlkOp::Write, buf.len() as u64, false);
                    return Err(e);
                }
            }
        }
        self.0.writes.fetch_add(1);
        self.0.stats.record(BlkOp::Write, buf.len() as u64, true);
        if crate::sched::STARTED.load_relaxed() {
            if let Some(p) = crate::sched::current_process_fast() {
                p.oublock.fetch_add(1);
                p.write_bytes.fetch_add(buf.len() as u64);
            }
        }
        Ok(())
    }

    fn flush(&self) -> ext4::Result<()> {
        self.0.flushes.fetch_add(1);
        let res = if self.0.flush_ok {
            match self.0.submit_req(T_FLUSH, 0, None, None, None, None) {
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            }
        } else {
            Ok(())
        };
        self.0.stats.record(BlkOp::Flush, 0, res.is_ok());
        res
    }

    fn discard(&self, off: u64, len: u64) -> ext4::Result<()> {
        if self.0.discard_ok {
            self.0.discard(off, len)
        } else {
            Ok(())
        }
    }

    fn size_bytes(&self) -> u64 {
        self.0.capacity.saturating_mul(SECTOR_SIZE)
    }
}

} // verus!
