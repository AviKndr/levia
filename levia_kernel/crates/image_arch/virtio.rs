// SPDX-License-Identifier: Apache-2.0
//! Virtio over PCI, the modern (1.0) interface, and split virtqueues.
//! Compare drivers/virtio/virtio_pci_modern_dev.c and virtio_ring.c.
//!
//! The device's registers are found through vendor-specific PCI capabilities
//! (cfg_type 1 common, 2 notify, 3 ISR, 4 device-specific), each naming a BAR
//! and an offset. A split virtqueue is three regions in memory the device
//! reads and writes directly: descriptors, the available ring (driver to
//! device) and the used ring (device to driver). Memory here is identity
//! mapped and physically contiguous per allocation, so an address is an
//! address.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::pci::{self, Dev};
use crate::sysreg::{
    dsb_sy, fence_seq_cst, mmio_read, mmio_read16, mmio_read8, mmio_write, mmio_write16,
    mmio_write64, mmio_write8, spin_loop_hint,
};
use alloc::vec::Vec;
use sync::hooks::AtomicU64Cell;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;

verus! {

pub const VENDOR: u16 = 0x1af4;
const CAP_VENDOR: u8 = 0x09;
const COMMON: u8 = 1;
const NOTIFY: u8 = 2;
const ISR: u8 = 3;
const DEVICE: u8 = 4;

// common configuration, virtio 1.0 section 4.1.4.3
const DEVICE_FEATURE_SELECT: u64 = 0x00;
const DEVICE_FEATURE: u64 = 0x04;
const DRIVER_FEATURE_SELECT: u64 = 0x08;
const DRIVER_FEATURE: u64 = 0x0c;
const CONFIG_MSIX_VECTOR: u64 = 0x10;
const DEVICE_STATUS: u64 = 0x14;
const QUEUE_SELECT: u64 = 0x16;
const QUEUE_SIZE: u64 = 0x18;
const QUEUE_MSIX_VECTOR: u64 = 0x1a;
const QUEUE_ENABLE: u64 = 0x1c;
const QUEUE_NOTIFY_OFF: u64 = 0x1e;
const QUEUE_DESC: u64 = 0x20;
const QUEUE_DRIVER: u64 = 0x28;
const QUEUE_DEVICE: u64 = 0x30;

pub const STATUS_ACK: u8 = 1;
pub const STATUS_DRIVER: u8 = 2;
pub const STATUS_DRIVER_OK: u8 = 4;
pub const STATUS_FEATURES_OK: u8 = 8;
pub const STATUS_NEEDS_RESET: u8 = 0x40;
pub const STATUS_FAILED: u8 = 0x80;
pub const F_EVENT_IDX: u64 = 1 << 29;
pub const F_VERSION_1: u64 = 1 << 32;

// virtio-mmio v1/v2 registers (VirtIO spec §4.2)
pub const MMIO_MAGIC_VALUE: u64 = 0x000;
pub const MMIO_MAGIC_EXPECTED: u32 = 0x7472_6976;
pub const MMIO_VERSION: u64 = 0x004;
pub const MMIO_DEVICE_ID: u64 = 0x008;
pub const MMIO_VENDOR_ID: u64 = 0x00c;
pub const MMIO_DEVICE_FEATURES: u64 = 0x010;
pub const MMIO_DEVICE_FEATURES_SEL: u64 = 0x014;
pub const MMIO_DRIVER_FEATURES: u64 = 0x020;
pub const MMIO_DRIVER_FEATURES_SEL: u64 = 0x024;
pub const MMIO_GUEST_PAGE_SIZE: u64 = 0x028;
pub const MMIO_QUEUE_SEL: u64 = 0x030;
pub const MMIO_QUEUE_NUM_MAX: u64 = 0x034;
pub const MMIO_QUEUE_NUM: u64 = 0x038;
pub const MMIO_QUEUE_ALIGN: u64 = 0x03c;
pub const MMIO_QUEUE_PFN: u64 = 0x040;
pub const MMIO_QUEUE_READY: u64 = 0x044;
pub const MMIO_QUEUE_NOTIFY: u64 = 0x050;
pub const MMIO_INTERRUPT_STATUS: u64 = 0x060;
pub const MMIO_INTERRUPT_ACK: u64 = 0x064;
pub const MMIO_STATUS: u64 = 0x070;
pub const MMIO_QUEUE_DESC_LOW: u64 = 0x080;
pub const MMIO_QUEUE_DESC_HIGH: u64 = 0x084;
pub const MMIO_QUEUE_AVAIL_LOW: u64 = 0x090;
pub const MMIO_QUEUE_AVAIL_HIGH: u64 = 0x094;
pub const MMIO_QUEUE_USED_LOW: u64 = 0x0a0;
pub const MMIO_QUEUE_USED_HIGH: u64 = 0x0a4;
pub const MMIO_CONFIG: u64 = 0x100;

// Legacy PCI BAR0 registers (VirtIO 0.9.5)
pub const LEGACY_DEV_FEATURES: u64 = 0x00;
pub const LEGACY_DRV_FEATURES: u64 = 0x04;
pub const LEGACY_QUEUE_PFN: u64 = 0x08;
pub const LEGACY_QUEUE_NUM: u64 = 0x0c;
pub const LEGACY_QUEUE_SEL: u64 = 0x0e;
pub const LEGACY_QUEUE_NOTIFY: u64 = 0x10;
pub const LEGACY_STATUS: u64 = 0x12;
pub const LEGACY_ISR: u64 = 0x13;
pub const LEGACY_CONFIG_NO_MSIX: u64 = 0x14;
pub const LEGACY_CONFIG_MSIX: u64 = 0x18;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TransportKind {
    ModernPci,
    LegacyPci,
    MmioV1,
    MmioV2,
}

pub fn mmio_header_valid(magic: u32, version: u32, device_id: u32) -> (ok: bool)
    ensures ok <==> (magic == MMIO_MAGIC_EXPECTED && (version == 1u32 || version == 2u32) && device_id != 0u32),
{
    magic == MMIO_MAGIC_EXPECTED && (version == 1 || version == 2) && device_id != 0
}

pub fn status_needs_reset(status: u8) -> (bad: bool)
    ensures bad <==> ((status & STATUS_NEEDS_RESET) != 0u8 || (status & STATUS_FAILED) != 0u8),
{
    (status & STATUS_NEEDS_RESET) != 0 || (status & STATUS_FAILED) != 0
}

pub fn legacy_pci_device_id(pci_dev: u16) -> (vid: u32) {
    if pci_dev >= 0x1040 {
        (pci_dev - 0x1040) as u32
    } else {
        match pci_dev {
            0x1000 => 1,
            0x1001 => 2,
            0x1002 => 5,
            0x1003 => 3,
            0x1004 => 8,
            0x1005 => 4,
            0x1009 => 9,
            0x1012 => 18,
            _ => 0,
        }
    }
}

pub const DESC_NEXT: u16 = 1;
pub const DESC_WRITE: u16 = 2;
pub const VQ_MAX_SIZE: u16 = 32768;

pub open spec fn spec_is_pow2_u16(x: u16) -> bool {
    x > 0u16 && (x & ((x - 1u16) as u16)) == 0u16
}

pub open spec fn spec_ring_slot(idx: u16, qsize: u16) -> u16 {
    (idx & ((qsize - 1u16) as u16)) as u16
}

pub proof fn lemma_pow2_mul2(x: u16)
    requires
        spec_is_pow2_u16(x),
        x <= 16384u16,
    ensures
        spec_is_pow2_u16((x * 2u16) as u16),
{
    let y = (x * 2u16) as u16;
    assert(y > 0u16 && (y & ((y - 1u16) as u16)) == 0u16) by (bit_vector)
        requires
            x > 0u16,
            (x & ((x - 1u16) as u16)) == 0u16,
            x <= 16384u16,
            y == (x * 2u16) as u16;
}

pub proof fn lemma_ring_slot_equiv_and_wrap(idx: u16, qsize: u16)
    requires
        spec_is_pow2_u16(qsize),
        qsize <= VQ_MAX_SIZE,
    ensures
        spec_ring_slot(idx, qsize) < qsize,
        (spec_ring_slot(idx, qsize) as nat) == (idx as nat) % (qsize as nat),
        (spec_ring_slot(idx.wrapping_add(1u16), qsize) as nat)
            == ((spec_ring_slot(idx, qsize) as nat) + 1) % (qsize as nat),
{
    let m = (qsize - 1u16) as u16;
    let s = (idx & m) as u16;
    let next_idx = idx.wrapping_add(1u16);
    let ns = (next_idx & m) as u16;
    assert(s < qsize && (s as u32) == (idx as u32) % (qsize as u32)) by (bit_vector)
        requires
            qsize > 0u16,
            qsize <= 32768u16,
            m == (qsize - 1u16) as u16,
            (qsize & m) == 0u16,
            s == (idx & m) as u16;
    assert((ns as u32) == (((s as u32) + 1u32) as u32) % (qsize as u32)) by (bit_vector)
        requires
            qsize > 0u16,
            qsize <= 32768u16,
            m == (qsize - 1u16) as u16,
            (qsize & m) == 0u16,
            s < qsize,
            s == (idx & m) as u16,
            next_idx == idx.wrapping_add(1u16),
            ns == (next_idx & m) as u16;
}

pub fn clamp_vq_size(dev_max: u16, req_max: u16) -> (res: Option<u16>)
    ensures
        res.is_some() <==> (dev_max > 0u16 && req_max > 0u16),
        res.is_some() ==> ({
            let sz = res.unwrap();
            spec_is_pow2_u16(sz)
                && sz <= VQ_MAX_SIZE
                && sz <= dev_max
                && sz <= req_max
        }),
{
    if dev_max == 0 || req_max == 0 {
        return None;
    }
    let m0 = if dev_max < req_max { dev_max } else { req_max };
    let m = if m0 > VQ_MAX_SIZE { VQ_MAX_SIZE } else { m0 };
    let mut sz: u16 = 1;
    proof {
        assert(spec_is_pow2_u16(1u16)) by (bit_vector);
    }
    while sz <= m / 2
        invariant
            1u16 <= sz && sz <= m && m <= VQ_MAX_SIZE,
            spec_is_pow2_u16(sz),
        decreases m - sz,
    {
        proof {
            lemma_pow2_mul2(sz);
        }
        sz = sz * 2;
    }
    Some(sz)
}

pub fn ring_slot(idx: u16, qsize: u16) -> (slot: u16)
    requires
        spec_is_pow2_u16(qsize),
        qsize <= VQ_MAX_SIZE,
    ensures
        slot < qsize,
        slot == spec_ring_slot(idx, qsize),
        (slot as nat) == (idx as nat) % (qsize as nat),
{
    let slot = idx & (qsize - 1);
    proof {
        lemma_ring_slot_equiv_and_wrap(idx, qsize);
    }
    slot
}

#[derive(Clone, Copy)]
pub struct VqLayout {
    pub size: u16,
    pub desc_bytes: u64,
    pub avail_off: u64,
    pub used_off: u64,
    pub total_bytes: u64,
    pub order: usize,
    pub alloc_bytes: u64,
}

pub fn compute_vq_layout(size: u16) -> (res: VqLayout)
    requires
        spec_is_pow2_u16(size),
        size <= VQ_MAX_SIZE,
    ensures
        res.size == size,
        res.desc_bytes == 16u64 * (size as u64),
        res.avail_off == res.desc_bytes,
        res.avail_off + 6u64 + 2u64 * (size as u64) <= res.used_off,
        (res.used_off % 4u64) == 0u64,
        res.total_bytes == res.used_off + 6u64 + 8u64 * (size as u64),
        res.total_bytes <= res.alloc_bytes,
        res.order <= 12usize,
        res.alloc_bytes == (4096u64 << (res.order as u64)),
{
    let desc_bytes = 16u64 * size as u64;
    let avail_off = desc_bytes;
    let avail_end = avail_off + 6 + 2 * size as u64;
    let used_off = (avail_end + 3) & !3u64;
    proof {
        assert(avail_end <= used_off && used_off <= avail_end + 3u64 && (used_off % 4u64) == 0u64)
            by (bit_vector)
            requires
                avail_end <= 1_000_000u64,
                used_off == (((avail_end + 3u64) as u64) & !3u64);
    }
    let total_bytes = used_off + 6 + 8 * size as u64;
    let pages = (total_bytes + 4095) / 4096;
    let mut order: usize = 0;
    let mut alloc_pages: u64 = 1;
    proof {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    }
    while alloc_pages < pages && order < 12
        invariant
            0usize <= order && order <= 12usize,
            alloc_pages == (1u64 << (order as u64)),
            pages <= 250u64,
        decreases 12usize - order,
    {
        proof {
            let next_o = (order + 1usize) as u64;
            assert((((1u64 << (order as u64)) * 2u64) as u64) == (1u64 << next_o)) by (bit_vector)
                requires order < 12usize, next_o == (order + 1usize) as u64;
        }
        alloc_pages = alloc_pages * 2;
        order = order + 1;
    }
    let alloc_bytes = 4096u64 << (order as u64);
    proof {
        let ord64 = order as u64;
        assert((1u64 << 12u64) == 4096u64) by (bit_vector);
        assert((1u64 << ord64) <= 4096u64) by (bit_vector)
            requires ord64 <= 12u64;
        assert((4096u64 << ord64) == ((4096u64 * (1u64 << ord64)) as u64)) by (bit_vector)
            requires ord64 <= 12u64;
        assert(alloc_bytes == (alloc_pages as nat) * 4096nat);
        assert(alloc_pages >= pages);
        assert(total_bytes <= pages * 4096u64);
        assert(pages * 4096u64 <= alloc_pages * 4096u64) by (nonlinear_arith)
            requires pages <= alloc_pages;
    }
    VqLayout { size, desc_bytes, avail_off, used_off, total_bytes, order, alloc_bytes }
}

pub fn compute_legacy_vq_layout(size: u16) -> (res: VqLayout)
    requires
        spec_is_pow2_u16(size),
        size <= VQ_MAX_SIZE,
    ensures
        res.size == size,
        res.desc_bytes == 16u64 * (size as u64),
        res.avail_off == res.desc_bytes,
        res.avail_off + 6u64 + 2u64 * (size as u64) <= res.used_off,
        (res.used_off % 4096u64) == 0u64,
        res.total_bytes == res.used_off + 6u64 + 8u64 * (size as u64),
        res.total_bytes <= res.alloc_bytes,
        res.order <= 12usize,
        res.alloc_bytes == (4096u64 << (res.order as u64)),
{
    let desc_bytes = 16u64 * size as u64;
    let avail_off = desc_bytes;
    let avail_end = avail_off + 6 + 2 * size as u64;
    let used_off = (avail_end + 4095) & !4095u64;
    proof {
        assert(avail_end <= used_off && used_off <= avail_end + 4095u64 && (used_off % 4096u64) == 0u64)
            by (bit_vector)
            requires
                avail_end <= 1_000_000u64,
                used_off == (((avail_end + 4095u64) as u64) & !4095u64);
    }
    let total_bytes = used_off + 6 + 8 * size as u64;
    let pages = (total_bytes + 4095) / 4096;
    let mut order: usize = 0;
    let mut alloc_pages: u64 = 1;
    proof {
        assert((1u64 << 0u64) == 1u64) by (bit_vector);
    }
    while alloc_pages < pages && order < 12
        invariant
            0usize <= order && order <= 12usize,
            alloc_pages == (1u64 << (order as u64)),
            pages <= 250u64,
        decreases 12usize - order,
    {
        proof {
            let next_o = (order + 1usize) as u64;
            assert((((1u64 << (order as u64)) * 2u64) as u64) == (1u64 << next_o)) by (bit_vector)
                requires order < 12usize, next_o == (order + 1usize) as u64;
        }
        alloc_pages = alloc_pages * 2;
        order = order + 1;
    }
    let alloc_bytes = 4096u64 << (order as u64);
    proof {
        let ord64 = order as u64;
        assert((1u64 << 12u64) == 4096u64) by (bit_vector);
        assert((1u64 << ord64) <= 4096u64) by (bit_vector)
            requires ord64 <= 12u64;
        assert((4096u64 << ord64) == ((4096u64 * (1u64 << ord64)) as u64)) by (bit_vector)
            requires ord64 <= 12u64;
        assert(alloc_bytes == (alloc_pages as nat) * 4096nat);
        assert(alloc_pages >= pages);
        assert(total_bytes <= pages * 4096u64);
        assert(pages * 4096u64 <= alloc_pages * 4096u64) by (nonlinear_arith)
            requires pages <= alloc_pages;
    }
    VqLayout { size, desc_bytes, avail_off, used_off, total_bytes, order, alloc_bytes }
}

pub open spec fn spec_count_true(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0nat
    } else {
        (if s[s.len() - 1] { 1nat } else { 0nat }) + spec_count_true(s.drop_last())
    }
}

pub proof fn lemma_count_true_all_false(s: Seq<bool>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !s[i],
    ensures
        spec_count_true(s) == 0nat,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_true_all_false(s.drop_last());
    }
}

pub proof fn lemma_count_true_bounds(s: Seq<bool>)
    ensures
        spec_count_true(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_true_bounds(s.drop_last());
    }
}

pub proof fn lemma_count_true_update(s: Seq<bool>, idx: int, val: bool)
    requires
        0 <= idx < s.len(),
    ensures
        s[idx] == val ==> spec_count_true(s.update(idx, val)) == spec_count_true(s),
        (!s[idx] && val) ==> spec_count_true(s.update(idx, val)) == spec_count_true(s) + 1nat,
        (s[idx] && !val) ==> (spec_count_true(s) >= 1nat && spec_count_true(s.update(idx, val)) + 1nat == spec_count_true(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        if idx == s.len() - 1 {
            assert(s.update(idx, val).drop_last() =~= s.drop_last());
        } else {
            lemma_count_true_update(s.drop_last(), idx, val);
            assert(s.update(idx, val).drop_last() =~= s.drop_last().update(idx, val));
        }
    }
}

pub proof fn lemma_count_true_has_true(s: Seq<bool>, idx: int)
    requires
        0 <= idx < s.len(),
        s[idx],
    ensures
        spec_count_true(s) >= 1nat,
    decreases s.len(),
{
    if idx < s.len() - 1 {
        lemma_count_true_has_true(s.drop_last(), idx);
    }
}

pub struct VqRing {
    pub size: u16,
    pub free: Vec<u16>,
    pub in_use: Vec<bool>,
    pub last_used: u16,
}

impl VqRing {
    pub open spec fn wf(&self) -> bool {
        spec_is_pow2_u16(self.size)
            && self.size <= VQ_MAX_SIZE
            && self.in_use@.len() == self.size as int
            && self.free@.len() + spec_count_true(self.in_use@) == self.size as nat
            && (forall|k: int| 0 <= k < self.free@.len() ==> (
                self.free@[k] < self.size && !self.in_use@[self.free@[k] as int]
            ))
            && (forall|i: int, j: int| 0 <= i < j < self.free@.len() ==> self.free@[i] != self.free@[j])
    }

    pub fn new(size: u16) -> (res: VqRing)
        requires
            spec_is_pow2_u16(size),
            size <= VQ_MAX_SIZE,
        ensures
            res.wf(),
            res.size == size,
            res.free@.len() == size as int,
            res.last_used == 0u16,
    {
        let n = size as usize;
        let mut in_use: Vec<bool> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                0usize <= i <= n,
                n == size as usize,
                in_use@.len() == i as int,
                forall|k: int| 0 <= k < i ==> !in_use@[k],
            decreases n - i,
        {
            in_use.push(false);
            i += 1;
        }
        let mut free: Vec<u16> = Vec::with_capacity(n);
        let mut k: u16 = size;
        while k > 0
            invariant
                0u16 <= k <= size,
                free@.len() == (size - k) as int,
                forall|m: int| 0 <= m < free@.len() ==> free@[m] == (size - 1 - m) as u16,
            decreases k,
        {
            k -= 1;
            free.push(k);
        }
        proof {
            lemma_count_true_all_false(in_use@);
        }
        VqRing { size, free, in_use, last_used: 0 }
    }

    pub fn alloc_chain(&mut self, count: usize) -> (ids: Option<Vec<u16>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).size == old(self).size,
            final(self).last_used == old(self).last_used,
            ids.is_some() <==> (1usize <= count && count <= old(self).free@.len()),
            ids.is_some() ==> ({
                let v = ids.unwrap();
                v@.len() == count
                    && v@.len() <= final(self).size as int
                    && final(self).free@.len() + count == old(self).free@.len()
                    && (forall|k: int| 0 <= k < v@.len() ==> (v@[k] < final(self).size && final(self).in_use@[v@[k] as int]))
                    && (forall|a: int, b: int| 0 <= a < b < v@.len() ==> v@[a] != v@[b])
            }),
            ids.is_none() ==> *final(self) == *old(self),
    {
        if count == 0 || self.free.len() < count {
            return None;
        }
        let mut ids: Vec<u16> = Vec::with_capacity(count);
        let mut k: usize = 0;
        while k < count
            invariant
                0usize <= k <= count,
                self.wf(),
                self.size == old(self).size,
                self.last_used == old(self).last_used,
                self.free@.len() + k == old(self).free@.len(),
                self.free@.len() >= count - k,
                ids@.len() == k as int,
                forall|m: int| 0 <= m < k ==> (ids@[m] < self.size && self.in_use@[ids@[m] as int]),
                forall|a: int, b: int| 0 <= a < b < k ==> ids@[a] != ids@[b],
            decreases count - k,
        {
            let d = self.free.pop().unwrap();
            proof {
                lemma_count_true_update(self.in_use@, d as int, true);
            }
            vfs::vops::vec_set(&mut self.in_use, d as usize, true);
            ids.push(d);
            k += 1;
        }
        proof {
            lemma_count_true_bounds(self.in_use@);
        }
        Some(ids)
    }

    pub fn free_desc(&mut self, d: u16) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).size == old(self).size,
            final(self).last_used == old(self).last_used,
            ok <==> (d < old(self).size && old(self).in_use@[d as int]),
            ok ==> (!final(self).in_use@[d as int] && final(self).free@.len() == old(self).free@.len() + 1),
            !ok ==> (final(self).free@ == old(self).free@ && final(self).in_use@ == old(self).in_use@),
    {
        if d >= self.size {
            return false;
        }
        if !self.in_use[d as usize] {
            return false;
        }
        proof {
            lemma_count_true_has_true(self.in_use@, d as int);
            lemma_count_true_update(self.in_use@, d as int, false);
        }
        vfs::vops::vec_set(&mut self.in_use, d as usize, false);
        self.free.push(d);
        true
    }
}

fn lo32(v: u64) -> (r: u32) {
    proof {
        assert((v & 0xffff_ffffu64) <= 0xffff_ffffu64) by (bit_vector);
    }
    (v & 0xffff_ffffu64) as u32
}

fn hi32(v: u64) -> (r: u32) {
    proof {
        assert((v >> 32u64) <= 0xffff_ffffu64) by (bit_vector);
    }
    (v >> 32u64) as u32
}

exec static ACTIVE_VIRTIO_CLASS: LockClass = LockClass::new("virtio_active");
exec static ACTIVE_VIRTIO: SpinLock<Vec<(TransportKind, u64)>> =
    SpinLock::new(&ACTIVE_VIRTIO_CLASS, Vec::new());

fn contains_common(src: &Vec<(TransportKind, u64)>, common: u64) -> bool {
    let n = src.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
        decreases n - i,
    {
        if src[i].1 == common {
            return true;
        }
        i += 1;
    }
    false
}

fn copy_transports(src: &Vec<(TransportKind, u64)>) -> Vec<(TransportKind, u64)> {
    let n = src.len();
    let mut out = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
        decreases n - i,
    {
        out.push(src[i]);
        i += 1;
    }
    out
}

fn register_transport(kind: TransportKind, common: u64) {
    if common == 0 {
        return;
    }
    let mut g = ACTIVE_VIRTIO.lock_irqsave();
    if contains_common(&*g, common) {
        return;
    }
    g.push((kind, common));
}

/// Reset every registered VirtIO transport so no DMA or interrupts survive kexec.
pub fn quiesce_all() {
    let list: Vec<(TransportKind, u64)> = {
        let g = ACTIVE_VIRTIO.lock_irqsave();
        copy_transports(&*g)
    };
    let mut i: usize = 0;
    let n = list.len();
    while i < n
        invariant
            0 <= i <= n,
            n == list@.len(),
        decreases n - i,
    {
        let (kind, common) = list[i];
        match kind {
            TransportKind::ModernPci => mmio_write8(common.wrapping_add(DEVICE_STATUS), 0),
            TransportKind::LegacyPci => mmio_write8(common.wrapping_add(LEGACY_STATUS), 0),
            TransportKind::MmioV1 | TransportKind::MmioV2 => {
                mmio_write(common.wrapping_add(MMIO_STATUS), 0);
            }
        }
        let mut wait: usize = 0;
        while wait < 100_000
            invariant
                0 <= wait <= 100_000,
            decreases 100_000usize - wait,
        {
            let st: u32 = match kind {
                TransportKind::ModernPci => mmio_read8(common.wrapping_add(DEVICE_STATUS)) as u32,
                TransportKind::LegacyPci => mmio_read8(common.wrapping_add(LEGACY_STATUS)) as u32,
                TransportKind::MmioV1 | TransportKind::MmioV2 => {
                    mmio_read(common.wrapping_add(MMIO_STATUS)) & 0xffu32
                }
            };
            if st == 0 {
                break;
            }
            spin_loop_hint();
            wait += 1;
        }
        i += 1;
    }
    dsb_sy();
}

/// Linux vp_modern_map_capability() minimum lengths per virtio-pci cap type.
pub fn cap_min_len(kind: u8) -> (n: u64)
    ensures
        kind == 1u8 ==> n == 0x38u64,
        kind == 2u8 ==> n == 2u64,
        kind == 3u8 ==> n == 1u64,
{
    if kind == COMMON {
        0x38
    } else if kind == NOTIFY {
        2
    } else if kind == ISR {
        1
    } else {
        0
    }
}

/// The 2-byte notify register for queue_notify_off `noff` lies inside the
/// notify capability: noff * multiplier + 2 <= notify_len.
pub fn notify_in_bounds(noff: u16, mult: u32, notify_len: u64) -> (ok: bool)
    ensures
        ok ==> (noff as int) * (mult as int) + 2 <= notify_len as int,
{
    match (noff as u64).checked_mul(mult as u64) {
        Some(o) => o <= notify_len && notify_len - o >= 2,
        None => false,
    }
}

pub struct Transport {
    pub common: u64,
    pub notify: u64,
    pub notify_mult: u32,
    /// Length of the modern-PCI notify capability region (0 for other kinds).
    pub notify_len: u64,
    pub isr: u64,
    pub device: u64,
    pub irq: u32,
    pub msix_irqs: Vec<u32>,
    pub kind: TransportKind,
    pub device_id: u32,
    pub mmio_pa: u64,
    pub features: AtomicU64Cell,
}

impl Transport {
    /// Probe a `virtio-mmio` v1 or v2 transport at physical address `pa`.
    pub fn new_mmio(pa: u64, size: u64, irq: u32) -> Option<Transport> {
        let map_sz = if size > 0x1000u64 { size } else { 0x1000u64 };
        let va = match crate::highmap::ioremap(pa, map_sz) {
            Some(v) => v,
            None => return None,
        };
        if va > u64::MAX - 0x200u64 {
            return None;
        }
        let magic = mmio_read(va + MMIO_MAGIC_VALUE);
        let version = mmio_read(va + MMIO_VERSION);
        let device_id = mmio_read(va + MMIO_DEVICE_ID);
        if !mmio_header_valid(magic, version, device_id) {
            return None;
        }
        if version == 1 {
            mmio_write(va + MMIO_GUEST_PAGE_SIZE, 4096);
        }
        let kind = if version == 1 { TransportKind::MmioV1 } else { TransportKind::MmioV2 };
        register_transport(kind, va);
        Some(Transport {
            common: va,
            notify: va + MMIO_QUEUE_NOTIFY,
            notify_mult: 0,
            notify_len: 0,
            isr: va + MMIO_INTERRUPT_STATUS,
            device: va + MMIO_CONFIG,
            irq,
            msix_irqs: Vec::new(),
            kind,
            device_id,
            mmio_pa: pa,
            features: AtomicU64Cell::new(0),
        })
    }

    pub fn status(&self) -> u8 {
        match self.kind {
            TransportKind::ModernPci => mmio_read8(self.common.wrapping_add(DEVICE_STATUS)),
            TransportKind::LegacyPci => mmio_read8(self.common.wrapping_add(LEGACY_STATUS)),
            TransportKind::MmioV1 | TransportKind::MmioV2 => {
                let st = mmio_read(self.common.wrapping_add(MMIO_STATUS));
                proof {
                    assert((st & 0xffu32) <= 0xffu32) by (bit_vector);
                }
                (st & 0xffu32) as u8
            }
        }
    }

    pub fn set_status(&self, s: u8) {
        match self.kind {
            TransportKind::ModernPci => mmio_write8(self.common.wrapping_add(DEVICE_STATUS), s),
            TransportKind::LegacyPci => mmio_write8(self.common.wrapping_add(LEGACY_STATUS), s),
            TransportKind::MmioV1 | TransportKind::MmioV2 => {
                mmio_write(self.common.wrapping_add(MMIO_STATUS), s as u32)
            }
        }
    }

    /// Reset, acknowledge, negotiate `wanted` features across modern PCI, legacy PCI, and virtio-mmio v1/v2.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn negotiate(&self, wanted: u64) -> Option<u64> {
        self.set_status(0);
        while self.status() != 0 {
            spin_loop_hint();
        }
        self.set_status(STATUS_ACK);
        self.set_status(STATUS_ACK | STATUS_DRIVER);
        let have = match self.kind {
            TransportKind::ModernPci => {
                mmio_write(self.common.wrapping_add(DEVICE_FEATURE_SELECT), 0);
                let lo = mmio_read(self.common.wrapping_add(DEVICE_FEATURE)) as u64;
                mmio_write(self.common.wrapping_add(DEVICE_FEATURE_SELECT), 1);
                let hi = mmio_read(self.common.wrapping_add(DEVICE_FEATURE)) as u64;
                let h = (lo | (hi << 32)) & (wanted | F_VERSION_1);
                if (h & F_VERSION_1) == 0 {
                    return None;
                }
                mmio_write(self.common.wrapping_add(DRIVER_FEATURE_SELECT), 0);
                mmio_write(self.common.wrapping_add(DRIVER_FEATURE), lo32(h));
                mmio_write(self.common.wrapping_add(DRIVER_FEATURE_SELECT), 1);
                mmio_write(self.common.wrapping_add(DRIVER_FEATURE), hi32(h));
                self.set_status(STATUS_ACK | STATUS_DRIVER | STATUS_FEATURES_OK);
                if (self.status() & STATUS_FEATURES_OK) == 0 {
                    return None;
                }
                h
            }
            TransportKind::MmioV2 => {
                mmio_write(self.common.wrapping_add(MMIO_DEVICE_FEATURES_SEL), 0);
                let lo = mmio_read(self.common.wrapping_add(MMIO_DEVICE_FEATURES)) as u64;
                mmio_write(self.common.wrapping_add(MMIO_DEVICE_FEATURES_SEL), 1);
                let hi = mmio_read(self.common.wrapping_add(MMIO_DEVICE_FEATURES)) as u64;
                let h = (lo | (hi << 32)) & (wanted | F_VERSION_1);
                if (h & F_VERSION_1) == 0 {
                    return None;
                }
                mmio_write(self.common.wrapping_add(MMIO_DRIVER_FEATURES_SEL), 0);
                mmio_write(self.common.wrapping_add(MMIO_DRIVER_FEATURES), lo32(h));
                mmio_write(self.common.wrapping_add(MMIO_DRIVER_FEATURES_SEL), 1);
                mmio_write(self.common.wrapping_add(MMIO_DRIVER_FEATURES), hi32(h));
                self.set_status(STATUS_ACK | STATUS_DRIVER | STATUS_FEATURES_OK);
                if (self.status() & STATUS_FEATURES_OK) == 0 {
                    return None;
                }
                h
            }
            TransportKind::MmioV1 => {
                mmio_write(self.common.wrapping_add(MMIO_GUEST_PAGE_SIZE), 4096);
                mmio_write(self.common.wrapping_add(MMIO_DEVICE_FEATURES_SEL), 0);
                let lo = mmio_read(self.common.wrapping_add(MMIO_DEVICE_FEATURES)) as u64;
                let h = lo & (wanted & 0xffff_ffff);
                mmio_write(self.common.wrapping_add(MMIO_DRIVER_FEATURES_SEL), 0);
                mmio_write(self.common.wrapping_add(MMIO_DRIVER_FEATURES), lo32(h));
                h
            }
            TransportKind::LegacyPci => {
                let lo = mmio_read(self.common.wrapping_add(LEGACY_DEV_FEATURES)) as u64;
                let h = lo & (wanted & 0xffff_ffff);
                mmio_write(self.common.wrapping_add(LEGACY_DRV_FEATURES), lo32(h));
                h
            }
        };
        self.features.store(have);
        Some(have)
    }

    pub fn driver_ok(&self) {
        let base = match self.kind {
            TransportKind::ModernPci | TransportKind::MmioV2 => {
                STATUS_ACK | STATUS_DRIVER | STATUS_FEATURES_OK | STATUS_DRIVER_OK
            }
            TransportKind::MmioV1 | TransportKind::LegacyPci => {
                STATUS_ACK | STATUS_DRIVER | STATUS_DRIVER_OK
            }
        };
        self.set_status(base);
    }

    /// Detect `DEVICE_NEEDS_RESET` / `FAILED` status and attempt full device reset + feature re-negotiation.
    pub fn recover_if_needed(&self, wanted: u64) -> bool {
        let st = self.status();
        if !status_needs_reset(st) {
            return false;
        }
        let ok = self.negotiate(wanted).is_some();
        if ok {
            self.driver_ok();
        }
        ok
    }

    /// Read and acknowledge the interrupt status.
    pub fn ack_irq(&self) -> u8 {
        match self.kind {
            TransportKind::ModernPci | TransportKind::LegacyPci => mmio_read8(self.isr),
            TransportKind::MmioV1 | TransportKind::MmioV2 => {
                let s = mmio_read(self.isr);
                if s != 0 {
                    mmio_write(self.common.wrapping_add(MMIO_INTERRUPT_ACK), s);
                }
                proof {
                    assert((s & 0xffu32) <= 0xffu32) by (bit_vector);
                }
                (s & 0xffu32) as u8
            }
        }
    }

    pub fn device_read32(&self, off: u64) -> u32 {
        mmio_read(self.device.wrapping_add(off))
    }

    pub fn device_write32(&self, off: u64, v: u32) {
        mmio_write(self.device.wrapping_add(off), v);
    }

    pub fn device_read16(&self, off: u64) -> u16 {
        mmio_read16(self.device.wrapping_add(off))
    }

    pub fn device_read8(&self, off: u64) -> u8 {
        mmio_read8(self.device.wrapping_add(off))
    }
}

/// A split virtqueue.
pub struct Queue {
    pub size: u16,
    desc: u64,
    avail: u64,
    used: u64,
    notify_addr: u64,
    notify_mmio_le32: bool,
    pub index: u16,
    ring: VqRing,
}

impl Queue {
    pub fn queue_size(&self) -> (s: u16)
        ensures
            s == self.spec_size(),
    {
        self.size
    }

    pub closed spec fn spec_size(&self) -> u16 {
        self.size
    }

    pub closed spec fn spec_index(&self) -> u16 {
        self.index
    }

    pub closed spec fn spec_desc(&self) -> u64 {
        self.desc
    }

    pub closed spec fn spec_avail(&self) -> u64 {
        self.avail
    }

    pub closed spec fn spec_used(&self) -> u64 {
        self.used
    }

    pub closed spec fn spec_ring(&self) -> VqRing {
        self.ring
    }

    pub closed spec fn spec_wf(&self) -> bool {
        self.ring.wf()
            && self.size == self.ring.size
            && spec_is_pow2_u16(self.size)
            && self.size <= VQ_MAX_SIZE
            && self.desc <= u64::MAX - (16u64 * (self.size as u64))
            && self.avail >= self.desc + 16u64 * (self.size as u64)
            && self.avail <= u64::MAX - (6u64 + 2u64 * (self.size as u64))
            && self.used >= self.avail + 6u64 + 2u64 * (self.size as u64)
            && self.used <= u64::MAX - (6u64 + 8u64 * (self.size as u64))
    }

    /// Set up queue `index` with at most `max` entries across modern, legacy PCI, or MMIO v1/v2.
    pub fn new(t: &Transport, index: u16, max: u16) -> (res: Option<Queue>)
        ensures
            res.is_some() ==> ({
                let q = res.unwrap();
                q.spec_wf()
                    && q.spec_size() > 0u16
                    && q.spec_size() <= max
                    && q.spec_index() == index
                    && q.spec_ring().free@.len() == q.spec_size() as int
            }),
    {
        let (dev_max, legacy_align) = match t.kind {
            TransportKind::ModernPci => {
                mmio_write16(t.common.wrapping_add(QUEUE_SELECT), index);
                (mmio_read16(t.common.wrapping_add(QUEUE_SIZE)), false)
            }
            TransportKind::MmioV2 => {
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_SEL), index as u32);
                let n = mmio_read(t.common.wrapping_add(MMIO_QUEUE_NUM_MAX));
                (lo32(n as u64) as u16, false)
            }
            TransportKind::MmioV1 => {
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_SEL), index as u32);
                let n = mmio_read(t.common.wrapping_add(MMIO_QUEUE_NUM_MAX));
                (lo32(n as u64) as u16, true)
            }
            TransportKind::LegacyPci => {
                mmio_write16(t.common.wrapping_add(LEGACY_QUEUE_SEL), index);
                (mmio_read16(t.common.wrapping_add(LEGACY_QUEUE_NUM)), true)
            }
        };
        let size = clamp_vq_size(dev_max, max)?;
        // Read queue_notify_off once: the value bounds-checked here is the one
        // used for the notify address below (the device cannot change it).
        let mut checked_noff: u64 = 0;
        match t.kind {
            TransportKind::ModernPci => {
                let noff = mmio_read16(t.common.wrapping_add(QUEUE_NOTIFY_OFF));
                if !notify_in_bounds(noff, t.notify_mult, t.notify_len) {
                    return None;
                }
                checked_noff = noff as u64;
            }
            _ => {}
        }
        let layout = if legacy_align {
            compute_legacy_vq_layout(size)
        } else {
            compute_vq_layout(size)
        };
        let base = crate::memory::alloc_pages(layout.order)?;
        if base > u64::MAX - layout.alloc_bytes {
            crate::memory::free_pages(base, layout.order);
            return None;
        }
        proof {
            let ord64 = layout.order as u64;
            let ab = layout.alloc_bytes;
            assert((ab % 8u64) == 0u64 && ab <= 16_777_216u64)
                by (bit_vector)
                requires
                    ord64 <= 12u64,
                    ab == (4096u64 << ord64);
        }
        let mut zoff: u64 = 0;
        while zoff < layout.alloc_bytes
            invariant
                0u64 <= zoff <= layout.alloc_bytes,
                (zoff % 8u64) == 0u64,
                (layout.alloc_bytes % 8u64) == 0u64,
                base <= u64::MAX - layout.alloc_bytes,
            decreases layout.alloc_bytes - zoff,
        {
            mmio_write64(base + zoff, 0);
            proof {
                assert(zoff + 8u64 <= layout.alloc_bytes) by (nonlinear_arith)
                    requires
                        zoff < layout.alloc_bytes,
                        (zoff % 8u64) == 0u64,
                        (layout.alloc_bytes % 8u64) == 0u64;
            }
            zoff += 8;
        }
        let notify_addr = match t.kind {
            TransportKind::ModernPci => {
                t.notify.wrapping_add(checked_noff.wrapping_mul(t.notify_mult as u64))
            }
            TransportKind::LegacyPci | TransportKind::MmioV1 | TransportKind::MmioV2 => t.notify,
        };
        let avail = base + layout.avail_off;
        let used = base + layout.used_off;
        let ring = VqRing::new(size);
        let q = Queue {
            size,
            desc: base,
            avail,
            used,
            notify_addr,
            notify_mmio_le32: match t.kind {
                TransportKind::MmioV1 | TransportKind::MmioV2 => true,
                TransportKind::ModernPci | TransportKind::LegacyPci => false,
            },
            index,
            ring,
        };
        let desc_pa = crate::memory::v2p(q.desc);
        let avail_pa = crate::memory::v2p(q.avail);
        let used_pa = crate::memory::v2p(q.used);
        match t.kind {
            TransportKind::ModernPci => {
                mmio_write16(t.common.wrapping_add(QUEUE_SIZE), size);
                mmio_write(t.common.wrapping_add(QUEUE_DESC), lo32(desc_pa));
                mmio_write(t.common.wrapping_add(QUEUE_DESC + 4), hi32(desc_pa));
                mmio_write(t.common.wrapping_add(QUEUE_DRIVER), lo32(avail_pa));
                mmio_write(t.common.wrapping_add(QUEUE_DRIVER + 4), hi32(avail_pa));
                mmio_write(t.common.wrapping_add(QUEUE_DEVICE), lo32(used_pa));
                mmio_write(t.common.wrapping_add(QUEUE_DEVICE + 4), hi32(used_pa));
                mmio_write16(t.common.wrapping_add(QUEUE_ENABLE), 1);
            }
            TransportKind::MmioV2 => {
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_NUM), size as u32);
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_DESC_LOW), lo32(desc_pa));
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_DESC_HIGH), hi32(desc_pa));
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_AVAIL_LOW), lo32(avail_pa));
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_AVAIL_HIGH), hi32(avail_pa));
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_USED_LOW), lo32(used_pa));
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_USED_HIGH), hi32(used_pa));
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_READY), 1);
            }
            TransportKind::MmioV1 => {
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_NUM), size as u32);
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_ALIGN), 4096);
                mmio_write(t.common.wrapping_add(MMIO_QUEUE_PFN), lo32(desc_pa >> 12));
            }
            TransportKind::LegacyPci => {
                mmio_write(t.common.wrapping_add(LEGACY_QUEUE_PFN), lo32(desc_pa >> 12));
            }
        }
        Some(q)
    }

    /// Post a chain of buffers (address, length, device-writes-it) and notify the device.
    pub fn submit(&mut self, bufs: &[(u64, u32, bool)]) -> (res: Option<u16>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_desc() == old(self).spec_desc(),
            final(self).spec_avail() == old(self).spec_avail(),
            final(self).spec_used() == old(self).spec_used(),
            res.is_some() ==> (
                bufs@.len() > 0
                    && res.unwrap() < old(self).spec_size()
                    && final(self).spec_ring().in_use@[res.unwrap() as int]
                    && final(self).spec_ring().free@.len() + bufs@.len() == old(self).spec_ring().free@.len()
            ),
            res.is_none() ==> (final(self).spec_ring() == old(self).spec_ring()),
    {
        let ids = self.ring.alloc_chain(bufs.len())?;
        let blen = bufs.len();
        let mut k: usize = 0;
        while k < blen
            invariant
                0usize <= k <= blen,
                blen == bufs@.len(),
                blen > 0usize,
                ids@.len() == blen,
                self.spec_wf(),
                forall|m: int| 0 <= m < blen ==> ids@[m] < self.size,
            decreases blen - k,
        {
            let (addr, len, write) = bufs[k];
            let more = k + 1 < blen;
            let flags: u16 = (if write { DESC_WRITE } else { 0u16 }) | (if more { DESC_NEXT } else { 0u16 });
            let next: u16 = if more { ids[k + 1] } else { 0u16 };
            let did = ids[k];
            proof {
                assert(16u64 * (did as u64) + 16u64 <= 16u64 * (self.size as u64)) by (nonlinear_arith)
                    requires did < self.size;
            }
            let p = self.desc + 16u64 * (did as u64);
            mmio_write64(p, addr);
            mmio_write(p + 8u64, len);
            mmio_write16(p + 12u64, flags);
            mmio_write16(p + 14u64, next);
            k += 1;
        }
        let idx_addr = self.avail + 2u64;
        let idx = mmio_read16(idx_addr);
        let slot = ring_slot(idx, self.size);
        proof {
            assert(4u64 + 2u64 * (slot as u64) + 2u64 <= 6u64 + 2u64 * (self.size as u64))
                by (nonlinear_arith)
                requires slot < self.size;
        }
        mmio_write16(self.avail + 4u64 + 2u64 * (slot as u64), ids[0]);
        fence_seq_cst(); // descriptors and ring slot before the index
        mmio_write16(idx_addr, idx.wrapping_add(1u16));
        fence_seq_cst(); // the index before the notification
        if self.notify_mmio_le32 {
            mmio_write(self.notify_addr, self.index as u32);
        } else {
            mmio_write16(self.notify_addr, self.index);
        }
        Some(ids[0])
    }

    /// Completed chains: (head id, bytes the device wrote), freeing their
    /// descriptors.
    pub fn poll(&mut self) -> (out: Vec<(u16, u32)>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_desc() == old(self).spec_desc(),
            final(self).spec_avail() == old(self).spec_avail(),
            final(self).spec_used() == old(self).spec_used(),
            out@.len() <= old(self).spec_size() as int,
            forall|i: int| 0 <= i < out@.len() ==> out@[i].0 < old(self).spec_size(),
            final(self).spec_ring().free@.len() >= old(self).spec_ring().free@.len(),
    {
        let mut out: Vec<(u16, u32)> = Vec::new();
        let qsize = self.size;
        let mut iter: u16 = 0;
        while iter < qsize
            invariant
                0u16 <= iter <= qsize,
                qsize == self.size,
                self.spec_wf(),
                self.desc == old(self).desc,
                self.avail == old(self).avail,
                self.used == old(self).used,
                out@.len() <= iter as int,
                forall|i: int| 0 <= i < out@.len() ==> out@[i].0 < qsize,
                self.ring.free@.len() >= old(self).ring.free@.len(),
            decreases qsize - iter,
        {
            let idx = mmio_read16(self.used + 2u64);
            if idx == self.ring.last_used {
                break;
            }
            fence_seq_cst();
            let slot_idx = ring_slot(self.ring.last_used, qsize);
            proof {
                assert(4u64 + 8u64 * (slot_idx as u64) + 8u64 <= 6u64 + 8u64 * (qsize as u64))
                    by (nonlinear_arith)
                    requires slot_idx < qsize;
            }
            let slot = self.used + 4u64 + 8u64 * (slot_idx as u64);
            let id = mmio_read(slot);
            let len = mmio_read(slot + 4u64);
            self.ring.last_used = self.ring.last_used.wrapping_add(1u16);
            if id < qsize as u32 {
                let head = id as u16;
                let mut d = head;
                let mut valid = false;
                let mut step: u16 = 0;
                while step < qsize
                    invariant
                        0u16 <= step <= qsize,
                        qsize == self.size,
                        self.spec_wf(),
                        self.desc == old(self).desc,
                        self.avail == old(self).avail,
                        self.used == old(self).used,
                        self.ring.free@.len() >= old(self).ring.free@.len(),
                    decreases qsize - step,
                {
                    if !self.ring.free_desc(d) {
                        break;
                    }
                    if step == 0 {
                        valid = true;
                    }
                    proof {
                        assert(d < qsize);
                        assert(16u64 * (d as u64) + 16u64 <= 16u64 * (qsize as u64))
                            by (nonlinear_arith)
                            requires d < qsize;
                    }
                    let p = self.desc + 16u64 * (d as u64);
                    let flags = mmio_read16(p + 12u64);
                    let next = mmio_read16(p + 14u64);
                    if (flags & DESC_NEXT) == 0 {
                        break;
                    }
                    d = next;
                    step += 1;
                }
                if valid {
                    out.push((head, len));
                }
            }
            iter += 1;
        }
        out
    }

    pub fn used_idx_addr(&self) -> (a: u64)
        requires self.spec_wf(),
    {
        self.used + 2u64
    }

    pub fn used_event_addr(&self) -> (a: u64)
        requires self.spec_wf(),
    {
        self.avail + 4u64 + 2u64 * (self.size as u64)
    }

    pub fn last_used(&self) -> u16 {
        self.ring.last_used
    }

    /// Zero-allocation variant of `poll()`: writes up to `out.len()` completed
    /// `(head_id, len)` pairs into `out` and returns the count written.
    pub fn poll_into(&mut self, out: &mut [(u16, u32)]) -> (cnt: usize)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_desc() == old(self).spec_desc(),
            final(self).spec_avail() == old(self).spec_avail(),
            final(self).spec_used() == old(self).spec_used(),
            final(out)@.len() == old(out)@.len(),
            cnt <= old(out)@.len(),
            forall|i: int| 0 <= i < cnt ==> final(out)@[i].0 < old(self).spec_size(),
            final(self).spec_ring().free@.len() >= old(self).spec_ring().free@.len(),
    {
        let qsize = self.size;
        let max_out = out.len();
        let mut cnt: usize = 0;
        let mut iter: u16 = 0;
        while iter < qsize && cnt < max_out
            invariant
                0u16 <= iter <= qsize,
                0 <= cnt <= max_out == out@.len(),
                qsize == self.size,
                self.spec_wf(),
                self.desc == old(self).desc,
                self.avail == old(self).avail,
                self.used == old(self).used,
                forall|i: int| 0 <= i < cnt ==> out@[i].0 < qsize,
                self.ring.free@.len() >= old(self).ring.free@.len(),
            decreases qsize - iter,
        {
            let idx = mmio_read16(self.used + 2u64);
            if idx == self.ring.last_used {
                break;
            }
            fence_seq_cst();
            let slot_idx = ring_slot(self.ring.last_used, qsize);
            proof {
                assert(4u64 + 8u64 * (slot_idx as u64) + 8u64 <= 6u64 + 8u64 * (qsize as u64))
                    by (nonlinear_arith)
                    requires slot_idx < qsize;
            }
            let slot = self.used + 4u64 + 8u64 * (slot_idx as u64);
            let id = mmio_read(slot);
            let len = mmio_read(slot + 4u64);
            self.ring.last_used = self.ring.last_used.wrapping_add(1u16);
            if id < qsize as u32 {
                let head = id as u16;
                let mut d = head;
                let mut valid = false;
                let mut step: u16 = 0;
                while step < qsize
                    invariant
                        0u16 <= step <= qsize,
                        qsize == self.size,
                        self.spec_wf(),
                        self.desc == old(self).desc,
                        self.avail == old(self).avail,
                        self.used == old(self).used,
                        self.ring.free@.len() >= old(self).ring.free@.len(),
                    decreases qsize - step,
                {
                    if !self.ring.free_desc(d) {
                        break;
                    }
                    if step == 0 {
                        valid = true;
                    }
                    proof {
                        assert(d < qsize);
                        assert(16u64 * (d as u64) + 16u64 <= 16u64 * (qsize as u64))
                            by (nonlinear_arith)
                            requires d < qsize;
                    }
                    let p = self.desc + 16u64 * (d as u64);
                    let flags = mmio_read16(p + 12u64);
                    let next = mmio_read16(p + 14u64);
                    if (flags & DESC_NEXT) == 0 {
                        break;
                    }
                    d = next;
                    step += 1;
                }
                if valid {
                    out[cnt] = (head, len);
                    cnt += 1;
                }
            }
            iter += 1;
        }
        cnt
    }
}

impl Transport {
    /// Locate modern VirtIO PCI capabilities, or fall back to legacy PCI v0.9.5 BAR0.
    pub fn new(d: &Dev) -> Option<Transport> {
        let vid = legacy_pci_device_id(d.device);
        let mut t = Transport {
            common: 0,
            notify: 0,
            notify_mult: 0,
            notify_len: 0,
            isr: 0,
            device: 0,
            irq: d.irq,
            msix_irqs: alloc::vec::Vec::new(),
            kind: TransportKind::ModernPci,
            device_id: vid,
            mmio_pa: 0,
            features: AtomicU64Cell::new(0),
        };
        if ((pci::read32(d, 4) >> 16) & 0x10) != 0 {
            let mut p = (pci::read8(d, 0x34) as u64) & !3;
            let mut step: usize = 0;
            while step < 48
                invariant
                    0 <= step <= 48,
                decreases 48 - step,
            {
                if p == 0 {
                    break;
                }
                let id = pci::read8(d, p);
                let next = pci::read8(d, p.wrapping_add(1)) as u64;
                if id == CAP_VENDOR {
                    let kind = pci::read8(d, p.wrapping_add(3));
                    let bar = pci::read8(d, p.wrapping_add(4)) as usize;
                    let off = pci::read32(d, p.wrapping_add(8)) as u64;
                    let len = pci::read32(d, p.wrapping_add(12)) as u64;
                    let base = if bar < 6 { d.bar_vas[bar] } else { 0 };
                    let bar_sz = if bar < 6 { d.bar_sizes[bar] } else { 0 };
                    if base != 0 && len >= cap_min_len(kind) && pci::bar_range_ok(bar_sz, off, len) {
                        if kind == COMMON {
                            t.common = base.wrapping_add(off);
                        } else if kind == NOTIFY {
                            t.notify = base.wrapping_add(off);
                            t.notify_len = len;
                            t.notify_mult = pci::read32(d, p.wrapping_add(16));
                        } else if kind == ISR {
                            t.isr = base.wrapping_add(off);
                        } else if kind == DEVICE {
                            t.device = base.wrapping_add(off);
                        }
                    }
                }
                p = next & !3;
                step += 1;
            }
        }
        if t.common != 0 && t.notify != 0 && t.isr != 0 {
            register_transport(t.kind, t.common);
            return Some(t);
        }
        // Legacy PCI fallback for transitional / pre-1.0 devices (`0x1000..=0x103f`).
        if d.device >= 0x1000 && d.device <= 0x103f && d.bar_vas[0] != 0 && vid != 0 {
            let b = d.bar_vas[0];
            t.kind = TransportKind::LegacyPci;
            t.common = b;
            t.notify = b.wrapping_add(LEGACY_QUEUE_NOTIFY);
            t.isr = b.wrapping_add(LEGACY_ISR);
            t.device = b.wrapping_add(LEGACY_CONFIG_NO_MSIX);
            register_transport(t.kind, t.common);
            return Some(t);
        }
        None
    }

    /// Enable MSI-X vectors (modern PCI only) for config and each queue before `driver_ok()`.
    pub fn enable_msix(&mut self, d: &Dev, config_vec: u16, queue_vecs: &[u16]) -> bool {
        if self.kind != TransportKind::ModernPci {
            return false;
        }
        let mut max_vec = config_vec;
        let qlen = queue_vecs.len();
        let mut mi: usize = 0;
        while mi < qlen
            invariant
                qlen == queue_vecs@.len(),
                0 <= mi <= qlen,
            decreases qlen - mi,
        {
            if queue_vecs[mi] > max_vec {
                max_vec = queue_vecs[mi];
            }
            mi += 1;
        }
        let irqs = match pci::enable_msix(d, (max_vec as usize) + 1) {
            Some(v) => v,
            None => return false,
        };
        mmio_write16(self.common.wrapping_add(CONFIG_MSIX_VECTOR), config_vec);
        if mmio_read16(self.common.wrapping_add(CONFIG_MSIX_VECTOR)) == 0xffff {
            pci::pci_dev_ctl(d, 1, 0, true, irqs.as_slice());
            return false;
        }
        let mut q: usize = 0;
        while q < qlen
            invariant
                qlen == queue_vecs@.len(),
                0 <= q <= qlen,
            decreases qlen - q,
        {
            #[verifier::truncate]
            let q_u16 = q as u16;
            let vec = queue_vecs[q];
            mmio_write16(self.common.wrapping_add(QUEUE_SELECT), q_u16);
            mmio_write16(self.common.wrapping_add(QUEUE_MSIX_VECTOR), vec);
            if mmio_read16(self.common.wrapping_add(QUEUE_MSIX_VECTOR)) == 0xffff {
                pci::pci_dev_ctl(d, 1, 0, true, irqs.as_slice());
                return false;
            }
            q += 1;
        }
        self.msix_irqs = irqs;
        true
    }
}

} // verus!
