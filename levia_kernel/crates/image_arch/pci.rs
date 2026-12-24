// SPDX-License-Identifier: Apache-2.0
//! PCI on QEMU virt: a generic ECAM host bridge ("pci-host-ecam-generic"),
//! enumerated and configured by the kernel itself, as Linux does when the
//! firmware (here, none: -kernel) leaves the BARs unassigned. Compare
//! drivers/pci/controller/pci-host-generic.c, drivers/pci/probe.c and
//! setup-bus.c. Bus 0 only: virt puts every -device on the root bus.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::console::KLine;
use crate::sysreg::{mmio_read, mmio_read16, mmio_read8, mmio_write, mmio_write16};
use alloc::vec::Vec;
use sync::hooks::AtomicU64Cell;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;

verus! {

pub const PCI_MAX_DEV: u8 = 32;
pub const PCI_MAX_FUNC: u8 = 8;
pub const PCI_CFG_SIZE: u16 = 4096;
pub const PCI_ECAM_BUS0_MAP_SIZE: u64 = 0x0100_0000;
pub const PCI_BAR_MIN_ALIGN: u64 = 4096;

pub open spec fn spec_is_pow2_u64(x: u64) -> bool {
    x > 0u64 && (x & ((x - 1u64) as u64)) == 0u64
}

pub open spec fn spec_ecam_offset(bus: u8, dev: u8, func: u8, reg: u16) -> u64 {
    (((bus as u64) << 20u64)
        | ((dev as u64) << 15u64)
        | ((func as u64) << 12u64)
        | (reg as u64)) as u64
}

pub proof fn lemma_ecam_offset_props(
    b1: u8, d1: u8, f1: u8, r1: u16,
    b2: u8, d2: u8, f2: u8, r2: u16,
)
    requires
        d1 < 32u8,
        f1 < 8u8,
        r1 < 4096u16,
        d2 < 32u8,
        f2 < 8u8,
        r2 < 4096u16,
    ensures
        spec_ecam_offset(b1, d1, f1, r1) < 0x1000_0000u64,
        b1 == 0u8 ==> spec_ecam_offset(b1, d1, f1, r1) < 0x0010_0000u64,
        spec_ecam_offset(b1, d1, f1, r1) == spec_ecam_offset(b2, d2, f2, r2)
            ==> (b1 == b2 && d1 == d2 && f1 == f2 && r1 == r2),
{
    let o1 = spec_ecam_offset(b1, d1, f1, r1);
    let o2 = spec_ecam_offset(b2, d2, f2, r2);
    assert(o1 < 0x1000_0000u64) by (bit_vector)
        requires
            d1 < 32u8, f1 < 8u8, r1 < 4096u16,
            o1 == ((((b1 as u64) << 20u64) | ((d1 as u64) << 15u64) | ((f1 as u64) << 12u64) | (r1 as u64)) as u64);
    assert(b1 == 0u8 ==> o1 < 0x0010_0000u64) by (bit_vector)
        requires
            d1 < 32u8, f1 < 8u8, r1 < 4096u16,
            o1 == ((((b1 as u64) << 20u64) | ((d1 as u64) << 15u64) | ((f1 as u64) << 12u64) | (r1 as u64)) as u64);
    assert(o1 == o2 ==> (b1 == b2 && d1 == d2 && f1 == f2 && r1 == r2)) by (bit_vector)
        requires
            d1 < 32u8, f1 < 8u8, r1 < 4096u16,
            d2 < 32u8, f2 < 8u8, r2 < 4096u16,
            o1 == ((((b1 as u64) << 20u64) | ((d1 as u64) << 15u64) | ((f1 as u64) << 12u64) | (r1 as u64)) as u64),
            o2 == ((((b2 as u64) << 20u64) | ((d2 as u64) << 15u64) | ((f2 as u64) << 12u64) | (r2 as u64)) as u64);
}

pub fn ecam_offset(bus: u8, dev: u8, func: u8, reg: u16) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (dev < PCI_MAX_DEV && func < PCI_MAX_FUNC && reg < PCI_CFG_SIZE),
        res.is_some() ==> (
            res.unwrap() == spec_ecam_offset(bus, dev, func, reg)
            && res.unwrap() < 0x1000_0000u64
            && (bus == 0u8 ==> res.unwrap() < 0x0010_0000u64)
        ),
{
    if dev >= PCI_MAX_DEV || func >= PCI_MAX_FUNC || reg >= PCI_CFG_SIZE {
        return None;
    }
    let off = ((bus as u64) << 20) | ((dev as u64) << 15) | ((func as u64) << 12) | (reg as u64);
    proof {
        lemma_ecam_offset_props(bus, dev, func, reg, bus, dev, func, reg);
    }
    Some(off)
}

pub fn ecam_addr(base: u64, bus: u8, dev: u8, func: u8, reg: u16) -> (res: Option<u64>)
    ensures
        res.is_some() ==> (
            dev < PCI_MAX_DEV
            && func < PCI_MAX_FUNC
            && reg < PCI_CFG_SIZE
            && res.unwrap() == base + spec_ecam_offset(bus, dev, func, reg)
        ),
{
    let off = ecam_offset(bus, dev, func, reg)?;
    base.checked_add(off)
}

pub fn ecam_in_boot_map(ecam: u64) -> (ok: bool)
    ensures
        ok ==> (ecam as nat) + (PCI_ECAM_BUS0_MAP_SIZE as nat) <= (u64::MAX as nat),
{
    match ecam.checked_add(PCI_ECAM_BUS0_MAP_SIZE) {
        Some(end) => end <= 0x4000_0000 || (ecam >= 0x40_0000_0000 && end <= 0x40_4000_0000),
        None => false,
    }
}

#[derive(Clone, Copy)]
pub struct BarLayout {
    pub size: u64,
    pub align: u64,
}

/// True when the byte range [off, off + len) lies inside a BAR of `bar_size`
/// bytes. Device-supplied offsets (MSI-X table, virtio capabilities) must pass
/// this before the kernel writes through the BAR mapping.
pub fn bar_range_ok(bar_size: u64, off: u64, len: u64) -> (ok: bool)
    ensures
        ok == (off as int + len as int <= bar_size as int),
{
    off <= bar_size && len <= bar_size - off
}

pub fn decode_bar_size(lo_raw: u32, hi_raw: Option<u32>) -> (res: Option<BarLayout>)
    ensures
        res.is_some() ==> ({
            let b = res.unwrap();
            spec_is_pow2_u64(b.size)
                && spec_is_pow2_u64(b.align)
                && b.align >= PCI_BAR_MIN_ALIGN
                && b.align >= b.size
                && (b.align % PCI_BAR_MIN_ALIGN) == 0u64
        }),
{
    let lo = lo_raw & !0xfu32;
    let is64 = hi_raw.is_some();
    if !is64 && lo == 0 {
        return None;
    }
    let size_mask = match hi_raw {
        Some(hi) => (lo as u64) | ((hi as u64) << 32),
        None => (lo as u64) | 0xffff_ffff_0000_0000u64,
    };
    if size_mask == u64::MAX {
        return None;
    }
    let size = (!size_mask).wrapping_add(1);
    if size == 0 || (size & (size - 1)) != 0 {
        return None;
    }
    let align = if size < PCI_BAR_MIN_ALIGN { PCI_BAR_MIN_ALIGN } else { size };
    proof {
        assert(spec_is_pow2_u64(4096u64) && (4096u64 % 4096u64) == 0u64) by (bit_vector);
        assert((size >= 4096u64 && spec_is_pow2_u64(size)) ==> (size % 4096u64) == 0u64) by (bit_vector);
    }
    Some(BarLayout { size, align })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MmioWindow {
    pub base: u64,
    pub next: u64,
    pub end: u64,
}

impl MmioWindow {
    pub open spec fn wf(self) -> bool {
        self.base <= self.next && self.next <= self.end
    }

    pub open spec fn is_empty(self) -> bool {
        self.base == self.end
    }

    pub fn new(base: u64, size: u64) -> (w: MmioWindow)
        ensures
            w.wf(),
            w.base == base,
            w.next == base,
            (size > 0u64 && (base as nat) + (size as nat) <= (u64::MAX as nat)) ==> w.end == base + size,
            ((base as nat) + (size as nat) > (u64::MAX as nat)) ==> w.end == base,
    {
        match base.checked_add(size) {
            Some(end) => MmioWindow { base, next: base, end },
            None => MmioWindow { base, next: base, end: base },
        }
    }

    pub fn alloc(&mut self, size: u64, align: u64) -> (res: Option<u64>)
        requires
            old(self).wf(),
            size > 0u64,
            spec_is_pow2_u64(align),
            align >= PCI_BAR_MIN_ALIGN,
        ensures
            final(self).wf(),
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            res.is_none() ==> *final(self) == *old(self),
            res.is_some() ==> ({
                let addr = res.unwrap();
                old(self).next <= addr
                    && final(self).base <= addr
                    && addr + size == final(self).next
                    && final(self).next <= final(self).end
                    && (addr & ((align - 1u64) as u64)) == 0u64
                    && (addr % PCI_BAR_MIN_ALIGN) == 0u64
            }),
    {
        let a_sum = match self.next.checked_add(align - 1) {
            Some(s) => s,
            None => return None,
        };
        let aligned = a_sum & !(align - 1);
        let new_next = match aligned.checked_add(size) {
            Some(e) => e,
            None => return None,
        };
        if new_next > self.end {
            return None;
        }
        proof {
            let cur = self.next;
            let am1 = (align - 1u64) as u64;
            let mask = !am1;
            assert(
                aligned >= cur
                    && (aligned & am1) == 0u64
                    && (aligned % 4096u64) == 0u64
            ) by (bit_vector)
                requires
                    align > 0u64,
                    (align & am1) == 0u64,
                    am1 == (align - 1u64) as u64,
                    align >= 4096u64,
                    (cur as u128) + (am1 as u128) <= 0xffff_ffff_ffff_ffffu128,
                    a_sum == (cur + am1) as u64,
                    mask == !am1,
                    aligned == (a_sum & mask);
        }
        self.next = new_next;
        Some(aligned)
    }
}

pub open spec fn spec_ranges_disjoint(a_start: u64, a_end: u64, b_start: u64, b_end: u64) -> bool {
    a_end <= b_start || b_end <= a_start
}

#[derive(Clone, Copy)]
pub struct PciMmioAllocator {
    pub w32: MmioWindow,
    pub w64: MmioWindow,
}

impl PciMmioAllocator {
    pub open spec fn wf(self) -> bool {
        self.w32.wf()
            && self.w64.wf()
            && (self.w32.is_empty()
                || self.w64.is_empty()
                || spec_ranges_disjoint(self.w32.base, self.w32.end, self.w64.base, self.w64.end))
    }

    pub fn new(b32: u64, s32: u64, b64: u64, s64: u64) -> (a: PciMmioAllocator)
        ensures
            a.wf(),
    {
        let w32 = MmioWindow::new(b32, s32);
        let mut w64 = MmioWindow::new(b64, s64);
        if w32.base < w32.end && w64.base < w64.end && !(w32.end <= w64.base || w64.end <= w32.base) {
            w64 = MmioWindow { base: b64, next: b64, end: b64 };
        }
        PciMmioAllocator { w32, w64 }
    }

    pub fn alloc_bar(&mut self, is64: bool, size: u64, align: u64) -> (res: Option<u64>)
        requires
            old(self).wf(),
            size > 0u64,
            spec_is_pow2_u64(align),
            align >= PCI_BAR_MIN_ALIGN,
        ensures
            final(self).wf(),
            final(self).w32.base == old(self).w32.base,
            final(self).w32.end == old(self).w32.end,
            final(self).w64.base == old(self).w64.base,
            final(self).w64.end == old(self).w64.end,
            final(self).w32.next >= old(self).w32.next,
            final(self).w64.next >= old(self).w64.next,
            res.is_some() ==> ({
                let addr = res.unwrap();
                (addr & ((align - 1u64) as u64)) == 0u64
                    && (addr % PCI_BAR_MIN_ALIGN) == 0u64
                    && (addr as nat) + (size as nat) <= (u64::MAX as nat)
                    && (
                        (old(self).w64.next <= addr && addr + size <= final(self).w64.next && final(self).w64.next <= final(self).w64.end && !final(self).w64.is_empty())
                        || (old(self).w32.next <= addr && addr + size <= final(self).w32.next && final(self).w32.next <= final(self).w32.end && !final(self).w32.is_empty())
                    )
                    && (old(self).w32.base < old(self).w32.next ==> spec_ranges_disjoint(old(self).w32.base, old(self).w32.next, addr, (addr + size) as u64))
                    && (old(self).w64.base < old(self).w64.next ==> spec_ranges_disjoint(old(self).w64.base, old(self).w64.next, addr, (addr + size) as u64))
            }),
    {
        if is64 && self.w64.end > self.w64.base {
            if let Some(a64) = self.w64.alloc(size, align) {
                return Some(a64);
            }
        }
        self.w32.alloc(size, align)
    }
}

pub proof fn lemma_two_bar_allocs_disjoint(
    a0: &PciMmioAllocator,
    a1: &PciMmioAllocator,
    a2: &PciMmioAllocator,
    addr1: u64,
    sz1: u64,
    addr2: u64,
    sz2: u64,
)
    requires
        a0.wf(),
        a1.wf(),
        a2.wf(),
        sz1 > 0u64,
        sz2 > 0u64,
        (addr1 as nat) + (sz1 as nat) <= (u64::MAX as nat),
        (addr2 as nat) + (sz2 as nat) <= (u64::MAX as nat),
        a1.w32.base == a0.w32.base && a1.w32.end == a0.w32.end,
        a1.w64.base == a0.w64.base && a1.w64.end == a0.w64.end,
        a2.w32.base == a1.w32.base && a2.w32.end == a1.w32.end,
        a2.w64.base == a1.w64.base && a2.w64.end == a1.w64.end,
        (a0.w64.next <= addr1 && addr1 + sz1 <= a1.w64.next && !a1.w64.is_empty())
            || (a0.w32.next <= addr1 && addr1 + sz1 <= a1.w32.next && !a1.w32.is_empty()),
        a1.w32.next <= a2.w32.next,
        a1.w64.next <= a2.w64.next,
        (a1.w64.next <= addr2 && addr2 + sz2 <= a2.w64.next && !a2.w64.is_empty())
            || (a1.w32.next <= addr2 && addr2 + sz2 <= a2.w32.next && !a2.w32.is_empty()),
    ensures
        spec_ranges_disjoint(addr1, (addr1 + sz1) as u64, addr2, (addr2 + sz2) as u64),
{
}

pub fn intx_spi_for_pin(slot: u8, pin: u8) -> (irq: u32)
    requires
        slot < PCI_MAX_DEV,
        pin > 0u8,
    ensures
        35u32 <= irq && irq <= 38u32,
{
    32 + 3 + ((slot as u32 + pin as u32 - 1) % 4)
}

pub fn swizzle_intx_pin(slot: u8, pin: u8) -> (swizzled: u8)
    requires pin >= 1u8, pin <= 4u8,
    ensures 1u8 <= swizzled && swizzled <= 4u8,
{
    let p0 = (pin - 1u8) as u32;
    let s0 = (slot % 4u8) as u32;
    (((p0 + s0) % 4u32) + 1u32) as u8
}

pub fn ecam_cfg_va(ecam_va: u64, bus: u8, slot: u8, func: u8, reg: u64) -> u64 {
    if reg < PCI_CFG_SIZE as u64 {
        if let Some(va) = ecam_addr(ecam_va, bus, slot, func, reg as u16) {
            return va;
        }
        if let Some(off) = ecam_offset(bus, slot, func, reg as u16) {
            return ecam_va.wrapping_add(off);
        }
    }
    ecam_va
}

pub fn decode_io_bar_size(lo_raw: u32) -> (res: Option<BarLayout>)
    ensures
        res.is_some() ==> ({
            let b = res.unwrap();
            spec_is_pow2_u64(b.size) && b.size >= 4u64 && b.align == b.size
        }),
{
    let lo = lo_raw & !0x3u32;
    if lo == 0 || lo == 0xffff_fffcu32 {
        return None;
    }
    let size32 = (!lo).wrapping_add(1);
    let size = (size32 as u64) & 0xffffu64;
    if size < 4 || (size & (size - 1)) != 0 {
        return None;
    }
    proof {
        assert(size >= 4u64 && (size & ((size - 1u64) as u64)) == 0u64 ==> spec_is_pow2_u64(size)) by (bit_vector);
    }
    Some(BarLayout { size, align: size })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PciIoWindow {
    pub cpu_base: u64,
    pub pci_base: u64,
    pub next: u64,
    pub end: u64,
}

impl PciIoWindow {
    pub fn new(cpu_base: u64, pci_base: u64, size: u64) -> Self {
        let clamped = if size > 0x1_0000 { 0x1_0000u64 } else { size };
        let start = if pci_base == 0 && clamped > 0x1000 { 0x1000u64 } else { pci_base };
        let end = pci_base.saturating_add(clamped);
        let init_next = if start <= end { start } else { end };
        PciIoWindow { cpu_base, pci_base, next: init_next, end }
    }

    pub fn alloc(&mut self, size: u64, align: u64) -> Option<(u64, u64)> {
        if size == 0 || align == 0 || self.next >= self.end {
            return None;
        }
        let mask = align - 1;
        let aligned = self.next.checked_add(mask)? & !mask;
        let end = aligned.checked_add(size)?;
        if end > self.end || aligned < self.pci_base {
            return None;
        }
        self.next = end;
        let off = aligned - self.pci_base;
        let cpu = self.cpu_base.checked_add(off)?;
        Some((aligned, cpu))
    }
}

/// Resolve PCI INTx using IEEE 1275 DT `interrupt-map` + `interrupt-map-mask` into GIC INTID (`32 + spi`).
pub fn resolve_dt_interrupt_map(
    bus: u8,
    slot: u8,
    func: u8,
    pin: u8,
    imap: &[u32],
    imask: &[u32],
    child_ac: usize,
    child_ic: usize,
) -> Option<u32> {
    if child_ac != 3 || child_ic != 1 || imask.len() < 4 || pin == 0 || pin > 4 {
        return None;
    }
    let child_hi: u32 = ((bus as u32) << 16) | ((slot as u32) << 11) | ((func as u32) << 8);
    let m0 = imask[0];
    let m1 = imask[1];
    let m2 = imask[2];
    let m3 = imask[3];
    let mut i: usize = 0;
    while i < imap.len() && imap.len() - i >= 8
        invariant 0 <= i <= imap.len(),
        decreases imap.len() - i,
    {
        let c0 = imap[i];
        let c1 = imap[i + 1];
        let c2 = imap[i + 2];
        let c3 = imap[i + 3];
        // Parent specifier: phandle(1), parent #address-cells(0 or 2), GIC 3 cells [type, spi, flags].
        // Check 10-cell layout (parent #address-cells = 2: [phandle, 0, 0, gic_type=0, spi, flags])
        // BEFORE 8-cell layout (parent #address-cells = 0) so parent address [0, 0] is never misread as typ=0, spi=0.
        let is_10 = imap.len() - i >= 10 && imap[i + 5] == 0 && imap[i + 6] == 0 && imap[i + 7] == 0;
        let stride: usize = if is_10 { 10 } else { 8 };
        let gic_off: usize = if is_10 { i + 7 } else { i + 5 };
        if (child_hi & m0) == (c0 & m0)
            && (0u32 & m1) == (c1 & m1)
            && (0u32 & m2) == (c2 & m2)
            && ((pin as u32) & m3) == (c3 & m3)
        {
            let typ = imap[gic_off];
            let spi = imap[gic_off + 1];
            if typ == 0 && spi < 988 {
                return Some(32 + spi);
            }
        }
        i = i + stride;
    }
    None
}

pub fn resolve_acpi_prt(slot: u8, pin: u8, prt: &[(u8, u8, u32)], len: u8) -> Option<u32> {
    if pin == 0 || pin > 4 {
        return None;
    }
    let want_pin = pin - 1;
    let cnt = if (len as usize) < prt.len() { len as usize } else { prt.len() };
    let mut i: usize = 0;
    while i < cnt
        invariant 0 <= i <= cnt <= prt.len(),
        decreases cnt - i,
    {
        if prt[i].0 == slot && prt[i].1 == want_pin && prt[i].2 >= 32 && prt[i].2 < 1020 {
            return Some(prt[i].2);
        }
        i = i + 1;
    }
    None
}

pub fn msi_msg_count_log2(wanted: usize, cap_max_log2: u8) -> (log2: u8)
    ensures log2 <= 5u8,
{
    let cap = if cap_max_log2 > 5 { 5u8 } else { cap_max_log2 };
    let mut n: u8 = 0;
    let mut v: usize = 1;
    while n < cap && v < wanted && v <= 16
        invariant 0 <= n <= cap <= 5, 1 <= v <= 32,
        decreases cap - n,
    {
        v = v * 2;
        n = n + 1;
    }
    n
}

#[derive(Clone, Copy, Debug)]
pub struct Dev {
    pub bus: u8,
    pub slot: u8,
    pub func: u8,
    pub vendor: u16,
    pub device: u16,
    pub subsys_vendor: u16,
    pub subsys_device: u16,
    pub class: u32,
    pub header_type: u8,
    pub bars: [u64; 6],
    pub bar_sizes: [u64; 6],
    pub bar_vas: [u64; 6],
    pub is_io: [bool; 6],
    pub irq: u32, // GIC INTID of its INTx, 0 if none
    pub irq_pin: u8,
}

exec static ECAM: AtomicU64Cell = AtomicU64Cell::new(0);
exec static WINDOWS_CLASS: LockClass = LockClass::new("pci_windows");
exec static WINDOWS: SpinLock<(u64, u64, u64, u64, u64, u64, u64)> =
    SpinLock::new(&WINDOWS_CLASS, (0, 0, 0, 0, 0, 0, 0));
exec static PROBED_DEVS_CLASS: LockClass = LockClass::new("pci_probed");
exec static PROBED_DEVS: SpinLock<Vec<(u8, u8, u8, u8)>> =
    SpinLock::new(&PROBED_DEVS_CLASS, Vec::new());

fn copy_probed_devs(src: &Vec<(u8, u8, u8, u8)>) -> Vec<(u8, u8, u8, u8)> {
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

/// Disable PCI Bus Master DMA, mask legacy INTx, and disable MSI/MSI-X on probed endpoints.
pub fn quiesce_all() {
    let ecam = ECAM.load();
    if ecam == 0 {
        return;
    }
    let devs: Vec<(u8, u8, u8, u8)> = {
        let pd = PROBED_DEVS.lock_irqsave();
        copy_probed_devs(&*pd)
    };
    let mut i: usize = 0;
    let n = devs.len();
    while i < n
        invariant
            0 <= i <= n,
            n == devs@.len(),
        decreases n - i,
    {
        let (bus, slot, func, htype) = devs[i];
        if htype == 0 && slot < PCI_MAX_DEV && func < PCI_MAX_FUNC {
            let cmd_va = ecam_cfg_va(ecam, bus, slot, func, 4);
            let cmd = mmio_read16(cmd_va);
            // Clear Bus Master (bit 2) and set Interrupt Disable (bit 10).
            mmio_write16(cmd_va, (cmd & !0x0004u16) | 0x0400u16);
            let sts = mmio_read16(ecam_cfg_va(ecam, bus, slot, func, 6));
            if (sts & 0x0010u16) != 0 {
                let mut p = (mmio_read8(ecam_cfg_va(ecam, bus, slot, func, 0x34)) as u64) & !3u64;
                let mut step: usize = 0;
                while step < 48 && p >= 0x40 && p <= 252
                    invariant
                        0 <= step <= 48,
                    decreases 48 - step,
                {
                    let id = mmio_read8(ecam_cfg_va(ecam, bus, slot, func, p));
                    if id == 0x05 {
                        let ctrl_va = ecam_cfg_va(ecam, bus, slot, func, p + 2);
                        let ctrl = mmio_read16(ctrl_va);
                        mmio_write16(ctrl_va, ctrl & !0x0001u16);
                    } else if id == 0x11 {
                        let ctrl_va = ecam_cfg_va(ecam, bus, slot, func, p + 2);
                        let ctrl = mmio_read16(ctrl_va);
                        mmio_write16(ctrl_va, ctrl & !0x8000u16);
                    }
                    p = (mmio_read8(ecam_cfg_va(ecam, bus, slot, func, p + 1)) as u64) & !3u64;
                    step += 1;
                }
            }
        }
        i += 1;
    }
}

pub fn windows() -> (u64, u64, u64, u64, u64, u64, u64) {
    *WINDOWS.lock_irqsave()
}

pub fn read32(d: &Dev, reg: u64) -> u32 {
    mmio_read(ecam_cfg_va(ECAM.load(), d.bus, d.slot, d.func, reg))
}

pub fn read16(d: &Dev, reg: u64) -> u16 {
    mmio_read16(ecam_cfg_va(ECAM.load(), d.bus, d.slot, d.func, reg))
}

pub fn read8(d: &Dev, reg: u64) -> u8 {
    mmio_read8(ecam_cfg_va(ECAM.load(), d.bus, d.slot, d.func, reg))
}

pub fn write16(d: &Dev, reg: u64, v: u16) {
    mmio_write16(ecam_cfg_va(ECAM.load(), d.bus, d.slot, d.func, reg), v);
}

pub fn write32(d: &Dev, reg: u64, v: u32) {
    mmio_write(ecam_cfg_va(ECAM.load(), d.bus, d.slot, d.func, reg), v);
}

/// Snapshot standard 256-byte PCI configuration space for sysfs `config`.
pub fn read_config(d: &Dev) -> Vec<u8> {
    let mut out = Vec::with_capacity(256);
    let mut off: u64 = 0;
    while off < 256
        invariant
            0 <= off <= 256,
            off % 4 == 0,
        decreases 256 - off,
    {
        let w = read32(d, off);
        #[verifier::truncate]
        let b0 = (w & 0xff) as u8;
        #[verifier::truncate]
        let b1 = ((w >> 8) & 0xff) as u8;
        #[verifier::truncate]
        let b2 = ((w >> 16) & 0xff) as u8;
        #[verifier::truncate]
        let b3 = ((w >> 24) & 0xff) as u8;
        out.push(b0);
        out.push(b1);
        out.push(b2);
        out.push(b3);
        off += 4;
    }
    out
}

fn find_cap(d: &Dev, cap_id: u8) -> (res: Option<u64>)
    ensures
        res.is_some() ==> res.unwrap() <= 255u64,
{
    if ((read32(d, 4) >> 16) & 0x10) == 0 {
        return None;
    }
    let raw_p = read8(d, 0x34) as u64;
    let mut p: u64 = raw_p & !3u64;
    proof {
        assert(p <= 255u64) by (bit_vector)
            requires
                raw_p <= 255u64,
                p == (raw_p & !3u64);
    }
    let mut step: usize = 0;
    while step < 48
        invariant
            0 <= step <= 48,
            p <= 255u64,
        decreases 48 - step,
    {
        if p == 0 {
            return None;
        }
        if read8(d, p) == cap_id {
            return Some(p);
        }
        let raw_nxt = read8(d, p + 1) as u64;
        let nxt = raw_nxt & !3u64;
        proof {
            assert(nxt <= 255u64) by (bit_vector)
                requires
                    raw_nxt <= 255u64,
                    nxt == (raw_nxt & !3u64);
        }
        p = nxt;
        step += 1;
    }
    None
}

/// Enable MSI-X (capability 0x11) on `d` with up to `num_vectors` GICv2m SPIs.
pub fn enable_msix(d: &Dev, num_vectors: usize) -> Option<Vec<u32>> {
    if num_vectors == 0 {
        return None;
    }
    let cap = find_cap(d, 0x11)?;
    let ctrl = read16(d, cap + 2);
    let raw_sz = (ctrl as u32) & 0x7ffu32;
    proof {
        assert(raw_sz <= 0x7ffu32) by (bit_vector)
            requires raw_sz == ((ctrl as u32) & 0x7ffu32);
    }
    let table_size = (raw_sz + 1u32) as usize;
    let tbl_reg = read32(d, cap + 4);
    let bir = (tbl_reg & 7) as usize;
    let off = (tbl_reg & !7) as u64;
    if bir >= 6 {
        return None;
    }
    let bar_va = d.bar_vas[bir];
    if bar_va == 0 {
        return None;
    }
    if !bar_range_ok(d.bar_sizes[bir], off, (table_size as u64) * 16u64) {
        return None;
    }
    let n = if num_vectors < table_size { num_vectors } else { table_size };
    write16(d, cap + 2, ctrl | 0x8000 | 0x4000);
    let mut irqs = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            cap <= 255u64,
        decreases n - i,
    {
        let (doorbell_pa, intid) = match crate::gic::alloc_msi() {
            Some(v) => v,
            None => {
                let mut fi: usize = 0;
                while fi < irqs.len()
                    invariant
                        0 <= fi <= irqs@.len(),
                    decreases irqs@.len() - fi,
                {
                    crate::gic::free_msi(irqs[fi]);
                    fi += 1;
                }
                write16(d, cap + 2, ctrl & !0x8000);
                return None;
            }
        };
        let entry = bar_va.wrapping_add(off).wrapping_add((i as u64).wrapping_mul(16));
        #[verifier::truncate]
        let db_lo = doorbell_pa as u32;
        #[verifier::truncate]
        let db_hi = (doorbell_pa >> 32) as u32;
        mmio_write(entry, db_lo);
        mmio_write(entry.wrapping_add(4), db_hi);
        mmio_write(entry.wrapping_add(8), intid);
        mmio_write(entry.wrapping_add(12), 0);
        irqs.push(intid);
        i += 1;
    }
    write16(d, cap + 2, (ctrl | 0x8000) & !0x4000);
    let cmd = read16(d, 4);
    write16(d, 4, cmd | (1 << 10)); // suppress legacy INTx
    Some(irqs)
}

/// Enable plain PCI MSI (capability 0x05) on `d` for up to `num_vectors` GICv2m SPIs.
pub fn enable_msi(d: &Dev, num_vectors: usize) -> Option<Vec<u32>> {
    if num_vectors == 0 {
        return None;
    }
    let cap = find_cap(d, 0x05)?;
    let ctrl = read16(d, cap + 2);
    let max_log2 = ((ctrl >> 1) & 0x7) as u8;
    let en_log2 = msi_msg_count_log2(num_vectors, max_log2);
    let n = 1usize << (en_log2 as usize);
    let is_64 = (ctrl & (1 << 7)) != 0;
    let pvm = (ctrl & (1 << 8)) != 0;
    let mut irqs = Vec::with_capacity(n);
    let mut db_pa: u64 = 0;
    let mut base_intid: u32 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
        decreases n - i,
    {
        let (doorbell_pa, intid) = match crate::gic::alloc_msi() {
            Some(v) => v,
            None => {
                let mut fi: usize = 0;
                while fi < irqs.len()
                    invariant
                        0 <= fi <= irqs@.len(),
                    decreases irqs@.len() - fi,
                {
                    crate::gic::free_msi(irqs[fi]);
                    fi += 1;
                }
                return None;
            }
        };
        if i == 0 {
            db_pa = doorbell_pa;
            base_intid = intid;
        }
        irqs.push(intid);
        i += 1;
    }
    #[verifier::truncate]
    let db_lo = db_pa as u32;
    #[verifier::truncate]
    let db_hi = (db_pa >> 32) as u32;
    #[verifier::truncate]
    let base_lo16 = base_intid as u16;
    write32(d, cap + 4, db_lo);
    if is_64 {
        write32(d, cap + 8, db_hi);
        write16(d, cap + 12, base_lo16);
        if pvm {
            write32(d, cap + 16, 0);
        }
    } else {
        write16(d, cap + 8, base_lo16);
        if pvm {
            write32(d, cap + 12, 0);
        }
    }
    let new_ctrl = (ctrl & !(0x7u16 << 4u16)) | ((en_log2 as u16) << 4u16) | 1u16;
    write16(d, cap + 2, new_ctrl);
    let cmd = read16(d, 4);
    write16(d, 4, cmd | (1 << 10));
    Some(irqs)
}

/// Device control (`op`: 0=enable/disable decode+busmaster, 1=free MSI/MSI-X, 2=mask vec, 3=unmask vec).
pub fn pci_dev_ctl(d: &Dev, op: u32, vec_idx: usize, is_msix: bool, irqs: &[u32]) -> bool {
    if op == 0 {
        let cmd = read16(d, 4);
        let want_on = vec_idx != 0;
        write16(d, 4, if want_on { cmd | 0x07 } else { cmd & !0x07 });
        return true;
    }
    if op == 1 {
        let cap_id: u8 = if is_msix { 0x11 } else { 0x05 };
        if let Some(p) = find_cap(d, cap_id) {
            let ctrl = read16(d, p + 2);
            let mask: u16 = if is_msix { !0x8000 } else { !0x0001 };
            write16(d, p + 2, ctrl & mask);
        }
        let mut fi: usize = 0;
        while fi < irqs.len()
            invariant
                0 <= fi <= irqs@.len(),
            decreases irqs@.len() - fi,
        {
            crate::gic::free_msi(irqs[fi]);
            fi += 1;
        }
        return true;
    }
    if op == 2 || op == 3 {
        let mask_on = op == 2;
        if is_msix {
            if let Some(p) = find_cap(d, 0x11) {
                let ctrl = read16(d, p + 2);
                let raw_sz = (ctrl as u32) & 0x7ffu32;
                proof {
                    assert(raw_sz <= 0x7ffu32) by (bit_vector)
                        requires raw_sz == ((ctrl as u32) & 0x7ffu32);
                }
                let tsz = (raw_sz as u64) + 1u64;
                if (vec_idx as u64) >= tsz {
                    return false;
                }
                let tbl_reg = read32(d, p + 4);
                let bir = (tbl_reg & 7) as usize;
                let off = (tbl_reg & !7) as u64;
                let bar_va = if bir < 6 { d.bar_vas[bir] } else { 0 };
                let bar_sz = if bir < 6 { d.bar_sizes[bir] } else { 0 };
                if bar_va != 0 && bar_range_ok(bar_sz, off, tsz * 16u64) {
                    let vctrl = bar_va
                        .wrapping_add(off)
                        .wrapping_add((vec_idx as u64).wrapping_mul(16))
                        .wrapping_add(12);
                    let cur = mmio_read(vctrl);
                    mmio_write(vctrl, if mask_on { cur | 1 } else { cur & !1 });
                    return true;
                }
            }
        } else if let Some(p) = find_cap(d, 0x05) {
            let ctrl = read16(d, p + 2);
            if (ctrl & (1 << 8)) == 0 {
                return false;
            }
            let reg = if (ctrl & (1 << 7)) != 0 { p + 16 } else { p + 12 };
            let cur = read32(d, reg);
            let shift: u32 = if vec_idx < 32 { vec_idx as u32 } else { 31u32 };
            let bit = 1u32 << shift;
            write32(d, reg, if mask_on { cur | bit } else { cur & !bit });
            return true;
        }
        return false;
    }
    false
}

struct BusScan {
    bus: u8,
    parent_slot: u8,
    depth: u8,
}

fn probe_device_fn(
    ecam_va: u64,
    bus: u8,
    parent_slot: u8,
    depth: u8,
    slot: u8,
    func: u8,
    next_bus: &mut u8,
    single_fn: &mut bool,
    mmio_alloc: &mut PciMmioAllocator,
    io_alloc: &mut PciIoWindow,
    io_sz: u64,
    dt_irq: Option<(&[u32], &[u32], usize, usize)>,
    acpi_prt: &[(u8, u8, u32)],
    acpi_prt_len: u8,
    stack: &mut Vec<BusScan>,
    out: &mut Vec<Dev>,
) -> (ok: bool)
    requires
        old(mmio_alloc).wf(),
        slot < PCI_MAX_DEV,
        parent_slot < PCI_MAX_DEV,
        forall|k: int| 0 <= k < old(stack)@.len() ==> (#[trigger] old(stack)@[k]).parent_slot < PCI_MAX_DEV,
    ensures
        final(mmio_alloc).wf(),
        forall|k: int| 0 <= k < final(stack)@.len() ==> (#[trigger] final(stack)@[k]).parent_slot < PCI_MAX_DEV,
{
    let id = mmio_read(ecam_cfg_va(ecam_va, bus, slot, func, 0));
    if (id & 0xffff) == 0xffff {
        return func != 0;
    }
    let ht_raw = mmio_read8(ecam_cfg_va(ecam_va, bus, slot, func, 0x0e));
    if func == 0 && (ht_raw & 0x80) == 0 {
        *single_fn = true;
    }
    let htype = ht_raw & 0x7f;
    let subsys = if htype == 0 {
        mmio_read(ecam_cfg_va(ecam_va, bus, slot, func, 0x2c))
    } else {
        0
    };
    #[verifier::truncate]
    let vendor = id as u16;
    #[verifier::truncate]
    let device = (id >> 16) as u16;
    #[verifier::truncate]
    let subsys_vendor = subsys as u16;
    #[verifier::truncate]
    let subsys_device = (subsys >> 16) as u16;
    let mut d = Dev {
        bus,
        slot,
        func,
        vendor,
        device,
        subsys_vendor,
        subsys_device,
        class: mmio_read(ecam_cfg_va(ecam_va, bus, slot, func, 8)) >> 8,
        header_type: htype,
        bars: [0; 6],
        bar_sizes: [0; 6],
        bar_vas: [0; 6],
        is_io: [false; 6],
        irq: 0,
        irq_pin: 0,
    };
    let cmd = mmio_read16(ecam_cfg_va(ecam_va, bus, slot, func, 4));
    mmio_write16(ecam_cfg_va(ecam_va, bus, slot, func, 4), cmd & !0x3);

    let max_bus: u8 = 15;
    if htype == 1 && *next_bus <= max_bus && depth < 8 {
        let sec = *next_bus;
        *next_bus = next_bus.saturating_add(1);
        let sub_limit = max_bus;
        mmio_write(
            ecam_cfg_va(ecam_va, bus, slot, func, 0x18),
            (bus as u32) | ((sec as u32) << 8) | ((sub_limit as u32) << 16),
        );
        // Open bridge forwarding windows for child BARs.
        let m32_lo = ((mmio_alloc.w32.base >> 16) & 0xfff0) as u32;
        let m32_hi = ((mmio_alloc.w32.end.saturating_sub(1) >> 16) & 0xfff0) as u32;
        mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, 0x20), m32_lo | (m32_hi << 16));
        let m64_lo = ((mmio_alloc.w64.base >> 16) & 0xfff0) as u32;
        let m64_hi = ((mmio_alloc.w64.end.saturating_sub(1) >> 16) & 0xfff0) as u32;
        mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, 0x24), m64_lo | (m64_hi << 16) | 1);
        #[verifier::truncate]
        let m64_b_hi = (mmio_alloc.w64.base >> 32) as u32;
        #[verifier::truncate]
        let m64_e_hi = (mmio_alloc.w64.end.saturating_sub(1) >> 32) as u32;
        mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, 0x28), m64_b_hi);
        mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, 0x2c), m64_e_hi);
        if io_sz > 0 {
            let io_lo = ((io_alloc.pci_base >> 8) & 0xf0) as u32;
            let io_hi = (((io_alloc.end.saturating_sub(1)) >> 8) & 0xf0) as u32;
            #[verifier::truncate]
            let io_reg = (io_lo | (io_hi << 8)) as u16;
            mmio_write16(ecam_cfg_va(ecam_va, bus, slot, func, 0x1c), io_reg);
        }
        mmio_write16(ecam_cfg_va(ecam_va, bus, slot, func, 4), (cmd | 0x7) & !0x400);
        let root_slot = if bus == 0 { slot } else { parent_slot };
        stack.push(BusScan { bus: sec, parent_slot: root_slot, depth: depth + 1 });
    } else {
        let max_bars: usize = if htype == 1 { 2 } else { 6 };
        let mut b: usize = 0;
        while b < max_bars
            invariant
                0 <= b <= max_bars <= 6,
                mmio_alloc.wf(),
            decreases max_bars - b,
        {
            let reg = 0x10 + 4 * (b as u64);
            let orig = mmio_read(ecam_cfg_va(ecam_va, bus, slot, func, reg));
            if (orig & 1) != 0 {
                mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, reg), 0xffff_ffff);
                let lo = mmio_read(ecam_cfg_va(ecam_va, bus, slot, func, reg));
                if let Some(bar) = decode_io_bar_size(lo) {
                    if let Some((pci_port, cpu_pa)) = io_alloc.alloc(bar.size, bar.align) {
                        #[verifier::truncate]
                        let port32 = pci_port as u32;
                        mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, reg), port32 | 1);
                        d.bars[b] = pci_port;
                        d.bar_sizes[b] = bar.size;
                        d.bar_vas[b] = match crate::highmap::ioremap(cpu_pa, 4096) {
                            Some(v) => v,
                            None => 0,
                        };
                        d.is_io[b] = true;
                    }
                }
                b += 1;
            } else {
                let is64 = ((orig >> 1) & 3 == 2) && (b + 1 < max_bars);
                mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, reg), 0xffff_ffff);
                let lo = mmio_read(ecam_cfg_va(ecam_va, bus, slot, func, reg));
                let hi = if is64 {
                    mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, reg + 4), 0xffff_ffff);
                    Some(mmio_read(ecam_cfg_va(ecam_va, bus, slot, func, reg + 4)))
                } else {
                    None
                };
                if let Some(bar) = decode_bar_size(lo, hi) {
                    if let Some(addr) = mmio_alloc.alloc_bar(is64, bar.size, bar.align) {
                        #[verifier::truncate]
                        let addr_lo = addr as u32;
                        mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, reg), addr_lo);
                        if is64 {
                            #[verifier::truncate]
                            let addr_hi = (addr >> 32) as u32;
                            mmio_write(ecam_cfg_va(ecam_va, bus, slot, func, reg + 4), addr_hi);
                        }
                        d.bars[b] = addr;
                        d.bar_sizes[b] = bar.size;
                        d.bar_vas[b] = match crate::highmap::ioremap(addr, bar.size) {
                            Some(v) => v,
                            None => 0,
                        };
                    }
                }
                b += if is64 { 2 } else { 1 };
            }
        }
        mmio_write16(ecam_cfg_va(ecam_va, bus, slot, func, 4), (cmd | 0x7) & !0x400);
    }

    let pin = mmio_read8(ecam_cfg_va(ecam_va, bus, slot, func, 0x3d));
    d.irq_pin = pin;
    if pin >= 1 && pin <= 4 {
        let eff_slot = if bus == 0 { slot } else { parent_slot };
        let eff_pin = if bus == 0 { pin } else { swizzle_intx_pin(slot, pin) };
        let resolved = match dt_irq {
            Some((im, msk, ac, ic)) => resolve_dt_interrupt_map(0, eff_slot, 0, eff_pin, im, msk, ac, ic),
            None => None,
        };
        let resolved = match resolved {
            Some(v) => Some(v),
            None => resolve_acpi_prt(eff_slot, eff_pin, acpi_prt, acpi_prt_len),
        };
        d.irq = match resolved {
            Some(v) => v,
            None => intx_spi_for_pin(eff_slot, eff_pin),
        };
    }
    out.push(d);
    true
}

fn read_dt_prop_u32s(f: &dt::Fdt, n: dt::Node<'_>, prop_name: &str) -> Vec<u32> {
    let mut v = Vec::new();
    if let Some(p) = f.prop(n, prop_name) {
        let mut it = p.cells();
        loop
            invariant
                it.spec_data() == p.data,
                it.spec_wf(),
            decreases it.spec_data()@.len() - it.spec_pos(),
        {
            match it.next_u32() {
                Some(x) => v.push(x),
                None => break,
            }
        }
    }
    v
}

/// Find and configure multi-bus PCIe devices from either DT or ACPI MCFG + AML `_CRS`/`_PRT`.
#[verifier::exec_allows_no_decreases_clause]
pub fn probe_host(fdt: Option<&dt::Fdt>, acpi_ecam: Option<u64>) -> Vec<Dev> {
    let (ecam, mem32, mem64, io_win, imap, imask, addr_cells, int_cells, use_acpi) =
        match fdt {
            Some(f) => {
                let n = match f.find_compatible("pci-host-ecam-generic") {
                    Some(v) => v,
                    None => return Vec::new(),
                };
                let ecam = match f.reg(n, 0) {
                    Some((p, _sz)) => p,
                    None => return Vec::new(),
                };
                let mut m32 = (0u64, 0u64);
                let mut m64 = (0u64, 0u64);
                let mut iow = (0u64, 0u64, 0u64);
                let c = read_dt_prop_u32s(f, n, "ranges");
                let mut ri: usize = 0;
                while c.len() - ri >= 7
                    invariant
                        0 <= ri <= c@.len(),
                    decreases c@.len() - ri,
                {
                    let r0 = c[ri];
                    let pci = ((c[ri + 1] as u64) << 32) | (c[ri + 2] as u64);
                    let cpu = ((c[ri + 3] as u64) << 32) | (c[ri + 4] as u64);
                    let size = ((c[ri + 5] as u64) << 32) | (c[ri + 6] as u64);
                    let space = (r0 >> 24) & 3;
                    if space == 1 {
                        iow = (cpu, pci, size);
                    } else if space == 2 {
                        m32 = (cpu, size);
                    } else if space == 3 {
                        m64 = (cpu, size);
                    }
                    ri += 7;
                }
                let im = read_dt_prop_u32s(f, n, "interrupt-map");
                let msk = read_dt_prop_u32s(f, n, "interrupt-map-mask");
                let ac = match f.prop(n, "#address-cells") {
                    Some(p) => match p.first_u32() {
                        Some(v) => v as usize,
                        None => 3,
                    },
                    None => 3,
                };
                let ic = match f.prop(n, "#interrupt-cells") {
                    Some(p) => match p.first_u32() {
                        Some(v) => v as usize,
                        None => 1,
                    },
                    None => 1,
                };
                (ecam, m32, m64, iow, im, msk, ac, ic, false)
            }
            None => match acpi_ecam {
                Some(ecam) => {
                    let ac = crate::acpi::info();
                    let mut m32 = (0x1000_0000u64, 0x2eff_0000u64);
                    let mut m64 = (0x80_0000_0000u64, 0x80_0000_0000u64);
                    let mut iow = (0x3eff_0000u64, 0u64, 0x1_0000u64);
                    if let Some(ref info) = ac {
                        if let Some(v) = info.aml.pci_mmio32 {
                            m32 = v;
                        }
                        if let Some(v) = info.aml.pci_mmio64 {
                            m64 = v;
                        }
                        if let Some(v) = info.aml.pci_io {
                            iow = v;
                        }
                    }
                    (ecam, m32, m64, iow, Vec::new(), Vec::new(), 3, 1, true)
                }
                None => return Vec::new(),
            },
        };

    let acpi_info = if use_acpi { crate::acpi::info() } else { None };
    let dt_irq = if !use_acpi { Some((imap.as_slice(), imask.as_slice(), addr_cells, int_cells)) } else { None };
    let empty_prt: [(u8, u8, u32); 0] = [];
    let (acpi_prt, acpi_prt_len): (&[(u8, u8, u32)], u8) = match acpi_info {
        Some(ref a) => (&a.aml.prt, a.aml.prt_len),
        None => (&empty_prt, 0),
    };
    let mut out = Vec::new();
    let ecam_va = if ecam_in_boot_map(ecam) {
        crate::memory::p2v(ecam)
    } else if let Some(va) = crate::highmap::ioremap(ecam, PCI_ECAM_BUS0_MAP_SIZE) {
        va
    } else {
        return out;
    };
    ECAM.store(ecam_va);
    let mut mmio_alloc = PciMmioAllocator::new(mem32.0, mem32.1, mem64.0, mem64.1);
    let mut io_alloc = PciIoWindow::new(io_win.0, io_win.1, io_win.2);
    *WINDOWS.lock_irqsave() = (
        mmio_alloc.w32.base, mmio_alloc.w32.end,
        mmio_alloc.w64.base, mmio_alloc.w64.end,
        io_win.0, io_win.1, io_win.2,
    );

    let mut next_bus: u8 = 1;
    let mut stack: Vec<BusScan> = Vec::new();
    stack.push(BusScan { bus: 0, parent_slot: 0, depth: 0 });
    while !stack.is_empty()
        invariant
            mmio_alloc.wf(),
            forall|k: int| 0 <= k < stack@.len() ==> (#[trigger] stack@[k]).parent_slot < PCI_MAX_DEV,
    {
        let bs = match stack.pop() {
            Some(v) => v,
            None => break,
        };
        if bs.parent_slot < PCI_MAX_DEV {
            let mut slot: u8 = 0;
            while slot < PCI_MAX_DEV
                invariant
                    0 <= slot <= PCI_MAX_DEV,
                    mmio_alloc.wf(),
                    bs.parent_slot < PCI_MAX_DEV,
                    forall|k: int| 0 <= k < stack@.len() ==> (#[trigger] stack@[k]).parent_slot < PCI_MAX_DEV,
                decreases PCI_MAX_DEV - slot,
            {
                let mut single_fn = false;
                let mut func: u8 = 0;
                while func < PCI_MAX_FUNC
                    invariant
                        0 <= func <= PCI_MAX_FUNC,
                        slot < PCI_MAX_DEV,
                        mmio_alloc.wf(),
                        bs.parent_slot < PCI_MAX_DEV,
                        forall|k: int| 0 <= k < stack@.len() ==> (#[trigger] stack@[k]).parent_slot < PCI_MAX_DEV,
                    decreases PCI_MAX_FUNC - func,
                {
                    if single_fn && func > 0 {
                        break;
                    }
                    let cont = probe_device_fn(
                        ecam_va,
                        bs.bus,
                        bs.parent_slot,
                        bs.depth,
                        slot,
                        func,
                        &mut next_bus,
                        &mut single_fn,
                        &mut mmio_alloc,
                        &mut io_alloc,
                        io_win.2,
                        dt_irq,
                        acpi_prt,
                        acpi_prt_len,
                        &mut stack,
                        &mut out,
                    );
                    if !cont {
                        break;
                    }
                    func += 1;
                }
                slot += 1;
            }
        }
    }

    // Tighten subordinate bus numbers on bridges.
    let top_bus = next_bus.saturating_sub(1);
    let olen = out.len();
    let mut oi: usize = 0;
    while oi < olen
        invariant
            olen == out@.len(),
            0 <= oi <= olen,
        decreases olen - oi,
    {
        if out[oi].header_type == 1 {
            let breg = mmio_read(ecam_cfg_va(ecam_va, out[oi].bus, out[oi].slot, out[oi].func, 0x18));
            mmio_write(
                ecam_cfg_va(ecam_va, out[oi].bus, out[oi].slot, out[oi].func, 0x18),
                (breg & 0xffff) | ((top_bus as u32) << 16),
            );
        }
        oi += 1;
    }

    let mut kl = KLine::new();
    kl.push_str("pci: ECAM at ");
    kl.push_hex_u64(ecam);
    kl.push_str(", ");
    kl.push_dec_u64(olen as u64);
    kl.push_str(" functions across buses 0..=");
    kl.push_dec_u64(top_bus as u64);
    kl.push_str(", mem32 ");
    kl.push_hex_u64(mem32.0);
    kl.push_str("..");
    kl.push_hex_u64(mmio_alloc.w32.end);
    kl.push_str(", mem64 ");
    kl.push_hex_u64(mem64.0);
    kl.push_str("..");
    kl.push_hex_u64(mmio_alloc.w64.end);
    kl.print_line();
    {
        let mut pd = PROBED_DEVS.lock_irqsave();
        pd.clear();
        let mut pi: usize = 0;
        while pi < olen
            invariant
                olen == out@.len(),
                0 <= pi <= olen,
            decreases olen - pi,
        {
            pd.push((out[pi].bus, out[pi].slot, out[pi].func, out[pi].header_type));
            pi += 1;
        }
    }
    out
}

} // verus!
