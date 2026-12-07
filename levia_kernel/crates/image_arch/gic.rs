// SPDX-License-Identifier: Apache-2.0
//! The interrupt controller, both generations avos boots on.
//!
//! `accel=hvf` presents a GICv3 (distributor + redistributors, CPU interface
//! through system registers); `accel=tcg` with cortex-a72 presents a GICv2
//! (distributor + memory-mapped CPU interface). Register offsets and bit
//! names follow include/linux/irqchip/arm-gic-v3.h and arm-gic.h so a reader
//! can check them against the C drivers.
extern crate alloc;
use crate::console::KLine;
use crate::percpu::{PerCpu, MAX_CPUS};
use crate::sysreg::{
    dsb_ish, isb, mmio_read, mmio_read64, mmio_write, mmio_write64, mmio_write8,
    read_cntfrq, read_cntvct, read_icc_iar1, read_icc_sre, write_icc_bpr1, write_icc_ctlr,
    write_icc_eoir1, write_icc_igrpen1, write_icc_pmr, write_icc_sgi1r, write_icc_sre,
};
use crate::Machine;
use alloc::string::String;
use alloc::vec::Vec;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell, OnceSlot};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::vops::{bytes_eq, push_dec_u64};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[derive(Clone, Copy)]
pub enum Kind {
    None,
    V2 { dist: u64, cpu: u64 },
    V3 { dist: u64, redist: u64 },
}

// GICD (both generations)
pub const GICD_CTLR: u64 = 0x0000;
pub const GICD_IGROUPR: u64 = 0x0080;
pub const GICD_ISENABLER: u64 = 0x0100;
pub const GICD_ICENABLER: u64 = 0x0180;
pub const GICD_ICPENDR: u64 = 0x0280;
pub const GICD_ICACTIVER: u64 = 0x0380;
pub const GICD_IPRIORITYR: u64 = 0x0400;
pub const GICD_ITARGETSR: u64 = 0x0800; // v2 only
pub const GICD_ICFGR: u64 = 0x0c00;
pub const GICD_IROUTER: u64 = 0x6000;   // v3 only
pub const GICD_CTLR_RWP: u32 = 1 << 31;
pub const GICD_CTLR_ARE_NS: u32 = 1 << 4;
pub const GICD_CTLR_ENABLE_G1A: u32 = 1 << 1;
pub const GICD_CTLR_ENABLE_G1: u32 = 1 << 0;
// GICR (v3): RD_base frame, then the SGI_base frame 64 KiB above it
pub const GICR_WAKER: u64 = 0x0014;
pub const GICR_WAKER_PROCESSOR_SLEEP: u32 = 1 << 1;
pub const GICR_WAKER_CHILDREN_ASLEEP: u32 = 1 << 2;
pub const GICR_SGI_BASE: u64 = 0x10000;
// GICC (v2)
pub const GICC_CTLR: u64 = 0x00;
pub const GICC_PMR: u64 = 0x04;
pub const GICC_IAR: u64 = 0x0c;
pub const GICC_EOIR: u64 = 0x10;

pub const SPURIOUS: u32 = 1023;
pub const GICR_TYPER: u64 = 0x0008;
pub const GICR_TYPER_VLPIS: u64 = 1 << 1;
pub const GICR_TYPER_LAST: u64 = 1 << 4;
pub const GICD_SGIR: u64 = 0x0f00; // v2

/// The inter-processor interrupts, as SGI numbers. Linux's IPI_RESCHEDULE,
/// IPI_CALL_FUNC and IPI_CPU_STOP, in the same order.
pub const IPI_RESCHEDULE: u32 = 0;
pub const IPI_CALL_FUNC: u32 = 1;
pub const IPI_CPU_STOP: u32 = 2;

pub const MAX_IRQ: usize = 256;
/// Up to 16 handlers per line: INTx is shared across PCI slots onto four SPIs.
pub const SHARE: usize = 16;

pub const GIC_SPI_BASE: u32 = 32;
pub const GIC_MAX_SPI_END: u32 = 1020;
pub const GIC_LPI_BASE: u32 = 8192;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntidClass {
    Sgi,
    Ppi,
    Spi,
    Special,
    Reserved,
    Lpi,
}

pub open spec fn spec_classify_intid(intid: u32) -> IntidClass {
    if intid < 16u32 {
        IntidClass::Sgi
    } else if intid < 32u32 {
        IntidClass::Ppi
    } else if intid < 1020u32 {
        IntidClass::Spi
    } else if intid < 1024u32 {
        IntidClass::Special
    } else if intid < 8192u32 {
        IntidClass::Reserved
    } else {
        IntidClass::Lpi
    }
}

pub fn classify_intid(intid: u32) -> (cls: IntidClass)
    ensures
        cls == spec_classify_intid(intid),
        (cls == IntidClass::Sgi) <==> (intid < 16u32),
        (cls == IntidClass::Ppi) <==> (16u32 <= intid && intid < 32u32),
        (cls == IntidClass::Spi) <==> (32u32 <= intid && intid < 1020u32),
        (cls == IntidClass::Special) <==> (1020u32 <= intid && intid < 1024u32),
        (cls == IntidClass::Lpi) <==> (intid >= 8192u32),
{
    if intid < 16 {
        IntidClass::Sgi
    } else if intid < 32 {
        IntidClass::Ppi
    } else if intid < 1020 {
        IntidClass::Spi
    } else if intid < 1024 {
        IntidClass::Special
    } else if intid < 8192 {
        IntidClass::Reserved
    } else {
        IntidClass::Lpi
    }
}

pub fn is_sgi(intid: u32) -> (ok: bool)
    ensures ok <==> spec_classify_intid(intid) == IntidClass::Sgi,
{
    intid < 16
}

pub fn is_ppi(intid: u32) -> (ok: bool)
    ensures ok <==> spec_classify_intid(intid) == IntidClass::Ppi,
{
    intid >= 16 && intid < 32
}

pub fn is_spi(intid: u32) -> (ok: bool)
    ensures ok <==> spec_classify_intid(intid) == IntidClass::Spi,
{
    intid >= 32 && intid < 1020
}

pub fn is_lpi(intid: u32) -> (ok: bool)
    ensures ok <==> spec_classify_intid(intid) == IntidClass::Lpi,
{
    intid >= 8192
}

/// Compute `GICD_ISENABLER` / `GICD_IGROUPR` `(reg_offset, bit_mask)` for `intid < 1020`.
pub fn gicd_enable_reg_bit(intid: u32) -> (res: (u64, u32))
    requires
        intid < GIC_MAX_SPI_END,
    ensures
        res.0 == ((intid / 32u32) as u64) * 4u64,
        res.0 <= 124u64,
        res.0 % 4u64 == 0u64,
        res.1 == (1u32 << (intid % 32u32)),
        res.1 != 0u32,
{
    let reg = ((intid / 32) as u64) * 4;
    let shift = intid % 32;
    let bit = 1u32 << shift;
    proof {
        assert((1u32 << shift) != 0u32) by (bit_vector)
            requires shift < 32u32;
    }
    (reg, bit)
}

/// Compute `GICD_ICFGR` `(reg_offset, edge_bit_mask)` for `intid < 1020`.
pub fn gicd_icfgr_reg_bit(intid: u32) -> (res: (u64, u32))
    requires
        intid < GIC_MAX_SPI_END,
    ensures
        res.0 == ((intid / 16u32) as u64) * 4u64,
        res.0 <= 252u64,
        res.0 % 4u64 == 0u64,
        res.1 == (2u32 << ((intid % 16u32) * 2u32)),
        res.1 != 0u32,
{
    let reg = ((intid / 16) as u64) * 4;
    let shift = (intid % 16) * 2;
    let bit = 2u32 << shift;
    proof {
        assert((2u32 << shift) != 0u32) by (bit_vector)
            requires shift <= 30u32;
    }
    (reg, bit)
}

pub fn gicd_ipriority_offset(intid: u32) -> (off: u64)
    requires
        intid < GIC_MAX_SPI_END,
    ensures
        off == GICD_IPRIORITYR + (intid as u64),
        off < GICD_IPRIORITYR + 1020u64,
{
    GICD_IPRIORITYR + intid as u64
}

pub fn gicd_itargets_offset(intid: u32) -> (off: u64)
    requires
        GIC_SPI_BASE <= intid && intid < GIC_MAX_SPI_END,
    ensures
        off == GICD_ITARGETSR + (intid as u64),
        off >= GICD_ITARGETSR + 32u64,
        off < GICD_ITARGETSR + 1020u64,
{
    GICD_ITARGETSR + intid as u64
}

pub fn gicd_irouter_offset(intid: u32) -> (off: u64)
    requires
        GIC_SPI_BASE <= intid && intid < GIC_MAX_SPI_END,
    ensures
        off == GICD_IROUTER + 8u64 * (intid as u64),
        off % 8u64 == 0u64,
        off < GICD_IROUTER + 8160u64,
{
    GICD_IROUTER + 8 * (intid as u64)
}

pub fn gicr_typer_aff(mpidr: u64) -> (aff: u64)
    ensures
        aff <= 0xffff_ffffu64,
{
    let hi = ((mpidr >> 32) & 0xff) << 24;
    let lo = mpidr & 0xff_ffff;
    let aff = hi | lo;
    proof {
        assert(((((mpidr >> 32u64) & 0xffu64) << 24u64) | (mpidr & 0xff_ffffu64)) <= 0xffff_ffffu64)
            by (bit_vector);
    }
    aff
}

pub fn gicr_sgi1r_val(mpidr: u64, ipi: u32) -> (val: u64)
    requires
        ipi < 16u32,
    ensures
        ((val >> 24u64) & 0xfu64) == ipi as u64,
{
    let aff0 = mpidr & 0xf; // QEMU virt: at most 16 CPUs per cluster
    let aff1 = (mpidr >> 8) & 0xff;
    let aff2 = (mpidr >> 16) & 0xff;
    let aff3 = (mpidr >> 32) & 0xff;
    proof {
        assert(aff0 < 16u64) by (bit_vector)
            requires aff0 == (mpidr & 0xfu64);
    }
    let target_list = 1u64 << aff0;
    let v = (aff3 << 48) | (aff2 << 32) | ((ipi as u64) << 24) | (aff1 << 16) | target_list;
    proof {
        assert((((((mpidr >> 32u64) & 0xffu64) << 48u64)
            | (((mpidr >> 16u64) & 0xffu64) << 32u64)
            | ((ipi as u64) << 24u64)
            | (((mpidr >> 8u64) & 0xffu64) << 16u64)
            | (1u64 << (mpidr & 0xfu64))) >> 24u64) & 0xfu64 == (ipi as u64))
            by (bit_vector)
            requires ipi < 16u32;
    }
    v
}

pub fn gicd_sgir_val(mask: u8, ipi: u32) -> (val: u32)
    requires
        ipi < 16u32,
    ensures
        (val & 0xfu32) == ipi,
        ((val >> 16u32) & 0xffu32) == mask as u32,
{
    let v = ((mask as u32) << 16) | ipi;
    proof {
        assert((((mask as u32) << 16u32) | ipi) & 0xfu32 == ipi
            && (((((mask as u32) << 16u32) | ipi) >> 16u32) & 0xffu32) == (mask as u32))
            by (bit_vector)
            requires ipi < 16u32;
    }
    v
}

/// Validate a GICv2m SPI range `[base, base + count)` within `[32, 1020)`.
pub fn validate_v2m_range(
    typer: u32,
    override_base: Option<u32>,
    override_count: Option<u32>,
) -> (res: Option<(u32, u32)>)
    ensures
        res.is_some() ==> ({
            let (base, count) = res.unwrap();
            GIC_SPI_BASE <= base
                && count > 0u32
                && (base as u64) + (count as u64) <= GIC_MAX_SPI_END as u64
        }),
{
    let mut base_spi = (typer >> 16) & 0x3ff;
    let mut num_spis = typer & 0x3ff;
    if let Some(v) = override_base {
        base_spi = v;
    }
    if let Some(v) = override_count {
        num_spis = v;
    }
    if num_spis == 0 || base_spi < GIC_SPI_BASE {
        return None;
    }
    let end = match base_spi.checked_add(num_spis) {
        Some(e) => e,
        None => return None,
    };
    if end > GIC_MAX_SPI_END {
        return None;
    }
    Some((base_spi, num_spis))
}

/// Allocate the next MSI SPI from `[base_spi, base_spi + num_spis)` within `MAX_IRQ`.
pub fn alloc_v2m_spi(base_spi: u32, num_spis: u32, next: u32) -> (res: Option<(u32, u32)>)
    requires
        GIC_SPI_BASE <= base_spi,
        (base_spi as u64) + (num_spis as u64) <= GIC_MAX_SPI_END as u64,
    ensures
        res.is_some() ==> ({
            let (intid, new_next) = res.unwrap();
            base_spi <= intid
                && (intid as u64) < (base_spi as u64) + (num_spis as u64)
                && intid < GIC_MAX_SPI_END
                && (intid as usize) < MAX_IRQ
                && new_next == next + 1u32
        }),
{
    if next >= num_spis {
        return None;
    }
    let intid = base_spi + next;
    if (intid as usize) >= MAX_IRQ {
        return None;
    }
    Some((intid, next + 1))
}

pub fn is_in_v2m_range(intid: u32, base: u32, count: u32) -> (ok: bool)
    requires
        (base as u64) + (count as u64) <= u32::MAX as u64,
    ensures
        ok <==> (base <= intid && (intid as u64) < (base as u64) + (count as u64)),
{
    intid >= base && intid < base + count
}

pub fn per_cpu_irq_count_idx(cpu: usize, intid: u32) -> (idx: Option<usize>)
    ensures
        (cpu < 8usize && (intid as usize) < MAX_IRQ) <==> idx.is_some(),
        idx.is_some() ==> idx.unwrap() < 8usize * MAX_IRQ,
{
    if cpu < 8 && (intid as usize) < MAX_IRQ {
        Some(cpu * MAX_IRQ + (intid as usize))
    } else {
        None
    }
}

/// Allocate the lowest free SPI slot from `bitmap[0..16]` (covering up to 1024 SPIs).
pub fn alloc_v2m_bitmap(
    base_spi: u32,
    num_spis: u32,
    bitmap: &mut [u64; 16],
) -> (res: Option<u32>)
    requires
        GIC_SPI_BASE <= base_spi,
        (base_spi as u64) + (num_spis as u64) <= GIC_MAX_SPI_END as u64,
    ensures
        res.is_some() ==> ({
            let intid = res.unwrap();
            base_spi <= intid
                && (intid as u64) < (base_spi as u64) + (num_spis as u64)
                && intid < GIC_MAX_SPI_END
                && (intid as usize) < MAX_IRQ
        }),
{
    let limit = if num_spis > 1024 { 1024u32 } else { num_spis };
    let mut off: u32 = 0;
    while off < limit
        invariant
            0 <= off <= limit <= 1024,
            limit <= num_spis,
            GIC_SPI_BASE <= base_spi,
            (base_spi as u64) + (num_spis as u64) <= GIC_MAX_SPI_END as u64,
        decreases limit - off,
    {
        let word = (off / 64) as usize;
        let bit = off % 64;
        let mask = 1u64 << bit;
        if (bitmap[word] & mask) == 0 {
            let intid = base_spi + off;
            if (intid as usize) < MAX_IRQ {
                bitmap[word] = bitmap[word] | mask;
                return Some(intid);
            }
            return None;
        }
        off = off + 1;
    }
    None
}

/// Release a previously allocated V2M SPI back to `bitmap`.
pub fn free_v2m_bitmap(
    base_spi: u32,
    num_spis: u32,
    intid: u32,
    bitmap: &mut [u64; 16],
) -> (ok: bool) {
    if intid < base_spi {
        return false;
    }
    let off = intid - base_spi;
    if off >= num_spis || off >= 1024 {
        return false;
    }
    let word = (off / 64) as usize;
    let bit = off % 64;
    let mask = 1u64 << bit;
    let was_set = (bitmap[word] & mask) != 0;
    bitmap[word] = bitmap[word] & !mask;
    was_set
}

pub trait IrqHandler: Sync {
    fn handle(&self);
}

pub trait IpiHook: Sync {
    fn handle_ipi(&self, ipi: u32);
}

pub trait IrqTraceHook: Sync {
    fn on_irq_entry(&self, irq: u32);
    fn on_irq_exit(&self, irq: u32, handled: bool);
}

#[derive(Clone, Copy)]
struct IrqSlot {
    tag: &'static str,
    handler: &'static dyn IrqHandler,
}

struct IrqNames {
    names: [Option<&'static str>; MAX_IRQ],
}

exec static HANDLERS_CLASS: LockClass = LockClass::new("gic_handlers");
exec static HANDLERS: SpinLock<Vec<Option<IrqSlot>>> = SpinLock::new(&HANDLERS_CLASS, Vec::new());

struct IrqCounts {
    vals: [AtomicU64Cell; MAX_IRQ],
}

impl IrqCounts {
    const fn new() -> Self {
        IrqCounts {
            vals: [
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
            ],
        }
    }
}

exec static COUNTS: PerCpu<IrqCounts> = PerCpu::new(
    IrqCounts::new(),
    IrqCounts::new(),
    IrqCounts::new(),
    IrqCounts::new(),
    IrqCounts::new(),
    IrqCounts::new(),
    IrqCounts::new(),
    IrqCounts::new(),
);
exec static HANDLER_MASK: [AtomicU64Cell; 4] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

struct V2m {
    doorbell_pa: u64,
    base_spi: u32,
    num_spis: u32,
    bitmap: [u64; 16],
}

/// Per CPU: its redistributor (v3) or its CPU-interface target mask / last IAR (v2).
exec static REDIST: PerCpu<AtomicU64Cell> = PerCpu::new(
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
);
exec static V2_LAST_IAR: PerCpu<AtomicU32Cell> = PerCpu::new(
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
);
exec static V2_MASK: PerCpu<AtomicU32Cell> = PerCpu::new(
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
);

exec static KIND: AtomicU32Cell = AtomicU32Cell::new(0);
exec static DIST: AtomicU64Cell = AtomicU64Cell::new(0);
exec static CPU_OR_REDIST: AtomicU64Cell = AtomicU64Cell::new(0);
exec static TIMER_IRQ: AtomicU64Cell = AtomicU64Cell::new(27);
exec static UART_IRQ: AtomicU64Cell = AtomicU64Cell::new(33);
exec static UART_BASE: AtomicU64Cell = AtomicU64Cell::new(0);

exec static IRQ_NAMES_CLASS: LockClass = LockClass::new("gic_irq_names");
exec static IRQ_NAMES: SpinLock<IrqNames> =
    SpinLock::new(&IRQ_NAMES_CLASS, IrqNames { names: [None; MAX_IRQ] });

pub exec static TOTAL_IRQS: PerCpu<AtomicU64Cell> = PerCpu::new(
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
);
/// Monotonic count of non-SGI, non-timer hardware device IRQs for `/sys/power/wakeup_count`.
pub exec static DEVICE_IRQS: AtomicU64Cell = AtomicU64Cell::new(0);

pub fn total_irq_count() -> u64 {
    let mut sum: u64 = 0;
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant 0 <= c <= MAX_CPUS,
        decreases MAX_CPUS - c,
    {
        sum = sum.wrapping_add(TOTAL_IRQS.on(c).load_relaxed());
        c += 1;
    }
    sum
}

exec static V2M_CLASS: LockClass = LockClass::new("gic_v2m");
exec static V2M: SpinLock<Option<V2m>> = SpinLock::new(&V2M_CLASS, None);

exec static IPI_HOOK: OnceSlot<Option<&'static dyn IpiHook>> = OnceSlot::new(None);
exec static IRQ_TRACE_HOOK: OnceSlot<Option<&'static dyn IrqTraceHook>> = OnceSlot::new(None);

exec static LAST_IRQ_ID: PerCpu<AtomicU32Cell> = PerCpu::new(
    AtomicU32Cell::new(SPURIOUS),
    AtomicU32Cell::new(SPURIOUS),
    AtomicU32Cell::new(SPURIOUS),
    AtomicU32Cell::new(SPURIOUS),
    AtomicU32Cell::new(SPURIOUS),
    AtomicU32Cell::new(SPURIOUS),
    AtomicU32Cell::new(SPURIOUS),
    AtomicU32Cell::new(SPURIOUS),
);

pub fn set_ipi_hook<H: IpiHook + 'static>(h: &'static H) {
    IPI_HOOK.set(Some(h as &'static dyn IpiHook));
}

pub fn set_irq_trace_hook<H: IrqTraceHook + 'static>(h: &'static H) {
    IRQ_TRACE_HOOK.set(Some(h as &'static dyn IrqTraceHook));
}

pub fn last_irq(cpu: usize) -> u32 {
    if cpu < MAX_CPUS {
        LAST_IRQ_ID.on(cpu).load_relaxed()
    } else {
        SPURIOUS
    }
}

/// 0 = SGI/IPI, 1 = timer PPI, 2 = peripheral/device IRQ.
pub fn irq_source_kind(intid: u32) -> u8 {
    if is_sgi(intid) {
        0
    } else if (intid as u64) == TIMER_IRQ.load() {
        1
    } else {
        2
    }
}

fn current_kind() -> Kind {
    let k = KIND.load();
    if k == 3 {
        Kind::V3 { dist: DIST.load(), redist: CPU_OR_REDIST.load() }
    } else if k == 2 {
        Kind::V2 { dist: DIST.load(), cpu: CPU_OR_REDIST.load() }
    } else {
        Kind::None
    }
}

/// Enable one interrupt at the distributor/redistributor.
#[verifier::exec_allows_no_decreases_clause]
fn enable(kind: Kind, intid: u32) {
    if intid >= GIC_MAX_SPI_END {
        return;
    }
    let (reg, bit) = gicd_enable_reg_bit(intid);
    let prio_off = gicd_ipriority_offset(intid);
    let cls = classify_intid(intid);
    match kind {
        Kind::V3 { dist, .. } => {
            let _ = dist;
            match cls {
                IntidClass::Sgi | IntidClass::Ppi => {
                    let sgi = REDIST.this().load().wrapping_add(GICR_SGI_BASE);
                    mmio_write(sgi.wrapping_add(GICD_IGROUPR), 0xffff_ffff);
                    mmio_write8(sgi.wrapping_add(prio_off), 0x80);
                    mmio_write(sgi.wrapping_add(GICD_ISENABLER), bit);
                    let rd = sgi.wrapping_sub(GICR_SGI_BASE);
                    while mmio_read(rd) & (1 << 3) != 0 {}
                }
                IntidClass::Spi => {
                    let grp = dist.wrapping_add(GICD_IGROUPR).wrapping_add(reg);
                    mmio_write(grp, mmio_read(grp) | bit);
                    mmio_write8(dist.wrapping_add(prio_off), 0x80);
                    mmio_write64(dist.wrapping_add(gicd_irouter_offset(intid)), 0);
                    mmio_write(dist.wrapping_add(GICD_ISENABLER).wrapping_add(reg), bit);
                    while mmio_read(dist.wrapping_add(GICD_CTLR)) & GICD_CTLR_RWP != 0 {}
                }
                _ => {}
            }
        }
        Kind::V2 { dist, .. } => {
            mmio_write8(dist.wrapping_add(prio_off), 0x80);
            if is_spi(intid) {
                mmio_write8(dist.wrapping_add(gicd_itargets_offset(intid)), 0x01);
            }
            mmio_write(dist.wrapping_add(GICD_ISENABLER).wrapping_add(reg), bit);
        }
        Kind::None => {}
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn set_irq_masked(intid: u32, masked: bool) {
    if intid >= GIC_MAX_SPI_END {
        return;
    }
    let (reg, bit) = gicd_enable_reg_bit(intid);
    let cur_kind = current_kind();
    if !masked {
        enable(cur_kind, intid);
        return;
    }
    match cur_kind {
        Kind::V3 { dist, .. } => {
            if is_sgi(intid) || is_ppi(intid) {
                let sgi = REDIST.this().load().wrapping_add(GICR_SGI_BASE);
                mmio_write(sgi.wrapping_add(GICD_ICENABLER), bit);
                let rd = sgi.wrapping_sub(GICR_SGI_BASE);
                while mmio_read(rd) & (1 << 3) != 0 {}
            } else {
                mmio_write(dist.wrapping_add(GICD_ICENABLER).wrapping_add(reg), bit);
                while mmio_read(dist.wrapping_add(GICD_CTLR)) & GICD_CTLR_RWP != 0 {}
            }
        }
        Kind::V2 { dist, .. } => {
            mmio_write(dist.wrapping_add(GICD_ICENABLER).wrapping_add(reg), bit);
        }
        Kind::None => {}
    }
}

fn wait_gicd_rwp(dist: u64) {
    let mut rwp: usize = 0;
    while rwp < 1_000_000
        invariant
            0 <= rwp <= 1_000_000,
        decreases 1_000_000usize - rwp,
    {
        if (mmio_read(dist.wrapping_add(GICD_CTLR)) & GICD_CTLR_RWP) == 0 {
            break;
        }
        rwp += 1;
    }
}

fn disable_clear_spis(dist: u64, is_v3: bool) {
    // Skip word 0 (SGIs/PPIs 0..31); clear SPIs 32..255 across words 1..8.
    let mut w: usize = 1;
    while w < 8
        invariant
            1 <= w <= 8,
        decreases 8usize - w,
    {
        let off = (w as u64) * 4u64;
        mmio_write(dist.wrapping_add(GICD_ICENABLER).wrapping_add(off), 0xffff_ffff);
        mmio_write(dist.wrapping_add(GICD_ICACTIVER).wrapping_add(off), 0xffff_ffff);
        mmio_write(dist.wrapping_add(GICD_ICPENDR).wrapping_add(off), 0xffff_ffff);
        w += 1;
    }
    if is_v3 {
        wait_gicd_rwp(dist);
    }
}

/// Bring the distributor up (once, on the boot CPU), then this CPU's
/// interface, and unmask the timer and UART lines. Returns the generation's
/// name for the boot log.
pub fn init(m: &Machine) -> &'static str {
    TIMER_IRQ.store(m.timer_irq as u64);
    UART_IRQ.store(m.uart_irq as u64);
    UART_BASE.store(m.uart);
    let name = match m.gic {
        Kind::V3 { dist, redist } => {
            KIND.store(3);
            DIST.store(dist);
            CPU_OR_REDIST.store(redist);
            mmio_write(dist.wrapping_add(GICD_CTLR), 0);
            wait_gicd_rwp(dist);
            disable_clear_spis(dist, true);
            mmio_write(
                dist.wrapping_add(GICD_CTLR),
                GICD_CTLR_ARE_NS | GICD_CTLR_ENABLE_G1A | GICD_CTLR_ENABLE_G1,
            );
            wait_gicd_rwp(dist);
            "GICv3"
        }
        Kind::V2 { dist, cpu } => {
            KIND.store(2);
            DIST.store(dist);
            CPU_OR_REDIST.store(cpu);
            mmio_write(dist.wrapping_add(GICD_CTLR), 0);
            disable_clear_spis(dist, false);
            mmio_write(dist.wrapping_add(GICD_CTLR), 1);
            "GICv2"
        }
        Kind::None => "none (no GIC in the device tree)",
    };
    let _ = cpu_init();
    enable(m.gic, m.uart_irq);
    name
}

/// Disable distributor forwarding, clear all SPIs, and silence this CPU's interface before kexec.
pub fn quiesce_all() {
    match current_kind() {
        Kind::V3 { dist, .. } => {
            mmio_write(dist.wrapping_add(GICD_CTLR), 0);
            wait_gicd_rwp(dist);
            disable_clear_spis(dist, true);
        }
        Kind::V2 { dist, .. } => {
            mmio_write(dist.wrapping_add(GICD_CTLR), 0);
            disable_clear_spis(dist, false);
        }
        Kind::None => {}
    }
    cpu_down();
}

/// `gic_cpu_init()` / `gic_cpu_sys_reg_init()`: this CPU's interface, its
/// private interrupts (the timer, the IPIs), for boot and secondary alike.
/// Returns false if a GICv3 has no redistributor for this CPU.
#[verifier::exec_allows_no_decreases_clause]
pub fn cpu_init() -> bool {
    let cpu = crate::percpu::this_cpu();
    let cur_kind = current_kind();
    match cur_kind {
        Kind::V3 { redist, .. } => {
            let mpidr = crate::percpu::current_mpidr();
            let aff = gicr_typer_aff(mpidr);
            let mut rd = redist;
            let mut found: u64 = 0;
            let mut step: usize = 0;
            while step < 64
                invariant
                    0 <= step <= 64,
                decreases 64 - step,
            {
                let typer = mmio_read64(rd.wrapping_add(GICR_TYPER));
                if (typer >> 32) == aff {
                    found = rd;
                    break;
                }
                if (typer & GICR_TYPER_LAST) != 0 {
                    break;
                }
                let stride: u64 = if (typer & GICR_TYPER_VLPIS) != 0 { 0x40000 } else { 0x20000 };
                rd = rd.wrapping_add(stride);
                step += 1;
            }
            if found == 0 {
                return false;
            }
            REDIST.on(cpu).store(found);
            let waker = mmio_read(found.wrapping_add(GICR_WAKER)) & !GICR_WAKER_PROCESSOR_SLEEP;
            mmio_write(found.wrapping_add(GICR_WAKER), waker);
            let t0 = read_cntvct();
            let freq = read_cntfrq();
            while (mmio_read(found.wrapping_add(GICR_WAKER)) & GICR_WAKER_CHILDREN_ASLEEP) != 0 {
                if read_cntvct().wrapping_sub(t0) > freq {
                    let mut kl = KLine::new();
                    kl.push_str("avos-rust: CPU");
                    kl.push_dec_u64(cpu as u64);
                    kl.push_str(": GIC redistributor failed to wake up");
                    kl.print_line();
                    break;
                }
            }
            write_icc_sre(read_icc_sre() | 1);
            isb();
            write_icc_pmr(0xf0);
            write_icc_bpr1(0);
            write_icc_ctlr(0);
            write_icc_igrpen1(1);
            isb();
        }
        Kind::V2 { dist, cpu: cpuif } => {
            V2_MASK.on(cpu).store((mmio_read(dist.wrapping_add(GICD_ITARGETSR)) & 0xff) as u32);
            mmio_write(cpuif.wrapping_add(GICC_PMR), 0xf0);
            mmio_write(cpuif.wrapping_add(GICC_CTLR), 1);
        }
        Kind::None => return true,
    }
    enable(cur_kind, IPI_RESCHEDULE);
    enable(cur_kind, IPI_CALL_FUNC);
    enable(cur_kind, IPI_CPU_STOP);
    #[verifier::truncate]
    let timer_irq = TIMER_IRQ.load() as u32;
    enable(cur_kind, timer_irq);
    true
}

/// Take this CPU's interface down before it goes offline: no interrupt may
/// be signalled to a CPU that is about to stop.
pub fn cpu_down() {
    let k = KIND.load();
    if k == 3 {
        write_icc_igrpen1(0);
        isb();
    } else if k == 2 {
        let cpu = CPU_OR_REDIST.load();
        mmio_write(cpu.wrapping_add(GICC_CTLR), 0);
    }
}

/// Send SGI `ipi` to logical CPU `target`.
pub fn send_ipi(target: usize, ipi: u32) {
    if !is_sgi(ipi) || target >= MAX_CPUS {
        return;
    }
    let k = KIND.load();
    if k == 3 {
        let mpidr = crate::percpu::MPIDR[target].load();
        let v = gicr_sgi1r_val(mpidr, ipi);
        dsb_ish();
        write_icc_sgi1r(v);
        isb();
    } else if k == 2 {
        let dist = DIST.load();
        #[verifier::truncate]
        let mask = V2_MASK.on(target).load() as u8;
        dsb_ish();
        mmio_write(dist.wrapping_add(GICD_SGIR), gicd_sgir_val(mask, ipi));
    }
}

/// Probe ARM GICv2m MSI frame from either device tree or ACPI MADT.
pub fn init_v2m(fdt: Option<&dt::Fdt>, acpi_v2m: Option<(u64, Option<u32>, Option<u32>)>) {
    let (base_pa, override_base, override_count) = match fdt {
        Some(f) => {
            let n = match f.find_compatible("arm,gic-v2m-frame") {
                Some(v) => v,
                None => return,
            };
            let pa = match f.reg(n, 0) {
                Some((p, _sz)) => p,
                None => return,
            };
            let obase = match f.prop(n, "arm,msi-base-spi") {
                Some(p) => p.first_u32(),
                None => None,
            };
            let ocount = match f.prop(n, "arm,msi-num-spis") {
                Some(p) => p.first_u32(),
                None => None,
            };
            (pa, obase, ocount)
        }
        None => match acpi_v2m {
            Some(v) => v,
            None => return,
        },
    };
    let va = match crate::highmap::ioremap(base_pa, 0x1000) {
        Some(v) => v,
        None => return,
    };
    let typer = mmio_read(va.wrapping_add(0x008));
    let (base_spi, num_spis) = match validate_v2m_range(typer, override_base, override_count) {
        Some(v) => v,
        None => return,
    };
    let doorbell_pa = base_pa.wrapping_add(0x040);
    *V2M.lock_irqsave() = Some(V2m { doorbell_pa, base_spi, num_spis, bitmap: [0u64; 16] });
    let mut kl = KLine::new();
    kl.push_str("gicv2m: range [");
    kl.push_dec_u64(base_spi as u64);
    kl.push_str("..");
    kl.push_dec_u64((base_spi as u64) + (num_spis as u64));
    kl.push_str(") doorbell ");
    kl.push_hex_u64(doorbell_pa);
    kl.print_line();
}

/// Allocate an edge-triggered MSI SPI and enable it on the distributor.
pub fn alloc_msi() -> Option<(u64, u32)> {
    let (doorbell_pa, intid) = {
        let mut g = V2M.lock_irqsave();
        let v = match &mut *g {
            Some(v) => v,
            None => return None,
        };
        if v.base_spi < GIC_SPI_BASE || (v.base_spi as u64) + (v.num_spis as u64) > GIC_MAX_SPI_END as u64 {
            return None;
        }
        let intid = alloc_v2m_bitmap(v.base_spi, v.num_spis, &mut v.bitmap)?;
        (v.doorbell_pa, intid)
    };
    let cur_kind = current_kind();
    let (reg, bit) = gicd_icfgr_reg_bit(intid);
    match cur_kind {
        Kind::V3 { dist, .. } | Kind::V2 { dist, .. } => {
            let icfgr = dist.wrapping_add(GICD_ICFGR).wrapping_add(reg);
            let cur = mmio_read(icfgr);
            mmio_write(icfgr, cur | bit);
        }
        Kind::None => return None,
    }
    enable(cur_kind, intid);
    Some((doorbell_pa, intid))
}

/// Free a previously allocated MSI SPI and mask it on the distributor.
pub fn free_msi(intid: u32) {
    set_irq_masked(intid, true);
    {
        let mut g = V2M.lock_irqsave();
        if let Some(ref mut v) = *g {
            let _ = free_v2m_bitmap(v.base_spi, v.num_spis, intid, &mut v.bitmap);
        }
    }
    if (intid as usize) < MAX_IRQ {
        IRQ_NAMES.lock_irqsave().names[intid as usize] = None;
    }
}

pub fn register_irq_name(intid: u32, name: &'static str) {
    if (intid as usize) < MAX_IRQ {
        IRQ_NAMES.lock_irqsave().names[intid as usize] = Some(name);
    }
}

fn chip_name() -> &'static str {
    let k = KIND.load();
    if k == 3 {
        "GICv3"
    } else if k == 2 {
        "GIC-400"
    } else {
        "none"
    }
}

fn v2m_bounds() -> Option<(u32, u32)> {
    let g = V2M.lock_irqsave();
    match &*g {
        Some(v) => Some((v.base_spi, v.num_spis)),
        None => None,
    }
}

fn irq_in_v2m(range: Option<(u32, u32)>, intid: u32) -> bool {
    match range {
        Some((base, cnt)) => {
            if (base as u64) + (cnt as u64) <= u32::MAX as u64 {
                is_in_v2m_range(intid, base, cnt)
            } else {
                false
            }
        }
        None => false,
    }
}

fn snapshot_irq_counts(n: usize) -> (all_counts: Vec<[u64; 8]>)
    requires
        n <= 8usize,
    ensures
        all_counts@.len() == MAX_IRQ,
{
    let mut all_counts: Vec<[u64; 8]> = Vec::with_capacity(MAX_IRQ);
    let mut i: usize = 0;
    while i < MAX_IRQ
        invariant
            0 <= i <= MAX_IRQ,
            all_counts@.len() == i,
        decreases MAX_IRQ - i,
    {
        all_counts.push([0u64; 8]);
        i += 1;
    }
    let mut c: usize = 0;
    while c < n
        invariant
            0 <= c <= n <= 8,
            all_counts@.len() == MAX_IRQ,
        decreases n - c,
    {
        let cg = COUNTS.on(c);
        let mut irq: usize = 0;
        while irq < MAX_IRQ
            invariant
                0 <= irq <= MAX_IRQ,
                c < 8,
                all_counts@.len() == MAX_IRQ,
            decreases MAX_IRQ - irq,
        {
            let mut row = all_counts[irq];
            row[c] = cg.vals[irq].load_relaxed();
            vfs::vops::vec_set(&mut all_counts, irq, row);
            irq += 1;
        }
        c += 1;
    }
    all_counts
}

fn fill_has_handler(slots: &Vec<Option<IrqSlot>>, has: &mut [bool; MAX_IRQ]) {
    if slots.len() >= MAX_IRQ * SHARE {
        let mut i: usize = 0;
        while i < MAX_IRQ
            invariant
                0 <= i <= MAX_IRQ,
                slots@.len() >= MAX_IRQ * SHARE,
            decreases MAX_IRQ - i,
        {
            has[i] = slots[i * SHARE].is_some();
            i += 1;
        }
    }
}

fn snapshot_has_handler() -> [bool; MAX_IRQ] {
    let mut has = [false; MAX_IRQ];
    let hg = HANDLERS.lock_irqsave();
    fill_has_handler(&*hg, &mut has);
    has
}

/// Snapshot active IRQ descriptors for `/sys/kernel/irq/<irq>/*`.
pub fn irq_sysfs_entries() -> Vec<(u32, &'static str, &'static str, bool, [u64; 8])> {
    let p = crate::percpu::possible();
    let n = if p < 8 { p } else { 8 };
    let chip = chip_name();
    let v2m_range = v2m_bounds();
    let names = IRQ_NAMES.lock_irqsave().names;
    let has_handler = snapshot_has_handler();
    let all_counts = snapshot_irq_counts(n);
    let timer = TIMER_IRQ.load();
    let uart = UART_IRQ.load();
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < MAX_IRQ
        invariant
            0 <= i <= MAX_IRQ,
            n <= 8,
            all_counts@.len() == MAX_IRQ,
        decreases MAX_IRQ - i,
    {
        let counts = all_counts[i];
        let mut total: u64 = 0;
        let mut c: usize = 0;
        while c < n
            invariant
                0 <= c <= n <= 8,
            decreases n - c,
        {
            total = total.wrapping_add(counts[c]);
            c += 1;
        }
        let named = names[i].is_some();
        if total != 0 || has_handler[i] || named || (i as u64) == timer || (i as u64) == uart {
            let is_msi = irq_in_v2m(v2m_range, i as u32);
            let what = if let Some(nm) = names[i] {
                nm
            } else if i < 16 {
                "IPI"
            } else if (i as u64) == timer {
                "arch_timer"
            } else if (i as u64) == uart {
                "uart-pl011"
            } else if is_msi {
                "virtio-pci-msix"
            } else {
                "virtio-pci"
            };
            let is_edge = i < 16 || is_msi;
            out.push((i as u32, chip, what, is_edge, counts));
        }
        i += 1;
    }
    out
}

fn push_right_dec(out: &mut String, val: u64, width: usize) {
    let mut tmp = String::new();
    push_dec_u64(&mut tmp, val);
    let len = tmp.as_str().as_bytes().len();
    let mut pad: usize = if width > len { width - len } else { 0 };
    while pad > 0
        decreases pad,
    {
        out.push(' ');
        pad -= 1;
    }
    out.push_str(tmp.as_str());
}

fn push_right_str(out: &mut String, val: &str, width: usize) {
    let len = val.as_bytes().len();
    let mut pad: usize = if width > len { width - len } else { 0 };
    while pad > 0
        decreases pad,
    {
        out.push(' ');
        pad -= 1;
    }
    out.push_str(val);
}

fn push_left_str(out: &mut String, val: &str, width: usize) {
    let len = val.as_bytes().len();
    out.push_str(val);
    let mut pad: usize = if width > len { width - len } else { 0 };
    while pad > 0
        decreases pad,
    {
        out.push(' ');
        pad -= 1;
    }
}

/// `/proc/interrupts`: every line that has fired, per CPU, with registered driver names.
pub fn proc_interrupts() -> String {
    let p = crate::percpu::possible();
    let n = if p < 8 { p } else { 8 };
    let chip = chip_name();
    let v2m_range = v2m_bounds();
    let names = IRQ_NAMES.lock_irqsave().names;
    let all_counts = snapshot_irq_counts(n);
    let timer = TIMER_IRQ.load();
    let uart = UART_IRQ.load();
    let mut s = String::new();
    s.push_str("    ");
    let mut c: usize = 0;
    while c < n
        invariant
            0 <= c <= n <= 8,
        decreases n - c,
    {
        s.push_str("       CPU");
        push_dec_u64(&mut s, c as u64);
        c += 1;
    }
    s.push('\n');
    let mut i: usize = 0;
    while i < MAX_IRQ
        invariant
            0 <= i <= MAX_IRQ,
            n <= 8,
            all_counts@.len() == MAX_IRQ,
        decreases MAX_IRQ - i,
    {
        let counts = all_counts[i];
        let mut total: u64 = 0;
        let mut ci: usize = 0;
        while ci < n
            invariant
                0 <= ci <= n <= 8,
            decreases n - ci,
        {
            total = total.wrapping_add(counts[ci]);
            ci += 1;
        }
        if total != 0 {
            let is_msi = irq_in_v2m(v2m_range, i as u32);
            push_right_dec(&mut s, i as u64, 3);
            s.push(':');
            let mut cj: usize = 0;
            while cj < n
                invariant
                    0 <= cj <= n <= 8,
                decreases n - cj,
            {
                s.push(' ');
                push_right_dec(&mut s, counts[cj], 10);
                cj += 1;
            }
            let what = if let Some(nm) = names[i] {
                nm
            } else if i < 16 {
                "IPI"
            } else if (i as u64) == timer {
                "arch_timer"
            } else if (i as u64) == uart {
                "uart-pl011"
            } else if is_msi {
                "virtio-pci-msix"
            } else {
                "virtio-pci"
            };
            let trig = if i < 16 || is_msi { "Edge" } else { "Level" };
            s.push(' ');
            push_right_str(&mut s, chip, 9);
            s.push(' ');
            push_right_dec(&mut s, i as u64, 3);
            s.push(' ');
            push_left_str(&mut s, trig, 5);
            s.push_str("  ");
            s.push_str(what);
            s.push('\n');
        }
        i += 1;
    }
    s
}

fn insert_irq_slot(slots: &mut Vec<Option<IrqSlot>>, idx: usize, tag: &'static str, h: &'static dyn IrqHandler) -> bool
    requires
        idx < MAX_IRQ,
{
    if slots.len() < MAX_IRQ * SHARE {
        let mut n = slots.len();
        while n < MAX_IRQ * SHARE
            invariant
                0 <= n <= MAX_IRQ * SHARE,
                slots@.len() == n,
            decreases MAX_IRQ * SHARE - n,
        {
            slots.push(None);
            n += 1;
        }
    }
    let base = idx * SHARE;
    let mut s: usize = 0;
    while s < SHARE
        invariant
            0 <= s <= SHARE,
            idx < MAX_IRQ,
            base == idx * SHARE,
            slots@.len() >= MAX_IRQ * SHARE,
        decreases SHARE - s,
    {
        match slots[base + s] {
            Some(existing) => {
                if bytes_eq(existing.tag.as_bytes(), tag.as_bytes()) {
                    return true;
                }
            }
            None => {
                vfs::vops::vec_set(slots, base + s, Some(IrqSlot { tag, handler: h }));
                return true;
            }
        }
        s += 1;
    }
    false
}

/// `request_irq()` for a shared-peripheral interrupt, routed to CPU 0.
pub fn register_irq<H: IrqHandler + 'static>(intid: u32, tag: &'static str, h: &'static H) {
    let hd: &'static dyn IrqHandler = h;
    if (intid as usize) >= MAX_IRQ {
        return;
    }
    let idx = intid as usize;
    let stored = {
        let mut hg = HANDLERS.lock_irqsave();
        let ok = insert_irq_slot(&mut *hg, idx, tag, hd);
        if ok {
            proof {
                assert((idx >> 6usize) < 4usize && ((idx & 63usize) as u64) < 64u64) by (bit_vector)
                    requires idx < 256usize;
            }
            let w = idx >> 6usize;
            let bit = 1u64 << ((idx & 63usize) as u64);
            let old_m = HANDLER_MASK[w].load_relaxed();
            HANDLER_MASK[w].store(old_m | bit);
        }
        ok
    };
    if !stored {
        let mut kl = KLine::new();
        kl.push_str("gic: irq ");
        kl.push_dec_u64(intid as u64);
        kl.push_str(": more than ");
        kl.push_dec_u64(SHARE as u64);
        kl.push_str(" sharers");
        kl.print_line();
        return;
    }
    let cur_kind = current_kind();
    enable(cur_kind, intid);
}

fn send_eoi_for(id: u32) {
    let k = KIND.load();
    if k == 3 {
        write_icc_eoir1(id as u64);
    } else if k == 2 {
        let c = CPU_OR_REDIST.load();
        let iar = V2_LAST_IAR.this().load();
        mmio_write(c.wrapping_add(GICC_EOIR), if (iar & 0x3ff) == id { iar } else { id });
    }
}

fn collect_irq_handlers(
    slots: &Vec<Option<IrqSlot>>,
    idx: usize,
    local: &mut [Option<&'static dyn IrqHandler>; SHARE],
) -> (cnt: usize)
    requires
        idx < MAX_IRQ,
    ensures
        cnt <= SHARE,
{
    if slots.len() < MAX_IRQ * SHARE {
        return 0;
    }
    let base = idx * SHARE;
    let mut n_handlers: usize = 0;
    let mut s: usize = 0;
    while s < SHARE
        invariant
            0 <= s <= SHARE,
            0 <= n_handlers <= s,
            idx < MAX_IRQ,
            base == idx * SHARE,
            slots@.len() >= MAX_IRQ * SHARE,
        decreases SHARE - s,
    {
        match slots[base + s] {
            Some(slot) => {
                local[n_handlers] = Some(slot.handler);
                n_handlers += 1;
            }
            None => break,
        }
        s += 1;
    }
    n_handlers
}

/// Called from the vector table for an IRQ taken at the current EL.
#[verifier::exec_allows_no_decreases_clause]
pub fn handle_irq() {
    loop {
        let k = KIND.load();
        let intid: u32 = if k == 3 {
            #[verifier::truncate]
            let v = (read_icc_iar1() & 0xff_ffff) as u32;
            v
        } else if k == 2 {
            let cpu_if = CPU_OR_REDIST.load();
            let iar = mmio_read(cpu_if.wrapping_add(GICC_IAR));
            V2_LAST_IAR.this().store(iar);
            iar & 0x3ff
        } else {
            SPURIOUS
        };
        if intid >= GIC_MAX_SPI_END || is_lpi(intid) {
            break; // spurious, LPI, or nothing pending
        }
        crate::random::IRQ_JITTER.fetch_xor(
            crate::clock::counter() ^ ((intid as u64).rotate_left(13)),
        );
        let cpu = crate::percpu::this_cpu();
        LAST_IRQ_ID.on(cpu).store_relaxed(intid);
        let _ = TOTAL_IRQS.on(cpu).fetch_add_relaxed(1);
        let timer_irq = TIMER_IRQ.load_relaxed();
        if !is_sgi(intid) && (intid as u64) != timer_irq {
            let _ = DEVICE_IRQS.fetch_add_relaxed(1);
        }
        if per_cpu_irq_count_idx(cpu, intid).is_some() {
            let idx = intid as usize;
            let _ = COUNTS.on(cpu).vals[idx].fetch_add_relaxed(1);
        }
        if let Some(th) = IRQ_TRACE_HOOK.get() {
            th.on_irq_entry(intid);
        }
        if is_sgi(intid) {
            send_eoi_for(intid);
            if let Some(cb) = IPI_HOOK.get() {
                cb.handle_ipi(intid);
            }
            if let Some(th) = IRQ_TRACE_HOOK.get() {
                th.on_irq_exit(intid, true);
            }
            continue;
        }
        if (intid as usize) < MAX_IRQ {
            let idx = intid as usize;
            proof {
                assert((idx >> 6usize) < 4usize && ((idx & 63usize) as u64) < 64u64) by (bit_vector)
                    requires idx < 256usize;
            }
            let may_have_dyn = (HANDLER_MASK[idx >> 6usize].load_relaxed() & (1u64 << ((idx & 63usize) as u64))) != 0;
            if may_have_dyn {
                let mut local: [Option<&'static dyn IrqHandler>; SHARE] = [
                    None, None, None, None, None, None, None, None,
                    None, None, None, None, None, None, None, None,
                ];
                let n_handlers = {
                    let hg = HANDLERS.lock_irqsave();
                    collect_irq_handlers(&*hg, idx, &mut local)
                };
                if n_handlers > 0 {
                    let mut hi: usize = 0;
                    while hi < n_handlers
                        invariant
                            0 <= hi <= n_handlers <= SHARE,
                        decreases n_handlers - hi,
                    {
                        if let Some(h) = local[hi] {
                            h.handle();
                        }
                        hi += 1;
                    }
                    send_eoi_for(intid);
                    if let Some(th) = IRQ_TRACE_HOOK.get() {
                        th.on_irq_exit(intid, true);
                    }
                    continue;
                }
            }
        }
        let mut handled = true;
        if (intid as u64) == timer_irq {
            crate::timer::handle_irq();
        } else if (intid as u64) == UART_IRQ.load_relaxed() {
            crate::uart::handle_irq(UART_BASE.load_relaxed());
        } else {
            handled = false;
            let mut kl = KLine::new();
            kl.push_str("avos-rust: unexpected interrupt ");
            kl.push_dec_u64(intid as u64);
            kl.print_line();
        }
        send_eoi_for(intid);
        if let Some(th) = IRQ_TRACE_HOOK.get() {
            th.on_irq_exit(intid, handled);
        }
    }
}

} // verus!
