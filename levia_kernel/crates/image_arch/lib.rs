// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Lane B hardware, firmware, MMU, GIC, PL011/PL031, PCIe, and VirtIO base crate.
#![cfg_attr(not(test), no_std)]

extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub mod acpi;
pub mod aml;
pub mod clock;
pub mod console;
pub mod efi;
pub mod fw_cfg;
pub mod gic;
pub mod highmap;
pub mod memory;
pub mod mmu;
pub mod pci;
pub mod percpu;
pub mod platform_fw;
pub mod psci;
pub mod random;
pub mod rtc;
pub mod sysreg;
pub mod timer;
pub mod uart;
pub mod virtio;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;

verus! {

pub const FDT_MAGIC: u32 = 0xd00d_feed;
pub const FDT_MIN_HDR_SIZE: usize = 40;
pub const EFI_HANDOFF_MAGIC: u64 = 0x4156_4f53_4546_4931;

/// What the device tree or UEFI/ACPI handoff told us. Filled once, read everywhere.
pub struct Machine {
    pub uart: u64,
    pub ram_base: u64,
    pub ram_size: u64,
    pub gic: gic::Kind,
    pub timer_irq: u32,
    pub uart_irq: u32,
    pub psci_hvc: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BootMode {
    Invalid,
    Efi,
    Fdt { total_size: usize },
}

pub open spec fn spec_be32(b: Seq<u8>, off: int) -> nat {
    ((b[off] as nat) * 16777216)
        + ((b[off + 1] as nat) * 65536)
        + ((b[off + 2] as nat) * 256)
        + (b[off + 3] as nat)
}

pub fn be32(b: &[u8], off: usize) -> (val: usize)
    requires
        off + 4 <= b@.len(),
    ensures
        val <= u32::MAX as usize,
{
    let b0 = b[off] as u32;
    let b1 = b[off + 1] as u32;
    let b2 = b[off + 2] as u32;
    let b3 = b[off + 3] as u32;
    let v = (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;
    v as usize
}

pub fn read_le64(b: &[u8], off: usize) -> (val: u64)
    requires
        off + 8 <= b@.len(),
{
    let _blen = b.len();
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            _blen == b@.len(),
            off + 8 <= _blen,
        decreases 8 - i,
    {
        acc = acc | ((b[off + i] as u64) << ((i * 8) as u64));
        i += 1;
    }
    acc
}

pub fn fdt_totalsize_checked(hdr: &[u8]) -> (res: Option<usize>)
    ensures
        hdr@.len() < FDT_MIN_HDR_SIZE ==> res.is_none(),
        res.is_some() ==> (
            hdr@.len() >= FDT_MIN_HDR_SIZE
            && res.unwrap() >= FDT_MIN_HDR_SIZE
            && res.unwrap() <= u32::MAX as usize
        ),
{
    if hdr.len() < FDT_MIN_HDR_SIZE {
        return None;
    }
    let magic = be32(hdr, 0);
    if magic != FDT_MAGIC as usize {
        return None;
    }
    let total = be32(hdr, 4);
    if total < FDT_MIN_HDR_SIZE {
        return None;
    }
    Some(total)
}

/// Dispatch between UEFI handoff (`EFI_BOOT_INFO_MAGIC`) and FDT (`0xd00dfeed`).
pub fn detect_boot_mode(hdr: &[u8]) -> (mode: BootMode)
    ensures
        hdr@.len() < 8usize ==> mode == BootMode::Invalid,
        match mode {
            BootMode::Efi => hdr@.len() >= 8usize,
            BootMode::Fdt { total_size } => (
                hdr@.len() >= FDT_MIN_HDR_SIZE
                && total_size >= FDT_MIN_HDR_SIZE
                && total_size <= u32::MAX as usize
            ),
            BootMode::Invalid => true,
        },
{
    if hdr.len() < 8 {
        return BootMode::Invalid;
    }
    if read_le64(hdr, 0) == EFI_HANDOFF_MAGIC {
        return BootMode::Efi;
    }
    match fdt_totalsize_checked(hdr) {
        Some(total_size) => BootMode::Fdt { total_size },
        None => BootMode::Invalid,
    }
}

pub fn dispatch_boot_tag(has_efi: bool, fdt_magic: u32, fdt_total: usize) -> (mode: BootMode)
    ensures
        has_efi ==> mode == BootMode::Efi,
        !has_efi && fdt_magic == FDT_MAGIC && FDT_MIN_HDR_SIZE <= fdt_total && fdt_total <= u32::MAX as usize
            ==> mode == (BootMode::Fdt { total_size: fdt_total }),
{
    if has_efi {
        BootMode::Efi
    } else if fdt_magic == FDT_MAGIC && fdt_total >= FDT_MIN_HDR_SIZE && fdt_total <= u32::MAX as usize {
        BootMode::Fdt { total_size: fdt_total }
    } else {
        BootMode::Invalid
    }
}

pub fn default_machine() -> (m: Machine)
    ensures
        validate_machine_spec(&m),
{
    Machine {
        uart: 0x0900_0000,
        ram_base: 0x4000_0000,
        ram_size: 0x8000_0000,
        gic: gic::Kind::None,
        timer_irq: 27,
        uart_irq: 33,
        psci_hvc: true,
    }
}

pub open spec fn validate_machine_spec(m: &Machine) -> bool {
    m.uart != 0u64
        && m.ram_size > 0u64
        && (m.ram_base as int) + (m.ram_size as int) <= (u64::MAX as int)
        && m.timer_irq < 1020u32
        && m.uart_irq < 1020u32
        && match m.gic {
            gic::Kind::None => true,
            gic::Kind::V2 { dist, cpu } => dist != 0u64 && cpu != 0u64,
            gic::Kind::V3 { dist, redist } => dist != 0u64 && redist != 0u64,
        }
}

pub fn validate_machine(m: &Machine) -> (ok: bool)
    ensures
        ok <==> validate_machine_spec(m),
{
    if m.uart == 0 || m.ram_size == 0 || m.ram_base.checked_add(m.ram_size).is_none() {
        return false;
    }
    if m.timer_irq >= 1020 || m.uart_irq >= 1020 {
        return false;
    }
    match m.gic {
        gic::Kind::None => true,
        gic::Kind::V2 { dist, cpu } => dist != 0 && cpu != 0,
        gic::Kind::V3 { dist, redist } => dist != 0 && redist != 0,
    }
}

} // verus!
