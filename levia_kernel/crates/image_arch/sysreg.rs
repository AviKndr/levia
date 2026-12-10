// SPDX-License-Identifier: Apache-2.0
//! System register access and the handful of barriers everything needs.
//! Each is one instruction; the macros exist so the register name is checked
//! by the assembler rather than by a lookup table of encodings.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const DAIF_F_BIT: u64 = 0x40;
pub const DAIF_I_BIT: u64 = 0x80;
pub const DAIF_A_BIT: u64 = 0x100;
pub const DAIF_D_BIT: u64 = 0x200;
pub const DAIF_MASK_ALL: u64 = DAIF_D_BIT | DAIF_A_BIT | DAIF_I_BIT | DAIF_F_BIT;

pub fn daif_irqs_disabled(daif: u64) -> (disabled: bool)
    ensures
        disabled <==> ((daif & DAIF_I_BIT) != 0u64),
{
    (daif & DAIF_I_BIT) != 0
}

pub fn daif_with_irqs_masked(daif: u64) -> (next: u64)
    ensures
        (next & DAIF_I_BIT) != 0u64,
        (next & !DAIF_I_BIT) == (daif & !DAIF_I_BIT),
{
    let next = daif | DAIF_I_BIT;
    proof {
        assert(((next & 0x80u64) != 0u64) && ((next & !0x80u64) == (daif & !0x80u64)))
            by (bit_vector)
            requires next == (daif | 0x80u64);
    }
    next
}

pub fn daif_with_irqs_unmasked(daif: u64) -> (next: u64)
    ensures
        (next & DAIF_I_BIT) == 0u64,
        (next & !DAIF_I_BIT) == (daif & !DAIF_I_BIT),
{
    let next = daif & !DAIF_I_BIT;
    proof {
        assert(((next & 0x80u64) == 0u64) && ((next & !0x80u64) == (daif & !0x80u64)))
            by (bit_vector)
            requires next == (daif & !0x80u64);
    }
    next
}

pub fn mmio_aligned_addr(addr: u64, width: u64) -> (ok: bool)
    ensures
        (width == 1u64 || width == 2u64 || width == 4u64 || width == 8u64) ==> (
            ok <==> ((addr & ((width - 1) as u64)) == 0u64)
        ),
{
    if width != 1 && width != 2 && width != 4 && width != 8 {
        return false;
    }
    (addr & (width - 1)) == 0
}

pub fn mmio_decode_u8(raw: u32) -> (v: u8)
    ensures
        v as u32 == (raw & 0xffu32),
{
    let v = raw as u8;
    proof {
        assert((raw as u8) as u32 == (raw & 0xffu32)) by (bit_vector);
    }
    v
}

pub fn mmio_decode_u16(raw: u32) -> (v: u16)
    ensures
        v as u32 == (raw & 0xffffu32),
{
    let v = raw as u16;
    proof {
        assert((raw as u16) as u32 == (raw & 0xffffu32)) by (bit_vector);
    }
    v
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MmioOp {
    Read8,
    Read16,
    Read32,
    Read64,
    Write8,
    Write16,
    Write32,
    Write64,
}

pub const SYSREG_CACHE_LINE_SIZE: u64 = 64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CpuOp {
    Isb,
    DsbSy,
    DsbIsh,
    DmbIshst,
    DsbIshSev,
    BarrierDsbIshstIsb,
    TlbiVmalle1is,
    TlbiVae1is,
    TlbiVale1is,
    TlbiRvae1is,
    TlbiRvale1is,
    TlbiAside1is,
    WriteTtbr0El1(bool),
    WriteTtbr1El1,
    WriteTcrEl1,
    DitEnable,
    DitDisable,
    SpecBarrier,
    SevlWfe,
    Wfet,
    ReadCntvctSs,
    WriteApiaKeyLo,
    WriteApiaKeyHi,
    WriteApibKeyLo,
    WriteApibKeyHi,
    WriteApdaKeyLo,
    WriteApdaKeyHi,
    WriteApdbKeyLo,
    WriteApdbKeyHi,
    WriteApgaKeyLo,
    WriteApgaKeyHi,
    ReadApiaKeyLo,
    ReadApiaKeyHi,
    FlushIcacheLines(u64, u64),
    FlushIcacheRange(u64, u64),
    DcCvacRange(u64, u64),
    EnablePan,
    FenceSeqCst,
    SpinLoop,
    Wfi,
    Wfe,
    EnableIrqs,
    DisableIrqs,
    IrqSave,
    IrqRestore,
    ReadDaif,
    ReadFp,
    ReadSp,
    ReadCurrentPc,
    ReadCtrEl0,
    ReadDczidEl0,
    ReadElrEl1,
    ReadEsrEl1,
    ReadFarEl1,
    ReadCpacrEl1,
    WriteCpacrEl1,
    ReadTtbr0El1,
    ReadTtbr1El1,
    ReadTcrEl1,
    ReadMairEl1,
    ReadSctlrEl1,
    WriteSctlrEl1,
    ReadVbarEl1,
    WriteVbarEl1,
    ReadTpidrEl0,
    WriteTpidrEl0,
    ReadSpEl0,
    WriteSpEl0,
    ReadMdscrEl1,
    WriteMdscrEl1,
    WriteOslarEl1,
    ReadCntkctlEl1,
    WriteCntkctlEl1,
    WriteCntvCtlEl0,
    WriteCntvCvalEl0,
    ReadPmcrEl0,
    WritePmcrEl0,
    ReadPmcntensetEl0,
    WritePmcntensetEl0,
    WritePmcntenclrEl0,
    ReadPmccntrEl0,
    WritePmccntrEl0,
    ReadPmselrEl0,
    WritePmselrEl0,
    ReadPmxevtyperEl0,
    WritePmxevtyperEl0,
    ReadPmxevcntrEl0,
    WritePmxevcntrEl0,
    ReadPmovsclrEl0,
    WritePmovsclrEl0,
    WritePmintensetEl0,
    WritePmintenclrEl0,
    ReadPmuserenrEl0,
    WritePmuserenrEl0,
    ReadPmccfiltrEl0,
    WritePmccfiltrEl0,
    ReadCntvct,
    ReadCntfrq,
    ReadMidr,
    ReadMpidr,
    ReadTpidrEl1,
    WriteTpidrEl1,
    ReadIccSre,
    WriteIccSre,
    WriteIccPmr,
    WriteIccBpr1,
    WriteIccCtlr,
    WriteIccIgrpen1,
    WriteIccSgi1r,
    ReadIccIar1,
    WriteIccEoir1,
    ReadIdAa64Dfr0El1,
    ReadIdAa64Isar0El1,
    ReadIdAa64Isar1El1,
    ReadIdAa64Mmfr0El1,
    ReadIdAa64Mmfr1El1,
    ReadIdAa64Mmfr2El1,
    ReadIdAa64Mmfr3El1,
    ReadIdAa64Pfr0El1,
    ReadIdAa64Pfr1El1,
    ReadTpidrroEl0,
    WriteTpidrroEl0,
    DcCivacRange(u64, u64),
    KexecJump {
        trampoline_pa: u64,
        dtb_pa: u64,
        list_pa: u64,
        entry_pa: u64,
        boot_l0_pa: u64,
    },
    ReadSysregS3_0C0C4_2,
    ReadSysregS3_0C0C4_4,
    ReadSysregS3_0C0C6_2,
    ReadSysregS3_0C0C6_3,
    KernelHeadVa,
    KernelTextStartVa,
    KernelSysrootTextStartVa,
    KernelRodataStartVa,
    KernelDataStartVa,
    KernelEndVa,
    BootL0Va,
    BootL1Va,
}

/// Consolidated MMIO load/store boundary (one instruction, one register: ESR.ISV preserved).
#[verifier::external_body]
#[inline(always)]
pub fn mmio_op(op: MmioOp, addr: u64, val: u64) -> u64 {
    // SAFETY: caller supplies valid nGnRnE device MMIO address and width.
    unsafe {
        match op {
            MmioOp::Read8 => {
                let v: u32;
                core::arch::asm!("ldrb {v:w}, [{a}]", a = in(reg) addr, v = out(reg) v, options(nostack));
                v as u64
            }
            MmioOp::Read16 => {
                let v: u32;
                core::arch::asm!("ldrh {v:w}, [{a}]", a = in(reg) addr, v = out(reg) v, options(nostack));
                v as u64
            }
            MmioOp::Read32 => {
                let v: u32;
                core::arch::asm!("ldr {v:w}, [{a}]", a = in(reg) addr, v = out(reg) v, options(nostack));
                v as u64
            }
            MmioOp::Read64 => {
                let v: u64;
                core::arch::asm!("ldr {v}, [{a}]", a = in(reg) addr, v = out(reg) v, options(nostack));
                v
            }
            MmioOp::Write8 => {
                let v = val as u32;
                core::arch::asm!("strb {v:w}, [{a}]", a = in(reg) addr, v = in(reg) v, options(nostack));
                0
            }
            MmioOp::Write16 => {
                let v = val as u32;
                core::arch::asm!("strh {v:w}, [{a}]", a = in(reg) addr, v = in(reg) v, options(nostack));
                0
            }
            MmioOp::Write32 => {
                let v = val as u32;
                core::arch::asm!("str {v:w}, [{a}]", a = in(reg) addr, v = in(reg) v, options(nostack));
                0
            }
            MmioOp::Write64 => {
                core::arch::asm!("str {v}, [{a}]", a = in(reg) addr, v = in(reg) val, options(nostack));
                0
            }
        }
    }
}

/// Consolidated arm64 barrier / IRQ-mask / sysreg primitive boundary.
#[verifier::external_body]
#[inline(always)]
pub fn cpu_op(op: CpuOp, arg: u64) -> u64 {
    // SAFETY: architectural barrier, DAIF IRQ state, or EL1 system register access.
    unsafe {
        match op {
            CpuOp::Isb => {
                core::arch::asm!("isb", options(nomem, nostack));
                0
            }
            CpuOp::DsbSy => {
                core::arch::asm!("dsb sy", options(nostack));
                0
            }
            CpuOp::DsbIsh => {
                core::arch::asm!("dsb ish", options(nostack));
                0
            }
            CpuOp::DmbIshst => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dmb ishst", options(nostack));
                0
            }
            CpuOp::DsbIshSev => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ish", "sev", options(nostack));
                0
            }
            CpuOp::BarrierDsbIshstIsb => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ishst", "isb", options(nostack));
                0
            }
            CpuOp::TlbiVmalle1is => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ishst", "tlbi vmalle1is", "dsb ish", "isb", options(nostack));
                0
            }
            CpuOp::TlbiVae1is => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ishst", "tlbi vae1is, {0}", "dsb ish", "isb", in(reg) arg, options(nostack));
                0
            }
            CpuOp::TlbiVale1is => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ishst", "tlbi vale1is, {0}", "dsb ish", "isb", in(reg) arg, options(nostack));
                0
            }
            CpuOp::TlbiRvae1is => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ishst", "sys #0, c8, c2, #1, {0}", "dsb ish", "isb", in(reg) arg, options(nostack));
                0
            }
            CpuOp::TlbiRvale1is => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ishst", "sys #0, c8, c2, #5, {0}", "dsb ish", "isb", in(reg) arg, options(nostack));
                0
            }
            CpuOp::TlbiAside1is => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("dsb ishst", "tlbi aside1is, {0}", "dsb ish", "isb", in(reg) arg, options(nostack));
                0
            }
            CpuOp::WriteTtbr0El1(flush_tlb) => {
                #[cfg(target_arch = "aarch64")]
                {
                    if flush_tlb {
                        core::arch::asm!("msr ttbr0_el1, {0}", "isb", "tlbi vmalle1is", "dsb ish", "isb", in(reg) arg, options(nostack));
                    } else {
                        core::arch::asm!("msr ttbr0_el1, {0}", "isb", in(reg) arg, options(nostack));
                    }
                }
                #[cfg(not(target_arch = "aarch64"))]
                let _ = flush_tlb;
                0
            }
            CpuOp::WriteTtbr1El1 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr ttbr1_el1, {0}", "isb", "tlbi vmalle1is", "dsb ish", "isb", in(reg) arg, options(nostack));
                0
            }
            CpuOp::WriteTcrEl1 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr tcr_el1, {0}", "isb", "tlbi vmalle1is", "dsb ish", "isb", in(reg) arg, options(nostack));
                0
            }
            CpuOp::DitEnable => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!(".inst 0xd503415f", options(nomem, nostack));
                0
            }
            CpuOp::DitDisable => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!(".inst 0xd503405f", options(nomem, nostack));
                0
            }
            CpuOp::SpecBarrier => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!(".inst 0xd50330ff", options(nomem, nostack));
                0
            }
            CpuOp::SevlWfe => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("sevl", "wfe", options(nomem, nostack));
                0
            }
            CpuOp::Wfet => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!(".inst 0xd5031000", in("x0") arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadCntvctSs => {
                let v: u64;
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("mrs {0}, s3_3_c14_c0_6", out(reg) v, options(nomem, nostack));
                #[cfg(not(target_arch = "aarch64"))]
                { v = 0; }
                v
            }
            CpuOp::WriteApiaKeyLo => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c1_0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApiaKeyHi => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c1_1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApibKeyLo => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c1_2, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApibKeyHi => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c1_3, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApdaKeyLo => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c2_0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApdaKeyHi => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c2_1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApdbKeyLo => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c2_2, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApdbKeyHi => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c2_3, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApgaKeyLo => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c3_0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteApgaKeyHi => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr s3_0_c2_c3_1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadApiaKeyLo => {
                let v: u64;
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("mrs {0}, s3_0_c2_c1_0", out(reg) v, options(nomem, nostack));
                #[cfg(not(target_arch = "aarch64"))]
                { v = 0; }
                v
            }
            CpuOp::ReadApiaKeyHi => {
                let v: u64;
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("mrs {0}, s3_0_c2_c1_1", out(reg) v, options(nomem, nostack));
                #[cfg(not(target_arch = "aarch64"))]
                { v = 0; }
                v
            }
            CpuOp::FlushIcacheLines(first, last) => {
                #[cfg(target_arch = "aarch64")]
                {
                    let mut addr = first;
                    loop {
                        core::arch::asm!("dc cvau, {0}", in(reg) addr, options(nostack));
                        if addr >= last {
                            break;
                        }
                        addr = match addr.checked_add(SYSREG_CACHE_LINE_SIZE) {
                            Some(n) => n,
                            None => break,
                        };
                    }
                    core::arch::asm!("dsb ish", options(nostack));
                    addr = first;
                    loop {
                        core::arch::asm!("ic ivau, {0}", in(reg) addr, options(nostack));
                        if addr >= last {
                            break;
                        }
                        addr = match addr.checked_add(SYSREG_CACHE_LINE_SIZE) {
                            Some(n) => n,
                            None => break,
                        };
                    }
                    core::arch::asm!("dsb ish", "isb", options(nostack));
                }
                #[cfg(not(target_arch = "aarch64"))]
                let _ = (first, last);
                0
            }
            CpuOp::FlushIcacheRange(va, len) => {
                #[cfg(target_arch = "aarch64")]
                {
                    let ctr: u64;
                    core::arch::asm!("mrs {0}, ctr_el0", out(reg) ctr, options(nomem, nostack));
                    let dline = 4u64 << ((ctr >> 16) & 0xf);
                    let end = va.saturating_add(len);
                    if ctr & (1 << 28) == 0 && len > 0 {
                        let mut a = va & !(dline - 1);
                        while a < end {
                            core::arch::asm!("dc cvau, {0}", in(reg) a, options(nostack));
                            a = match a.checked_add(dline) {
                                Some(n) => n,
                                None => break,
                            };
                        }
                    }
                    core::arch::asm!("dsb ish", options(nostack));
                    if ctr & (1 << 29) == 0 && len > 0 {
                        if (ctr >> 14) & 3 == 3 {
                            let iline = 4u64 << (ctr & 0xf);
                            let mut a = va & !(iline - 1);
                            while a < end {
                                core::arch::asm!("ic ivau, {0}", in(reg) a, options(nostack));
                                a = match a.checked_add(iline) {
                                    Some(n) => n,
                                    None => break,
                                };
                            }
                        } else {
                            core::arch::asm!("ic ialluis", options(nostack));
                        }
                    }
                    core::arch::asm!("dsb ish", "isb", options(nostack));
                }
                #[cfg(not(target_arch = "aarch64"))]
                let _ = (va, len);
                0
            }
            CpuOp::DcCvacRange(start, len) => {
                #[cfg(target_arch = "aarch64")]
                {
                    let end = start.saturating_add(len);
                    let mut p = start & !(SYSREG_CACHE_LINE_SIZE - 1);
                    while p < end {
                        core::arch::asm!("dc cvac, {0}", in(reg) p, options(nostack));
                        p = match p.checked_add(SYSREG_CACHE_LINE_SIZE) {
                            Some(n) => n,
                            None => break,
                        };
                    }
                    core::arch::asm!("dsb sy", options(nostack));
                }
                #[cfg(not(target_arch = "aarch64"))]
                let _ = (start, len);
                0
            }
            CpuOp::EnablePan => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!(".inst 0xd500419f", "isb", options(nostack));
                0
            }
            CpuOp::FenceSeqCst => {
                core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
                0
            }
            CpuOp::SpinLoop => {
                core::hint::spin_loop();
                0
            }
            CpuOp::Wfi => {
                core::arch::asm!("wfi", options(nomem, nostack));
                0
            }
            CpuOp::Wfe => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("wfe", options(nomem, nostack));
                0
            }
            CpuOp::EnableIrqs => {
                core::arch::asm!("msr daifclr, #2", options(nomem, nostack));
                0
            }
            CpuOp::DisableIrqs => {
                core::arch::asm!("msr daifset, #2", options(nomem, nostack));
                0
            }
            CpuOp::IrqSave => {
                let daif: u64;
                core::arch::asm!("mrs {0}, daif", out(reg) daif, options(nomem, nostack));
                if (daif & DAIF_I_BIT) == 0 {
                    core::arch::asm!("msr daifset, #2", options(nomem, nostack));
                }
                daif
            }
            CpuOp::IrqRestore => {
                if (arg & DAIF_I_BIT) == 0 {
                    core::arch::asm!("msr daifclr, #2", options(nomem, nostack));
                }
                0
            }
            CpuOp::ReadDaif => {
                let daif: u64;
                core::arch::asm!("mrs {0}, daif", out(reg) daif, options(nomem, nostack));
                daif
            }
            CpuOp::ReadFp => {
                let v: u64;
                core::arch::asm!("mov {0}, x29", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::ReadSp => {
                let v: u64;
                core::arch::asm!("mov {0}, sp", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::ReadCurrentPc => {
                let v: u64;
                core::arch::asm!("adr {0}, .", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::ReadCtrEl0 => { let v: u64; core::arch::asm!("mrs {0}, ctr_el0", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadDczidEl0 => { let v: u64; core::arch::asm!("mrs {0}, dczid_el0", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadElrEl1 => { let v: u64; core::arch::asm!("mrs {0}, elr_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadEsrEl1 => { let v: u64; core::arch::asm!("mrs {0}, esr_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadFarEl1 => { let v: u64; core::arch::asm!("mrs {0}, far_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadCpacrEl1 => { let v: u64; core::arch::asm!("mrs {0}, cpacr_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WriteCpacrEl1 => { core::arch::asm!("msr cpacr_el1, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadTtbr0El1 => { let v: u64; core::arch::asm!("mrs {0}, ttbr0_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadTtbr1El1 => { let v: u64; core::arch::asm!("mrs {0}, ttbr1_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadTcrEl1 => { let v: u64; core::arch::asm!("mrs {0}, tcr_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadMairEl1 => { let v: u64; core::arch::asm!("mrs {0}, mair_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadSctlrEl1 => { let v: u64; core::arch::asm!("mrs {0}, sctlr_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WriteSctlrEl1 => { core::arch::asm!("msr sctlr_el1, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadVbarEl1 => { let v: u64; core::arch::asm!("mrs {0}, vbar_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WriteVbarEl1 => { core::arch::asm!("msr vbar_el1, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadTpidrEl0 => { let v: u64; core::arch::asm!("mrs {0}, tpidr_el0", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WriteTpidrEl0 => { core::arch::asm!("msr tpidr_el0, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadSpEl0 => { let v: u64; core::arch::asm!("mrs {0}, sp_el0", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WriteSpEl0 => { core::arch::asm!("msr sp_el0, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadMdscrEl1 => { let v: u64; core::arch::asm!("mrs {0}, mdscr_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WriteMdscrEl1 => { core::arch::asm!("msr mdscr_el1, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::WriteOslarEl1 => { core::arch::asm!("msr oslar_el1, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadCntkctlEl1 => { let v: u64; core::arch::asm!("mrs {0}, cntkctl_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WriteCntkctlEl1 => { core::arch::asm!("msr cntkctl_el1, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::WriteCntvCtlEl0 => { core::arch::asm!("msr cntv_ctl_el0, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::WriteCntvCvalEl0 => { core::arch::asm!("msr cntv_cval_el0, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadPmcrEl0 => { let v: u64; core::arch::asm!("mrs {0}, pmcr_el0", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WritePmcrEl0 => { core::arch::asm!("msr pmcr_el0, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::ReadPmcntensetEl0 => { let v: u64; core::arch::asm!("mrs {0}, pmcntenset_el0", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WritePmcntensetEl0 => { core::arch::asm!("msr pmcntenset_el0, {0}", in(reg) arg, options(nomem, nostack)); 0 }
            CpuOp::WritePmcntenclrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmcntenclr_el0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadPmccntrEl0 => { let v: u64; core::arch::asm!("mrs {0}, pmccntr_el0", out(reg) v, options(nomem, nostack)); v }
            CpuOp::WritePmccntrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmccntr_el0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadPmselrEl0 => {
                #[cfg(target_arch = "aarch64")]
                { let v: u64; core::arch::asm!("mrs {0}, pmselr_el0", out(reg) v, options(nomem, nostack)); v }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::WritePmselrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmselr_el0, {0}", "isb", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadPmxevtyperEl0 => {
                #[cfg(target_arch = "aarch64")]
                { let v: u64; core::arch::asm!("mrs {0}, pmxevtyper_el0", out(reg) v, options(nomem, nostack)); v }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::WritePmxevtyperEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmxevtyper_el0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadPmxevcntrEl0 => {
                #[cfg(target_arch = "aarch64")]
                { let v: u64; core::arch::asm!("mrs {0}, pmxevcntr_el0", out(reg) v, options(nomem, nostack)); v }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::WritePmxevcntrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmxevcntr_el0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadPmovsclrEl0 => {
                #[cfg(target_arch = "aarch64")]
                { let v: u64; core::arch::asm!("mrs {0}, pmovsclr_el0", out(reg) v, options(nomem, nostack)); v }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::WritePmovsclrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmovsclr_el0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WritePmintensetEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmintenset_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WritePmintenclrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmintenclr_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadPmuserenrEl0 => {
                #[cfg(target_arch = "aarch64")]
                { let v: u64; core::arch::asm!("mrs {0}, pmuserenr_el0", out(reg) v, options(nomem, nostack)); v }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::WritePmuserenrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmuserenr_el0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadPmccfiltrEl0 => {
                #[cfg(target_arch = "aarch64")]
                { let v: u64; core::arch::asm!("mrs {0}, pmccfiltr_el0", out(reg) v, options(nomem, nostack)); v }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::WritePmccfiltrEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr pmccfiltr_el0, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadIdAa64Dfr0El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64dfr0_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadIdAa64Isar0El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64isar0_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadIdAa64Isar1El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64isar1_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadIdAa64Mmfr0El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64mmfr0_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadIdAa64Mmfr1El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64mmfr1_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadIdAa64Mmfr2El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64mmfr2_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadIdAa64Pfr0El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64pfr0_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadIdAa64Pfr1El1 => { let v: u64; core::arch::asm!("mrs {0}, id_aa64pfr1_el1", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadSysregS3_0C0C4_2 => { let v: u64; core::arch::asm!("mrs {0}, s3_0_c0_c4_2", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadSysregS3_0C0C4_4 => { let v: u64; core::arch::asm!("mrs {0}, s3_0_c0_c4_4", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadSysregS3_0C0C6_2 => { let v: u64; core::arch::asm!("mrs {0}, s3_0_c0_c6_2", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadSysregS3_0C0C6_3 => { let v: u64; core::arch::asm!("mrs {0}, s3_0_c0_c6_3", out(reg) v, options(nomem, nostack)); v }
            CpuOp::ReadCntvct => {
                let v: u64;
                core::arch::asm!("mrs {0}, cntvct_el0", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::ReadCntfrq => {
                let v: u64;
                core::arch::asm!("mrs {0}, cntfrq_el0", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::ReadMidr => {
                let v: u64;
                core::arch::asm!("mrs {0}, midr_el1", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::ReadMpidr => {
                let v: u64;
                core::arch::asm!("mrs {0}, mpidr_el1", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::ReadTpidrEl1 => {
                let v: u64;
                core::arch::asm!("mrs {0}, tpidr_el1", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::WriteTpidrEl1 => {
                core::arch::asm!("msr tpidr_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadIccSre => {
                let v: u64;
                core::arch::asm!("mrs {0}, icc_sre_el1", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::WriteIccSre => {
                core::arch::asm!("msr icc_sre_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteIccPmr => {
                core::arch::asm!("msr icc_pmr_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteIccBpr1 => {
                core::arch::asm!("msr icc_bpr1_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteIccCtlr => {
                core::arch::asm!("msr icc_ctlr_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteIccIgrpen1 => {
                core::arch::asm!("msr icc_igrpen1_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::WriteIccSgi1r => {
                core::arch::asm!("msr icc_sgi1r_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadIccIar1 => {
                let v: u64;
                core::arch::asm!("mrs {0}, icc_iar1_el1", out(reg) v, options(nomem, nostack));
                v
            }
            CpuOp::WriteIccEoir1 => {
                core::arch::asm!("msr icc_eoir1_el1, {0}", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::KernelHeadVa => {
                extern "C" {
                    static _head: u8;
                }
                &_head as *const u8 as u64
            }
            CpuOp::KernelTextStartVa => {
                extern "C" {
                    static __text_start: u8;
                }
                &__text_start as *const u8 as u64
            }
            CpuOp::KernelSysrootTextStartVa => {
                extern "C" {
                    static __sysroot_text_start: u8;
                }
                &__sysroot_text_start as *const u8 as u64
            }
            CpuOp::KernelRodataStartVa => {
                extern "C" {
                    static __rodata_start: u8;
                }
                &__rodata_start as *const u8 as u64
            }
            CpuOp::KernelDataStartVa => {
                extern "C" {
                    static __data_start: u8;
                }
                &__data_start as *const u8 as u64
            }
            CpuOp::KernelEndVa => {
                extern "C" {
                    static _end: u8;
                }
                &_end as *const u8 as u64
            }
            CpuOp::BootL0Va => {
                extern "C" {
                    static boot_l0: u8;
                }
                &boot_l0 as *const u8 as u64
            }
            CpuOp::BootL1Va => {
                extern "C" {
                    static boot_l1: u8;
                }
                &boot_l1 as *const u8 as u64
            }
            CpuOp::ReadTpidrroEl0 => {
                #[cfg(target_arch = "aarch64")]
                {
                    let v: u64;
                    core::arch::asm!("mrs {0}, tpidrro_el0", out(reg) v, options(nomem, nostack));
                    v
                }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::WriteTpidrroEl0 => {
                #[cfg(target_arch = "aarch64")]
                core::arch::asm!("msr tpidrro_el0, {0}", "isb", in(reg) arg, options(nomem, nostack));
                0
            }
            CpuOp::ReadIdAa64Mmfr3El1 => {
                #[cfg(target_arch = "aarch64")]
                {
                    let v: u64;
                    core::arch::asm!("mrs {0}, s3_0_c0_c7_3", out(reg) v, options(nomem, nostack));
                    v
                }
                #[cfg(not(target_arch = "aarch64"))]
                0
            }
            CpuOp::DcCivacRange(va, len) => {
                #[cfg(target_arch = "aarch64")]
                {
                    if len > 0 {
                        let end = va.saturating_add(len);
                        let mut p = va & !(SYSREG_CACHE_LINE_SIZE - 1);
                        while p < end {
                            core::arch::asm!("dc civac, {0}", in(reg) p, options(nostack));
                            p = match p.checked_add(SYSREG_CACHE_LINE_SIZE) {
                                Some(n) => n,
                                None => break,
                            };
                        }
                    }
                    core::arch::asm!("dsb sy", "ic iallu", "dsb nsh", "isb", options(nostack));
                }
                #[cfg(not(target_arch = "aarch64"))]
                let _ = (va, len);
                0
            }
            CpuOp::KexecJump { trampoline_pa, dtb_pa, list_pa, entry_pa, boot_l0_pa } => {
                #[cfg(target_arch = "aarch64")]
                {
                    core::arch::asm!(
                        "msr daifset, #0xf",
                        "msr ttbr0_el1, x10",
                        "tlbi vmalle1",
                        "dsb sy",
                        "isb",
                        "mov x0, x11",
                        "mov x1, x12",
                        "mov x2, x13",
                        "br x9",
                        in("x9") trampoline_pa,
                        in("x10") boot_l0_pa,
                        in("x11") dtb_pa,
                        in("x12") list_pa,
                        in("x13") entry_pa,
                        options(noreturn)
                    );
                }
                #[cfg(not(target_arch = "aarch64"))]
                {
                    let _ = (trampoline_pa, dtb_pa, list_pa, entry_pa, boot_l0_pa);
                    0
                }
            }
        }
    }
}

#[inline(always)]
pub fn isb() {
    let _ = cpu_op(CpuOp::Isb, 0);
}

#[inline(always)]
pub fn dsb_sy() {
    let _ = cpu_op(CpuOp::DsbSy, 0);
}

#[inline(always)]
pub fn dsb_ish() {
    let _ = cpu_op(CpuOp::DsbIsh, 0);
}

#[inline(always)]
pub fn barrier_dsb_ishst_isb() {
    let _ = cpu_op(CpuOp::BarrierDsbIshstIsb, 0);
}

#[inline(always)]
pub fn tlbi_vmalle1is() {
    let _ = cpu_op(CpuOp::TlbiVmalle1is, 0);
}

#[inline(always)]
pub fn flush_icache_lines(first: u64, last: u64)
    requires
        first <= last,
        (first % SYSREG_CACHE_LINE_SIZE) == 0u64,
        (last % SYSREG_CACHE_LINE_SIZE) == 0u64,
{
    let _ = cpu_op(CpuOp::FlushIcacheLines(first, last), 0);
}

#[inline(always)]
pub fn fence_seq_cst() {
    let _ = cpu_op(CpuOp::FenceSeqCst, 0);
}

#[inline(always)]
pub fn spin_loop_hint() {
    let _ = cpu_op(CpuOp::SpinLoop, 0);
}

#[inline(always)]
pub fn wfi() {
    let _ = cpu_op(CpuOp::Wfi, 0);
}

#[inline(always)]
pub fn wfe() {
    let _ = cpu_op(CpuOp::Wfe, 0);
}

/// ARMv8.4 `FEAT_DIT`: enter Data-Independent Timing mode for constant-time crypto.
#[inline(always)]
pub fn dit_enter() {
    if crate::mmu::has_dit() {
        let _ = cpu_op(CpuOp::DitEnable, 0);
    }
}

/// ARMv8.4 `FEAT_DIT`: leave Data-Independent Timing mode.
#[inline(always)]
pub fn dit_exit() {
    if crate::mmu::has_dit() {
        let _ = cpu_op(CpuOp::DitDisable, 0);
    }
}

/// ARMv8.5 `FEAT_SB` (present on Apple M1 & Snapdragon 8 Elite): hardware speculation barrier.
#[inline(always)]
pub fn spec_barrier() {
    if crate::mmu::has_sb() {
        let _ = cpu_op(CpuOp::SpecBarrier, 0);
    }
}

/// Unmask IRQs (DAIF.I).
#[inline(always)]
pub fn enable_irqs() {
    let _ = cpu_op(CpuOp::EnableIrqs, 0);
}

/// Mask IRQs (DAIF.I).
#[inline(always)]
pub fn disable_irqs() {
    let _ = cpu_op(CpuOp::DisableIrqs, 0);
}

#[inline(always)]
pub fn read_cntvct() -> u64 {
    cpu_op(CpuOp::ReadCntvct, 0)
}

#[inline(always)]
pub fn read_cntfrq() -> u64 {
    cpu_op(CpuOp::ReadCntfrq, 0)
}

#[inline(always)]
pub fn read_midr() -> u64 {
    cpu_op(CpuOp::ReadMidr, 0)
}

#[inline(always)]
pub fn read_mpidr() -> u64 {
    cpu_op(CpuOp::ReadMpidr, 0)
}

#[inline(always)]
pub fn read_tpidr_el1() -> u64 {
    cpu_op(CpuOp::ReadTpidrEl1, 0)
}

#[inline(always)]
pub fn write_tpidr_el1(v: u64) {
    let _ = cpu_op(CpuOp::WriteTpidrEl1, v);
}

#[inline(always)]
pub fn read_icc_sre() -> u64 {
    cpu_op(CpuOp::ReadIccSre, 0)
}

#[inline(always)]
pub fn write_icc_sre(v: u64) {
    let _ = cpu_op(CpuOp::WriteIccSre, v);
}

#[inline(always)]
pub fn write_icc_pmr(v: u64) {
    let _ = cpu_op(CpuOp::WriteIccPmr, v);
}

#[inline(always)]
pub fn write_icc_bpr1(v: u64) {
    let _ = cpu_op(CpuOp::WriteIccBpr1, v);
}

#[inline(always)]
pub fn write_icc_ctlr(v: u64) {
    let _ = cpu_op(CpuOp::WriteIccCtlr, v);
}

#[inline(always)]
pub fn write_icc_igrpen1(v: u64) {
    let _ = cpu_op(CpuOp::WriteIccIgrpen1, v);
}

#[inline(always)]
pub fn write_icc_sgi1r(v: u64) {
    let _ = cpu_op(CpuOp::WriteIccSgi1r, v);
}

#[inline(always)]
pub fn read_icc_iar1() -> u64 {
    cpu_op(CpuOp::ReadIccIar1, 0)
}

#[inline(always)]
pub fn write_icc_eoir1(v: u64) {
    let _ = cpu_op(CpuOp::WriteIccEoir1, v);
}

#[inline(always)]
pub fn kernel_head_va() -> u64 {
    cpu_op(CpuOp::KernelHeadVa, 0)
}

#[inline(always)]
pub fn kernel_text_start_va() -> u64 {
    cpu_op(CpuOp::KernelTextStartVa, 0)
}

#[inline(always)]
pub fn kernel_sysroot_text_start_va() -> u64 {
    cpu_op(CpuOp::KernelSysrootTextStartVa, 0)
}

#[inline(always)]
pub fn kernel_rodata_start_va() -> u64 {
    cpu_op(CpuOp::KernelRodataStartVa, 0)
}

#[inline(always)]
pub fn kernel_data_start_va() -> u64 {
    cpu_op(CpuOp::KernelDataStartVa, 0)
}

#[inline(always)]
pub fn kernel_end_va() -> u64 {
    cpu_op(CpuOp::KernelEndVa, 0)
}

#[inline(always)]
pub fn boot_l0_va() -> u64 {
    cpu_op(CpuOp::BootL0Va, 0)
}

#[inline(always)]
pub fn boot_l1_va() -> u64 {
    cpu_op(CpuOp::BootL1Va, 0)
}

/// Device register access, as inline asm rather than `read_volatile` /
/// `write_volatile`.
///
/// The compiler may lower a volatile access to any instruction with the right
/// semantics, and adjacent ones can become forms -- pairs, pre/post-indexed --
/// that carry no instruction syndrome (ESR.ISV = 0). A hypervisor cannot
/// emulate such an access: QEMU under HVF asserts on it. That is not
/// hypothetical -- the first version of the GICv3 bring-up died there, and
/// moved when a print statement changed the schedule. arch/arm64's
/// __raw_readl/__raw_writel are asm for the same reason. One instruction, one
/// register, always.
#[verifier::truncate]
#[inline(always)]
pub fn mmio_read(addr: u64) -> u32 {
    mmio_op(MmioOp::Read32, addr, 0) as u32
}

/// A 64-bit device read, one `ldr x`. GICR_TYPER must be read this way:
/// under HVF the two 32-bit halves both read as zero.
#[inline(always)]
pub fn mmio_read64(addr: u64) -> u64 {
    mmio_op(MmioOp::Read64, addr, 0)
}

#[inline(always)]
pub fn mmio_write(addr: u64, v: u32) {
    let _ = mmio_op(MmioOp::Write32, addr, v as u64);
}

#[inline(always)]
pub fn mmio_write8(addr: u64, v: u8) {
    let _ = mmio_op(MmioOp::Write8, addr, v as u64);
}

#[inline(always)]
pub fn mmio_write64(addr: u64, v: u64) {
    let _ = mmio_op(MmioOp::Write64, addr, v);
}

/// `local_irq_save()`: mask IRQs, returning the previous DAIF.
#[inline(always)]
pub fn irq_save() -> u64 {
    cpu_op(CpuOp::IrqSave, 0)
}

/// `local_irq_restore()`.
#[inline(always)]
pub fn irq_restore(daif: u64) {
    let _ = cpu_op(CpuOp::IrqRestore, daif);
}

#[inline(always)]
pub fn read_daif() -> u64 {
    cpu_op(CpuOp::ReadDaif, 0)
}

#[inline(always)]
pub fn irqs_disabled() -> (disabled: bool) {
    daif_irqs_disabled(read_daif())
}

#[verifier::truncate]
#[inline(always)]
pub fn mmio_read8(addr: u64) -> u8 {
    mmio_decode_u8(mmio_op(MmioOp::Read8, addr, 0) as u32)
}

#[verifier::truncate]
#[inline(always)]
pub fn mmio_read16(addr: u64) -> u16 {
    mmio_decode_u16(mmio_op(MmioOp::Read16, addr, 0) as u32)
}

#[inline(always)]
pub fn mmio_write16(addr: u64, v: u16) {
    let _ = mmio_op(MmioOp::Write16, addr, v as u64);
}

} // verus!
