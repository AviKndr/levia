// SPDX-License-Identifier: Apache-2.0
//! The vector table and what happens after it.
//!
//! Sixteen entries, four kinds (synchronous, IRQ, FIQ, SError) for each of
//! four origins (current EL with SP0, current EL with SPx, lower EL AArch64,
//! lower EL AArch32). Every entry saves the register file in the layout of
//! `struct pt_regs` -- the same `uapi::PtRegs` the layout oracle checks --
//! then calls one Rust function with the frame and the entry index. There is
//! no userspace yet, so anything but an IRQ from the current EL is an oops.
use crate::gic;
extern crate alloc;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell, AtomicU8Cell};
use uapi::PtRegs;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[allow(dead_code)]
pub const ESR_EC_UNKNOWN: u64 = 0x00;
pub const ESR_EC_FP_SIMD: u64 = 0x07;
#[allow(dead_code)]
pub const ESR_EC_BTI: u64 = 0x0d;
#[allow(dead_code)]
pub const ESR_EC_ILLEGAL: u64 = 0x0e;
pub const ESR_EC_SVC64: u64 = 0x15;
pub const ESR_EC_SYS64: u64 = 0x18;
pub const ESR_EC_IABT_LOW: u64 = 0x20;
#[allow(dead_code)]
pub const ESR_EC_IABT_CUR: u64 = 0x21;
pub const ESR_EC_PC_ALIGN: u64 = 0x22;
pub const ESR_EC_DABT_LOW: u64 = 0x24;
pub const ESR_EC_DABT_CUR: u64 = 0x25;
pub const ESR_EC_SP_ALIGN: u64 = 0x26;
#[allow(dead_code)]
pub const ESR_EC_FP_EXC64: u64 = 0x2c;
#[allow(dead_code)]
pub const ESR_EC_SERROR: u64 = 0x2f;
pub const ESR_EC_BREAKPT_LOW: u64 = 0x30;
pub const ESR_EC_BREAKPT_CUR: u64 = 0x31;
pub const ESR_EC_SOFTSTP_LOW: u64 = 0x32;
pub const ESR_EC_SOFTSTP_CUR: u64 = 0x33;
pub const ESR_EC_WATCHPT_LOW: u64 = 0x34;
pub const ESR_EC_WATCHPT_CUR: u64 = 0x35;
pub const ESR_EC_BRK: u64 = 0x3c;

#[allow(dead_code)]
pub const DBG_SPSR_SS: u64 = 1u64 << 21;
#[allow(dead_code)]
pub const MDSCR_EL1_SS: u64 = 1u64 << 0;
#[allow(dead_code)]
pub const MDSCR_EL1_KDE: u64 = 1u64 << 13;

#[allow(dead_code)]
pub const PSR_MODE_MASK: u64 = 0xf;
#[allow(dead_code)]
pub const PSR_MODE_EL0T: u64 = 0x0;

pub open spec fn spec_esr_ec(esr: u64) -> u64 {
    (esr >> 26u64) & 0x3fu64
}

pub open spec fn spec_esr_iss(esr: u64) -> u64 {
    esr & 0x01ff_ffffu64
}

pub open spec fn spec_esr_dfsc(esr: u64) -> u64 {
    esr & 0x3fu64
}

pub fn esr_ec(esr: u64) -> (ec: u64)
    ensures
        ec == spec_esr_ec(esr),
        ec <= 0x3fu64,
{
    let ec = (esr >> 26) & 0x3f;
    proof {
        assert(((esr >> 26u64) & 0x3fu64) <= 0x3fu64) by (bit_vector);
    }
    ec
}

/// The exception class, from `ESR_EL1[31:26]`.
pub fn ec_name(esr: u64) -> (name: &'static str) {
    match esr_ec(esr) {
        0x00 => "unknown",
        0x0d => "bti",
        0x0e => "illegal execution state",
        0x15 => "svc (AArch64)",
        0x18 => "msr/mrs trap",
        0x20 => "instruction abort, lower EL",
        0x21 => "instruction abort, same EL",
        0x22 => "pc alignment",
        0x24 => "data abort, lower EL",
        0x25 => "data abort, same EL",
        0x26 => "sp alignment",
        0x2c => "fp exception",
        0x2f => "serror",
        0x30 | 0x31 => "breakpoint",
        0x32 | 0x33 => "single-step",
        0x34 | 0x35 => "watchpoint",
        0x3c => "brk",
        _ => "other",
    }
}

/// Classify EL0 vs EL1 from saved `SPSR_EL1` (`M[3:0] == 0` is EL0t).
#[allow(dead_code)]
pub fn is_el0_spsr(spsr: u64) -> (el0: bool)
    ensures
        el0 <==> ((spsr & PSR_MODE_MASK) == PSR_MODE_EL0T),
{
    (spsr & PSR_MODE_MASK) == PSR_MODE_EL0T
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum El0SyncAction {
    Syscall,
    UserFault,
    FpTrap,
    AlignmentBus,
    BreakpointTrap,
    SoftStep,
    MrsEmulate,
    Illegal,
}

pub fn classify_el0_sync(esr: u64) -> (act: El0SyncAction)
    ensures
        (spec_esr_ec(esr) == ESR_EC_SVC64) <==> (act == El0SyncAction::Syscall),
        (spec_esr_ec(esr) == ESR_EC_DABT_LOW || spec_esr_ec(esr) == ESR_EC_IABT_LOW)
            <==> (act == El0SyncAction::UserFault),
        (spec_esr_ec(esr) == ESR_EC_FP_SIMD) <==> (act == El0SyncAction::FpTrap),
        (spec_esr_ec(esr) == ESR_EC_PC_ALIGN || spec_esr_ec(esr) == ESR_EC_SP_ALIGN)
            <==> (act == El0SyncAction::AlignmentBus),
        (spec_esr_ec(esr) == ESR_EC_SYS64) <==> (act == El0SyncAction::MrsEmulate),
        (spec_esr_ec(esr) == ESR_EC_SOFTSTP_LOW) <==> (act == El0SyncAction::SoftStep),
{
    match esr_ec(esr) {
        ESR_EC_SVC64 => El0SyncAction::Syscall,
        ESR_EC_DABT_LOW | ESR_EC_IABT_LOW => El0SyncAction::UserFault,
        ESR_EC_FP_SIMD => El0SyncAction::FpTrap,
        ESR_EC_PC_ALIGN | ESR_EC_SP_ALIGN => El0SyncAction::AlignmentBus,
        ESR_EC_SYS64 => El0SyncAction::MrsEmulate,
        ESR_EC_SOFTSTP_LOW => El0SyncAction::SoftStep,
        ESR_EC_BRK | ESR_EC_BREAKPT_LOW | ESR_EC_BREAKPT_CUR
        | ESR_EC_SOFTSTP_CUR | ESR_EC_WATCHPT_LOW | ESR_EC_WATCHPT_CUR => {
            El0SyncAction::BreakpointTrap
        }
        ESR_EC_BTI => El0SyncAction::Illegal,
        _ => El0SyncAction::Illegal,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Arm64IdRegs {
    pub midr: u64,
    pub ctr: u64,
    pub dczid: u64,
    pub pfr0: u64,
    pub pfr1: u64,
    pub pfr2: u64,
    pub isar0: u64,
    pub isar1: u64,
    pub isar2: u64,
    pub isar3: u64,
    pub mmfr0: u64,
    pub mmfr1: u64,
    pub mmfr2: u64,
    pub dfr0: u64,
    pub zfr0: u64,
}

pub const fn esr_sysreg_key(op0: u64, op1: u64, crn: u64, crm: u64, op2: u64) -> u64 {
    ((op0 & 3) << 20)
        | ((op2 & 7) << 17)
        | ((op1 & 7) << 14)
        | ((crn & 15) << 10)
        | ((crm & 15) << 1)
        | 1
}

/// Emulate trapped EL0 `MRS Xt, <sysreg>` (`EC = 0x18`) returning `(rt, sanitized_value)`.
pub fn emulate_arm64_mrs(esr: u64, ids: &Arm64IdRegs) -> (res: Option<(usize, u64)>)
    ensures
        res.is_some() ==> res.unwrap().0 < 32usize,
{
    if (esr & 1) == 0 {
        return None;
    }
    let rt = ((esr >> 5) & 0x1f) as usize;
    if rt >= 32 {
        return None;
    }
    let key = esr & 0x003f_fc1f;
    let val = if key == esr_sysreg_key(3, 0, 0, 0, 0) {
        ids.midr
    } else if key == esr_sysreg_key(3, 0, 0, 0, 6) {
        0
    } else if key == esr_sysreg_key(3, 3, 0, 0, 1) {
        ids.ctr
    } else if key == esr_sysreg_key(3, 3, 0, 0, 7) {
        ids.dczid
    } else if key == esr_sysreg_key(3, 0, 0, 4, 0) {
        ids.pfr0 & 0xff0f_0000_0ff0_000f
    } else if key == esr_sysreg_key(3, 0, 0, 4, 1) {
        // Mask out MTE [11:8] (and unenabled fields above SSBS/BTI) until MTE is implemented.
        ids.pfr1 & 0x0000_0000_0000_00ff
    } else if key == esr_sysreg_key(3, 0, 0, 4, 2) {
        ids.pfr2 & 0x0000_000f_0000_0000
    } else if key == esr_sysreg_key(3, 0, 0, 4, 4) {
        0
    } else if key == esr_sysreg_key(3, 0, 0, 5, 0) || key == esr_sysreg_key(3, 0, 0, 5, 1) {
        0
    } else if key == esr_sysreg_key(3, 0, 0, 6, 0) {
        ids.isar0 & 0xf0ff_ffff_ff0f_fff0
    } else if key == esr_sysreg_key(3, 0, 0, 6, 1) {
        ids.isar1 & 0xf0ff_ffff_ffff_ffff
    } else if key == esr_sysreg_key(3, 0, 0, 6, 2) {
        ids.isar2 & 0x0ff0_0000_f0f0_ffff
    } else if key == esr_sysreg_key(3, 0, 0, 6, 3) {
        ids.isar3 & 0x0000_0000_0000_ffff
    } else if key == esr_sysreg_key(3, 0, 0, 7, 0) {
        0
    } else if key == esr_sysreg_key(3, 0, 0, 7, 1) {
        ids.mmfr1 & 0x0000_f000_0000_0000
    } else if key == esr_sysreg_key(3, 0, 0, 7, 2) {
        ids.mmfr2 & 0x0000_000f_0000_0000
    } else {
        return None;
    };
    Some((rt, val))
}

fn nibble(reg: u64, shift: u64) -> (v: u64)
    requires shift < 64u64,
{
    (reg >> shift) & 0xf
}

/// Derive Linux `(AT_HWCAP, AT_HWCAP2)` bitmasks from sanitized ID registers.
pub fn compute_arm64_hwcaps(ids: &Arm64IdRegs) -> (caps: (u64, u64)) {
    // HWCAP_EVTSTRM (bit 2: CNTKCTL_EL1.EVNTEN active) | HWCAP_CPUID (bit 11: EL0 MRS emulation)
    let mut c1: u64 = (1u64 << 2) | (1u64 << 11);
    let mut c2: u64 = 0;

    let fp = nibble(ids.pfr0, 16);
    if fp != 0xf {
        c1 |= 1u64 << 0; // HWCAP_FP
        if fp >= 1 && fp < 0x8 { c1 |= 1u64 << 9; } // HWCAP_FPHP
    }
    let asimd = nibble(ids.pfr0, 20);
    if asimd != 0xf {
        c1 |= 1u64 << 1; // HWCAP_ASIMD
        if asimd >= 1 && asimd < 0x8 { c1 |= 1u64 << 10; } // HWCAP_ASIMDHP
    }
    if nibble(ids.pfr0, 48) >= 1 { c1 |= 1u64 << 24; } // HWCAP_DIT

    // HWCAP2_BTI (bit 17) is not advertised: user-space BTI is not enforced
    // (SCTLR_EL1.BT0 is clear and PROT_BTI user pages get no GP bit), and
    // Linux advertises the hwcap only where it enforces it.
    if nibble(ids.pfr1, 4) >= 2 { c1 |= 1u64 << 28; } // HWCAP_SSBS

    let aes = nibble(ids.isar0, 4);
    if aes >= 1 { c1 |= 1u64 << 3; } // HWCAP_AES
    if aes >= 2 { c1 |= 1u64 << 4; } // HWCAP_PMULL
    if nibble(ids.isar0, 8) >= 1 { c1 |= 1u64 << 5; } // HWCAP_SHA1
    let sha2 = nibble(ids.isar0, 12);
    if sha2 >= 1 { c1 |= 1u64 << 6; } // HWCAP_SHA2
    if sha2 >= 2 { c1 |= 1u64 << 21; } // HWCAP_SHA512
    if nibble(ids.isar0, 16) >= 1 { c1 |= 1u64 << 7; } // HWCAP_CRC32
    let atm = nibble(ids.isar0, 20);
    if atm >= 2 { c1 |= 1u64 << 8; } // HWCAP_ATOMICS
    if atm >= 3 { c2 |= 1u64 << 47; } // HWCAP2_LSE128
    if nibble(ids.isar0, 28) >= 1 { c1 |= 1u64 << 12; } // HWCAP_ASIMDRDM
    if nibble(ids.isar0, 32) >= 1 { c1 |= 1u64 << 17; } // HWCAP_SHA3
    if nibble(ids.isar0, 36) >= 1 { c1 |= 1u64 << 18; } // HWCAP_SM3
    if nibble(ids.isar0, 40) >= 1 { c1 |= 1u64 << 19; } // HWCAP_SM4
    if nibble(ids.isar0, 44) >= 1 { c1 |= 1u64 << 20; } // HWCAP_ASIMDDP
    if nibble(ids.isar0, 48) >= 1 { c1 |= 1u64 << 23; } // HWCAP_ASIMDFHM
    let ts = nibble(ids.isar0, 52);
    if ts >= 1 { c1 |= 1u64 << 27; } // HWCAP_FLAGM
    if ts >= 2 { c2 |= 1u64 << 7; }  // HWCAP2_FLAGM2
    if nibble(ids.isar0, 60) >= 1 { c2 |= 1u64 << 16; } // HWCAP2_RNG

    let dpb = nibble(ids.isar1, 0);
    if dpb >= 1 { c1 |= 1u64 << 16; } // HWCAP_DCPOP
    if dpb >= 2 { c2 |= 1u64 << 0; }  // HWCAP2_DCPODP
    if nibble(ids.isar1, 12) >= 1 { c1 |= 1u64 << 13; } // HWCAP_JSCVT
    if nibble(ids.isar1, 16) >= 1 { c1 |= 1u64 << 14; } // HWCAP_FCMA
    let lrc = nibble(ids.isar1, 20);
    if lrc >= 1 { c1 |= 1u64 << 15; } // HWCAP_LRCPC
    if lrc >= 2 { c1 |= 1u64 << 26; } // HWCAP_ILRCPC
    if lrc >= 3 { c2 |= 1u64 << 46; } // HWCAP2_LRCPC3
    if nibble(ids.isar1, 32) >= 1 { c2 |= 1u64 << 8; }  // HWCAP2_FRINT
    if nibble(ids.isar1, 36) >= 1 { c1 |= 1u64 << 29; } // HWCAP_SB
    let bf16 = nibble(ids.isar1, 44);
    if bf16 >= 1 { c2 |= 1u64 << 14; } // HWCAP2_BF16
    if bf16 >= 2 { c2 |= 1u64 << 32; } // HWCAP2_EBF16
    if nibble(ids.isar1, 48) >= 1 { c2 |= 1u64 << 15; } // HWCAP2_DGH
    if nibble(ids.isar1, 52) >= 1 { c2 |= 1u64 << 13; } // HWCAP2_I8MM

    if nibble(ids.mmfr2, 32) >= 1 { c1 |= 1u64 << 25; } // HWCAP_USCAT
    if nibble(ids.isar1, 4) >= 1 || nibble(ids.isar1, 8) >= 1 || nibble(ids.isar2, 12) >= 1 {
        c1 |= 1u64 << 30; // HWCAP_PACA
    }
    if nibble(ids.isar1, 24) >= 1 || nibble(ids.isar1, 28) >= 1 || nibble(ids.isar2, 8) >= 1 {
        c1 |= 1u64 << 31; // HWCAP_PACG
    }
    // Omit HWCAP2_MTE until hardware MAIR/SCTLR/tag switching is implemented.
    // Omit HWCAP2_MOPS until SCTLR_EL1.MSCEn (bit 33) and EC=0x1e MOPS fixups are enabled.
    if nibble(ids.isar2, 20) >= 1 { c2 |= 1u64 << 44; } // HWCAP2_HBC
    if nibble(ids.isar2, 52) >= 1 { c2 |= 1u64 << 34; } // HWCAP2_CSSC
    (c1, c2)
}

pub fn cpuinfo_feature_names(hwcap: u64, hwcap2: u64) -> (out: alloc::vec::Vec<&'static str>) {
    let mut v = alloc::vec::Vec::new();
    if (hwcap & (1u64 << 0)) != 0 { v.push("fp"); }
    if (hwcap & (1u64 << 1)) != 0 { v.push("asimd"); }
    if (hwcap & (1u64 << 2)) != 0 { v.push("evtstrm"); }
    if (hwcap & (1u64 << 3)) != 0 { v.push("aes"); }
    if (hwcap & (1u64 << 4)) != 0 { v.push("pmull"); }
    if (hwcap & (1u64 << 5)) != 0 { v.push("sha1"); }
    if (hwcap & (1u64 << 6)) != 0 { v.push("sha2"); }
    if (hwcap & (1u64 << 7)) != 0 { v.push("crc32"); }
    if (hwcap & (1u64 << 8)) != 0 { v.push("atomics"); }
    if (hwcap & (1u64 << 9)) != 0 { v.push("fphp"); }
    if (hwcap & (1u64 << 10)) != 0 { v.push("asimdhp"); }
    if (hwcap & (1u64 << 11)) != 0 { v.push("cpuid"); }
    if (hwcap & (1u64 << 12)) != 0 { v.push("asimdrdm"); }
    if (hwcap & (1u64 << 13)) != 0 { v.push("jscvt"); }
    if (hwcap & (1u64 << 14)) != 0 { v.push("fcma"); }
    if (hwcap & (1u64 << 15)) != 0 { v.push("lrcpc"); }
    if (hwcap & (1u64 << 16)) != 0 { v.push("dcpop"); }
    if (hwcap & (1u64 << 17)) != 0 { v.push("sha3"); }
    if (hwcap & (1u64 << 18)) != 0 { v.push("sm3"); }
    if (hwcap & (1u64 << 19)) != 0 { v.push("sm4"); }
    if (hwcap & (1u64 << 20)) != 0 { v.push("asimddp"); }
    if (hwcap & (1u64 << 21)) != 0 { v.push("sha512"); }
    if (hwcap & (1u64 << 23)) != 0 { v.push("asimdfhm"); }
    if (hwcap & (1u64 << 24)) != 0 { v.push("dit"); }
    if (hwcap & (1u64 << 25)) != 0 { v.push("uscat"); }
    if (hwcap & (1u64 << 26)) != 0 { v.push("ilrcpc"); }
    if (hwcap & (1u64 << 27)) != 0 { v.push("flagm"); }
    if (hwcap & (1u64 << 28)) != 0 { v.push("ssbs"); }
    if (hwcap & (1u64 << 29)) != 0 { v.push("sb"); }
    if (hwcap & (1u64 << 30)) != 0 { v.push("paca"); }
    if (hwcap & (1u64 << 31)) != 0 { v.push("pacg"); }
    if (hwcap2 & (1u64 << 13)) != 0 { v.push("i8mm"); }
    if (hwcap2 & (1u64 << 14)) != 0 { v.push("bf16"); }
    if (hwcap2 & (1u64 << 16)) != 0 { v.push("rng"); }
    if (hwcap2 & (1u64 << 17)) != 0 { v.push("bti"); }
    if (hwcap2 & (1u64 << 18)) != 0 { v.push("mte"); }
    v
}

/// CPU vulnerability sysfs status strings (`kind`: 0=meltdown, 1=spectre_v1, 2=spectre_v2, 3=spectre_bhb, 4=spec_store_bypass).
pub fn arm64_vuln_status(kind: u32, ids: &Arm64IdRegs, kpti_on: bool) -> (s: &'static str) {
    let csv3 = nibble(ids.pfr0, 60);
    let csv2 = nibble(ids.pfr0, 56);
    let clrbhb = nibble(ids.isar2, 28);
    let ssbs = nibble(ids.pfr1, 4);
    let ecbhb = nibble(ids.mmfr1, 28);
    if kind == 0 {
        if csv3 >= 1 { "Not affected" } else if kpti_on { "Mitigation: PTI" } else { "Vulnerable" }
    } else if kind == 1 {
        "Mitigation: __user pointer sanitization"
    } else if kind == 2 {
        if csv2 >= 1 { "Mitigation: CSV2, BHB" } else { "Mitigation: Branch predictor hardening" }
    } else if kind == 3 {
        if csv2 >= 3 || clrbhb >= 1 || ecbhb >= 1 {
            "Not affected"
        } else {
            "Mitigation: BHB loop"
        }
    } else if kind == 4 {
        if ssbs >= 1 { "Mitigation: Speculative Store Bypass disabled via prctl" } else { "Vulnerable" }
    } else {
        "Unknown"
    }
}

pub fn oops_is_recoverable(
    kind: u64,
    panic_on_oops: bool,
    in_irq: bool,
    irqs_masked_at_fault: bool,
    pid: u32,
    has_thread: bool,
) -> (rec: bool)
    ensures
        panic_on_oops ==> !rec,
        in_irq ==> !rec,
        pid <= 1u32 ==> !rec,
{
    if panic_on_oops || in_irq || irqs_masked_at_fault || !has_thread || pid <= 1 {
        false
    } else {
        kind == 4
    }
}

pub fn is_el1_data_abort(kind: u64, esr: u64) -> (ok: bool)
    ensures
        ok <==> (kind == 4u64 && spec_esr_ec(esr) == ESR_EC_DABT_CUR),
{
    kind == 4 && esr_ec(esr) == ESR_EC_DABT_CUR
}

/// Point VBAR_EL1 at the table. After this, an exception has somewhere to go.
pub fn install() {
    let addr = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::VectorTableAddr);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteVbarEl1, addr);
    crate::sysreg::isb();
}

exec static KIND_NAMES: [&str; 16] ensures true {
    [
        "sync/SP0", "irq/SP0", "fiq/SP0", "serror/SP0",
        "sync", "irq", "fiq", "serror",
        "sync/EL0", "irq/EL0", "fiq/EL0", "serror/EL0",
        "sync/EL0-32", "irq/EL0-32", "fiq/EL0-32", "serror/EL0-32",
    ]
}

exec static REG_NAMES: [&str; 31] ensures true {
    [
        "  x0 = ", "  x1 = ", "  x2 = ", "  x3 = ", "  x4 = ",
        "  x5 = ", "  x6 = ", "  x7 = ", "  x8 = ", "  x9 = ",
        " x10 = ", " x11 = ", " x12 = ", " x13 = ", " x14 = ",
        " x15 = ", " x16 = ", " x17 = ", " x18 = ", " x19 = ",
        " x20 = ", " x21 = ", " x22 = ", " x23 = ", " x24 = ",
        " x25 = ", " x26 = ", " x27 = ", " x28 = ", " x29 = ",
        " x30 = ",
    ]
}

/// Per CPU entry-critical state isolated onto its own 128-byte Apple Silicon
/// cache line: `entry_task` (loaded into SP_EL0 on EL0 entry) and EL0 `APIAKey`
/// (`Lo, Hi`, installed in `ret_to_user`). Zero false sharing across cores or with
/// neighboring globals.
#[repr(C, align(128))]
pub struct EntryCpuSlot {
    pub entry_task: AtomicU64Cell,
    pub user_apia_lo: AtomicU64Cell,
    pub user_apia_hi: AtomicU64Cell,
}

impl EntryCpuSlot {
    const fn init() -> Self {
        EntryCpuSlot {
            entry_task: AtomicU64Cell::new(0),
            user_apia_lo: AtomicU64Cell::new(0x9e37_79b9_7f4a_7c15),
            user_apia_hi: AtomicU64Cell::new(0xbf58_476d_1ce4_e5b9),
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), no_mangle)]
pub exec static ENTRY_CPU: [EntryCpuSlot; crate::percpu::MAX_CPUS] ensures true {
    [
        EntryCpuSlot::init(), EntryCpuSlot::init(), EntryCpuSlot::init(), EntryCpuSlot::init(),
        EntryCpuSlot::init(), EntryCpuSlot::init(), EntryCpuSlot::init(), EntryCpuSlot::init(),
    ]
}

exec static OOPS_COUNT: AtomicU64Cell ensures true {
    AtomicU64Cell::new(0)
}
exec static PANIC_ON_OOPS: AtomicBoolCell ensures true {
    AtomicBoolCell::new(false)
}
exec static IN_OOPS: [AtomicBoolCell; crate::percpu::MAX_CPUS] ensures true {
    [
        AtomicBoolCell::new(false), AtomicBoolCell::new(false), AtomicBoolCell::new(false), AtomicBoolCell::new(false),
        AtomicBoolCell::new(false), AtomicBoolCell::new(false), AtomicBoolCell::new(false), AtomicBoolCell::new(false),
    ]
}
exec static ID_STATE: AtomicU8Cell ensures true {
    AtomicU8Cell::new(0)
}
exec static ID_CACHE: [AtomicU64Cell; 15] ensures true {
    [
        AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
        AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
        AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    ]
}

#[verifier::exec_allows_no_decreases_clause]
pub fn arm64_id_regs() -> Arm64IdRegs {
    if ID_STATE.load() != 2 {
        if ID_STATE.compare_exchange(0, 1).is_ok() {
            let vals = [
                crate::sysreg::read_midr(),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadCtrEl0, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadDczidEl0, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Pfr0El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Pfr1El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSysregS3_0C0C4_2, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Isar0El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Isar1El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSysregS3_0C0C6_2, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSysregS3_0C0C6_3, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Mmfr0El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Mmfr1El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Mmfr2El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Dfr0El1, 0),
                crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSysregS3_0C0C4_4, 0),
            ];
            let mut i: usize = 0;
            while i < 15
                invariant
                    i <= 15,
                    15usize == vals@.len(),
                decreases 15usize - i,
            {
                ID_CACHE[i].store(vals[i]);
                i += 1;
            }
            ID_STATE.store(2);
        } else {
            while ID_STATE.load() != 2 {
                crate::sysreg::spin_loop_hint();
            }
        }
    }
    Arm64IdRegs {
        midr: ID_CACHE[0].load(),
        ctr: ID_CACHE[1].load(),
        dczid: ID_CACHE[2].load(),
        pfr0: ID_CACHE[3].load(),
        pfr1: ID_CACHE[4].load(),
        pfr2: ID_CACHE[5].load(),
        isar0: ID_CACHE[6].load(),
        isar1: ID_CACHE[7].load(),
        isar2: ID_CACHE[8].load(),
        isar3: ID_CACHE[9].load(),
        mmfr0: ID_CACHE[10].load(),
        mmfr1: ID_CACHE[11].load(),
        mmfr2: ID_CACHE[12].load(),
        dfr0: ID_CACHE[13].load(),
        zfr0: ID_CACHE[14].load(),
    }
}

pub fn oops_ctl(set_panic_on_oops: Option<bool>) -> (u64, bool) {
    if let Some(v) = set_panic_on_oops {
        PANIC_ON_OOPS.store(v);
    }
    (OOPS_COUNT.load(), PANIC_ON_OOPS.load())
}

/// Every exception from EL0: syscalls, faults, interrupts.
#[cfg_attr(not(verus_keep_ghost), no_mangle)]
pub extern "C" fn el0_exception(regs: &mut PtRegs, kind: u64) {
    regs.syscallno = -1; // until dispatch says otherwise: nothing to restart
    match kind {
        9 => {
            crate::pmu::note_el0_irq_regs(
                crate::percpu::this_cpu(),
                regs.user_regs.pc,
                regs.user_regs.regs[29],
                regs.user_regs.regs[30],
            );
            let c = crate::sched::CPUS.this();
            let _ = c.in_irq.fetch_add(1);
            gic::handle_irq();
            let _ = c.in_irq.fetch_sub(1);
        }
        8 => {
            let esr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadEsrEl1, 0);
            let act = classify_el0_sync(esr);
            let raw_far = match act {
                El0SyncAction::UserFault | El0SyncAction::AlignmentBus => {
                    crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFarEl1, 0)
                }
                _ => 0u64,
            };
            let far = crate::uaccess::untagged_user_va(raw_far);
            crate::sysreg::enable_irqs();
            match act {
                El0SyncAction::Syscall => crate::syscall::dispatch(regs),
                El0SyncAction::UserFault => crate::usermm::user_fault(regs, far, esr),
                El0SyncAction::FpTrap => crate::usermm::fp_trap(regs),
                El0SyncAction::AlignmentBus => crate::signal::force_with_esr(regs, crate::signal::SIGBUS, far, esr, 0),
                El0SyncAction::BreakpointTrap => crate::signal::force_with_esr(regs, crate::signal::SIGTRAP, regs.user_regs.pc, esr, 0),
                El0SyncAction::SoftStep => {
                    let pc = regs.user_regs.pc;
                    crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_NOTIFY_SINGLESTEP_TRAP, pc, Some(regs));
                }
                El0SyncAction::MrsEmulate => {
                    let ids = arm64_id_regs();
                    if let Some((rt, val)) = emulate_arm64_mrs(esr, &ids) {
                        if rt < 31 {
                            regs.user_regs.regs[rt] = val;
                        }
                        regs.user_regs.pc = regs.user_regs.pc.wrapping_add(4);
                    } else {
                        crate::signal::force_with_esr(regs, crate::signal::SIGILL, regs.user_regs.pc, esr, 0);
                    }
                }
                El0SyncAction::Illegal => crate::signal::force_with_esr(regs, crate::signal::SIGILL, regs.user_regs.pc, esr, 0),
            }
        }
        _ => crate::signal::force(regs, crate::signal::SIGKILL, 0),
    }
}

/// Every exception lands here with its frame and which vector it came in by.
#[cfg_attr(not(verus_keep_ghost), no_mangle)]
pub extern "C" fn exception_entry(regs: &mut PtRegs, kind: u64) {
    if kind == 4 {
        let esr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadEsrEl1, 0);
        if is_el1_data_abort(kind, esr) {
            let raw_far = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFarEl1, 0);
            let far = crate::uaccess::untagged_user_va(raw_far);
            if crate::uaccess::kernel_fault(regs, far, esr) {
                return;
            }
            if crate::kunit::handle_fault(regs, far, esr) {
                return;
            }
        }
    }
    match kind {
        5 => {
            let c = crate::sched::CPUS.this();
            let _ = c.in_irq.fetch_add(1);
            c.in_el1_irq.store_relaxed(true);
            gic::handle_irq();
            c.in_el1_irq.store_relaxed(false);
            let _ = c.in_irq.fetch_sub(1);
            crate::sched::irq_exit_preempt();
        }
        _ => oops(regs, kind),
    }
}

fn oops(regs: &PtRegs, kind: u64) -> ! {
    use crate::console::{raw_hex, raw_str};
    let cpu = crate::percpu::this_cpu();
    if cpu < crate::percpu::MAX_CPUS && IN_OOPS[cpu].swap(true) {
        crate::memory::kernel_panic_halt("Recursive oops")
    }
    let esr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadEsrEl1, 0);
    let far = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFarEl1, 0);
    let oops_seq = OOPS_COUNT.fetch_add(1).wrapping_add(1);
    let panic_on_oops = PANIC_ON_OOPS.load();
    let in_irq = crate::sched::CPUS.this().in_irq.load() != 0;
    let cur_pid = {
        let cur_proc = crate::process::current_process();
        match &cur_proc {
            Some(p) => p.pid,
            None => 0,
        }
    };
    let has_thread = crate::process::current_thread().is_some();
    crate::pstore_quota::pstore_record_oops(ec_name(esr).as_bytes());
    raw_str("avos-rust: Oops: #");
    raw_hex(oops_seq);
    raw_str(" kind ");
    raw_hex(kind);
    raw_str(" [");
    let kind_idx = (kind & 15) as usize;
    if kind_idx < 16 {
        raw_str(KIND_NAMES[kind_idx]);
    }
    raw_str("] elr ");
    raw_hex(crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadElrEl1, 0));
    raw_str(" pid ");
    raw_hex(cur_pid as u64);
    raw_str("\n  ");
    raw_str(" exception, ");
    raw_str(ec_name(esr));
    raw_str("\n  esr ");
    raw_hex(esr);
    raw_str("  far ");
    raw_hex(far);
    raw_str("\n  pc  ");
    raw_hex(regs.user_regs.pc);
    raw_str("  lr  ");
    raw_hex(regs.user_regs.regs[30]);
    raw_str("\n  fp  ");
    raw_hex(regs.user_regs.regs[29]);
    raw_str("  sp  ");
    raw_hex(regs.user_regs.sp);
    raw_str("  pstate ");
    raw_hex(regs.user_regs.pstate);
    raw_str("\n");
    let mut i: usize = 0;
    while i < 31
        invariant
            i <= 31,
        decreases 31usize - i,
    {
        raw_str(REG_NAMES[i]);
        raw_hex(regs.user_regs.regs[i]);
        if i % 2 == 1 {
            raw_str("\n");
        }
        i += 1;
    }
    raw_str("\n");
    let masked = (regs.user_regs.pstate & crate::sysreg::DAIF_I_BIT) != 0;
    if oops_is_recoverable(kind, panic_on_oops, in_irq, masked, cur_pid, has_thread) {
        raw_str("avos-rust: Oops recovered; killing offending task\n");
        if cpu < crate::percpu::MAX_CPUS {
            IN_OOPS[cpu].store(false);
        }
        crate::sysreg::enable_irqs();
        crate::process::exit_thread(crate::signal::SIGKILL as i32, false);
    }
    crate::memory::kernel_panic_halt("Fatal exception")
}

} // verus!

// The asm below hard-codes the frame size and field offsets; keep them honest.
const _: () = assert!(core::mem::size_of::<PtRegs>() == 320);
const _: () = assert!(core::mem::offset_of!(PtRegs, user_regs) == 0);
const _: () = assert!(core::mem::offset_of!(PtRegs, orig_x0) == 272);
const _: () = assert!(core::mem::size_of::<EntryCpuSlot>() == 128);
const _: () = assert!(core::mem::align_of::<EntryCpuSlot>() == 128);
const _: () = assert!(core::mem::offset_of!(EntryCpuSlot, entry_task) == 0);
const _: () = assert!(core::mem::offset_of!(EntryCpuSlot, user_apia_lo) == 8);
const _: () = assert!(core::mem::offset_of!(EntryCpuSlot, user_apia_hi) == 16);
const _: () = assert!(core::mem::size_of::<[EntryCpuSlot; crate::percpu::MAX_CPUS]>() == 128 * crate::percpu::MAX_CPUS);

core::arch::global_asm!(
    r#"
    .macro kernel_entry
        sub     sp, sp, #320
        stp     x0, x1,   [sp, #16 * 0]
        stp     x2, x3,   [sp, #16 * 1]
        stp     x4, x5,   [sp, #16 * 2]
        stp     x6, x7,   [sp, #16 * 3]
        stp     x8, x9,   [sp, #16 * 4]
        stp     x10, x11, [sp, #16 * 5]
        stp     x12, x13, [sp, #16 * 6]
        stp     x14, x15, [sp, #16 * 7]
        stp     x16, x17, [sp, #16 * 8]
        stp     x18, x19, [sp, #16 * 9]
        stp     x20, x21, [sp, #16 * 10]
        stp     x22, x23, [sp, #16 * 11]
        stp     x24, x25, [sp, #16 * 12]
        stp     x26, x27, [sp, #16 * 13]
        stp     x28, x29, [sp, #16 * 14]
        add     x21, sp, #320           // the SP before the exception
        mrs     x22, elr_el1
        mrs     x23, spsr_el1
        stp     x30, x21, [sp, #16 * 15] // regs[30] = lr, then sp
        stp     x22, x23, [sp, #16 * 16] // pc, pstate
        str     x0, [sp, #272]           // orig_x0
    .endm

    .macro kernel_exit
        ldp     x22, x23, [sp, #16 * 16]
        msr     elr_el1, x22
        msr     spsr_el1, x23
        ldp     x30, x21, [sp, #16 * 15]
        ldp     x0, x1,   [sp, #16 * 0]
        ldp     x2, x3,   [sp, #16 * 1]
        ldp     x4, x5,   [sp, #16 * 2]
        ldp     x6, x7,   [sp, #16 * 3]
        ldp     x8, x9,   [sp, #16 * 4]
        ldp     x10, x11, [sp, #16 * 5]
        ldp     x12, x13, [sp, #16 * 6]
        ldp     x14, x15, [sp, #16 * 7]
        ldp     x16, x17, [sp, #16 * 8]
        ldp     x18, x19, [sp, #16 * 9]
        ldp     x20, x21, [sp, #16 * 10]
        ldp     x22, x23, [sp, #16 * 11]
        ldp     x24, x25, [sp, #16 * 12]
        ldp     x26, x27, [sp, #16 * 13]
        ldp     x28, x29, [sp, #16 * 14]
        add     sp, sp, #320
        eret
    .endm

    // A vector slot is 128 bytes. The save sequence alone is 34 instructions,
    // so each slot holds one branch and the real entry lives in .text -- the
    // same split as arch/arm64/kernel/entry.S's kernel_ventry / entry_handler.
    // (The first version of this file expanded the whole sequence inline;
    // the slots overlapped and every exception landed mid-instruction-stream
    // in the previous one, which is why its oopses were unreadable.)
    .macro ventry kind
        .balign 128
        b       el1_vector_\kind
    .endm
    .macro ventry0 kind
        .balign 128
        b       el0_vector_\kind
    .endm

    .macro vhandler kind
el1_vector_\kind:
        kernel_entry
        mov     x0, sp
        mov     x1, #\kind
        bl      exception_entry
        kernel_exit
    .endm

    // From EL0: the user's SP is in SP_EL0 and goes into the frame; SP_EL0
    // then gets `current` back from the per-CPU slot, since the kernel keeps
    // current there (arm64's `ldr_this_cpu tsk, __entry_task` then
    // `msr sp_el0, tsk`). The way out restores the user's SP last of all.
    .macro el0_vhandler kind
el0_vector_\kind:
        sub     sp, sp, #320
        stp     x0, x1,   [sp, #16 * 0]
        stp     x2, x3,   [sp, #16 * 1]
        stp     x4, x5,   [sp, #16 * 2]
        stp     x6, x7,   [sp, #16 * 3]
        stp     x8, x9,   [sp, #16 * 4]
        stp     x10, x11, [sp, #16 * 5]
        stp     x12, x13, [sp, #16 * 6]
        stp     x14, x15, [sp, #16 * 7]
        stp     x16, x17, [sp, #16 * 8]
        stp     x18, x19, [sp, #16 * 9]
        stp     x20, x21, [sp, #16 * 10]
        stp     x22, x23, [sp, #16 * 11]
        stp     x24, x25, [sp, #16 * 12]
        stp     x26, x27, [sp, #16 * 13]
        stp     x28, x29, [sp, #16 * 14]
        mrs     x21, sp_el0
        mrs     x22, elr_el1
        mrs     x23, spsr_el1
        stp     x30, x21, [sp, #16 * 15]
        stp     x22, x23, [sp, #16 * 16]
        str     x0, [sp, #272]
        mrs     x20, tpidr_el1
        adrp    x21, ENTRY_CPU
        add     x21, x21, :lo12:ENTRY_CPU
        add     x21, x21, x20, lsl #7
        ldr     x21, [x21]
        msr     sp_el0, x21
        // Restore kernel APIAKey before calling any PAC-signed Rust function.
        adrp    x21, KERNEL_PAC_STATE
        add     x21, x21, :lo12:KERNEL_PAC_STATE
        ldr     x22, [x21]
        cbz     x22, .Lel0_pac_done_\kind
        ldp     x22, x23, [x21, #8]
        msr     s3_0_c2_c1_0, x22
        msr     s3_0_c2_c1_1, x23
        isb
.Lel0_pac_done_\kind:
        mov     x29, xzr
        mov     x0, sp
        mov     x1, #\kind
        bl      el0_exception
        b       ret_to_user
    .endm
    .section .text.vectors, "ax", @progbits
    .balign 2048
    .globl vector_table
vector_table:
    ventry 0        // current EL, SP0: synchronous
    ventry 1        //                  IRQ
    ventry 2        //                  FIQ
    ventry 3        //                  SError
    ventry 4        // current EL, SPx: synchronous
    ventry 5        //                  IRQ
    ventry 6        //                  FIQ
    ventry 7        //                  SError
    ventry0 8       // lower EL, AArch64: synchronous
    ventry0 9       //                    IRQ
    ventry0 10      //                    FIQ
    ventry0 11      //                    SError
    ventry 12       // lower EL, AArch32: unsupported (64-bit-only ARMv8.4+ EL0)
    ventry 13
    ventry 14
    ventry 15

    .section .text.vector_handlers, "ax", @progbits
    // Back to EL0 through the frame at sp: signals and rescheduling first
    // (exit_to_user_mode returns with IRQs masked), then the registers, and
    // the user's SP into SP_EL0 last, since until then SP_EL0 is `current`.
    .globl ret_to_user
ret_to_user:
        bti     c
        mov     x0, sp
        bl      exit_to_user_mode
        // Install this task's EL0 APIAKey right before eret (eret synchronizes context).
        adrp    x21, KERNEL_PAC_STATE
        ldr     x21, [x21, :lo12:KERNEL_PAC_STATE]
        cbz     x21, .Lret_pac_done
        mrs     x20, tpidr_el1
        adrp    x21, ENTRY_CPU
        add     x21, x21, :lo12:ENTRY_CPU
        add     x21, x21, x20, lsl #7
        ldp     x22, x23, [x21, #8]
        msr     s3_0_c2_c1_0, x22
        msr     s3_0_c2_c1_1, x23
.Lret_pac_done:
        ldp     x22, x23, [sp, #16 * 16]
        msr     elr_el1, x22
        msr     spsr_el1, x23
        ldp     x30, x21, [sp, #16 * 15]
        msr     sp_el0, x21
        ldp     x0, x1,   [sp, #16 * 0]
        ldp     x2, x3,   [sp, #16 * 1]
        ldp     x4, x5,   [sp, #16 * 2]
        ldp     x6, x7,   [sp, #16 * 3]
        ldp     x8, x9,   [sp, #16 * 4]
        ldp     x10, x11, [sp, #16 * 5]
        ldp     x12, x13, [sp, #16 * 6]
        ldp     x14, x15, [sp, #16 * 7]
        ldp     x16, x17, [sp, #16 * 8]
        ldp     x18, x19, [sp, #16 * 9]
        ldp     x20, x21, [sp, #16 * 10]
        ldp     x22, x23, [sp, #16 * 11]
        ldp     x24, x25, [sp, #16 * 12]
        ldp     x26, x27, [sp, #16 * 13]
        ldp     x28, x29, [sp, #16 * 14]
        add     sp, sp, #320
        eret

    // start_user(frame): leave the kernel for the first time -- exec from a
    // kernel thread -- with the frame built at the top of this task's stack.
    .globl start_user
start_user:
        bti     c
        mov     sp, x0
        b       ret_to_user

    // A forked child's first return from cpu_switch_to lands here, its frame
    // at the top of its stack, a copy of its parent's with x0 = 0.
    .globl ret_from_fork_user
ret_from_fork_user:
        bti     c
        bl      schedule_tail
        b       ret_to_user
    vhandler 0
    vhandler 1
    vhandler 2
    vhandler 3
    vhandler 4
    vhandler 5
    vhandler 6
    vhandler 7
    el0_vhandler 8
    el0_vhandler 9
    el0_vhandler 10
    el0_vhandler 11
    vhandler 12
    vhandler 13
    vhandler 14
    vhandler 15
"#
);
