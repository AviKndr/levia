// SPDX-License-Identifier: Apache-2.0
//! PSCI: the firmware interface that powers the machine off, through the
//! conduit the device tree names. QEMU virt says `hvc` on both paths.

use sync::hooks::{AtomicBoolCell, AtomicU32Cell};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const PSCI_VERSION: u64 = 0x8400_0000;
pub const PSCI_CPU_SUSPEND_64: u64 = 0xc400_0001;
pub const PSCI_SYSTEM_OFF: u64 = 0x8400_0008;
pub const PSCI_SYSTEM_RESET: u64 = 0x8400_0009;
pub const PSCI_FEATURES: u64 = 0x8400_000a;
pub const PSCI_CPU_OFF: u64 = 0x8400_0002;
pub const PSCI_CPU_ON_64: u64 = 0xc400_0003;
pub const PSCI_AFFINITY_INFO_64: u64 = 0xc400_0004;

pub const PSCI_STATE_TYPE_POWERDOWN: u32 = 1u32 << 16;

pub const PSCI_SMC64_FLAG: u64 = 0x4000_0000;
pub const PSCI_STD_SERVICE_FLAG: u64 = 0x8400_0000;

pub const PSCI_RET_SUCCESS: i64 = 0;
pub const PSCI_RET_NOT_SUPPORTED: i64 = -1;
pub const PSCI_RET_INVALID_PARAMS: i64 = -2;
pub const PSCI_RET_DENIED: i64 = -3;
pub const PSCI_RET_ALREADY_ON: i64 = -4;
pub const PSCI_RET_ON_PENDING: i64 = -5;
pub const PSCI_RET_INTERNAL_FAILURE: i64 = -6;
pub const PSCI_RET_NOT_PRESENT: i64 = -7;
pub const PSCI_RET_DISABLED: i64 = -8;
pub const PSCI_RET_INVALID_ADDRESS: i64 = -9;

pub const PSCI_AFFINITY_ON: i64 = 0;
pub const PSCI_AFFINITY_OFF: i64 = 1;
pub const PSCI_AFFINITY_ON_PENDING: i64 = 2;

pub proof fn lemma_psci_fids()
    ensures
        PSCI_CPU_OFF != PSCI_SYSTEM_OFF,
        PSCI_SYSTEM_OFF != PSCI_SYSTEM_RESET,
        PSCI_CPU_ON_64 != PSCI_AFFINITY_INFO_64,
        PSCI_CPU_SUSPEND_64 != PSCI_CPU_ON_64,
        (PSCI_CPU_SUSPEND_64 & PSCI_SMC64_FLAG) != 0u64,
        (PSCI_CPU_ON_64 & PSCI_SMC64_FLAG) != 0u64,
        (PSCI_AFFINITY_INFO_64 & PSCI_SMC64_FLAG) != 0u64,
        (PSCI_CPU_OFF & PSCI_SMC64_FLAG) == 0u64,
        (PSCI_SYSTEM_OFF & PSCI_SMC64_FLAG) == 0u64,
{
    assert((PSCI_CPU_SUSPEND_64 & PSCI_SMC64_FLAG) != 0u64
        && (PSCI_CPU_ON_64 & PSCI_SMC64_FLAG) != 0u64
        && (PSCI_AFFINITY_INFO_64 & PSCI_SMC64_FLAG) != 0u64
        && (PSCI_CPU_OFF & PSCI_SMC64_FLAG) == 0u64
        && (PSCI_SYSTEM_OFF & PSCI_SMC64_FLAG) == 0u64) by (bit_vector);
}

pub open spec fn spec_valid_psci_fid(fid: u64) -> bool {
    fid == PSCI_VERSION
        || fid == PSCI_CPU_SUSPEND_64
        || fid == PSCI_SYSTEM_OFF
        || fid == PSCI_SYSTEM_RESET
        || fid == PSCI_FEATURES
        || fid == PSCI_CPU_OFF
        || fid == PSCI_CPU_ON_64
        || fid == PSCI_AFFINITY_INFO_64
}

pub open spec fn spec_valid_scmi_fid(fid: u64) -> bool {
    (fid & 0xbf00_0000u64) == 0x8200_0000u64 || (fid & 0xbf00_0000u64) == 0x8300_0000u64
}

pub open spec fn spec_valid_smc_fid(fid: u64) -> bool {
    spec_valid_psci_fid(fid) || spec_valid_scmi_fid(fid)
}

pub fn is_valid_psci_fid(fid: u64) -> (ok: bool)
    ensures
        ok <==> spec_valid_psci_fid(fid),
{
    fid == PSCI_VERSION
        || fid == PSCI_CPU_SUSPEND_64
        || fid == PSCI_SYSTEM_OFF
        || fid == PSCI_SYSTEM_RESET
        || fid == PSCI_FEATURES
        || fid == PSCI_CPU_OFF
        || fid == PSCI_CPU_ON_64
        || fid == PSCI_AFFINITY_INFO_64
}

/// Encode a PSCI `CPU_SUSPEND` `power_state` word (`[15:0]=state_id`, `[16]=powerdown`, `[25:24]=affinity_level`).
pub const fn encode_psci_power_state(state_id: u16, powerdown: bool, aff_level: u8) -> (ps: u32)
    requires
        aff_level <= 3u8,
    ensures
        (ps & 0xffffu32) == (state_id as u32),
        ((ps & PSCI_STATE_TYPE_POWERDOWN) != 0u32) == powerdown,
        ((ps >> 24u32) & 0x3u32) == (aff_level as u32),
{
    let pd = if powerdown { PSCI_STATE_TYPE_POWERDOWN } else { 0u32 };
    let al = (aff_level as u32) << 24u32;
    let ps = (state_id as u32) | pd | al;
    proof {
        assert(
            (ps & 0xffffu32) == (state_id as u32)
                && (((ps & PSCI_STATE_TYPE_POWERDOWN) != 0u32) == powerdown)
                && (((ps >> 24u32) & 0x3u32) == (aff_level as u32))
        ) by (bit_vector)
            requires
                aff_level <= 3u8,
                pd == (if powerdown { PSCI_STATE_TYPE_POWERDOWN } else { 0u32 }),
                al == ((aff_level as u32) << 24u32),
                ps == ((state_id as u32) | pd | al);
    }
    ps
}

pub fn is_psci_64bit_fid(fid: u64) -> (is64: bool)
    ensures
        is64 <==> ((fid & PSCI_SMC64_FLAG) != 0u64),
{
    (fid & PSCI_SMC64_FLAG) != 0
}

pub fn psci_error_to_errno(ret: i64) -> (err: i32)
    ensures
        ret == PSCI_RET_SUCCESS ==> err == 0i32,
        ret != PSCI_RET_SUCCESS ==> err < 0i32,
{
    match ret {
        0 => 0,
        -1 => -95,  // -EOPNOTSUPP
        -2 | -9 => -22, // -EINVAL
        -3 | -8 => -1,  // -EPERM
        -4 | -5 => -16, // -EBUSY
        -7 => -19,      // -ENODEV
        _ => -5,        // -EIO
    }
}

pub fn is_affinity_on(st: i64) -> (ok: bool)
    ensures ok <==> st == PSCI_AFFINITY_ON,
{
    st == PSCI_AFFINITY_ON
}

pub fn is_affinity_off(st: i64) -> (ok: bool)
    ensures ok <==> st == PSCI_AFFINITY_OFF,
{
    st == PSCI_AFFINITY_OFF
}

/// Whether calls go through `hvc` (QEMU virt says so on both paths) or `smc`.
exec static HVC: AtomicBoolCell = AtomicBoolCell::new(true);
exec static SUSPEND_SUPPORTED: AtomicBoolCell = AtomicBoolCell::new(false);
/// Platform retention/standby `arm,psci-suspend-param` from DT `/cpus/idle-states` (0 = use `WFI`).
exec static DT_IDLE_STANDBY_PARAM: AtomicU32Cell = AtomicU32Cell::new(0);

#[verifier::external_body]
fn psci_smc_hvc(hvc: bool, fid: u64, a1: u64, a2: u64, a3: u64) -> i64
    requires
        spec_valid_smc_fid(fid),
{
    let r: u64;
    // SAFETY: a PSCI call; the firmware preserves everything but x0-x3.
    unsafe {
        if hvc {
            core::arch::asm!("hvc #0", inout("x0") fid => r, inout("x1") a1 => _, inout("x2") a2 => _, inout("x3") a3 => _, options(nostack));
        } else {
            core::arch::asm!("smc #0", inout("x0") fid => r, inout("x1") a1 => _, inout("x2") a2 => _, inout("x3") a3 => _, options(nostack));
        }
    }
    r as i64
}

pub fn set_conduit(hvc: bool) {
    HVC.store(hvc);
}

/// Return true if PSCI calls use `hvc`, false if `smc`.
pub fn is_hvc() -> bool {
    HVC.load()
}

fn call(fid: u64, a1: u64, a2: u64, a3: u64) -> i64
    requires
        spec_valid_psci_fid(fid),
{
    psci_smc_hvc(HVC.load(), fid, a1, a2, a3)
}

/// CPU_ON: start `mpidr` at physical `entry` with `context` in x0.
pub fn cpu_on(mpidr: u64, entry: u64, context: u64) -> i64 {
    call(PSCI_CPU_ON_64, mpidr, entry, context)
}

/// CPU_OFF: never returns on success. Returns the error code if it does.
pub fn cpu_off() -> i64 {
    call(PSCI_CPU_OFF, 0, 0, 0)
}

/// AFFINITY_INFO: 0 on, 1 off, 2 on-pending.
pub fn affinity_info(mpidr: u64) -> i64 {
    call(PSCI_AFFINITY_INFO_64, mpidr, 0, 0)
}

/// PSCI_VERSION: returns `(major, minor)`.
#[verifier::truncate]
pub fn version() -> (u16, u16) {
    let raw = call(PSCI_VERSION, 0, 0, 0);
    if raw < 0 {
        return (0, 0);
    }
    let u = raw as u32;
    ((u >> 16) as u16, (u & 0xffff) as u16)
}

/// PSCI_FEATURES (PSCI 1.0+): returns `>= 0` if `fid` is supported, negative otherwise.
pub fn features(fid: u64) -> i64 {
    call(PSCI_FEATURES, fid, 0, 0)
}

/// Probe firmware PSCI version & `CPU_SUSPEND` standby capability at boot.
pub fn probe_suspend_support() -> bool {
    let (maj, _min) = version();
    let ok = maj >= 1 && features(PSCI_CPU_SUSPEND_64) >= 0;
    SUSPEND_SUPPORTED.store(ok);
    ok
}

pub fn has_standby_suspend() -> bool {
    SUSPEND_SUPPORTED.load_relaxed()
}

pub fn set_dt_idle_standby_param(param: u32) {
    // Only accept retention/standby states (powerdown bit 16 clear) so register/MMU state is preserved.
    let safe = if (param & PSCI_STATE_TYPE_POWERDOWN) == 0 { param } else { 0u32 };
    DT_IDLE_STANDBY_PARAM.store(safe);
}

pub fn dt_idle_standby_param() -> u32 {
    DT_IDLE_STANDBY_PARAM.load_relaxed()
}

/// True only when firmware supports `PSCI_CPU_SUSPEND` AND DT `/cpus/idle-states`
/// explicitly advertises a retention `arm,psci-suspend-param` (matching Linux `cpuidle-psci`).
pub fn has_dt_standby_idle() -> bool {
    has_standby_suspend() && dt_idle_standby_param() != 0
}

/// `PSCI_CPU_SUSPEND` (retention/standby state, `powerdown` bit masked off): preserves CPU
/// register/MMU context and returns directly to the caller on interrupt wakeup.
pub fn cpu_suspend_standby(power_state: u32) -> i64 {
    let ps = (power_state & !PSCI_STATE_TYPE_POWERDOWN) as u64;
    call(PSCI_CPU_SUSPEND_64, ps, 0, 0)
}

/// ARM `arm,scmi-smc` doorbell conduit (SMCCC SiP/OEM Fast Call `0x8200_0000..0x83ff_ffff`).
pub fn scmi_smc_doorbell(fid: u64, param: u64) -> i64 {
    if (fid & 0xbf00_0000u64) == 0x8200_0000u64 || (fid & 0xbf00_0000u64) == 0x8300_0000u64 {
        psci_smc_hvc(false, fid, param, 0, 0)
    } else {
        PSCI_RET_NOT_SUPPORTED
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn system_off(hvc: bool) -> ! {
    let _ = psci_smc_hvc(hvc, PSCI_SYSTEM_OFF, 0, 0, 0);
    loop {
        crate::sysreg::wfi();
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn system_reset() -> ! {
    let _ = psci_smc_hvc(HVC.load(), PSCI_SYSTEM_RESET, 0, 0, 0);
    loop {
        crate::sysreg::wfi();
    }
}

} // verus!
