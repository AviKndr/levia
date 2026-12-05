// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The PL031 real-time clock QEMU virt provides (`arm,pl031`): seconds since
//! the epoch, read once at boot and advanced by the monotonic clock after.
//! Compare drivers/rtc/rtc-pl031.c and the timekeeping core's wall clock.
//! Filesystems need it: ext4 stamps a freed inode's i_dtime with it, and a
//! dtime smaller than the inode count reads as an orphan-list link.
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const RTCDR: u64 = 0x00;
pub const RTCMR: u64 = 0x04;
pub const RTCLR: u64 = 0x08;
pub const RTCCR: u64 = 0x0c;
pub const RTCIMSC: u64 = 0x10;
pub const RTCMIS: u64 = 0x18;
pub const RTCICR: u64 = 0x1c;
pub const PL031_NS_PER_SEC: u64 = 1_000_000_000;

pub const RTC_CTL_READ: u32 = 0;
pub const RTC_CTL_ALM_SET: u32 = 1;
pub const RTC_CTL_AIE_ON: u32 = 2;
pub const RTC_CTL_AIE_OFF: u32 = 3;
pub const RTC_CTL_UIE_ON: u32 = 4;
pub const RTC_CTL_UIE_OFF: u32 = 5;

pub fn pl031_reg_offset_ok(off: u64) -> (ok: bool)
    ensures
        ok ==> (off == RTCDR && off % 4u64 == 0u64),
{
    off == RTCDR
}

pub fn pl031_elapsed_seconds(boot_epoch: u64, boot_ns: u64, now_ns: u64) -> (secs: u64)
    ensures
        secs >= boot_epoch,
        now_ns <= boot_ns ==> secs == boot_epoch,
        now_ns >= boot_ns
            && (boot_epoch as int) + (((now_ns - boot_ns) as int) / (PL031_NS_PER_SEC as int)) <= (u64::MAX as int)
            ==> (secs as int) == (boot_epoch as int) + (((now_ns - boot_ns) as int) / (PL031_NS_PER_SEC as int)),
{
    let delta_ns = now_ns.saturating_sub(boot_ns);
    let delta_s = delta_ns / PL031_NS_PER_SEC;
    boot_epoch.saturating_add(delta_s)
}

pub fn pl031_is_present(boot_epoch: u64) -> (ok: bool)
    ensures
        ok <==> boot_epoch != 0u64,
{
    boot_epoch != 0
}

pub fn pl031_seconds_u32(secs: u64) -> (s32: u32)
    ensures
        secs <= u32::MAX as u64 ==> s32 as u64 == secs,
{
    secs as u32
}

exec static PRESENT: AtomicBoolCell = AtomicBoolCell::new(false);
exec static BASE_VA: AtomicU64Cell = AtomicU64Cell::new(0);
exec static BOOT_EPOCH: AtomicU64Cell = AtomicU64Cell::new(0);
exec static BOOT_NS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static ALM_EPOCH: AtomicU64Cell = AtomicU64Cell::new(0);
exec static ALM_ON: AtomicBoolCell = AtomicBoolCell::new(false);
exec static ALM_FIRED_COUNT: AtomicU64Cell = AtomicU64Cell::new(0);
exec static UIE_ON: AtomicBoolCell = AtomicBoolCell::new(false);

pub fn init(base: u64) -> u64 {
    let secs = crate::sysreg::mmio_read(base.wrapping_add(RTCDR)) as u64;
    BASE_VA.store(base);
    BOOT_NS.store(crate::clock::now_ns());
    BOOT_EPOCH.store(secs);
    PRESENT.store(true);
    secs
}

/// `ktime_get_real_seconds()`.
pub fn real_seconds() -> u64 {
    let epoch = BOOT_EPOCH.load();
    let boot_ns = BOOT_NS.load();
    pl031_elapsed_seconds(
        epoch,
        boot_ns,
        crate::clock::now_ns(),
    )
}

#[verifier::truncate]
pub fn set_time_seconds(sec: u64) {
    BOOT_NS.store(crate::clock::now_ns());
    BOOT_EPOCH.store(sec);
    let base = BASE_VA.load();
    if base != 0 {
        crate::sysreg::mmio_write(base.wrapping_add(RTCLR), sec as u32);
    }
}

#[verifier::truncate]
pub fn alarm_ctl(op: u32, val: u64) -> (u64, bool, bool) {
    match op {
        RTC_CTL_ALM_SET => {
            ALM_EPOCH.store(val);
            let base = BASE_VA.load();
            if base != 0 {
                crate::sysreg::mmio_write(base.wrapping_add(RTCMR), val as u32);
            }
        }
        RTC_CTL_AIE_ON => {
            ALM_ON.store(true);
            let base = BASE_VA.load();
            if base != 0 {
                crate::sysreg::mmio_write(base.wrapping_add(RTCIMSC), 1);
            }
        }
        RTC_CTL_AIE_OFF => {
            ALM_ON.store(false);
            let base = BASE_VA.load();
            if base != 0 {
                crate::sysreg::mmio_write(base.wrapping_add(RTCIMSC), 0);
            }
        }
        RTC_CTL_UIE_ON => UIE_ON.store(true),
        RTC_CTL_UIE_OFF => UIE_ON.store(false),
        _ => {}
    }
    (ALM_EPOCH.load(), ALM_ON.load(), UIE_ON.load())
}

pub fn present() -> bool {
    PRESENT.load() || pl031_is_present(BOOT_EPOCH.load())
}

pub fn hw_seconds() -> u64 {
    let base = BASE_VA.load();
    if base != 0 {
        crate::sysreg::mmio_read(base.wrapping_add(RTCDR)) as u64
    } else {
        real_seconds()
    }
}

pub fn alarm_epoch() -> Option<u64> {
    if ALM_ON.load() {
        Some(ALM_EPOCH.load())
    } else {
        None
    }
}

pub fn alarm_irq_count() -> u64 {
    ALM_FIRED_COUNT.load()
}

pub fn handle_alarm_irq() -> bool {
    let base = BASE_VA.load();
    if base == 0 {
        return false;
    }
    let mis = crate::sysreg::mmio_read(base.wrapping_add(RTCMIS));
    if (mis & 1) != 0 {
        crate::sysreg::mmio_write(base.wrapping_add(RTCICR), 1);
        crate::sysreg::mmio_write(base.wrapping_add(RTCIMSC), 0);
        ALM_ON.store(false);
        let _ = ALM_FIRED_COUNT.fetch_add(1);
        true
    } else {
        false
    }
}

pub fn real_seconds_u32() -> u32 {
    pl031_seconds_u32(real_seconds())
}

} // verus!
