// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure-Rust arm64 userspace vDSO (`linux-vdso.so.1`).
//!
//! Exports `LINUX_2.6.39`-versioned symbols:
//! - `__kernel_rt_sigreturn`
//! - `__kernel_clock_gettime`
//! - `__kernel_gettimeofday`
//! - `__kernel_clock_getres`
//! - `__kernel_getrandom`
//!
//! Reads the 4 `[vvar]` pages mapped immediately below `[vdso]` (`vdso_u_data =
//! _text - 4 * PAGE_SIZE`), including timens redirection when
//! `clock_mode == VDSO_CLOCKMODE_TIMENS`.
#![cfg_attr(not(test), no_std)]
#![allow(clippy::missing_safety_doc)]

#[cfg(not(verus_keep_ghost))]
use core::hint::spin_loop;
#[cfg(not(verus_keep_ghost))]
use core::sync::atomic::{AtomicU32, Ordering};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const PAGE_SIZE: usize = 4096;
pub const CLOCK_SIZE: usize = 224;
pub const CS_HRES_COARSE: usize = 0;
pub const CS_RAW: usize = 1;

pub const OFF_SEQ: usize = 0;
pub const OFF_MODE: usize = 4;
pub const OFF_CYCLE_LAST: usize = 8;
pub const OFF_MASK: usize = 16;
pub const OFF_MULT: usize = 24;
pub const OFF_SHIFT: usize = 28;
pub const OFF_BASETIME: usize = 32;
pub const OFF_TZ: usize = 2240;
pub const OFF_HRTIMER_RES: usize = 2248;

pub const VDSO_CLOCKMODE_NONE: u32 = 0;
pub const VDSO_CLOCKMODE_ARCHTIMER: u32 = 1;
/// ARMv8.6 `FEAT_ECV` self-synchronized virtual counter (`CNTVCTSS_EL0`, zero `ISB`).
pub const VDSO_CLOCKMODE_ARCHTIMER_ECV: u32 = 2;
pub const VDSO_CLOCKMODE_TIMENS: u32 = i32::MAX as u32;

pub const CLOCK_REALTIME: i32 = 0;
pub const CLOCK_MONOTONIC: i32 = 1;
pub const CLOCK_MONOTONIC_RAW: i32 = 4;
pub const CLOCK_REALTIME_COARSE: i32 = 5;
pub const CLOCK_MONOTONIC_COARSE: i32 = 6;
pub const CLOCK_BOOTTIME: i32 = 7;
pub const CLOCK_TAI: i32 = 11;

pub const NSEC_PER_SEC: u64 = 1_000_000_000;
pub const LOW_RES_NSEC: u64 = 4_000_000; // 1_000_000_000 / HZ (HZ = 250)

#[repr(C)]
pub struct Timespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

#[repr(C)]
pub struct Timeval {
    pub tv_sec: i64,
    pub tv_usec: i64,
}

#[repr(C)]
pub struct Timezone {
    pub tz_minuteswest: i32,
    pub tz_dsttime: i32,
}

pub open spec fn spec_calc_ns(
    cycles: u64,
    cycle_last: u64,
    mask: u64,
    mult: u32,
    shift: u32,
    base_nsec: u64,
) -> u64 {
    let delta: u64 = cycles.wrapping_sub(cycle_last) & mask;
    ((((delta as u128).wrapping_mul(mult as u128)).wrapping_add(base_nsec as u128)) >> (shift as u128)) as u64
}

#[inline(always)]
pub fn calc_ns(cycles: u64, cycle_last: u64, mask: u64, mult: u32, shift: u32, base_nsec: u64) -> (ns: u64)
    requires
        shift < 64u32,
    ensures
        ns == spec_calc_ns(cycles, cycle_last, mask, mult, shift, base_nsec),
{
    let delta = cycles.wrapping_sub(cycle_last) & mask;
    if let Some(prod) = delta.checked_mul(mult as u64) {
        if let Some(sum) = prod.checked_add(base_nsec) {
            let res = sum >> (shift as u64);
            proof {
                assert((delta as u128) * (mult as u128) == (prod as u128));
                assert(((delta as u128).wrapping_mul(mult as u128).wrapping_add(base_nsec as u128)) == (sum as u128));
                let sh64 = shift as u64;
                let sh128 = shift as u128;
                assert(((sum as u128) >> sh128) as u64 == (sum >> sh64)) by (bit_vector)
                    requires
                        sh64 < 64u64,
                        sh128 == sh64 as u128;
            }
            return res;
        }
    }
    (((delta as u128).wrapping_mul(mult as u128).wrapping_add(base_nsec as u128)) >> (shift as u128)) as u64
}

/// ARMv8.6 `FEAT_ECV` & vDSO monotonicity theorem:
/// 1) `VDSO_CLOCKMODE_ARCHTIMER_ECV` is distinct from `NONE`, `ARCHTIMER`, and `TIMENS`.
/// 2) Within the non-wrapping counter window, `spec_calc_ns` is monotonically non-decreasing in `cycles`.
pub proof fn theorem_vdso_calc_ns_monotone_and_ecv(
    c1: u64,
    c2: u64,
    cycle_last: u64,
    mult: u32,
    shift: u32,
    base_nsec: u64,
)
    requires
        cycle_last <= c1,
        c1 <= c2,
        shift < 64u32,
        ((c2 - cycle_last) as int) * (mult as int) + (base_nsec as int) <= (u64::MAX as int),
    ensures
        VDSO_CLOCKMODE_ARCHTIMER_ECV != VDSO_CLOCKMODE_NONE,
        VDSO_CLOCKMODE_ARCHTIMER_ECV != VDSO_CLOCKMODE_ARCHTIMER,
        VDSO_CLOCKMODE_ARCHTIMER_ECV != VDSO_CLOCKMODE_TIMENS,
        spec_calc_ns(c1, cycle_last, u64::MAX, mult, shift, base_nsec)
            <= spec_calc_ns(c2, cycle_last, u64::MAX, mult, shift, base_nsec),
{
    let d1: u64 = (c1 - cycle_last) as u64;
    let d2: u64 = (c2 - cycle_last) as u64;
    assert(c1.wrapping_sub(cycle_last) == d1);
    assert(c2.wrapping_sub(cycle_last) == d2);
    assert((d1 & u64::MAX) == d1 && (d2 & u64::MAX) == d2) by (bit_vector);
    let p1: int = (d1 as int) * (mult as int);
    let p2: int = (d2 as int) * (mult as int);
    assert(0 <= p1 && p1 <= p2 && p2 + (base_nsec as int) <= (u64::MAX as int)) by (nonlinear_arith)
        requires
            d1 <= d2,
            p1 == (d1 as int) * (mult as int),
            p2 == (d2 as int) * (mult as int),
            (d2 as int) * (mult as int) + (base_nsec as int) <= (u64::MAX as int);
    let s1: u128 = ((d1 as u128).wrapping_mul(mult as u128)).wrapping_add(base_nsec as u128);
    let s2: u128 = ((d2 as u128).wrapping_mul(mult as u128)).wrapping_add(base_nsec as u128);
    assert(s1 as int == p1 + (base_nsec as int));
    assert(s2 as int == p2 + (base_nsec as int));
    assert(s1 <= s2 && s2 <= (u64::MAX as u128));
    let sh128: u128 = shift as u128;
    assert(((s1 >> sh128) as u64) <= ((s2 >> sh128) as u64)) by (bit_vector)
        requires
            s1 <= s2,
            s2 <= 0xffff_ffff_ffff_ffffu128,
            sh128 < 64u128;
}

#[inline(always)]
pub fn normalize_timespec(sec: i64, ns: u64) -> (res: (i64, i64))
    ensures
        0 <= res.1 && res.1 < (NSEC_PER_SEC as i64),
        i64::MIN <= (sec as int) + ((ns as int) / (NSEC_PER_SEC as int))
            && (sec as int) + ((ns as int) / (NSEC_PER_SEC as int)) <= i64::MAX
            ==> (res.0 as int) * (NSEC_PER_SEC as int) + (res.1 as int)
                == (sec as int) * (NSEC_PER_SEC as int) + (ns as int),
{
    if ns < NSEC_PER_SEC {
        return (sec, ns as i64);
    }
    if ns < 2 * NSEC_PER_SEC {
        return (sec.wrapping_add(1), (ns - NSEC_PER_SEC) as i64);
    }
    let extra = (ns / NSEC_PER_SEC) as i64;
    let rem = (ns % NSEC_PER_SEC) as i64;
    (sec.wrapping_add(extra), rem)
}

#[inline(always)]
pub fn add_timens_offset(sec: i64, ns: u64, off_sec: i64, off_nsec: i64) -> (res: (i64, i64))
    ensures
        0 <= res.1 && res.1 < (NSEC_PER_SEC as i64),
        ({
            let n = NSEC_PER_SEC as int;
            let tot = (sec as int) * n + (ns as int) + (off_sec as int) * n + (off_nsec as int);
            let q = tot / n;
            i64::MIN <= q && q <= i64::MAX
                ==> (res.0 as int) * n + (res.1 as int) == tot
        }),
{
    let n: i128 = NSEC_PER_SEC as i128;
    let total_ns: i128 = (ns as i128) + (off_nsec as i128);
    let (extra_128, rem_128) = if total_ns >= 0 {
        let q: i128 = total_ns / n;
        let r: i128 = total_ns % n;
        (q, r)
    } else {
        let neg: i128 = -total_ns;
        let q: i128 = neg / n;
        let r: i128 = neg % n;
        if r == 0 {
            (-q, 0)
        } else {
            (-q - 1, n - r)
        }
    };
    proof {
        assert(0 <= rem_128 && rem_128 < n);
        assert((extra_128 as int) * (n as int) + (rem_128 as int) == (total_ns as int));
        let sum_sec: int = (sec as int) + (off_sec as int) + (extra_128 as int);
        let tot_int: int = (sec as int) * (n as int) + (ns as int) + (off_sec as int) * (n as int) + (off_nsec as int);
        assert(sum_sec * (n as int) + (rem_128 as int) == tot_int) by (nonlinear_arith)
            requires
                sum_sec == (sec as int) + (off_sec as int) + (extra_128 as int),
                (extra_128 as int) * (n as int) + (rem_128 as int) == (ns as int) + (off_nsec as int),
                tot_int == (sec as int) * (n as int) + (ns as int) + (off_sec as int) * (n as int) + (off_nsec as int);
        let q_int = tot_int / (n as int);
        assert(sum_sec == q_int) by (nonlinear_arith)
            requires
                sum_sec * (n as int) + (rem_128 as int) == tot_int,
                0 <= (rem_128 as int) && (rem_128 as int) < (n as int),
                q_int == tot_int / (n as int);
    }
    let sum_i128: i128 = (sec as i128) + (off_sec as i128) + extra_128;
    #[verifier::truncate]
    let out_sec = sum_i128 as i64;
    (out_sec, rem_128 as i64)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClockKind {
    HresCoarse,
    HresRaw,
    Coarse,
    Unsupported,
}

#[inline(always)]
pub const fn classify_clock(clock: i32) -> (kind: ClockKind)
    ensures
        (clock == CLOCK_REALTIME || clock == CLOCK_MONOTONIC || clock == CLOCK_BOOTTIME || clock == CLOCK_TAI)
            ==> kind == ClockKind::HresCoarse,
        clock == CLOCK_MONOTONIC_RAW ==> kind == ClockKind::HresRaw,
        (clock == CLOCK_REALTIME_COARSE || clock == CLOCK_MONOTONIC_COARSE) ==> kind == ClockKind::Coarse,
        (clock != CLOCK_REALTIME && clock != CLOCK_MONOTONIC && clock != CLOCK_BOOTTIME
            && clock != CLOCK_TAI && clock != CLOCK_MONOTONIC_RAW
            && clock != CLOCK_REALTIME_COARSE && clock != CLOCK_MONOTONIC_COARSE)
            ==> kind == ClockKind::Unsupported,
{
    if clock == CLOCK_REALTIME || clock == CLOCK_MONOTONIC || clock == CLOCK_BOOTTIME || clock == CLOCK_TAI {
        ClockKind::HresCoarse
    } else if clock == CLOCK_MONOTONIC_RAW {
        ClockKind::HresRaw
    } else if clock == CLOCK_REALTIME_COARSE || clock == CLOCK_MONOTONIC_COARSE {
        ClockKind::Coarse
    } else {
        ClockKind::Unsupported
    }
}

#[inline(always)]
pub const fn clock_getres_ns(clock: i32, hrtimer_res: u32) -> (res: Option<i64>)
    ensures
        (clock == CLOCK_REALTIME || clock == CLOCK_MONOTONIC || clock == CLOCK_MONOTONIC_RAW
            || clock == CLOCK_BOOTTIME || clock == CLOCK_TAI)
            ==> res == Some(hrtimer_res as i64),
        (clock == CLOCK_REALTIME_COARSE || clock == CLOCK_MONOTONIC_COARSE)
            ==> res == Some(LOW_RES_NSEC as i64),
        (clock != CLOCK_REALTIME && clock != CLOCK_MONOTONIC && clock != CLOCK_MONOTONIC_RAW
            && clock != CLOCK_BOOTTIME && clock != CLOCK_TAI
            && clock != CLOCK_REALTIME_COARSE && clock != CLOCK_MONOTONIC_COARSE)
            ==> res.is_none(),
{
    match classify_clock(clock) {
        ClockKind::HresCoarse | ClockKind::HresRaw => Some(hrtimer_res as i64),
        ClockKind::Coarse => Some(LOW_RES_NSEC as i64),
        ClockKind::Unsupported => None,
    }
}

#[inline(always)]
pub const fn is_getrandom_probe(buf_is_null: bool, len: usize, flags: u32, opaque_len: usize) -> (probe: bool)
    ensures
        probe <==> (opaque_len == usize::MAX && buf_is_null && len == 0usize && flags == 0u32),
{
    opaque_len == usize::MAX && buf_is_null && len == 0 && flags == 0
}

#[inline(always)]
pub const fn seqlock_is_even(seq: u32) -> (even: bool)
    ensures
        even <==> ((seq & 1u32) == 0u32),
{
    (seq & 1) == 0
}

#[inline(always)]
pub const fn seqlock_is_timens(mode: u32) -> (is_timens: bool)
    ensures
        is_timens <==> (mode == VDSO_CLOCKMODE_TIMENS),
{
    mode == VDSO_CLOCKMODE_TIMENS
}

#[inline(always)]
pub const fn is_archtimer_mode(mode: u32) -> (ok: bool)
    ensures
        ok <==> (mode == VDSO_CLOCKMODE_ARCHTIMER || mode == VDSO_CLOCKMODE_ARCHTIMER_ECV),
{
    mode == VDSO_CLOCKMODE_ARCHTIMER || mode == VDSO_CLOCKMODE_ARCHTIMER_ECV
}

#[inline(always)]
pub const fn seqlock_needs_retry(cur_seq: u32, start_seq: u32) -> (retry: bool)
    ensures
        retry <==> cur_seq != start_seq,
{
    cur_seq != start_seq
}

#[inline(always)]
pub const fn timespec_to_timeval(tv_sec: i64, tv_nsec: i64) -> (tv: (i64, i64))
    ensures
        tv.0 == tv_sec,
        tv_nsec >= 0 ==> tv.1 == tv_nsec / 1000i64,
        (0 <= tv_nsec && tv_nsec < (NSEC_PER_SEC as i64)) ==> (0 <= tv.1 && tv.1 < 1_000_000i64),
{
    (tv_sec, tv_nsec / 1000)
}

#[inline(always)]
pub const fn hres_timens_offset(clock: i32) -> (off: usize)
    ensures
        clock == CLOCK_MONOTONIC_RAW ==> off == CS_RAW * CLOCK_SIZE,
        clock != CLOCK_MONOTONIC_RAW ==> off == CS_HRES_COARSE * CLOCK_SIZE,
        off + CLOCK_SIZE <= PAGE_SIZE,
{
    if clock == CLOCK_MONOTONIC_RAW {
        CS_RAW * CLOCK_SIZE
    } else {
        CS_HRES_COARSE * CLOCK_SIZE
    }
}

#[inline(always)]
pub const fn basetime_off(clock: i32) -> (res: Option<usize>)
    ensures
        (0 <= clock && clock <= CLOCK_TAI) <==> res.is_some(),
        res.is_some() ==> (
            res.unwrap() == OFF_BASETIME + 16 * (clock as usize)
            && res.unwrap() + 16 <= CLOCK_SIZE
        ),
{
    if clock >= 0 && clock <= CLOCK_TAI {
        Some(OFF_BASETIME + 16 * (clock as usize))
    } else {
        None
    }
}

#[inline(always)]
pub const fn timens_page_off(is_timens: bool) -> (off: usize)
    ensures
        is_timens ==> off == PAGE_SIZE,
        !is_timens ==> off == 0usize,
{
    if is_timens {
        PAGE_SIZE
    } else {
        0
    }
}

#[derive(Clone, Copy)]
pub struct HresSample {
    pub mode: u32,
    pub cycles: u64,
    pub cycle_last: u64,
    pub mask: u64,
    pub mult: u32,
    pub shift: u32,
    pub base_sec: i64,
    pub base_nsec: u64,
}

#[inline(always)]
pub fn eval_hres_sample(s: &HresSample) -> (res: Option<(i64, u64)>)
    ensures
        ((s.mode == VDSO_CLOCKMODE_ARCHTIMER || s.mode == VDSO_CLOCKMODE_ARCHTIMER_ECV) && s.shift < 64u32) <==> res.is_some(),
        res.is_some() ==> res.unwrap() == (
            s.base_sec,
            spec_calc_ns(s.cycles, s.cycle_last, s.mask, s.mult, s.shift, s.base_nsec),
        ),
{
    if !is_archtimer_mode(s.mode) || s.shift >= 64 {
        return None;
    }
    let ns = calc_ns(s.cycles, s.cycle_last, s.mask, s.mult, s.shift, s.base_nsec);
    Some((s.base_sec, ns))
}

#[inline(always)]
pub fn finalize_hres(sec: i64, ns: u64, timens_off: Option<(i64, i64)>) -> (ts: Timespec)
    ensures
        0 <= ts.tv_nsec && ts.tv_nsec < (NSEC_PER_SEC as i64),
{
    let (tv_sec, tv_nsec) = match timens_off {
        Some((off_sec, off_nsec)) => add_timens_offset(sec, ns, off_sec, off_nsec),
        None => normalize_timespec(sec, ns),
    };
    Timespec { tv_sec, tv_nsec }
}

#[inline(always)]
pub fn finalize_coarse(sec: i64, ns: i64, timens_off: Option<(i64, i64)>) -> (ts: Timespec)
    ensures
        timens_off.is_some() ==> (0 <= ts.tv_nsec && ts.tv_nsec < (NSEC_PER_SEC as i64)),
{
    match timens_off {
        Some((off_sec, off_nsec)) => {
            #[verifier::truncate]
            let ns_u64 = ns as u64;
            let (tv_sec, tv_nsec) = add_timens_offset(sec, ns_u64, off_sec, off_nsec);
            Timespec { tv_sec, tv_nsec }
        }
        None => Timespec { tv_sec: sec, tv_nsec: ns },
    }
}

#[inline(always)]
pub const fn vdso_clock_dispatch(clock: i32) -> (plan: Option<(ClockKind, usize, usize)>)
    ensures
        plan.is_some() ==> ({
            let (kind, vc_off, bt_off) = plan.unwrap();
            kind != ClockKind::Unsupported
                && vc_off + CLOCK_SIZE <= PAGE_SIZE
                && bt_off + 16usize <= CLOCK_SIZE
        }),
{
    let kind = classify_clock(clock);
    let bt_off = match basetime_off(clock) {
        Some(o) => o,
        None => return None,
    };
    match kind {
        ClockKind::HresCoarse => Some((ClockKind::HresCoarse, CS_HRES_COARSE * CLOCK_SIZE, bt_off)),
        ClockKind::HresRaw => Some((ClockKind::HresRaw, CS_RAW * CLOCK_SIZE, bt_off)),
        ClockKind::Coarse => Some((ClockKind::Coarse, CS_HRES_COARSE * CLOCK_SIZE, bt_off)),
        ClockKind::Unsupported => None,
    }
}

#[inline(always)]
pub const fn vdso_timens_hres_plan(clock: i32) -> (plan: Option<(usize, usize, usize)>)
    ensures
        plan.is_some() ==> ({
            let (page_off, vc_off, bt_off) = plan.unwrap();
            page_off == PAGE_SIZE
                && vc_off + CLOCK_SIZE <= PAGE_SIZE
                && bt_off + 16usize <= CLOCK_SIZE
        }),
{
    let bt_off = match basetime_off(clock) {
        Some(o) => o,
        None => return None,
    };
    Some((timens_page_off(true), hres_timens_offset(clock), bt_off))
}

#[inline(always)]
pub const fn vdso_timens_coarse_plan(clock: i32) -> (plan: Option<(usize, usize, usize)>)
    ensures
        plan.is_some() ==> ({
            let (page_off, vc_off, bt_off) = plan.unwrap();
            page_off == PAGE_SIZE
                && vc_off + CLOCK_SIZE <= PAGE_SIZE
                && bt_off + 16usize <= CLOCK_SIZE
        }),
{
    let bt_off = match basetime_off(clock) {
        Some(o) => o,
        None => return None,
    };
    Some((timens_page_off(true), hres_timens_offset(CLOCK_REALTIME), bt_off))
}

#[inline(always)]
pub const fn vdso_gettimeofday_tv(ts: Timespec) -> (tv: Timeval)
    requires
        0 <= ts.tv_nsec && ts.tv_nsec < (NSEC_PER_SEC as i64),
    ensures
        tv.tv_sec == ts.tv_sec,
        0 <= tv.tv_usec && tv.tv_usec < 1_000_000i64,
{
    let (tv_sec, tv_usec) = timespec_to_timeval(ts.tv_sec, ts.tv_nsec);
    Timeval { tv_sec, tv_usec }
}

#[inline(always)]
pub const fn vdso_getres_timespec(clock: i32, hrtimer_res: u32) -> (res: Option<Timespec>)
    ensures
        (clock == CLOCK_REALTIME || clock == CLOCK_MONOTONIC || clock == CLOCK_MONOTONIC_RAW
            || clock == CLOCK_BOOTTIME || clock == CLOCK_TAI)
            ==> (res.is_some() && res.unwrap().tv_sec == 0i64 && res.unwrap().tv_nsec == hrtimer_res as i64),
        (clock == CLOCK_REALTIME_COARSE || clock == CLOCK_MONOTONIC_COARSE)
            ==> (res.is_some() && res.unwrap().tv_sec == 0i64 && res.unwrap().tv_nsec == LOW_RES_NSEC as i64),
        (clock != CLOCK_REALTIME && clock != CLOCK_MONOTONIC && clock != CLOCK_MONOTONIC_RAW
            && clock != CLOCK_BOOTTIME && clock != CLOCK_TAI
            && clock != CLOCK_REALTIME_COARSE && clock != CLOCK_MONOTONIC_COARSE)
            ==> res.is_none(),
{
    match clock_getres_ns(clock, hrtimer_res) {
        Some(ns) => Some(Timespec { tv_sec: 0, tv_nsec: ns }),
        None => None,
    }
}

#[inline(always)]
pub const fn vdso_getrandom_check(
    buf_is_null: bool,
    len: usize,
    flags: u32,
    opaque_len: usize,
) -> (ret: Option<isize>)
    ensures
        ret.is_some() <==> (opaque_len == usize::MAX && buf_is_null && len == 0usize && flags == 0u32),
        ret.is_some() ==> ret.unwrap() == -38isize,
{
    if is_getrandom_probe(buf_is_null, len, flags, opaque_len) {
        Some(-38)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
#[inline(always)]
unsafe fn read_u32(ptr: *const u8, off: usize) -> u32 {
    core::ptr::read_volatile(ptr.add(off) as *const u32)
}

#[cfg(all(not(test), not(verus_keep_ghost)))]
#[inline(always)]
unsafe fn read_i32(ptr: *const u8, off: usize) -> i32 {
    core::ptr::read_volatile(ptr.add(off) as *const i32)
}

#[cfg(all(not(test), not(verus_keep_ghost)))]
#[inline(always)]
unsafe fn read_u64(ptr: *const u8, off: usize) -> u64 {
    core::ptr::read_volatile(ptr.add(off) as *const u64)
}

#[cfg(all(not(test), not(verus_keep_ghost)))]
#[inline(always)]
unsafe fn read_i64(ptr: *const u8, off: usize) -> i64 {
    core::ptr::read_volatile(ptr.add(off) as *const i64)
}

#[cfg(not(verus_keep_ghost))]
#[inline(always)]
unsafe fn seqlock_begin_or_timens(vc: *const u8) -> (bool, u32) {
    loop {
        let seq = (*(vc.add(OFF_SEQ) as *const AtomicU32)).load(Ordering::Acquire);
        if seqlock_is_even(seq) {
            return (false, seq);
        }
        if seqlock_is_timens(read_u32(vc, OFF_MODE)) {
            return (true, seq);
        }
        spin_loop();
    }
}

#[cfg(all(not(test), not(verus_keep_ghost)))]
mod target {
    use super::*;

    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo) -> ! {
        loop {}
    }

    core::arch::global_asm!(
        r#"
        .pushsection .note.Linux, "a", @note
        .balign 4
        .long 6
        .long 4
        .long 0
        .asciz "Linux"
        .balign 4
        .long 0x00070203
        .balign 4
        .popsection

        .section .text.sigreturn, "ax", @progbits
        .balign 8
        nop
        .globl __kernel_rt_sigreturn
        .type __kernel_rt_sigreturn, @function
        __kernel_rt_sigreturn:
        mov     x8, #139
        svc     #0
        .size __kernel_rt_sigreturn, . - __kernel_rt_sigreturn
        "#
    );

    #[inline(always)]
    unsafe fn vdso_time_data() -> *const u8 {
        let ptr: *const u8;
        core::arch::asm!(
            "adrp {0}, vdso_u_time_data",
            "add  {0}, {0}, :lo12:vdso_u_time_data",
            out(reg) ptr,
            options(pure, nomem, nostack),
        );
        ptr
    }

    #[inline(always)]
    unsafe fn read_cntvct(ecv: bool) -> u64 {
        let cnt: u64;
        if ecv {
            core::arch::asm!(
                "mrs {0}, s3_3_c14_c0_6",
                out(reg) cnt,
                options(nomem, nostack),
            );
        } else {
            core::arch::asm!(
                "isb",
                "mrs {0}, cntvct_el0",
                out(reg) cnt,
                options(nomem, nostack),
            );
        }
        cnt
    }

    #[inline(always)]
    unsafe fn seqlock_retry(vc: *const u8, seq: u32, dep: u64) -> bool {
        let cur: u32;
        core::arch::asm!(
            "eor {tmp}, {dep}, {dep}",
            "ldr {cur:w}, [{vc}, {tmp}]",
            vc = in(reg) vc,
            dep = in(reg) dep,
            tmp = out(reg) _,
            cur = out(reg) cur,
            options(nostack, readonly),
        );
        seqlock_needs_retry(cur, seq)
    }

    #[inline(always)]
    unsafe fn read_hres_pair(vc: *const u8, bt_off: usize) -> Option<(i64, u64, u64)> {
        let bt = vc.add(bt_off);
        let mode = read_u32(vc, OFF_MODE);
        let cycles = read_cntvct(mode == VDSO_CLOCKMODE_ARCHTIMER_ECV);
        let sample = HresSample {
            mode,
            cycles,
            cycle_last: read_u64(vc, OFF_CYCLE_LAST),
            mask: read_u64(vc, OFF_MASK),
            mult: read_u32(vc, OFF_MULT),
            shift: read_u32(vc, OFF_SHIFT),
            base_sec: read_i64(bt, 0),
            base_nsec: read_u64(bt, 8),
        };
        let (s, n) = eval_hres_sample(&sample)?;
        // `n` already carries a true data dependency on cycles, cycle_last, mask, mult, shift, base_nsec.
        let dep = n ^ (s as u64) ^ (mode as u64);
        Some((s, n, dep))
    }

    #[cold]
    #[inline(never)]
    unsafe fn do_hres_timens(vdns: *const u8, vcns: *const u8, clock: i32, ts: *mut Timespec) -> bool {
        let Some((page_off, vc_off, bt_off)) = vdso_timens_hres_plan(clock) else {
            return false;
        };
        let vd = vdns.add(page_off);
        let vc = vd.add(vc_off);
        let off_ptr = vcns.add(bt_off);
        let timens_off = (read_i64(off_ptr, 0), read_i64(off_ptr, 8));
        let mut sec: i64;
        let mut ns: u64;
        loop {
            let (_, seq) = seqlock_begin_or_timens(vc);
            let Some((s, n, dep)) = read_hres_pair(vc, bt_off) else {
                return false;
            };
            sec = s;
            ns = n;
            if !seqlock_retry(vc, seq, dep) {
                break;
            }
        }
        let out = finalize_hres(sec, ns, Some(timens_off));
        core::ptr::write_volatile(&mut (*ts).tv_sec, out.tv_sec);
        core::ptr::write_volatile(&mut (*ts).tv_nsec, out.tv_nsec);
        true
    }

    #[inline(always)]
    unsafe fn do_hres(vd: *const u8, vc: *const u8, clock: i32, bt_off: usize) -> Option<Timespec> {
        let mut sec: i64;
        let mut ns: u64;
        loop {
            let (is_timens, seq) = seqlock_begin_or_timens(vc);
            if is_timens {
                let mut ts = Timespec { tv_sec: 0, tv_nsec: 0 };
                return if do_hres_timens(vd, vc, clock, &mut ts) { Some(ts) } else { None };
            }
            let (s, n, dep) = read_hres_pair(vc, bt_off)?;
            sec = s;
            ns = n;
            if !seqlock_retry(vc, seq, dep) {
                break;
            }
        }
        Some(finalize_hres(sec, ns, None))
    }

    #[cold]
    #[inline(never)]
    unsafe fn do_coarse_timens(vdns: *const u8, vcns: *const u8, clock: i32, ts: *mut Timespec) -> bool {
        let Some((page_off, vc_off, bt_off)) = vdso_timens_coarse_plan(clock) else {
            return false;
        };
        let vd = vdns.add(page_off);
        let vc = vd.add(vc_off);
        let off_ptr = vcns.add(bt_off);
        let timens_off = (read_i64(off_ptr, 0), read_i64(off_ptr, 8));
        let bt = vc.add(bt_off);
        let mut sec: i64;
        let mut ns: i64;
        loop {
            let (_, seq) = seqlock_begin_or_timens(vc);
            sec = read_i64(bt, 0);
            ns = read_i64(bt, 8);
            if !seqlock_retry(vc, seq, (sec as u64) ^ (ns as u64)) {
                break;
            }
        }
        let out = finalize_coarse(sec, ns, Some(timens_off));
        core::ptr::write_volatile(&mut (*ts).tv_sec, out.tv_sec);
        core::ptr::write_volatile(&mut (*ts).tv_nsec, out.tv_nsec);
        true
    }

    #[cold]
    #[inline(never)]
    unsafe fn do_coarse(vd: *const u8, vc: *const u8, clock: i32, bt_off: usize, ts: *mut Timespec) -> bool {
        let bt = vc.add(bt_off);
        let mut sec: i64;
        let mut ns: i64;
        loop {
            let (is_timens, seq) = seqlock_begin_or_timens(vc);
            if is_timens {
                return do_coarse_timens(vd, vc, clock, ts);
            }
            sec = read_i64(bt, 0);
            ns = read_i64(bt, 8);
            if !seqlock_retry(vc, seq, (sec as u64) ^ (ns as u64)) {
                break;
            }
        }
        let out = finalize_coarse(sec, ns, None);
        core::ptr::write_volatile(&mut (*ts).tv_sec, out.tv_sec);
        core::ptr::write_volatile(&mut (*ts).tv_nsec, out.tv_nsec);
        true
    }

    #[cold]
    #[inline(never)]
    unsafe fn clock_gettime_cold(clock: i32, ts: *mut Timespec) -> i32 {
        let vd = vdso_time_data();
        let ok = match vdso_clock_dispatch(clock) {
            Some((ClockKind::HresCoarse, vc_off, _))
            | Some((ClockKind::HresRaw, vc_off, _)) => do_hres_timens(vd, vd.add(vc_off), clock, ts),
            Some((ClockKind::Coarse, vc_off, bt_off)) => do_coarse(vd, vd.add(vc_off), clock, bt_off, ts),
            Some((ClockKind::Unsupported, _, _)) | None => false,
        };
        if ok { 0 } else { syscall2(113, clock as i64 as u64, ts as u64) as i32 }
    }

    #[inline(always)]
    unsafe fn syscall2(nr: u64, a0: u64, a1: u64) -> i64 {
        let ret: i64;
        core::arch::asm!(
            "svc #0",
            in("x8") nr,
            inout("x0") a0 => ret,
            in("x1") a1,
            options(nostack),
        );
        ret
    }

    #[inline(always)]
    unsafe fn syscall3(nr: u64, a0: u64, a1: u64, a2: u64) -> isize {
        let ret: isize;
        core::arch::asm!(
            "svc #0",
            in("x8") nr,
            inout("x0") a0 => ret,
            in("x1") a1,
            in("x2") a2,
            options(nostack),
        );
        ret
    }

    #[no_mangle]
    pub unsafe extern "C" fn __kernel_clock_gettime(clock: i32, ts: *mut Timespec) -> i32 {
        let vd = vdso_time_data();
        let Some((kind, vc_off, bt_off)) = vdso_clock_dispatch(clock) else {
            return clock_gettime_cold(clock, ts);
        };
        if matches!(kind, ClockKind::Coarse | ClockKind::Unsupported) {
            return clock_gettime_cold(clock, ts);
        }
        let vc = vd.add(vc_off);
        let mut sec: i64;
        let mut ns: u64;
        loop {
            let (is_timens, seq) = seqlock_begin_or_timens(vc);
            if is_timens {
                return clock_gettime_cold(clock, ts);
            }
            let Some((s, n, dep)) = read_hres_pair(vc, bt_off) else {
                return clock_gettime_cold(clock, ts);
            };
            sec = s;
            ns = n;
            if !seqlock_retry(vc, seq, dep) {
                break;
            }
        }
        let out = finalize_hres(sec, ns, None);
        core::ptr::write_volatile(&mut (*ts).tv_sec, out.tv_sec);
        core::ptr::write_volatile(&mut (*ts).tv_nsec, out.tv_nsec);
        0
    }

    #[no_mangle]
    pub unsafe extern "C" fn __kernel_gettimeofday(tv: *mut Timeval, tz: *mut Timezone) -> i32 {
        let mut vd = vdso_time_data();
        let Some((_, vc_off, bt_off)) = vdso_clock_dispatch(CLOCK_REALTIME) else {
            return syscall2(169, tv as u64, tz as u64) as i32;
        };
        let vc = vd.add(vc_off);
        if !tv.is_null() {
            let Some(ts) = do_hres(vd, vc, CLOCK_REALTIME, bt_off) else {
                return syscall2(169, tv as u64, tz as u64) as i32;
            };
            let tv_val = vdso_gettimeofday_tv(Timespec { tv_sec: ts.tv_sec, tv_nsec: ts.tv_nsec.clamp(0, (NSEC_PER_SEC - 1) as i64) });
            core::ptr::write_volatile(&mut (*tv).tv_sec, tv_val.tv_sec);
            core::ptr::write_volatile(&mut (*tv).tv_usec, tv_val.tv_usec);
        }
        if !tz.is_null() {
            vd = vd.add(timens_page_off(seqlock_is_timens(read_u32(vc, OFF_MODE))));
            core::ptr::write_volatile(&mut (*tz).tz_minuteswest, read_i32(vd, OFF_TZ));
            core::ptr::write_volatile(&mut (*tz).tz_dsttime, read_i32(vd, OFF_TZ + 4));
        }
        0
    }

    #[no_mangle]
    pub unsafe extern "C" fn __kernel_clock_getres(clock: i32, res: *mut Timespec) -> i32 {
        let mut vd = vdso_time_data();
        vd = vd.add(timens_page_off(seqlock_is_timens(read_u32(vd, OFF_MODE))));
        let Some(ts) = vdso_getres_timespec(clock, read_u32(vd, OFF_HRTIMER_RES)) else {
            return syscall2(114, clock as i64 as u64, res as u64) as i32;
        };
        if !res.is_null() {
            core::ptr::write_volatile(&mut (*res).tv_sec, ts.tv_sec);
            core::ptr::write_volatile(&mut (*res).tv_nsec, ts.tv_nsec);
        }
        0
    }

    #[no_mangle]
    pub unsafe extern "C" fn __kernel_getrandom(
        buf: *mut u8,
        len: usize,
        flags: u32,
        _opaque_state: *mut u8,
        opaque_len: usize,
    ) -> isize {
        if let Some(rc) = vdso_getrandom_check(buf.is_null(), len, flags, opaque_len) {
            return rc;
        }
        syscall3(278, buf as u64, len as u64, flags as u64)
    }
}

} // verus!

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
