// SPDX-License-Identifier: Apache-2.0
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
#![cfg_attr(not(verus_keep_ghost), deny(unsafe_op_in_unsafe_fn))]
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
    let sh64 = (shift & 63u32) as u64;
    if delta < 0x8000_0000u64 && base_nsec < 0x8000_0000_0000_0000u64 {
        let prod = delta.wrapping_mul(mult as u64);
        let sum = prod.wrapping_add(base_nsec);
        proof {
            assert(sh64 == (shift as u64)) by (bit_vector)
                requires
                    shift < 64u32,
                    sh64 == ((shift & 63u32) as u64);
            assert((delta as u128) * (mult as u128) < 0x8000_0000_0000_0000u128) by (nonlinear_arith)
                requires
                    delta < 0x8000_0000u64,
                    (mult as u64) <= 0xffff_ffffu64;
            assert((prod as u128) == (delta as u128).wrapping_mul(mult as u128));
            assert((sum as u128) == (delta as u128).wrapping_mul(mult as u128).wrapping_add(base_nsec as u128));
            let sh128 = shift as u128;
            assert(((sum as u128) >> sh128) as u64 == (sum >> sh64)) by (bit_vector)
                requires
                    sh64 < 64u64,
                    sh128 == sh64 as u128;
        }
        let res = sum >> sh64;
        return res;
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
    let q_ns: u64 = ns / NSEC_PER_SEC;
    let r_ns: u64 = ns % NSEC_PER_SEC;
    let (q_off, r_off): (i64, i64) = if off_nsec >= 0 {
        let u: u64 = off_nsec as u64;
        let qo: u64 = u / NSEC_PER_SEC;
        let ro: u64 = u % NSEC_PER_SEC;
        proof {
            let n: int = NSEC_PER_SEC as int;
            assert((qo as int) * n + (ro as int) == (u as int)) by (nonlinear_arith)
                requires
                    qo == u / NSEC_PER_SEC,
                    ro == u % NSEC_PER_SEC,
                    n == NSEC_PER_SEC as int;
        }
        (qo as i64, ro as i64)
    } else {
        let mag: u64 = if off_nsec == i64::MIN {
            0x8000_0000_0000_0000u64
        } else {
            (-off_nsec) as u64
        };
        let qm: u64 = mag / NSEC_PER_SEC;
        let rm: u64 = mag % NSEC_PER_SEC;
        proof {
            let n: int = NSEC_PER_SEC as int;
            assert((mag as int) == -(off_nsec as int));
            assert((qm as int) * n + (rm as int) == (mag as int)) by (nonlinear_arith)
                requires
                    qm == mag / NSEC_PER_SEC,
                    rm == mag % NSEC_PER_SEC,
                    n == NSEC_PER_SEC as int;
        }
        if rm == 0 {
            let qo = -(qm as i64);
            proof {
                let n: int = NSEC_PER_SEC as int;
                assert((qo as int) * n == -(qm as int) * n) by (nonlinear_arith)
                    requires (qo as int) == -(qm as int);
            }
            (qo, 0i64)
        } else {
            let qo = -(qm as i64) - 1i64;
            let ro = (NSEC_PER_SEC - rm) as i64;
            proof {
                let n: int = NSEC_PER_SEC as int;
                assert((qo as int) * n + (ro as int) == -((qm as int) * n + (rm as int))) by (nonlinear_arith)
                    requires
                        (qo as int) == -(qm as int) - 1int,
                        (ro as int) == n - (rm as int);
            }
            (qo, ro)
        }
    };
    let r_sum: i64 = (r_ns as i64) + r_off;
    let (carry, rem): (i64, i64) = if r_sum >= (NSEC_PER_SEC as i64) {
        (1i64, r_sum - (NSEC_PER_SEC as i64))
    } else {
        (0i64, r_sum)
    };
    let extra_128: i128 = (q_ns as i128) + (q_off as i128) + (carry as i128);
    proof {
        let n: int = NSEC_PER_SEC as int;
        assert(0 <= rem && rem < (NSEC_PER_SEC as i64));
        assert((q_ns as int) * n + (r_ns as int) == (ns as int)) by (nonlinear_arith)
            requires
                q_ns == ns / NSEC_PER_SEC,
                r_ns == ns % NSEC_PER_SEC,
                n == NSEC_PER_SEC as int;
        assert((q_off as int) * n + (r_off as int) == (off_nsec as int));
        assert((carry as int) * n + (rem as int) == (r_ns as int) + (r_off as int));
        assert((extra_128 as int) * n + (rem as int) == (ns as int) + (off_nsec as int)) by (nonlinear_arith)
            requires
                (extra_128 as int) == (q_ns as int) + (q_off as int) + (carry as int),
                (q_ns as int) * n + (r_ns as int) == (ns as int),
                (q_off as int) * n + (r_off as int) == (off_nsec as int),
                (carry as int) * n + (rem as int) == (r_ns as int) + (r_off as int);
        let sum_sec: int = (sec as int) + (off_sec as int) + (extra_128 as int);
        let tot_int: int = (sec as int) * n + (ns as int) + (off_sec as int) * n + (off_nsec as int);
        assert(sum_sec * n + (rem as int) == tot_int) by (nonlinear_arith)
            requires
                sum_sec == (sec as int) + (off_sec as int) + (extra_128 as int),
                (extra_128 as int) * n + (rem as int) == (ns as int) + (off_nsec as int),
                tot_int == (sec as int) * n + (ns as int) + (off_sec as int) * n + (off_nsec as int);
        let q_int = tot_int / n;
        assert(sum_sec == q_int) by (nonlinear_arith)
            requires
                sum_sec * n + (rem as int) == tot_int,
                0 <= (rem as int) && (rem as int) < n,
                q_int == tot_int / n;
    }
    let sum_i128: i128 = (sec as i128) + (off_sec as i128) + extra_128;
    #[verifier::truncate]
    let out_sec = sum_i128 as i64;
    (out_sec, rem)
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
#[derive(Clone, Copy)]
struct Vvar(*const u8);

#[cfg(not(verus_keep_ghost))]
impl Vvar {
    #[cfg(not(test))]
    #[inline(always)]
    fn add(self, off: usize) -> Self {
        Self(self.0.wrapping_add(off))
    }

    #[inline(always)]
    fn read<T: Copy>(self, off: usize) -> T {
        // SAFETY: `self.0` points into the kernel-mapped `[vvar]` / timens page and `off`
        // is a fixed page-bounded ABI offset for `T`.
        unsafe { core::ptr::read_volatile(self.0.add(off) as *const T) }
    }

    #[inline(always)]
    fn load_seq_acquire(self) -> u32 {
        // SAFETY: `OFF_SEQ` in the mapped `[vvar]` page is a 4-byte-aligned `AtomicU32`.
        unsafe { (*(self.0.add(OFF_SEQ) as *const AtomicU32)).load(Ordering::Acquire) }
    }

    #[inline(always)]
    fn seqlock_begin_or_timens(self) -> (bool, u32) {
        loop {
            let seq = self.load_seq_acquire();
            if seqlock_is_even(seq) {
                return (false, seq);
            }
            if seqlock_is_timens(self.read::<u32>(OFF_MODE)) {
                return (true, 1);
            }
            spin_loop();
        }
    }

    #[cfg(test)]
    fn from_page(page: &[u8; PAGE_SIZE]) -> Self {
        Self(page.as_ptr())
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

    impl Vvar {
        #[inline(always)]
        fn time_data() -> Self {
            let ptr: *const u8;
            // SAFETY: `vdso_u_time_data` is the linker symbol immediately preceding the mapped `[vvar]` pages.
            unsafe {
                core::arch::asm!(
                    "adrp {0}, vdso_u_time_data",
                    "add  {0}, {0}, :lo12:vdso_u_time_data",
                    out(reg) ptr,
                    options(pure, nomem, nostack),
                );
            }
            Self(ptr)
        }

        #[inline(always)]
        fn seqlock_retry(self, seq: u32, dep1: u64, dep2: u64) -> bool {
            let cur: u32;
            // SAFETY: `self.0` points to the `[vvar]` sequence word; the false XOR dependency enforces load ordering without `dmb`.
            unsafe {
                core::arch::asm!(
                    "eor {tmp}, {dep1}, {dep2}",
                    "eor {tmp}, {tmp}, {tmp}",
                    "ldr {cur:w}, [{vc}, {tmp}]",
                    vc = in(reg) self.0,
                    dep1 = in(reg) dep1,
                    dep2 = in(reg) dep2,
                    tmp = out(reg) _,
                    cur = out(reg) cur,
                    options(nostack, readonly),
                );
            }
            seqlock_needs_retry(cur, seq)
        }
    }

    #[inline(always)]
    fn read_cntvct(ecv: bool) -> u64 {
        let cnt: u64;
        // SAFETY: EL0 read-only counter instructions (`cntvct_el0` / FEAT_ECV `cntvctss_el0`).
        unsafe {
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
        }
        cnt
    }

    #[inline(always)]
    fn read_hres_raw(vc: Vvar, bt_off: usize) -> (HresSample, u64) {
        let bt = vc.add(bt_off);
        let mode = vc.read::<u32>(OFF_MODE);
        let cycles = read_cntvct(mode == VDSO_CLOCKMODE_ARCHTIMER_ECV);
        let [cycle_last, mask] = vc.read::<[u64; 2]>(OFF_CYCLE_LAST);
        let mult_shift = vc.read::<u64>(OFF_MULT);
        let mult = mult_shift as u32;
        let shift = (mult_shift >> 32) as u32;
        let [base_sec_u, base_nsec] = bt.read::<[u64; 2]>(0);
        let base_sec = base_sec_u as i64;
        let dep = cycles ^ cycle_last ^ mask ^ mult_shift ^ base_sec_u ^ base_nsec ^ (mode as u64);
        (
            HresSample { mode, cycles, cycle_last, mask, mult, shift, base_sec, base_nsec },
            dep,
        )
    }

    #[cold]
    #[inline(never)]
    fn do_hres_timens(vdns: Vvar, vcns: Vvar, clock: i32) -> Option<Timespec> {
        let (page_off, vc_off, bt_off) = vdso_timens_hres_plan(clock)?;
        let vd = vdns.add(page_off);
        let vc = vd.add(vc_off);
        let off_ptr = vcns.add(bt_off);
        let timens_off = (off_ptr.read::<i64>(0), off_ptr.read::<i64>(8));
        let sample = loop {
            let (_, seq) = vc.seqlock_begin_or_timens();
            let (s, dep) = read_hres_raw(vc, bt_off);
            if !vc.seqlock_retry(seq, dep, 0) {
                break s;
            }
        };
        let (sec, ns) = eval_hres_sample(&sample)?;
        Some(finalize_hres(sec, ns, Some(timens_off)))
    }

    #[inline(always)]
    fn do_hres(vd: Vvar, vc: Vvar, clock: i32, bt_off: usize) -> Option<Timespec> {
        let sample = loop {
            let (is_timens, seq) = vc.seqlock_begin_or_timens();
            if is_timens {
                return do_hres_timens(vd, vc, clock);
            }
            let (s, dep) = read_hres_raw(vc, bt_off);
            if !vc.seqlock_retry(seq, dep, 0) {
                break s;
            }
        };
        let (sec, ns) = eval_hres_sample(&sample)?;
        Some(finalize_hres(sec, ns, None))
    }

    #[cold]
    #[inline(never)]
    fn do_coarse_timens(vdns: Vvar, vcns: Vvar, clock: i32) -> Option<Timespec> {
        let (page_off, vc_off, bt_off) = vdso_timens_coarse_plan(clock)?;
        let vd = vdns.add(page_off);
        let vc = vd.add(vc_off);
        let off_ptr = vcns.add(bt_off);
        let timens_off = (off_ptr.read::<i64>(0), off_ptr.read::<i64>(8));
        let bt = vc.add(bt_off);
        let mut sec: i64;
        let mut ns: i64;
        loop {
            let (_, seq) = vc.seqlock_begin_or_timens();
            sec = bt.read::<i64>(0);
            ns = bt.read::<i64>(8);
            if !vc.seqlock_retry(seq, sec as u64, ns as u64) {
                break;
            }
        }
        Some(finalize_coarse(sec, ns, Some(timens_off)))
    }

    #[cold]
    #[inline(never)]
    fn do_coarse(vd: Vvar, vc: Vvar, clock: i32, bt_off: usize) -> Option<Timespec> {
        let bt = vc.add(bt_off);
        let mut sec: i64;
        let mut ns: i64;
        loop {
            let (is_timens, seq) = vc.seqlock_begin_or_timens();
            if is_timens {
                return do_coarse_timens(vd, vc, clock);
            }
            sec = bt.read::<i64>(0);
            ns = bt.read::<i64>(8);
            if !vc.seqlock_retry(seq, sec as u64, ns as u64) {
                break;
            }
        }
        Some(finalize_coarse(sec, ns, None))
    }

    #[cold]
    #[inline(never)]
    unsafe fn clock_gettime_cold(clock: i32, ts: *mut Timespec) -> i32 {
        let vd = Vvar::time_data();
        let res = match vdso_clock_dispatch(clock) {
            Some((ClockKind::HresCoarse, vc_off, bt_off))
            | Some((ClockKind::HresRaw, vc_off, bt_off)) => do_hres(vd, vd.add(vc_off), clock, bt_off),
            Some((ClockKind::Coarse, vc_off, bt_off)) => do_coarse(vd, vd.add(vc_off), clock, bt_off),
            Some((ClockKind::Unsupported, _, _)) | None => None,
        };
        if let Some(out) = res {
            // SAFETY: caller ABI guarantees `ts` is a valid writable user `Timespec`.
            unsafe {
                core::ptr::write_volatile(&mut (*ts).tv_sec, out.tv_sec);
                core::ptr::write_volatile(&mut (*ts).tv_nsec, out.tv_nsec);
            }
            0
        } else {
            // SAFETY: falls back to `SYS_clock_gettime` (113) with caller's `clock` and `ts`.
            unsafe { syscall2(113, clock as i64 as u64, ts as u64) as i32 }
        }
    }

    #[inline(always)]
    unsafe fn syscall2(nr: u64, a0: u64, a1: u64) -> i64 {
        let ret: i64;
        // SAFETY: caller selects a valid Linux arm64 syscall number and arguments.
        unsafe {
            core::arch::asm!(
                "svc #0",
                in("x8") nr,
                inout("x0") a0 => ret,
                in("x1") a1,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    unsafe fn syscall3(nr: u64, a0: u64, a1: u64, a2: u64) -> isize {
        let ret: isize;
        // SAFETY: caller selects a valid Linux arm64 syscall number and arguments.
        unsafe {
            core::arch::asm!(
                "svc #0",
                in("x8") nr,
                inout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                options(nostack),
            );
        }
        ret
    }

    #[no_mangle]
    pub unsafe extern "C" fn __kernel_clock_gettime(clock: i32, ts: *mut Timespec) -> i32 {
        if (clock as u32) <= 1u32 {
            let vd = Vvar::time_data();
            let seq = vd.load_seq_acquire();
            let mode = vd.read::<u32>(OFF_MODE);
            if seqlock_is_even(seq) && mode == VDSO_CLOCKMODE_ARCHTIMER {
                let bt = vd.add(OFF_BASETIME + ((clock as usize) << 4));
                let cycles = read_cntvct(false);
                let [cycle_last, mask] = vd.read::<[u64; 2]>(OFF_CYCLE_LAST);
                let mult_shift = vd.read::<u64>(OFF_MULT);
                let [base_sec_u, base_nsec] = bt.read::<[u64; 2]>(0);
                let vvar_dep = (cycle_last ^ mask) ^ (mult_shift ^ base_sec_u) ^ base_nsec;
                let delta = cycles.wrapping_sub(cycle_last) & mask;
                let mult = mult_shift as u32;
                let shift = (mult_shift >> 32) as u32;
                let ns = (delta.wrapping_mul(mult as u64).wrapping_add(base_nsec)) >> ((shift & 63) as u64);
                if !vd.seqlock_retry(seq, vvar_dep, cycles) {
                    let rem = ns.wrapping_sub(NSEC_PER_SEC);
                    let over = ns >= NSEC_PER_SEC;
                    if (delta >> 31) == 0 && (!over || rem < NSEC_PER_SEC) {
                        let base_sec = base_sec_u as i64;
                        let tv_sec = if over { base_sec.wrapping_add(1) } else { base_sec };
                        let tv_nsec = (if over { rem } else { ns }) as i64;
                        // SAFETY: Linux vDSO ABI requires `ts` to point to writable `Timespec`.
                        unsafe {
                            (*ts).tv_sec = tv_sec;
                            (*ts).tv_nsec = tv_nsec;
                        }
                        return 0;
                    }
                }
            }
        }
        // SAFETY: caller ABI guarantees `ts` is writable; cold path handles retries, ECV, other clocks, timens, overflow, or syscall fallback.
        unsafe { clock_gettime_cold(clock, ts) }
    }

    #[no_mangle]
    pub unsafe extern "C" fn __kernel_gettimeofday(tv: *mut Timeval, tz: *mut Timezone) -> i32 {
        let mut vd = Vvar::time_data();
        let Some((_, vc_off, bt_off)) = vdso_clock_dispatch(CLOCK_REALTIME) else {
            // SAFETY: fallback to `SYS_gettimeofday` (169).
            return unsafe { syscall2(169, tv as u64, tz as u64) as i32 };
        };
        let vc = vd.add(vc_off);
        if !tv.is_null() {
            let Some(ts) = do_hres(vd, vc, CLOCK_REALTIME, bt_off) else {
                // SAFETY: fallback to `SYS_gettimeofday` (169).
                return unsafe { syscall2(169, tv as u64, tz as u64) as i32 };
            };
            let tv_val = vdso_gettimeofday_tv(Timespec { tv_sec: ts.tv_sec, tv_nsec: ts.tv_nsec.clamp(0, (NSEC_PER_SEC - 1) as i64) });
            // SAFETY: checked non-null `tv` per Linux vDSO ABI.
            unsafe {
                core::ptr::write_volatile(&mut (*tv).tv_sec, tv_val.tv_sec);
                core::ptr::write_volatile(&mut (*tv).tv_usec, tv_val.tv_usec);
            }
        }
        if !tz.is_null() {
            vd = vd.add(timens_page_off(seqlock_is_timens(vc.read::<u32>(OFF_MODE))));
            // SAFETY: checked non-null `tz` per Linux vDSO ABI.
            unsafe {
                core::ptr::write_volatile(&mut (*tz).tz_minuteswest, vd.read::<i32>(OFF_TZ));
                core::ptr::write_volatile(&mut (*tz).tz_dsttime, vd.read::<i32>(OFF_TZ + 4));
            }
        }
        0
    }

    #[no_mangle]
    pub unsafe extern "C" fn __kernel_clock_getres(clock: i32, res: *mut Timespec) -> i32 {
        let mut vd = Vvar::time_data();
        vd = vd.add(timens_page_off(seqlock_is_timens(vd.read::<u32>(OFF_MODE))));
        let Some(ts) = vdso_getres_timespec(clock, vd.read::<u32>(OFF_HRTIMER_RES)) else {
            // SAFETY: fallback to `SYS_clock_getres` (114).
            return unsafe { syscall2(114, clock as i64 as u64, res as u64) as i32 };
        };
        if !res.is_null() {
            // SAFETY: checked non-null `res` per Linux vDSO ABI.
            unsafe {
                core::ptr::write_volatile(&mut (*res).tv_sec, ts.tv_sec);
                core::ptr::write_volatile(&mut (*res).tv_nsec, ts.tv_nsec);
            }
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
        // SAFETY: delegates to `SYS_getrandom` (278) with caller arguments.
        unsafe { syscall3(278, buf as u64, len as u64, flags as u64) }
    }
}

} // verus!

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
