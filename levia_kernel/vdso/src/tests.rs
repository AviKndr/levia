// SPDX-License-Identifier: Apache-2.0
//! Host unit tests for pure-Rust arm64 vDSO math, clock classification,
//! seqlock predicates, and timens offset helpers.
use super::*;

#[test]
fn timespec_normalization_and_calc() {
    // 62.5 MHz counter example: 1 second in ticks -> 1_000_000_000 ns
    let freq = 62_500_000u64;
    let shift = 24u32;
    let mult = (((NSEC_PER_SEC as u128) << shift) + (freq as u128 / 2)) as u64 / freq;
    let ns = calc_ns(1000 + freq, 1000, u64::MAX, mult as u32, shift, 0);
    let (sec, nsec) = normalize_timespec(10, ns);
    assert_eq!(sec, 11);
    assert!(nsec.abs_diff(0) < 10);
}

#[test]
fn timens_offset_borrow_and_carry() {
    // Carry across 1s boundary
    assert_eq!(add_timens_offset(10, 700_000_000, 5, 500_000_000), (16, 200_000_000));
    // Negative nsec offset borrows 1s cleanly and keeps tv_nsec in [0, 1e9)
    assert_eq!(add_timens_offset(10, 200_000_000, -2, -500_000_000), (7, 700_000_000));
    assert_eq!(add_timens_offset(10, 0, -1, 0), (9, 0));
}

#[test]
fn seqlock_timens_redirect() {
    let mut page = [0u8; PAGE_SIZE];
    unsafe {
        (page.as_mut_ptr().add(OFF_SEQ) as *mut u32).write_volatile(1);
        (page.as_mut_ptr().add(OFF_MODE) as *mut u32).write_volatile(VDSO_CLOCKMODE_TIMENS);
        assert_eq!(Vvar::from_page(&page).seqlock_begin_or_timens(), (true, 1));

        (page.as_mut_ptr().add(OFF_MODE) as *mut u32).write_volatile(VDSO_CLOCKMODE_ARCHTIMER);
        (page.as_mut_ptr().add(OFF_SEQ) as *mut u32).write_volatile(42);
        assert_eq!(Vvar::from_page(&page).seqlock_begin_or_timens(), (false, 42));
    }
}

#[test]
fn clock_classification_getres_and_probe() {
    assert_eq!(classify_clock(CLOCK_REALTIME), ClockKind::HresCoarse);
    assert_eq!(classify_clock(CLOCK_MONOTONIC), ClockKind::HresCoarse);
    assert_eq!(classify_clock(CLOCK_BOOTTIME), ClockKind::HresCoarse);
    assert_eq!(classify_clock(CLOCK_TAI), ClockKind::HresCoarse);
    assert_eq!(classify_clock(CLOCK_MONOTONIC_RAW), ClockKind::HresRaw);
    assert_eq!(classify_clock(CLOCK_REALTIME_COARSE), ClockKind::Coarse);
    assert_eq!(classify_clock(CLOCK_MONOTONIC_COARSE), ClockKind::Coarse);
    assert_eq!(classify_clock(99), ClockKind::Unsupported);

    assert_eq!(clock_getres_ns(CLOCK_MONOTONIC, 1), Some(1));
    assert_eq!(clock_getres_ns(CLOCK_REALTIME_COARSE, 1), Some(LOW_RES_NSEC as i64));
    assert_eq!(clock_getres_ns(-1, 1), None);

    assert!(is_getrandom_probe(true, 0, 0, usize::MAX));
    assert!(!is_getrandom_probe(false, 0, 0, usize::MAX));
    assert!(!is_getrandom_probe(true, 1, 0, usize::MAX));

    assert!(seqlock_is_even(0));
    assert!(!seqlock_is_even(1));
    assert!(seqlock_is_timens(VDSO_CLOCKMODE_TIMENS));
    assert!(!seqlock_is_timens(VDSO_CLOCKMODE_ARCHTIMER));
    assert_eq!(timespec_to_timeval(123, 456_789_000), (123, 456_789));
    assert_eq!(hres_timens_offset(CLOCK_MONOTONIC_RAW), CS_RAW * CLOCK_SIZE);
    assert_eq!(hres_timens_offset(CLOCK_MONOTONIC), CS_HRES_COARSE * CLOCK_SIZE);
    assert_eq!(basetime_off(CLOCK_TAI), Some(OFF_BASETIME + 16 * 11));
    assert_eq!(basetime_off(12), None);
}

#[test]
fn verified_vdso_state_machine_helpers() {
    let freq = 62_500_000u64;
    let shift = 24u32;
    let mult = ((((NSEC_PER_SEC as u128) << shift) + (freq as u128 / 2)) as u64 / freq) as u32;

    assert!(eval_hres_sample(&HresSample {
        mode: VDSO_CLOCKMODE_NONE,
        cycles: 1000,
        cycle_last: 1000,
        mask: u64::MAX,
        mult,
        shift,
        base_sec: 10,
        base_nsec: 0,
    }).is_none());
    assert!(eval_hres_sample(&HresSample {
        mode: VDSO_CLOCKMODE_ARCHTIMER,
        cycles: 1000,
        cycle_last: 1000,
        mask: u64::MAX,
        mult,
        shift: 64,
        base_sec: 10,
        base_nsec: 0,
    }).is_none());

    let (sec, ns) = eval_hres_sample(&HresSample {
        mode: VDSO_CLOCKMODE_ARCHTIMER,
        cycles: 1000 + freq,
        cycle_last: 1000,
        mask: u64::MAX,
        mult,
        shift,
        base_sec: 10,
        base_nsec: 0,
    }).unwrap();
    let ts = finalize_hres(sec, ns, None);
    assert_eq!(ts.tv_sec, 11);
    assert!(ts.tv_nsec >= 0 && ts.tv_nsec < 10);

    let (sec_ecv, ns_ecv) = eval_hres_sample(&HresSample {
        mode: VDSO_CLOCKMODE_ARCHTIMER_ECV,
        cycles: 1000 + freq,
        cycle_last: 1000,
        mask: u64::MAX,
        mult,
        shift,
        base_sec: 10,
        base_nsec: 0,
    }).unwrap();
    assert_eq!((sec_ecv, ns_ecv), (sec, ns));

    let ts_off = finalize_hres(10, 700_000_000, Some((2, 500_000_000)));
    assert_eq!((ts_off.tv_sec, ts_off.tv_nsec), (13, 200_000_000));

    let coarse = finalize_coarse(5, 123_456, None);
    assert_eq!((coarse.tv_sec, coarse.tv_nsec), (5, 123_456));
    let coarse_tn = finalize_coarse(10, 200_000_000, Some((-1, -300_000_000)));
    assert_eq!((coarse_tn.tv_sec, coarse_tn.tv_nsec), (8, 900_000_000));

    assert_eq!(vdso_clock_dispatch(CLOCK_REALTIME), Some((ClockKind::HresCoarse, 0, OFF_BASETIME)));
    assert_eq!(vdso_clock_dispatch(CLOCK_MONOTONIC_RAW), Some((ClockKind::HresRaw, CLOCK_SIZE, OFF_BASETIME + 64)));
    assert_eq!(vdso_clock_dispatch(CLOCK_REALTIME_COARSE), Some((ClockKind::Coarse, 0, OFF_BASETIME + 80)));
    assert!(vdso_clock_dispatch(99).is_none());

    assert_eq!(vdso_timens_hres_plan(CLOCK_MONOTONIC_RAW), Some((PAGE_SIZE, CLOCK_SIZE, OFF_BASETIME + 64)));
    assert_eq!(vdso_timens_coarse_plan(CLOCK_MONOTONIC_COARSE), Some((PAGE_SIZE, 0, OFF_BASETIME + 96)));

    let tv = vdso_gettimeofday_tv(Timespec { tv_sec: 42, tv_nsec: 123_999_999 });
    assert_eq!((tv.tv_sec, tv.tv_usec), (42, 123_999));

    let res = vdso_getres_timespec(CLOCK_MONOTONIC, 1).unwrap();
    assert_eq!((res.tv_sec, res.tv_nsec), (0, 1));
    assert!(vdso_getres_timespec(-1, 1).is_none());

    assert_eq!(vdso_getrandom_check(true, 0, 0, usize::MAX), Some(-38));
    assert_eq!(vdso_getrandom_check(false, 8, 0, 16), None);
}
