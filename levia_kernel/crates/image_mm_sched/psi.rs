// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Pressure Stall Information (PSI) EWMA, trigger parsing, and formatting.
//! Compare Linux `kernel/sched/psi.c`.
use alloc::string::String;
use vfs::errno::EINVAL;
use vfs::vops::{bytes_eq, bytes_trim, parse_u64_dec, push_dec_u64, push_dec_u64_padded};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const PSI_FSHIFT: u32 = 11;
pub const PSI_FIXED_1: u64 = 2048;
/// Window decay constants for ~2s update interval (`EXP_10`, `EXP_60`, `EXP_300` from Linux `psi.c`).
pub const PSI_EXP_10: u64 = 1884;
pub const PSI_EXP_60: u64 = 2014;
pub const PSI_EXP_300: u64 = 2037;
pub const PSI_LOAD_PCT_MAX: u64 = 204_800; // 100 * 2048
pub const PSI_WINDOW_MIN_US: u64 = 500_000;
pub const PSI_WINDOW_MAX_US: u64 = 10_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PsiResource {
    Cpu,
    Memory,
    Io,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PsiTrigger {
    pub full: bool,
    pub stall_us: u64,
    pub window_us: u64,
}

pub open spec fn spec_psi_window_valid(stall_us: u64, window_us: u64) -> bool {
    PSI_WINDOW_MIN_US <= window_us
        && window_us <= PSI_WINDOW_MAX_US
        && 0u64 < stall_us
        && stall_us <= window_us
}

/// Fixed-point EWMA load step (`LOAD_INT`/`LOAD_FRAC` compatible).
/// `avg` is scaled by `PSI_FIXED_1` (`0..=100 * 2048`), `sample_pct` is `0..=100`.
pub const fn calc_load_step(avg: u64, exp: u64, sample_pct: u64) -> (next: u64)
    requires
        exp <= PSI_FIXED_1,
        sample_pct <= 100u64,
    ensures
        next <= PSI_LOAD_PCT_MAX,
{
    let a = if avg > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { avg };
    let sample_fixed = sample_pct * PSI_FIXED_1;
    let rem_exp = PSI_FIXED_1 - exp;
    proof {
        assert(sample_fixed <= 204_800u64);
        assert(a * exp <= 204_800u64 * 2048u64) by (nonlinear_arith)
            requires a <= 204_800u64, exp <= 2048u64;
        assert(sample_fixed * rem_exp <= 204_800u64 * 2048u64) by (nonlinear_arith)
            requires sample_fixed <= 204_800u64, rem_exp <= 2048u64;
    }
    let decay = a * exp;
    let contrib = sample_fixed * rem_exp;
    let mut sum = decay + contrib;
    if sum >= 1024u64 && sum <= u64::MAX - 1024u64 {
        sum = sum + 1024u64;
    }
    let res = sum / PSI_FIXED_1;
    if res > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { res }
}

/// Advance all 3 EWMA buckets (`10s`, `60s`, `300s`) across `periods` 2s epochs for a single sample percentage (`0..=100`).
pub fn calc_load_n(avgs: [u64; 3], sample_pct: u64, periods: u64) -> (out: [u64; 3])
    ensures
        out[0] <= PSI_LOAD_PCT_MAX,
        out[1] <= PSI_LOAD_PCT_MAX,
        out[2] <= PSI_LOAD_PCT_MAX,
{
    let sp = if sample_pct > 100u64 { 100u64 } else { sample_pct };
    let mut a0 = if avgs[0] > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { avgs[0] };
    let mut a1 = if avgs[1] > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { avgs[1] };
    let mut a2 = if avgs[2] > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { avgs[2] };
    let n = if periods > 512u64 { 512u64 } else { periods };
    let mut i: u64 = 0;
    while i < n
        invariant
            0 <= i <= n,
            sp <= 100u64,
            a0 <= PSI_LOAD_PCT_MAX,
            a1 <= PSI_LOAD_PCT_MAX,
            a2 <= PSI_LOAD_PCT_MAX,
        decreases n - i,
    {
        let next0 = calc_load_step(a0, PSI_EXP_10, sp);
        let next1 = calc_load_step(a1, PSI_EXP_60, sp);
        let next2 = calc_load_step(a2, PSI_EXP_300, sp);
        a0 = if next0 > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { next0 };
        a1 = if next1 > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { next1 };
        a2 = if next2 > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { next2 };
        i += 1;
    }
    [a0, a1, a2]
}

/// Convert fixed-point EWMA (`0..=100 * 2048`) to hundredths of percent (`0..=10000`).
pub const fn fixed_to_centipct(fixed: u64) -> (pct_x100: u32)
    ensures
        pct_x100 <= 10_000u32,
{
    let f = if fixed > PSI_LOAD_PCT_MAX { PSI_LOAD_PCT_MAX } else { fixed };
    let scaled = ((f * 100u64) + 1024u64) / PSI_FIXED_1;
    if scaled > 10_000u64 {
        10_000u32
    } else {
        scaled as u32
    }
}

/// Parse a PSI poll trigger written to `/proc/pressure/*` or `<cgroup>/*.pressure`:
/// `"some <stall_us> <window_us>"` or `"full <stall_us> <window_us>"`.
pub fn parse_psi_trigger(raw: &[u8], allow_full: bool) -> (res: Result<PsiTrigger, i32>)
    ensures
        res.is_ok() ==> ({
            let t = res.unwrap();
            spec_psi_window_valid(t.stall_us, t.window_us) && (allow_full || !t.full)
        }),
{
    let mut end = raw.len();
    while end > 0 && raw[end - 1] == 0
        invariant 0 <= end <= raw@.len(),
        decreases end,
    {
        end -= 1;
    }
    let b = bytes_trim(&raw[0..end]);
    if b.is_empty() {
        return Err(EINVAL);
    }
    let n = b.len();
    let mut i: usize = 0;
    while i < n && b[i] != b' ' && b[i] != b'\t'
        invariant
            0 <= i <= n,
            n == b@.len(),
        decreases n - i,
    {
        i += 1;
    }
    if i == 0 || i >= n {
        return Err(EINVAL);
    }
    let full = if bytes_eq(&b[0..i], b"some") {
        false
    } else if bytes_eq(&b[0..i], b"full") {
        if !allow_full {
            return Err(EINVAL);
        }
        true
    } else {
        return Err(EINVAL);
    };

    while i < n && (b[i] == b' ' || b[i] == b'\t')
        invariant
            0 <= i <= n,
            n == b@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let s_start = i;
    while i < n && b[i] != b' ' && b[i] != b'\t'
        invariant
            s_start <= i <= n,
            n == b@.len(),
        decreases n - i,
    {
        i += 1;
    }
    if i == s_start || i >= n {
        return Err(EINVAL);
    }
    let stall_us = match parse_u64_dec(&b[s_start..i]) {
        Some(v) => v,
        None => return Err(EINVAL),
    };

    while i < n && (b[i] == b' ' || b[i] == b'\t')
        invariant
            0 <= i <= n,
            n == b@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let w_start = i;
    while i < n && b[i] != b' ' && b[i] != b'\t'
        invariant
            w_start <= i <= n,
            n == b@.len(),
        decreases n - i,
    {
        i += 1;
    }
    if i == w_start {
        return Err(EINVAL);
    }
    let window_us = match parse_u64_dec(&b[w_start..i]) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    while i < n
        invariant
            0 <= i <= n,
            n == b@.len(),
        decreases n - i,
    {
        if b[i] != b' ' && b[i] != b'\t' {
            return Err(EINVAL);
        }
        i += 1;
    }
    if window_us < PSI_WINDOW_MIN_US || window_us > PSI_WINDOW_MAX_US {
        return Err(EINVAL);
    }
    if stall_us == 0 || stall_us > window_us {
        return Err(EINVAL);
    }
    Ok(PsiTrigger { full, stall_us, window_us })
}

fn push_centipct(out: &mut String, pct_x100: u32) {
    let clamped = if pct_x100 > 10_000 { 10_000 } else { pct_x100 };
    let whole = (clamped / 100) as u64;
    let frac = (clamped % 100) as u64;
    push_dec_u64(out, whole);
    out.push('.');
    push_dec_u64_padded(out, frac, 2, '0');
}

fn push_psi_line(out: &mut String, prefix: &str, avgs: [u32; 3], total_us: u64) {
    out.push_str(prefix);
    out.push_str(" avg10=");
    push_centipct(out, avgs[0]);
    out.push_str(" avg60=");
    push_centipct(out, avgs[1]);
    out.push_str(" avg300=");
    push_centipct(out, avgs[2]);
    out.push_str(" total=");
    push_dec_u64(out, total_us);
    out.push('\n');
}

pub fn format_psi_text(
    include_full: bool,
    some_avgs: [u32; 3],
    some_total_us: u64,
    full_avgs: [u32; 3],
    full_total_us: u64,
) -> String {
    let mut out = String::new();
    push_psi_line(&mut out, "some", some_avgs, some_total_us);
    if include_full {
        push_psi_line(&mut out, "full", full_avgs, full_total_us);
    }
    out
}

} // verus!
