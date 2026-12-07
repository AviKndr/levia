// SPDX-License-Identifier: Apache-2.0
//! Hardware clocksource (`arch_sys_counter`, `CNTVCT_EL0` / `CNTFRQ_EL0`) and mult/shift conversion.
use crate::sysreg::{isb, read_cntvct};
use sync::hooks::AtomicU64Cell;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const HZ: u64 = 250;
pub const SHIFT: u32 = 24;
pub const NSEC_PER_SEC: u64 = 1_000_000_000;
pub const USEC_PER_SEC: u64 = 1_000_000;
pub const NSEC_PER_USEC: u64 = 1_000;

pub const fn calc_mult(freq: u64) -> (mult: u64)
    ensures
        ({
            let f1: int = if freq == 0u64 { 1 } else { freq as int };
            let raw: int = ((NSEC_PER_SEC as int) * 16_777_216 + f1 / 2) / f1;
            0 <= raw && raw <= (u64::MAX as int) && (mult as int) == raw
        }),
{
    let f1: u64 = if freq == 0 { 1 } else { freq };
    let base: u128 = (NSEC_PER_SEC as u128) << (SHIFT as u128);
    proof {
        assert(base == 16_777_216_000_000_000u128) by (bit_vector)
            requires base == (1_000_000_000u128 << 24u128);
    }
    let num: u128 = base + ((f1 as u128) / 2);
    let den: u128 = f1 as u128;
    let q: u128 = num / den;
    proof {
        assert((num as int) <= (u64::MAX as int) * (den as int)) by (nonlinear_arith)
            requires
                (den as int) >= 1,
                (num as int) == 16_777_216_000_000_000 + (den as int) / 2;
        assert((q as int) <= (u64::MAX as int)) by (nonlinear_arith)
            requires
                (den as int) >= 1,
                (num as int) <= (u64::MAX as int) * (den as int),
                (q as int) == (num as int) / (den as int);
    }
    q as u64
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub const fn cnt_to_ns_with_mult(c: u64, mult: u64) -> (ns: u64)
    ensures
        c == 0u64 || mult == 0u64 ==> ns == 0u64,
        ({
            let raw = ((c as int) * (mult as int)) / 16_777_216;
            (raw <= (u64::MAX as int) ==> (ns as int) == raw)
                && (raw > (u64::MAX as int) ==> ns == u64::MAX)
        }),
{
    proof {
        assert((c as int) * (mult as int) <= (u128::MAX as int)) by (nonlinear_arith)
            requires 0 <= (c as int) <= (u64::MAX as int), 0 <= (mult as int) <= (u64::MAX as int);
    }
    let prod: u128 = (c as u128) * (mult as u128);
    let shifted: u128 = prod >> (SHIFT as u128);
    proof {
        assert((prod >> 24u128) == prod / 16_777_216u128) by (bit_vector);
        if c == 0u64 || mult == 0u64 {
            assert((prod as int) == 0) by (nonlinear_arith)
                requires (prod as int) == (c as int) * (mult as int), (c == 0u64 || mult == 0u64);
        }
    }
    if shifted > (u64::MAX as u128) {
        u64::MAX
    } else {
        shifted as u64
    }
}

pub const fn ns_to_cnt_with_mult(ns: u64, mult: u64) -> (cnt: u64)
    ensures
        mult == 0u64 ==> cnt == 0u64,
        ns == 0u64 ==> cnt == 0u64,
        mult > 0u64 ==> ({
            let num: int = (ns as int) * 16_777_216;
            let m: int = mult as int;
            let q: int = (num + m - 1) / m;
            (q <= (u64::MAX as int) ==> (
                (cnt as int) == q
                && (cnt as int) * m >= num
                && (ns > 0u64 ==> ((cnt as int) - 1) * m < num)
            )) && (q > (u64::MAX as int) ==> cnt == u64::MAX)
        }),
{
    if mult == 0 {
        return 0;
    }
    let m: u128 = mult as u128;
    let num: u128 = (ns as u128) << (SHIFT as u128);
    proof {
        assert(((ns as u128) << 24u128) == (ns as u128) * 16_777_216u128) by (bit_vector);
        assert((num as int) <= (u64::MAX as int) * 16_777_216);
        assert((num as int) + (m as int) - 1 <= (u128::MAX as int)) by (nonlinear_arith)
            requires
                0 <= (num as int) <= (u64::MAX as int) * 16_777_216,
                1 <= (m as int) <= (u64::MAX as int);
    }
    let q: u128 = (num + m - 1) / m;
    proof {
        let num_i = num as int;
        let m_i = m as int;
        let q_i = q as int;
        let r_i = (num_i + m_i - 1) % m_i;
        assert(0 <= r_i && r_i < m_i && q_i * m_i + r_i == num_i + m_i - 1) by (nonlinear_arith)
            requires m_i >= 1, num_i >= 0, q_i == (num_i + m_i - 1) / m_i, r_i == (num_i + m_i - 1) % m_i;
        assert(q_i * m_i >= num_i) by (nonlinear_arith)
            requires q_i * m_i + r_i == num_i + m_i - 1, 0 <= r_i && r_i < m_i;
        if ns > 0u64 {
            assert((q_i - 1) * m_i < num_i) by (nonlinear_arith)
                requires q_i * m_i + r_i == num_i + m_i - 1, 0 <= r_i && r_i < m_i;
        } else {
            assert(num == 0u128);
            assert(q_i * m_i <= m_i - 1) by (nonlinear_arith)
                requires
                    num_i == 0,
                    m_i >= 1,
                    0 <= r_i && r_i < m_i,
                    q_i * m_i + r_i == num_i + m_i - 1;
            assert(q_i >= 0 && q_i * m_i <= m_i - 1 ==> q_i == 0) by (nonlinear_arith)
                requires m_i >= 1;
        }
    }
    if q > (u64::MAX as u128) {
        u64::MAX
    } else {
        q as u64
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub const fn elapsed_cnt_safe(now: u64, boot: u64) -> (delta: u64)
    ensures
        now >= boot ==> delta == now - boot,
        now < boot ==> delta == 0u64,
{
    now.saturating_sub(boot)
}

pub const CLOCKSOURCE: &str = "arch_sys_counter";

pub exec static FREQ: AtomicU64Cell = AtomicU64Cell::new(0);
pub exec static BOOT_CNT: AtomicU64Cell = AtomicU64Cell::new(0);
/// The counter's period as the vDSO applies it: `ns = cycles * MULT >> SHIFT`.
pub exec static MULT: AtomicU64Cell = AtomicU64Cell::new(0);

#[inline(always)]
pub fn counter() -> u64 {
    if crate::mmu::has_ecv() {
        crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadCntvctSs, 0)
    } else {
        isb(); // cntvct reads may be speculated; order them
        read_cntvct()
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn freq() -> u64 {
    FREQ.load_relaxed()
}

/// Nanoseconds since the counter's zero.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn cnt_to_ns(c: u64) -> u64 {
    cnt_to_ns_with_mult(c, MULT.load_relaxed())
}

/// The counter ticks until `ns` has passed: rounded up.
pub fn ns_to_cnt(ns: u64) -> u64 {
    ns_to_cnt_with_mult(ns, MULT.load_relaxed())
}

/// For update_vsyscall(): the counter now, MULT and SHIFT.
#[verifier::truncate]
pub fn vdso_base() -> (u64, u32, u32) {
    (counter(), MULT.load_relaxed() as u32, SHIFT)
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn boot_cnt() -> u64 {
    BOOT_CNT.load_relaxed()
}

/// `ktime_get()`: monotonic nanoseconds since boot.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn now_ns() -> u64 {
    if freq() == 0 {
        return 0;
    }
    cnt_to_ns(elapsed_cnt_safe(counter(), BOOT_CNT.load_relaxed()))
}

} // verus!
