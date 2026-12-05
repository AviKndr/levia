// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The virtual generic timer's interrupt, routed to time.rs. The one every
//! EL1 kernel on arm64 uses, and the one the `arm,armv8-timer` node's third
//! interrupt names.
use sync::hooks::OnceSlot;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const CNTV_CTL_ENABLE: u64 = 1;
pub const CNTV_CTL_IMASK: u64 = 2;
pub const CNTV_CTL_ISTATUS: u64 = 4;
pub const ARM_VIRT_TIMER_PPI: u32 = 27;
pub const TIMER_NS_PER_SEC: u64 = 1_000_000_000;

pub fn cntv_ctl_enable_unmasked() -> (ctl: u64)
    ensures
        (ctl & CNTV_CTL_ENABLE) != 0u64,
        (ctl & CNTV_CTL_IMASK) == 0u64,
{
    let ctl = CNTV_CTL_ENABLE;
    proof {
        assert((1u64 & 1u64) != 0u64 && (1u64 & 2u64) == 0u64) by (bit_vector);
    }
    ctl
}

pub fn cntv_ctl_is_pending(ctl: u64) -> (pending: bool)
    ensures
        pending <==> (
            (ctl & CNTV_CTL_ENABLE) != 0u64
            && (ctl & CNTV_CTL_IMASK) == 0u64
            && (ctl & CNTV_CTL_ISTATUS) != 0u64
        ),
{
    (ctl & CNTV_CTL_ENABLE) != 0 && (ctl & CNTV_CTL_IMASK) == 0 && (ctl & CNTV_CTL_ISTATUS) != 0
}

pub fn cntv_is_valid_freq(freq: u64) -> (ok: bool)
    ensures
        ok <==> freq > 0u64,
{
    freq > 0
}

pub fn cntv_ticks_for_ns(ns: u64, freq: u64) -> (ticks: u64)
    ensures
        ((ns as int) * (TIMER_NS_PER_SEC as int)) >= 0
            && (((ns as int) * (freq as int)) / (TIMER_NS_PER_SEC as int)) <= (u64::MAX as int)
            ==> (ticks as int) == ((ns as int) * (freq as int)) / (TIMER_NS_PER_SEC as int),
{
    proof {
        assert((ns as int) * (freq as int) <= (u128::MAX as int)) by (nonlinear_arith)
            requires 0 <= ns <= u64::MAX, 0 <= freq <= u64::MAX;
    }
    let prod = (ns as u128) * (freq as u128);
    let q = prod / (TIMER_NS_PER_SEC as u128);
    if q > u64::MAX as u128 {
        u64::MAX
    } else {
        q as u64
    }
}

pub fn cntv_ns_for_ticks(ticks: u64, freq: u64) -> (ns: u64)
    requires
        freq > 0u64,
    ensures
        (((ticks as int) * (TIMER_NS_PER_SEC as int)) / (freq as int)) <= (u64::MAX as int)
            ==> (ns as int) == ((ticks as int) * (TIMER_NS_PER_SEC as int)) / (freq as int),
{
    proof {
        assert((ticks as int) * (TIMER_NS_PER_SEC as int) <= (u128::MAX as int)) by (nonlinear_arith)
            requires 0 <= ticks <= u64::MAX;
    }
    let prod = (ticks as u128) * (TIMER_NS_PER_SEC as u128);
    let q = prod / (freq as u128);
    if q > u64::MAX as u128 {
        u64::MAX
    } else {
        q as u64
    }
}

pub fn cntv_next_cval(now_vct: u64, delta_ticks: u64) -> (cval: u64)
    ensures
        cval >= now_vct,
        (now_vct as int) + (delta_ticks as int) <= (u64::MAX as int)
            ==> cval == (now_vct + delta_ticks) as u64,
{
    now_vct.saturating_add(delta_ticks)
}

pub trait TimerIrqHook: Sync {
    fn on_timer_irq(&self);
}

exec static TIMER_IRQ_HOOK: OnceSlot<Option<&'static dyn TimerIrqHook>> = OnceSlot::new(None);

pub fn set_irq_hook<H: TimerIrqHook + 'static>(h: &'static H) {
    TIMER_IRQ_HOOK.set(Some(h));
}

pub fn frequency() -> u64 {
    crate::clock::freq()
}

pub fn handle_irq() {
    if let Some(h) = TIMER_IRQ_HOOK.get() {
        h.on_timer_irq();
    }
}

} // verus!
