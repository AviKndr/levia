// SPDX-License-Identifier: Apache-2.0
//! RCU's grace-period machine: when has every CPU passed a quiescent state
//! since a grace period began?
//!
//! Readers disable preemption (`rcu_read_lock()` is `preempt_disable()`), so
//! a CPU is quiescent whenever it is *not* inside one: at a context switch,
//! in the idle loop, or at a tick that interrupted code running with
//! preemption enabled. That is RCU-sched, the flavour PLAN.md section 4.4
//! describes. The C kernel runs PREEMPT_RCU, whose readers may be preempted;
//! the grace-period guarantee is the same, the reader's cost differs, and
//! the difference is documented rather than hidden.
//!
//! The sequence counter is the C's `rcu_seq`: the low bit says a grace
//! period is in progress, the rest counts them. A cookie from `get_state()`
//! is `rcu_seq_snap()` -- the value the counter will have reached once a
//! grace period that began after the call has ended -- and `poll_state()` is
//! a comparison against it, wrap-safe.
//!
//! The per-CPU callback lists and the thread that drives this are the
//! scheduler's (the image's rcu.rs); this is the part with no arch in it.
use crate::hooks::{self, HookOp};
use crate::spin::{ticket_proto, RawSpinLock, TrueInv};
#[cfg(not(verus_keep_ghost))]
use crate::vshim::*;
#[cfg(verus_keep_ghost)]
use vstd::atomic_ghost::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_CPUS: usize = 64;

pub open spec fn spec_seq_in_progress(s: u64) -> bool {
    (s & 1u64) != 0u64
}

pub open spec fn spec_seq_snap(s: u64) -> u64 {
    ((s.wrapping_add(3u64)) & !1u64)
}

pub open spec fn spec_seq_ge(a: u64, b: u64) -> bool {
    (a.wrapping_sub(b) as i64) >= 0i64
}

pub open spec fn spec_completed_gps(s: u64) -> nat {
    (s >> 1u64) as nat
}

pub open spec fn spec_started_gps(s: u64) -> nat {
    ((s >> 1u64) + (s & 1u64)) as nat
}

pub const fn seq_in_progress(s: u64) -> (res: bool)
    ensures
        res == spec_seq_in_progress(s),
        res <==> (s % 2 == 1),
{
    proof {
        assert(((s & 1u64) != 0u64) <==> (s % 2u64 == 1u64)) by (bit_vector);
    }
    s & 1 != 0
}

/// `rcu_seq_snap()`: the counter value after which a full grace period that
/// started after now has completed (wraparound-safe).
pub const fn seq_snap(s: u64) -> (res: u64)
    ensures
        res == spec_seq_snap(s),
        !spec_seq_in_progress(res),
        res != s,
        spec_seq_ge(res, s),
        !spec_seq_in_progress(s) ==> res == s.wrapping_add(2),
        spec_seq_in_progress(s) ==> res == s.wrapping_add(3),
{
    let s3 = s.wrapping_add(3);
    let res = s3 & !1u64;
    proof {
        lemma_u64_wrap_add_bv(s, 3u64);
        lemma_u64_wrap_add_bv(s, 2u64);
        assert(res == (add(s, 3u64) & !1u64));
        assert((res & 1u64) == 0u64) by (bit_vector)
            requires res == (add(s, 3u64) & !1u64);
        assert(((s & 1u64) == 0u64 ==> res == add(s, 2u64))
            && ((s & 1u64) != 0u64 ==> res == add(s, 3u64)))
            by (bit_vector)
            requires res == (add(s, 3u64) & !1u64);
        assert(sub(res, s) == 2u64 || sub(res, s) == 3u64) by (bit_vector)
            requires res == (add(s, 3u64) & !1u64);
        lemma_u64_wrap_sub_bv(res, s);
    }
    res
}

/// `ULONG_CMP_GE`: wrap-safe `a >= b`.
pub const fn seq_ge(a: u64, b: u64) -> (res: bool)
    ensures
        res == spec_seq_ge(a, b),
{
    #[verifier::truncate]
    let diff = a.wrapping_sub(b) as i64;
    diff >= 0
}

/// Per-CPU bitmask for `cpu < MAX_CPUS`; `None` for out-of-range CPU IDs.
pub const fn cpu_bit(cpu: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> cpu < MAX_CPUS,
        res.is_some() ==> (res.unwrap() == (1u64 << (cpu as u64)) && res.unwrap() != 0u64),
{
    if cpu < MAX_CPUS {
        let b = 1u64 << (cpu as u64);
        proof {
            assert((1u64 << (cpu as u64)) != 0u64) by (bit_vector)
                requires (cpu as u64) < 64u64;
        }
        Some(b)
    } else {
        None
    }
}

pub const fn should_start_gp(gp_seq: u64, requested: u64) -> (ok: bool)
    ensures
        ok <==> (!spec_seq_in_progress(gp_seq) && !spec_seq_ge(gp_seq, requested)),
{
    !seq_in_progress(gp_seq) && !seq_ge(gp_seq, requested)
}

/// Compute `(next_gp_seq, next_qs_pending)` when starting a grace period.
pub const fn start_gp_step(gp_seq: u64, online: u64) -> (res: (u64, u64))
    requires
        !spec_seq_in_progress(gp_seq),
    ensures
        online == 0u64 ==> (res.0 == gp_seq.wrapping_add(2) && res.1 == 0u64
            && !spec_seq_in_progress(res.0)),
        online != 0u64 ==> (res.0 == gp_seq.wrapping_add(1) && res.1 == online
            && spec_seq_in_progress(res.0) && (res.1 & !online) == 0u64 && res.1 != 0u64),
{
    let s1 = gp_seq.wrapping_add(1);
    let s2 = gp_seq.wrapping_add(2);
    proof {
        lemma_u64_wrap_add_bv(gp_seq, 1u64);
        lemma_u64_wrap_add_bv(gp_seq, 2u64);
        assert((add(gp_seq, 1u64) & 1u64) == 1u64
            && (add(gp_seq, 2u64) & 1u64) == 0u64)
            by (bit_vector)
            requires (gp_seq & 1u64) == 0u64;
        assert((online & !online) == 0u64) by (bit_vector);
    }
    if online == 0 {
        (s2, 0)
    } else {
        (s1, online)
    }
}

/// Clear `bit` from `pending` while a grace period may be in progress.
/// Returns `(next_gp_seq, next_pending, gp_ended)`.
pub const fn clear_pending_step(gp_seq: u64, pending: u64, bit: u64) -> (res: (u64, u64, bool))
    ensures
        !spec_seq_in_progress(gp_seq) ==> (res.0 == gp_seq && res.1 == pending && !res.2),
        spec_seq_in_progress(gp_seq) ==> (
            (pending & !bit) == 0u64 ==> (
                res.0 == gp_seq.wrapping_add(1) && res.1 == 0u64 && res.2
                && !spec_seq_in_progress(res.0)
            )
        ),
        spec_seq_in_progress(gp_seq) ==> (
            (pending & !bit) != 0u64 ==> (
                res.0 == gp_seq && res.1 == (pending & !bit) && !res.2
                && spec_seq_in_progress(res.0) && res.1 != 0u64
            )
        ),
{
    if !seq_in_progress(gp_seq) {
        (gp_seq, pending, false)
    } else {
        let left = pending & !bit;
        if left == 0 {
            let s1 = gp_seq.wrapping_add(1);
            proof {
                lemma_u64_wrap_add_bv(gp_seq, 1u64);
                assert((add(gp_seq, 1u64) & 1u64) == 0u64) by (bit_vector)
                    requires (gp_seq & 1u64) != 0u64;
            }
            (s1, 0, true)
        } else {
            (gp_seq, left, false)
        }
    }
}

/// Pure RCU grace-period state machine model matching `RcuState`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RcuMachine {
    pub gp_seq: u64,
    pub qs_pending: u64,
    pub online: u64,
    pub requested: u64,
}

impl RcuMachine {
    pub open spec fn wf(&self) -> bool {
        (!spec_seq_in_progress(self.gp_seq) ==> self.qs_pending == 0u64)
            && (spec_seq_in_progress(self.gp_seq) ==> (
                (self.qs_pending & !self.online) == 0u64 && self.qs_pending != 0u64
            ))
    }

    pub open spec fn completed_gps(&self) -> nat {
        spec_completed_gps(self.gp_seq)
    }

    pub open spec fn started_gps(&self) -> nat {
        spec_started_gps(self.gp_seq)
    }

    pub const fn new() -> (m: Self)
        ensures
            m.wf(),
            !spec_seq_in_progress(m.gp_seq),
            m.gp_seq == 0u64,
            m.completed_gps() == 0,
            m.started_gps() == 0,
    {
        proof {
            assert((0u64 & 1u64) == 0u64 && (0u64 >> 1u64) == 0u64) by (bit_vector);
        }
        RcuMachine {
            gp_seq: 0,
            qs_pending: 0,
            online: 0,
            requested: 0,
        }
    }

    pub fn get_state(&mut self) -> (cookie: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).gp_seq == old(self).gp_seq,
            final(self).qs_pending == old(self).qs_pending,
            final(self).online == old(self).online,
            cookie == spec_seq_snap(old(self).gp_seq),
            !spec_seq_ge(final(self).gp_seq, cookie),
    {
        let snap = seq_snap(self.gp_seq);
        if snap > self.requested {
            self.requested = snap;
        }
        proof {
            lemma_cookie_requires_full_gp(self.gp_seq);
        }
        snap
    }

    pub const fn poll_state(&self, cookie: u64) -> (ready: bool)
        ensures
            ready == spec_seq_ge(self.gp_seq, cookie),
    {
        seq_ge(self.gp_seq, cookie)
    }

    pub fn maybe_start_gp(&mut self) -> (started: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).online == old(self).online,
            started ==> !spec_seq_in_progress(old(self).gp_seq),
            (started && old(self).online == 0u64) ==> (
                final(self).gp_seq == old(self).gp_seq.wrapping_add(2)
                && !spec_seq_in_progress(final(self).gp_seq)
            ),
            (started && old(self).online != 0u64) ==> (
                final(self).gp_seq == old(self).gp_seq.wrapping_add(1)
                && spec_seq_in_progress(final(self).gp_seq)
                && final(self).qs_pending == old(self).online
            ),
            !started ==> *final(self) == *old(self),
    {
        let s = self.gp_seq;
        let started = should_start_gp(s, self.requested);
        if started {
            let (ns, np) = start_gp_step(s, self.online);
            self.gp_seq = ns;
            self.qs_pending = np;
        }
        started
    }

    pub fn note_qs(&mut self, cpu: usize) -> (ended: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).online == old(self).online,
            cpu >= MAX_CPUS ==> (!ended && *final(self) == *old(self)),
            ended ==> (
                spec_seq_in_progress(old(self).gp_seq)
                && !spec_seq_in_progress(final(self).gp_seq)
                && final(self).gp_seq == old(self).gp_seq.wrapping_add(1)
                && final(self).qs_pending == 0u64
            ),
    {
        let Some(bit) = cpu_bit(cpu) else {
            return false;
        };
        if (self.qs_pending & bit) == 0 {
            return false;
        }
        let (ns, np, ended) = clear_pending_step(self.gp_seq, self.qs_pending, bit);
        proof {
            let old_p = self.qs_pending;
            let online = self.online;
            assert((old_p & !online) == 0u64 ==> ((old_p & !bit) & !online) == 0u64)
                by (bit_vector);
        }
        self.gp_seq = ns;
        self.qs_pending = np;
        ended
    }

    pub fn cpu_online(&mut self, cpu: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).gp_seq == old(self).gp_seq,
            final(self).qs_pending == old(self).qs_pending,
            cpu < MAX_CPUS ==> final(self).online == (old(self).online | (1u64 << (cpu as u64))),
            cpu >= MAX_CPUS ==> final(self).online == old(self).online,
    {
        let Some(bit) = cpu_bit(cpu) else {
            return;
        };
        let old_online = self.online;
        let new_online = old_online | bit;
        proof {
            let p = self.qs_pending;
            assert((p & !old_online) == 0u64 ==> (p & !(old_online | bit)) == 0u64)
                by (bit_vector);
        }
        self.online = new_online;
    }

    pub fn cpu_offline(&mut self, cpu: usize) -> (ended: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            cpu >= MAX_CPUS ==> (!ended && *final(self) == *old(self)),
            cpu < MAX_CPUS ==> final(self).online == (old(self).online & !(1u64 << (cpu as u64))),
            ended ==> (
                spec_seq_in_progress(old(self).gp_seq)
                && !spec_seq_in_progress(final(self).gp_seq)
                && final(self).gp_seq == old(self).gp_seq.wrapping_add(1)
                && final(self).qs_pending == 0u64
            ),
    {
        let Some(bit) = cpu_bit(cpu) else {
            return false;
        };
        let old_online = self.online;
        let new_online = old_online & !bit;
        let (ns, np, ended) = clear_pending_step(self.gp_seq, self.qs_pending, bit);
        proof {
            let old_p = self.qs_pending;
            assert((old_p & !old_online) == 0u64
                ==> ((old_p & !bit) & !(old_online & !bit)) == 0u64)
                by (bit_vector);
        }
        self.online = new_online;
        self.gp_seq = ns;
        self.qs_pending = np;
        ended
    }
}

proof fn lemma_u64_wrap_add_bv(a: u64, d: u64)
    ensures
        a.wrapping_add(d) == add(a, d),
{
    assert((a + d <= 0xffff_ffff_ffff_ffffu64 ==> add(a, d) == a + d)
        && (a + d > 0xffff_ffff_ffff_ffffu64 ==> add(a, d) == a + d - 0x1_0000_0000_0000_0000))
        by (bit_vector);
}

proof fn lemma_u64_wrap_sub_bv(a: u64, b: u64)
    ensures
        a.wrapping_sub(b) == sub(a, b),
        (a.wrapping_sub(b) as i64) >= 0i64 <==> (sub(a, b) <= 0x7fff_ffff_ffff_ffffu64),
{
    assert((a >= b ==> sub(a, b) == a - b)
        && (a < b ==> sub(a, b) == a + 0x1_0000_0000_0000_0000 - b))
        by (bit_vector);
    assert(((sub(a, b) as i64) >= 0i64) <==> (sub(a, b) <= 0x7fff_ffff_ffff_ffffu64))
        by (bit_vector);
}

/// Started vs completed grace-period count invariant.
pub proof fn lemma_started_completed_ordering(s: u64)
    ensures
        spec_completed_gps(s) <= spec_started_gps(s),
        spec_started_gps(s) <= spec_completed_gps(s) + 1,
        !spec_seq_in_progress(s) <==> (spec_started_gps(s) == spec_completed_gps(s)),
        spec_seq_in_progress(s) <==> (spec_started_gps(s) == spec_completed_gps(s) + 1),
        s < u64::MAX ==> (
            spec_completed_gps(s.wrapping_add(1)) == (if spec_seq_in_progress(s) { spec_completed_gps(s) + 1 } else { spec_completed_gps(s) })
            && spec_started_gps(s.wrapping_add(1)) == (if !spec_seq_in_progress(s) { spec_started_gps(s) + 1 } else { spec_started_gps(s) })
        ),
{
    assert(((s & 1u64) == 0u64 || (s & 1u64) == 1u64)) by (bit_vector);
    if s < u64::MAX {
        lemma_u64_wrap_add_bv(s, 1u64);
        assert(((s & 1u64) == 0u64 ==> (add(s, 1u64) >> 1u64) == (s >> 1u64) && (add(s, 1u64) & 1u64) == 1u64)
            && ((s & 1u64) == 1u64 ==> (add(s, 1u64) >> 1u64) == (s >> 1u64) + 1u64 && (add(s, 1u64) & 1u64) == 0u64))
            by (bit_vector)
            requires s < 0xffff_ffff_ffff_ffffu64;
    }
}

/// Wraparound-safe cookie contract: a cookie from `seq_snap(s0)` never finishes
/// before a full new grace period completes after `s0`.
pub proof fn lemma_cookie_requires_full_gp(s0: u64)
    ensures
        ({
            let ck = spec_seq_snap(s0);
            let s1 = s0.wrapping_add(1);
            let s2 = s0.wrapping_add(2);
            let s3 = s0.wrapping_add(3);
            !spec_seq_ge(s0, ck)
                && (!spec_seq_in_progress(s0) ==> (!spec_seq_ge(s1, ck) && spec_seq_ge(s2, ck)))
                && (spec_seq_in_progress(s0) ==> (!spec_seq_ge(s1, ck) && !spec_seq_ge(s2, ck) && spec_seq_ge(s3, ck)))
        }),
{
    let ck = spec_seq_snap(s0);
    let s1 = s0.wrapping_add(1);
    let s2 = s0.wrapping_add(2);
    let s3 = s0.wrapping_add(3);
    lemma_u64_wrap_add_bv(s0, 1u64);
    lemma_u64_wrap_add_bv(s0, 2u64);
    lemma_u64_wrap_add_bv(s0, 3u64);
    lemma_u64_wrap_sub_bv(s0, ck);
    lemma_u64_wrap_sub_bv(s1, ck);
    lemma_u64_wrap_sub_bv(s2, ck);
    lemma_u64_wrap_sub_bv(s3, ck);
    assert(ck == (add(s0, 3u64) & !1u64));
    assert(sub(s0, ck) > 0x7fff_ffff_ffff_ffffu64
        && ((s0 & 1u64) == 0u64 ==> (sub(s1, ck) > 0x7fff_ffff_ffff_ffffu64 && sub(s2, ck) == 0u64))
        && ((s0 & 1u64) != 0u64 ==> (sub(s1, ck) > 0x7fff_ffff_ffff_ffffu64 && sub(s2, ck) > 0x7fff_ffff_ffff_ffffu64 && sub(s3, ck) == 0u64)))
        by (bit_vector)
        requires
            ck == (add(s0, 3u64) & !1u64),
            s1 == add(s0, 1u64),
            s2 == add(s0, 2u64),
            s3 == add(s0, 3u64);
}

/// Callback batch completion invariant: any batch of callbacks whose cookies were
/// captured at times `t_i <= s_batch` (within half the 64-bit window) becomes
/// completely ready once `gp_seq` reaches `spec_seq_snap(s_batch)`.
pub proof fn lemma_callback_batch_completion(s_batch: u64, gp_seq: u64, cookies: Seq<u64>, capture_seqs: Seq<u64>)
    requires
        cookies.len() == capture_seqs.len(),
        s_batch < 0x4000_0000_0000_0000u64,
        gp_seq < 0x4000_0000_0000_0000u64,
        forall|i: int| 0 <= i < capture_seqs.len() ==> (
            #[trigger] capture_seqs[i] <= s_batch && #[trigger] cookies[i] == spec_seq_snap(capture_seqs[i])
        ),
        spec_seq_ge(gp_seq, spec_seq_snap(s_batch)),
    ensures
        forall|i: int| 0 <= i < cookies.len() ==> spec_seq_ge(gp_seq, #[trigger] cookies[i]),
{
    assert forall|i: int| 0 <= i < cookies.len() implies spec_seq_ge(gp_seq, #[trigger] cookies[i]) by {
        let ti = capture_seqs[i];
        let ci = cookies[i];
        let cs = spec_seq_snap(s_batch);
        lemma_u64_wrap_add_bv(ti, 3u64);
        lemma_u64_wrap_add_bv(s_batch, 3u64);
        lemma_u64_wrap_sub_bv(gp_seq, cs);
        lemma_u64_wrap_sub_bv(gp_seq, ci);
        assert((add(ti, 3u64) & !1u64) <= (add(s_batch, 3u64) & !1u64)
            && (sub(gp_seq, cs) <= 0x7fff_ffff_ffff_ffffu64 ==> sub(gp_seq, ci) <= 0x7fff_ffff_ffff_ffffu64))
            by (bit_vector)
            requires
                ti <= s_batch,
                s_batch < 0x4000_0000_0000_0000u64,
                gp_seq < 0x4000_0000_0000_0000u64,
                ci == (add(ti, 3u64) & !1u64),
                cs == (add(s_batch, 3u64) & !1u64);
    };
}

/// When a grace period is in progress and a sequence of quiescent states covers
/// every pending CPU bit (`(pending & !qs_mask) == 0`), the grace period ends
/// and `completed_gps` advances by 1.
pub proof fn lemma_qs_mask_completes_gp(gp_seq: u64, pending: u64, qs_mask: u64)
    requires
        spec_seq_in_progress(gp_seq),
        gp_seq < u64::MAX,
        (pending & !qs_mask) == 0u64,
    ensures
        !spec_seq_in_progress(gp_seq.wrapping_add(1)),
        spec_completed_gps(gp_seq.wrapping_add(1)) == spec_completed_gps(gp_seq) + 1,
        spec_started_gps(gp_seq.wrapping_add(1)) == spec_completed_gps(gp_seq.wrapping_add(1)),
{
    lemma_started_completed_ordering(gp_seq);
    lemma_u64_wrap_add_bv(gp_seq, 1u64);
    assert((add(gp_seq, 1u64) & 1u64) == 0u64) by (bit_vector)
        requires (gp_seq & 1u64) != 0u64;
    lemma_started_completed_ordering(gp_seq.wrapping_add(1));
}

struct_with_invariants! {
    pub struct RcuState {
        gp_seq: AtomicU64<_, (), _>,
        /// CPUs that still owe a quiescent state for the grace period in progress.
        qs_pending: AtomicU64<_, (), _>,
        /// CPUs a grace period must wait for.
        online: AtomicU64<_, (), _>,
        /// A grace period has been asked for and not yet started.
        requested: AtomicU64<_, (), _>,
        lock: RawSpinLock,
    }

    pub closed spec fn wf(&self) -> bool {
        invariant on gp_seq is (v: u64, g: ()) { true }
        invariant on qs_pending is (v: u64, g: ()) { true }
        invariant on online is (v: u64, g: ()) { true }
        invariant on requested is (v: u64, g: ()) { true }
    }
}

impl RcuState {
    pub const fn new() -> (r: RcuState)
        ensures
            r.wf(),
    {
        let m = RcuMachine::new();
        RcuState {
            gp_seq: AtomicU64::new(Ghost(()), m.gp_seq, Tracked(())),
            qs_pending: AtomicU64::new(Ghost(()), m.qs_pending, Tracked(())),
            online: AtomicU64::new(Ghost(()), m.online, Tracked(())),
            requested: AtomicU64::new(Ghost(()), m.requested, Tracked(())),
            lock: RawSpinLock::new(),
        }
    }

    pub fn gp_seq(&self) -> (s: u64)
        requires
            self.wf(),
    {
        atomic_with_ghost!(&self.gp_seq => load(); ghost g => {})
    }

    /// `get_state_synchronize_rcu()`, and records that a grace period is
    /// wanted.
    pub fn get_state(&self) -> (cookie: u64)
        requires
            self.wf(),
        ensures
            !spec_seq_in_progress(cookie),
    {
        let snap = seq_snap(self.gp_seq());
        let _ = atomic_with_ghost!(&self.requested => fetch_max(snap); ghost g => {});
        snap
    }

    /// `poll_state_synchronize_rcu()`.
    pub fn poll_state(&self, cookie: u64) -> (ready: bool)
        requires
            self.wf(),
    {
        seq_ge(self.gp_seq(), cookie)
    }

    /// Is a grace period needed and not running? Start one: every online CPU
    /// now owes a quiescent state. Returns true if one started.
    pub fn maybe_start_gp(&self) -> (started: bool)
        requires
            self.wf(),
    {
        let flags = hooks::call_op(HookOp::IrqSavePreemptDisable);
        let (tok, perm) = self.lock.lock_tok();
        let s = atomic_with_ghost!(&self.gp_seq => load(); ghost g => {});
        let want = atomic_with_ghost!(&self.requested => load(); ghost g => {});
        let started = should_start_gp(s, want);
        if started {
            let online = atomic_with_ghost!(&self.online => load(); ghost g => {});
            let (next_s, next_pending) = start_gp_step(s, online);
            atomic_with_ghost!(&self.qs_pending => store(next_pending); ghost g => {});
            atomic_with_ghost!(&self.gp_seq => store(next_s); ghost g => {});
        }
        self.lock.unlock_tok(tok, perm);
        let _ = hooks::call_op(HookOp::IrqRestorePreemptEnable { flags });
        started
    }

    /// `rcu_qs()` plus `rcu_report_qs_rdp()`: this CPU has passed a quiescent
    /// state. Returns true if that ended the grace period.
    pub fn note_qs(&self, cpu: usize) -> (ended: bool)
        requires
            self.wf(),
        ensures
            cpu >= MAX_CPUS ==> !ended,
    {
        let bit = match cpu_bit(cpu) {
            Some(b) => b,
            None => return false,
        };
        if (atomic_with_ghost!(&self.qs_pending => load(); ghost g => {}) & bit) == 0 {
            return false;
        }
        let flags = hooks::call_op(HookOp::IrqSavePreemptDisable);
        let (tok, perm) = self.lock.lock_tok();
        let ended = self.clear_locked(bit, Ghost(tok@));
        self.lock.unlock_tok(tok, perm);
        let _ = hooks::call_op(HookOp::IrqRestorePreemptEnable { flags });
        ended
    }

    fn clear_locked(&self, bit: u64, _lock_held: Ghost<ticket_proto::holder<(), TrueInv>>) -> (ended: bool)
        requires
            self.wf(),
    {
        let s = atomic_with_ghost!(&self.gp_seq => load(); ghost g => {});
        if !seq_in_progress(s) {
            return false;
        }
        let prev = atomic_with_ghost!(&self.qs_pending => fetch_and(!bit); ghost g => {});
        let (next_s, _left, ended) = clear_pending_step(s, prev, bit);
        if ended && atomic_with_ghost!(&self.qs_pending => load(); ghost g => {}) == 0 {
            atomic_with_ghost!(&self.gp_seq => store(next_s); ghost g => {});
            return true;
        }
        false
    }

    /// A CPU comes online: grace periods starting from now wait for it.
    pub fn cpu_online(&self, cpu: usize)
        requires
            self.wf(),
    {
        let bit = match cpu_bit(cpu) {
            Some(b) => b,
            None => return,
        };
        let flags = hooks::call_op(HookOp::IrqSavePreemptDisable);
        let (tok, perm) = self.lock.lock_tok();
        let _ = atomic_with_ghost!(&self.online => fetch_or(bit); ghost g => {});
        self.lock.unlock_tok(tok, perm);
        let _ = hooks::call_op(HookOp::IrqRestorePreemptEnable { flags });
    }

    /// A CPU goes offline: no grace period waits for it any more, including
    /// the one in progress. Returns true if that ended it.
    pub fn cpu_offline(&self, cpu: usize) -> (ended: bool)
        requires
            self.wf(),
        ensures
            cpu >= MAX_CPUS ==> !ended,
    {
        let bit = match cpu_bit(cpu) {
            Some(b) => b,
            None => return false,
        };
        let flags = hooks::call_op(HookOp::IrqSavePreemptDisable);
        let (tok, perm) = self.lock.lock_tok();
        let _ = atomic_with_ghost!(&self.online => fetch_and(!bit); ghost g => {});
        let ended = self.clear_locked(bit, Ghost(tok@));
        self.lock.unlock_tok(tok, perm);
        let _ = hooks::call_op(HookOp::IrqRestorePreemptEnable { flags });
        ended
    }

    pub fn online_mask(&self) -> (m: u64)
        requires
            self.wf(),
    {
        atomic_with_ghost!(&self.online => load(); ghost g => {})
    }

    pub fn pending_mask(&self) -> (m: u64)
        requires
            self.wf(),
    {
        atomic_with_ghost!(&self.qs_pending => load(); ghost g => {})
    }
}

} // verus!
