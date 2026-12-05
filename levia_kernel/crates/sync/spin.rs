// SPDX-License-Identifier: Apache-2.0
//! Ticket spinlocks: `arch_spinlock_t` as arm64 had it before qspinlock, and
//! the right shape for eight CPUs -- FIFO, so no CPU starves, one cache line.
//!
//! `SpinLock<T>` owns what it protects, so the compiler rather than a comment
//! enforces "hold the lock to touch this". Taking one disables preemption, as
//! `spin_lock()` does, because a task preempted while holding a spinlock
//! makes every other CPU spin for a whole time slice; `lock_irqsave()` masks
//! interrupts as well, for data an interrupt handler also touches. Every
//! acquisition goes through lockdep with the lock's class.
use crate::hooks::{self, AtomicU64Cell, HookOp};
use crate::lockdep::{self, LockClass};
pub use crate::mutex::{LockInv, TrueInv};
#[cfg(not(verus_keep_ghost))]
use crate::vshim::*;
use core::ops::{Deref, DerefMut};
#[cfg(verus_keep_ghost)]
use verus_state_machines_macros::tokenized_state_machine;
#[cfg(verus_keep_ghost)]
use vstd::atomic_ghost::*;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::cell::pcell::{PCell, PointsTo};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::{tokenized_state_machine, verus};

verus! {

/// Packed 32-bit ticket-spinlock word: low 16 bits = `owner`, high 16 bits = `next`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TicketWord {
    pub word: u32,
}

impl TicketWord {
    pub open spec fn spec_owner(w: u32) -> u16 {
        (w & 0xffffu32) as u16
    }

    pub open spec fn spec_next(w: u32) -> u16 {
        (w >> 16u32) as u16
    }

    pub open spec fn spec_pack(owner: u16, next: u16) -> u32 {
        (((next as u32) << 16u32) | (owner as u32))
    }

    pub open spec fn spec_is_locked(w: u32) -> bool {
        Self::spec_next(w) != Self::spec_owner(w)
    }

    pub open spec fn spec_waiters(w: u32) -> u16 {
        Self::spec_next(w).wrapping_sub(Self::spec_owner(w))
    }

    pub const fn new(word: u32) -> (s: Self)
        ensures
            s.word == word,
    {
        TicketWord { word }
    }

    pub const fn from_parts(owner: u16, next: u16) -> (s: Self)
        ensures
            s.word == Self::spec_pack(owner, next),
            Self::spec_owner(s.word) == owner,
            Self::spec_next(s.word) == next,
    {
        let w = ((next as u32) << 16) | (owner as u32);
        proof {
            assert((w & 0xffffu32) as u16 == owner && (w >> 16u32) as u16 == next)
                by (bit_vector)
                requires w == (((next as u32) << 16u32) | (owner as u32));
        }
        TicketWord { word: w }
    }

    pub const fn owner(self) -> (o: u16)
        ensures
            o == Self::spec_owner(self.word),
    {
        let w = self.word;
        #[verifier::truncate]
        let o = w as u16;
        proof {
            assert((w as u16) == ((w & 0xffffu32) as u16)) by (bit_vector);
        }
        o
    }

    pub const fn next_ticket(self) -> (n: u16)
        ensures
            n == Self::spec_next(self.word),
    {
        (self.word >> 16) as u16
    }

    pub const fn is_locked(self) -> (locked: bool)
        ensures
            locked == Self::spec_is_locked(self.word),
    {
        self.next_ticket() != self.owner()
    }

    pub const fn waiters(self) -> (cnt: u16)
        ensures
            cnt == Self::spec_waiters(self.word),
            (cnt == 0u16) <==> !Self::spec_is_locked(self.word),
    {
        self.next_ticket().wrapping_sub(self.owner())
    }

    /// Try acquiring an uncontended ticket lock (`next == owner`).
    pub const fn try_acquire(self) -> (res: Option<Self>)
        ensures
            res.is_some() <==> !Self::spec_is_locked(self.word),
            res.is_some() ==> ({
                let nw = res.unwrap().word;
                nw == self.word.wrapping_add(1u32 << 16u32)
                    && Self::spec_owner(nw) == Self::spec_owner(self.word)
                    && Self::spec_next(nw) == Self::spec_next(self.word).wrapping_add(1)
                    && Self::spec_is_locked(nw)
                    && Self::spec_waiters(nw) == 1u16
            }),
    {
        if self.next_ticket() != self.owner() {
            None
        } else {
            let w = self.word;
            let nw = w.wrapping_add(1u32 << 16);
            proof {
                lemma_ticket_hi_inc(w, nw);
                let n1 = Self::spec_next(nw);
                let o1 = Self::spec_owner(nw);
                assert(n1 == Self::spec_next(w).wrapping_add(1));
                assert(n1 != o1) by (bit_vector)
                    requires
                        o1 == ((w & 0xffffu32) as u16),
                        ((w >> 16u32) as u16) == o1,
                        n1 == add((w >> 16u32) as u16, 1u16);
                lemma_u16_sub_bv(n1, o1);
                assert(sub(n1, o1) == 1u16) by (bit_vector)
                    requires
                        o1 == ((w & 0xffffu32) as u16),
                        ((w >> 16u32) as u16) == o1,
                        n1 == add((w >> 16u32) as u16, 1u16);
            }
            Some(TicketWord { word: nw })
        }
    }

    /// Model `fetch_add(1 << 16)` ticket issuance: returns `(new_word, my_ticket)`.
    pub const fn issue_ticket(self) -> (res: (Self, u16))
        ensures
            res.1 == Self::spec_next(self.word),
            Self::spec_owner(res.0.word) == Self::spec_owner(self.word),
            Self::spec_next(res.0.word) == Self::spec_next(self.word).wrapping_add(1),
            Self::spec_waiters(self.word) < u16::MAX ==> (
                Self::spec_is_locked(res.0.word)
                && Self::spec_waiters(res.0.word) == Self::spec_waiters(self.word) + 1
            ),
    {
        let w = self.word;
        let ticket = self.next_ticket();
        let nw = w.wrapping_add(1u32 << 16);
        proof {
            lemma_ticket_hi_inc(w, nw);
            let n0 = Self::spec_next(w);
            let o0 = Self::spec_owner(w);
            let n1 = Self::spec_next(nw);
            let o1 = Self::spec_owner(nw);
            lemma_u16_sub_bv(n0, o0);
            lemma_u16_sub_bv(n1, o1);
            assert(sub(n0, o0) < 0xffffu16 ==> (n1 != o1 && sub(n1, o1) == sub(n0, o0) + 1u16))
                by (bit_vector)
                requires o1 == o0, n1 == add(n0, 1u16);
        }
        (TicketWord { word: nw }, ticket)
    }

    /// Replace only the low `owner` half without touching or carrying into `next`.
    pub const fn with_owner(self, owner: u16) -> (res: Self)
        ensures
            Self::spec_owner(res.word) == owner,
            Self::spec_next(res.word) == Self::spec_next(self.word),
            (owner == Self::spec_owner(self.word).wrapping_add(1)
                && Self::spec_waiters(self.word) > 0)
                ==> (Self::spec_waiters(res.word) == Self::spec_waiters(self.word) - 1
                    && (Self::spec_is_locked(res.word) <==> Self::spec_waiters(self.word) > 1)),
    {
        let w = self.word;
        let nw = (w & 0xffff_0000) | (owner as u32);
        proof {
            let o0 = Self::spec_owner(w);
            let n0 = Self::spec_next(w);
            let o1 = Self::spec_owner(nw);
            let n1 = Self::spec_next(nw);
            assert((((((w & 0xffff_0000u32) | (owner as u32)) & 0xffffu32) as u16) == owner)
                && (((((w & 0xffff_0000u32) | (owner as u32)) >> 16u32) as u16) == ((w >> 16u32) as u16)))
                by (bit_vector);
            assert(o1 == owner && n1 == n0);
            lemma_u16_add1_bv(o0);
            lemma_u16_sub_bv(n0, o0);
            lemma_u16_sub_bv(n1, o1);
            assert((owner == add(o0, 1u16) && sub(n0, o0) > 0u16)
                ==> sub(n1, o1) == sub(n0, o0) - 1u16)
                by (bit_vector)
                requires n1 == n0, o1 == owner;
        }
        TicketWord { word: nw }
    }
}

proof fn lemma_u16_add1_bv(a: u16)
    ensures
        a.wrapping_add(1u16) == add(a, 1u16),
{
    assert((a < 0xffffu16 ==> add(a, 1u16) == a + 1u16)
        && (a == 0xffffu16 ==> add(a, 1u16) == 0u16))
        by (bit_vector);
}

proof fn lemma_u16_sub_bv(a: u16, b: u16)
    ensures
        a.wrapping_sub(b) == sub(a, b),
{
    assert((a >= b ==> sub(a, b) == a - b)
        && (a < b ==> sub(a, b) == a + 0x10000 - b))
        by (bit_vector);
}

proof fn lemma_ticket_hi_inc(w: u32, nw: u32)
    requires
        nw == w.wrapping_add(1u32 << 16),
    ensures
        TicketWord::spec_owner(nw) == TicketWord::spec_owner(w),
        TicketWord::spec_next(nw) == TicketWord::spec_next(w).wrapping_add(1),
        TicketWord::spec_next(nw) == add(TicketWord::spec_next(w), 1u16),
{
    assert((1u32 << 16u32) == 0x1_0000u32) by (bit_vector);
    assert((w < 0xffff_0000u32 ==> add(w, 0x1_0000u32) == w + 0x1_0000u32)
        && (w >= 0xffff_0000u32 ==> add(w, 0x1_0000u32) == w - 0xffff_0000u32))
        by (bit_vector);
    assert(nw == add(w, 0x1_0000u32));
    assert(((nw & 0xffffu32) as u16) == ((w & 0xffffu32) as u16)
        && ((nw >> 16u32) as u16) == add((w >> 16u32) as u16, 1u16))
        by (bit_vector)
        requires nw == add(w, 0x1_0000u32);
    lemma_u16_add1_bv(TicketWord::spec_next(w));
}

pub proof fn lemma_ticket_fifo_serving(base_owner: u16, i: u16, served: u16)
    requires
        i < u16::MAX,
        served < u16::MAX,
    ensures
        (base_owner.wrapping_add(served) == base_owner.wrapping_add(i)) <==> (served == i),
{
    assert((base_owner + served <= 0xffff ==> add(base_owner, served) == base_owner + served)
        && (base_owner + served > 0xffff ==> add(base_owner, served) == base_owner + served - 0x10000)
        && (base_owner + i <= 0xffff ==> add(base_owner, i) == base_owner + i)
        && (base_owner + i > 0xffff ==> add(base_owner, i) == base_owner + i - 0x10000))
        by (bit_vector);
    assert((add(base_owner, served) == add(base_owner, i)) <==> (served == i))
        by (bit_vector);
}

tokenized_state_machine! {
    #[verifier::reject_recursive_types_in_ground_variants(T)]
    ticket_proto<T, I: LockInv<T>> {
        fields {
            #[sharding(constant)]
            pub cell_id: CellId,
            #[sharding(variable)]
            pub word: u32,
            #[sharding(option)]
            pub holder: Option<u32>,
            #[sharding(storage_option)]
            pub storage: Option<PointsTo<T>>,
            #[sharding(constant)]
            pub _inv: core::marker::PhantomData<I>,
        }
        init! {
            initialize(cell_id: CellId, perm: PointsTo<T>) {
                require(perm.id() == cell_id && I::inv(perm.value()));
                init cell_id = cell_id;
                init word = 0u32;
                init holder = Option::None;
                init storage = Option::Some(perm);
                init _inv = core::marker::PhantomData;
            }
        }
        transition! {
            acquire_uncontended(nw: u32) {
                require(TicketWord::spec_next(pre.word) == TicketWord::spec_owner(pre.word));
                require(nw == pre.word.wrapping_add(1u32 << 16u32));
                birds_eye let p = pre.storage.unwrap();
                withdraw storage -= Some(p);
                assert(p.id() == pre.cell_id && I::inv(p.value()));
                update word = nw;
                add holder += Some(nw);
            }
        }
        transition! {
            release(w: u32, nw: u32, p: PointsTo<T>) {
                remove holder -= Some(w);
                require(p.id() == pre.cell_id && I::inv(p.value()));
                require(TicketWord::spec_owner(nw) == TicketWord::spec_owner(pre.word).wrapping_add(1u16));
                require(TicketWord::spec_next(nw) == TicketWord::spec_next(pre.word));
                deposit storage += Some(p);
                update word = nw;
            }
        }
        property! {
            holder_implies_locked(w: u32) {
                have holder >= Some(w);
                assert(pre.word == w && TicketWord::spec_is_locked(pre.word));
            }
        }
        #[invariant] pub fn inv(&self) -> bool {
            let o = TicketWord::spec_owner(self.word);
            let n = TicketWord::spec_next(self.word);
            &&& (self.holder.is_some() <==> (n == o.wrapping_add(1u16)))
            &&& (self.holder.is_some() ==> self.holder.unwrap() == self.word)
            &&& (self.holder.is_none() ==> n == o)
            &&& (self.holder.is_some() ==> self.storage.is_none())
            &&& (self.holder.is_none() ==> (
                self.storage.is_some()
                && self.storage.unwrap().id() == self.cell_id
                && I::inv(self.storage.unwrap().value())
            ))
        }
        #[inductive(initialize)] fn init_ind(post: Self, cell_id: CellId, perm: PointsTo<T>) {
            assert((0u32 & 0xffffu32) == 0u32 && (0u32 >> 16u32) == 0u32) by (bit_vector);
        }
        #[inductive(acquire_uncontended)] fn acq_ind(pre: Self, post: Self, nw: u32) {
            let pw = pre.word;
            lemma_ticket_hi_inc(pw, nw);
            let o = TicketWord::spec_owner(pw);
            let n = TicketWord::spec_next(nw);
            lemma_u16_add1_bv(o);
            assert(n == add(o, 1u16) && n != o) by (bit_vector)
                requires
                    o == ((pw & 0xffffu32) as u16),
                    ((pw >> 16u32) as u16) == o,
                    n == add(o, 1u16);
        }
        #[inductive(release)] fn rel_ind(pre: Self, post: Self, w: u32, nw: u32, p: PointsTo<T>) {
            let o1 = TicketWord::spec_owner(nw);
            let n1 = TicketWord::spec_next(nw);
            assert(o1 == n1);
        }
    }
}

struct_with_invariants! {
    #[verifier::reject_recursive_types_in_ground_variants(T)]
    pub struct RawSpinLockData<T, I: LockInv<T>> {
        /// low half: the ticket now being served; high half: the next ticket
        word: AtomicU32<_, ticket_proto::word<T, I>, _>,
        #[allow(dead_code)]
        inst: Tracked<ticket_proto::Instance<T, I>>,
    }

    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        invariant on word with (inst) is (v: u32, g: ticket_proto::word<T, I>) {
            g.instance_id() == inst@.id() && g.value() == v
        }
    }
}

pub type RawSpinLock = RawSpinLockData<(), TrueInv>;

impl<T, I: LockInv<T>> RawSpinLockData<T, I> {
    pub closed spec fn spec_id(&self) -> vstd::resource::Loc {
        self.inst@.id()
    }

    pub closed spec fn spec_cell_id(&self) -> CellId {
        self.inst@.cell_id()
    }

    pub const fn new_with_cell(_cell_id: Ghost<CellId>, Tracked(perm): Tracked<PointsTo<T>>) -> (s: Self)
        requires
            perm.id() == _cell_id@,
            I::inv(perm.value()),
        ensures
            s.spec_cell_id() == _cell_id@,
    {
        let init_word = TicketWord::from_parts(0, 0).word;
        proof {
            assert(((0u32 << 16u32) | 0u32) == 0u32) by (bit_vector);
        }
        let tracked (Tracked(inst), Tracked(word_tok), _) = ticket_proto::Instance::initialize(_cell_id@, perm, Some(perm));
        let word = AtomicU32::new(Ghost(Tracked(inst)), init_word, Tracked(word_tok));
        RawSpinLockData { word, inst: Tracked(inst) }
    }

    #[inline]
    pub fn try_lock_tok(&self) -> (res: Option<(Tracked<ticket_proto::holder<T, I>>, Tracked<PointsTo<T>>)>)
        ensures
            res.is_some() ==> (
                res.unwrap().0@.instance_id() == self.spec_id()
                && res.unwrap().1@.id() == self.spec_cell_id()
                && I::inv(res.unwrap().1@.value())
            ),
    {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        let w = atomic_with_ghost!(&self.word => load(); ghost g => {});
        #[cfg(not(verus_keep_ghost))]
        let w = self.word.inner.load(core::sync::atomic::Ordering::Relaxed);
        let next = match TicketWord::new(w).try_acquire() {
            Some(n) => n,
            None => return None,
        };
        #[cfg(verus_keep_ghost)]
        {
            let tracked mut tok: Option<ticket_proto::holder<T, I>> = None;
            let tracked mut perm: Option<PointsTo<T>> = None;
            let res = atomic_with_ghost!(
                &self.word => compare_exchange(w, next.word);
                update prev -> next_v;
                returning ret;
                ghost g => {
                    if ret.is_ok() {
                        let tracked (Tracked(t), _, Tracked(p)) = self.inst.borrow().acquire_uncontended(next.word, &mut g);
                        tok = Some(t);
                        perm = Some(p);
                    }
                }
            );
            match res {
                Ok(_) => Some((Tracked(tok.tracked_unwrap()), Tracked(perm.tracked_unwrap()))),
                Err(_) => None,
            }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            match self.word.inner.compare_exchange(
                w,
                next.word,
                core::sync::atomic::Ordering::Acquire,
                core::sync::atomic::Ordering::Relaxed,
            ) {
                Ok(_) => Some((Tracked::assume_new(), Tracked::assume_new())),
                Err(_) => None,
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    #[inline]
    pub fn lock_tok(&self) -> (res: (Tracked<ticket_proto::holder<T, I>>, Tracked<PointsTo<T>>))
        ensures
            res.0@.instance_id() == self.spec_id(),
            res.1@.id() == self.spec_cell_id(),
            I::inv(res.1@.value()),
    {
        proof { use_type_invariant(self); }
        // Test-and-test-and-set lock stealing via TicketWord::try_acquire().
        // Avoids FIFO ticket reservation convoys when a queued vCPU is preempted
        // by the host hypervisor (HVF under host CPU load), matching Linux's
        // PV_LOCK_STEALING motivation.
        loop
            invariant
                self.wf(),
        {
            if let Some(pair) = self.try_lock_tok() {
                return pair;
            }
            let mut spins: u32 = 0;
            while self.is_locked()
                invariant
                    self.wf(),
            {
                if spins < 64u32 {
                    spins += 1;
                    #[cfg(not(verus_keep_ghost))]
                    core::hint::spin_loop();
                } else {
                    let _ = hooks::call_op(HookOp::SpinWait);
                }
            }
        }
    }

    #[inline]
    pub fn unlock_tok(&self, Tracked(tok): Tracked<ticket_proto::holder<T, I>>, Tracked(perm): Tracked<PointsTo<T>>)
        requires
            tok.instance_id() == self.spec_id(),
            perm.id() == self.spec_cell_id(),
            I::inv(perm.value()),
    {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            let cur = atomic_with_ghost!(
                &self.word => load();
                returning ret;
                ghost g => {
                    self.inst.borrow().holder_implies_locked(tok.value(), &g, &tok);
                }
            );
            let owner = TicketWord::new(cur).owner().wrapping_add(1);
            let new_w = TicketWord::new(cur).with_owner(owner).word;
            atomic_with_ghost!(
                &self.word => store(new_w);
                ghost g => {
                    self.inst.borrow().holder_implies_locked(tok.value(), &g, &tok);
                    self.inst.borrow().release(tok.value(), new_w, perm, &mut g, tok, perm);
                }
            );
        }
        #[cfg(not(verus_keep_ghost))]
        {
            let cur = self.word.inner.load(core::sync::atomic::Ordering::Relaxed);
            let owner = TicketWord::new(cur).owner().wrapping_add(1);
            let new_w = TicketWord::new(cur).with_owner(owner).word;
            self.word.inner.store(new_w, core::sync::atomic::Ordering::Release);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn is_locked(&self) -> (locked: bool) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        let w = atomic_with_ghost!(&self.word => load(); ghost g => {});
        #[cfg(not(verus_keep_ghost))]
        let w = self.word.inner.load(core::sync::atomic::Ordering::Relaxed);
        TicketWord::new(w).is_locked()
    }
}

impl RawSpinLockData<(), TrueInv> {
    pub const fn new() -> (s: Self) {
        let (_cell, perm) = PCell::new(());
        Self::new_with_cell(Ghost(_cell.id()), perm)
    }
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct SpinLock<T, I: LockInv<T> = TrueInv> {
    raw: RawSpinLockData<T, I>,
    class: &'static LockClass,
    id: AtomicU64Cell,
    data: PCell<T>,
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct SpinGuard<'a, T> {
    lock: &'a SpinLock<T, TrueInv>,
    irq: Option<usize>,
    acq_ns: u64,
    tok: Tracked<ticket_proto::holder<T, TrueInv>>,
    perm: Tracked<PointsTo<T>>,
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct InvSpinGuard<'a, T, I: LockInv<T>> {
    lock: &'a SpinLock<T, I>,
    irq: Option<usize>,
    tok: Tracked<ticket_proto::holder<T, I>>,
    perm: Tracked<PointsTo<T>>,
    #[cfg(not(verus_keep_ghost))]
    released: bool,
}

impl<T, I: LockInv<T>> SpinLock<T, I> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.raw.spec_cell_id() == self.data.id()
    }

    pub closed spec fn spec_id(&self) -> vstd::resource::Loc {
        self.raw.spec_id()
    }

    pub closed spec fn spec_cell_id(&self) -> CellId {
        self.data.id()
    }

    pub const fn new_inv(class: &'static LockClass, data: T) -> (l: SpinLock<T, I>)
        requires
            I::inv(&data),
    {
        #[cfg(verus_keep_ghost)]
        {
            let (cell, perm) = PCell::new(data);
            let raw = RawSpinLockData::new_with_cell(Ghost(cell.id()), perm);
            SpinLock { raw, class, id: AtomicU64Cell::new(0), data: cell }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            let raw = RawSpinLockData::new_with_cell(Ghost::assume_new(), Tracked::assume_new());
            SpinLock { raw, class, id: AtomicU64Cell::new(0), data: PCell::from_inner(data) }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn lock_inv(&self) -> (g: InvSpinGuard<'_, T, I>)
        ensures
            I::inv(&g@),
    {
        proof { use_type_invariant(self); }
        lockdep::spin_enter(self.class, &self.id);
        let (tok, perm) = self.raw.lock_tok();
        InvSpinGuard {
            lock: self,
            irq: None,
            tok,
            perm,
            #[cfg(not(verus_keep_ghost))]
            released: false,
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn lock_irqsave_inv(&self) -> (g: InvSpinGuard<'_, T, I>)
        ensures
            I::inv(&g@),
    {
        proof { use_type_invariant(self); }
        let flags = lockdep::spin_irq_enter(self.class, &self.id);
        let (tok, perm) = self.raw.lock_tok();
        InvSpinGuard {
            lock: self,
            irq: Some(flags),
            tok,
            perm,
            #[cfg(not(verus_keep_ghost))]
            released: false,
        }
    }

    /// Raw leaf-lock acquisition: caller has already masked IRQs and guarantees
    /// no nested locks are acquired while held (used by per-CPU allocator magazines
    /// to avoid lockdep/vtable recursion on every `kmalloc`/`kfree`).
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn lock_raw_inv(&self) -> (g: InvSpinGuard<'_, T, I>)
        ensures
            I::inv(&g@),
    {
        proof { use_type_invariant(self); }
        let (tok, perm) = self.raw.lock_tok();
        InvSpinGuard {
            lock: self,
            irq: Some(usize::MAX),
            tok,
            perm,
            #[cfg(not(verus_keep_ghost))]
            released: false,
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn try_lock_irqsave_inv(&self) -> (res: Option<InvSpinGuard<'_, T, I>>)
        ensures
            res.is_some() ==> I::inv(&res.unwrap()@),
    {
        proof { use_type_invariant(self); }
        let flags = hooks::call_op(HookOp::IrqSavePreemptDisable);
        if let Some((tok, perm)) = self.raw.try_lock_tok() {
            let lid = hooks::lock_id_of(&self.id);
            lockdep::acquire(self.class, lockdep::Kind::Spin, lid);
            Some(InvSpinGuard {
                lock: self,
                irq: Some(flags),
                tok,
                perm,
                #[cfg(not(verus_keep_ghost))]
                released: false,
            })
        } else {
            let _ = hooks::call_op(HookOp::IrqRestorePreemptEnable { flags });
            None
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn is_locked(&self) -> (locked: bool) {
        self.raw.is_locked()
    }
}

impl<T> SpinLock<T, TrueInv> {
    pub const fn new(class: &'static LockClass, data: T) -> (l: SpinLock<T, TrueInv>) {
        Self::new_inv(class, data)
    }

    /// `spin_lock()`: preemption off while held.
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn lock(&self) -> (g: SpinGuard<'_, T>) {
        proof { use_type_invariant(self); }
        lockdep::spin_enter(self.class, &self.id);
        if lockdep::lockstat_enabled() {
            let t0 = hooks::call_op(HookOp::NowNs) as u64;
            if let Some((tok, perm)) = self.raw.try_lock_tok() {
                lockdep::lockstat_record_acquire(self.class, 0, false);
                return SpinGuard { lock: self, irq: None, acq_ns: t0, tok, perm };
            }
            let (tok, perm) = self.raw.lock_tok();
            let t1 = hooks::call_op(HookOp::NowNs) as u64;
            lockdep::lockstat_record_acquire(self.class, t1.saturating_sub(t0), true);
            return SpinGuard { lock: self, irq: None, acq_ns: t1, tok, perm };
        }
        let (tok, perm) = self.raw.lock_tok();
        SpinGuard { lock: self, irq: None, acq_ns: 0, tok, perm }
    }

    /// `spin_lock_irqsave()`: interrupts masked too, restored on drop.
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn lock_irqsave(&self) -> (g: SpinGuard<'_, T>) {
        proof { use_type_invariant(self); }
        let flags = lockdep::spin_irq_enter(self.class, &self.id);
        if lockdep::lockstat_enabled() {
            let t0 = hooks::call_op(HookOp::NowNs) as u64;
            if let Some((tok, perm)) = self.raw.try_lock_tok() {
                lockdep::lockstat_record_acquire(self.class, 0, false);
                return SpinGuard { lock: self, irq: Some(flags), acq_ns: t0, tok, perm };
            }
            let (tok, perm) = self.raw.lock_tok();
            let t1 = hooks::call_op(HookOp::NowNs) as u64;
            lockdep::lockstat_record_acquire(self.class, t1.saturating_sub(t0), true);
            return SpinGuard { lock: self, irq: Some(flags), acq_ns: t1, tok, perm };
        }
        let (tok, perm) = self.raw.lock_tok();
        SpinGuard { lock: self, irq: Some(flags), acq_ns: 0, tok, perm }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn try_lock_irqsave(&self) -> (res: Option<SpinGuard<'_, T>>) {
        proof { use_type_invariant(self); }
        let flags = hooks::call_op(HookOp::IrqSavePreemptDisable);
        if let Some((tok, perm)) = self.raw.try_lock_tok() {
            let lid = hooks::lock_id_of(&self.id);
            lockdep::acquire(self.class, lockdep::Kind::Spin, lid);
            let acq_ns = if lockdep::lockstat_enabled() {
                let t = hooks::call_op(HookOp::NowNs) as u64;
                lockdep::lockstat_record_acquire(self.class, 0, false);
                t
            } else {
                0
            };
            Some(SpinGuard { lock: self, irq: Some(flags), acq_ns, tok, perm })
        } else {
            let _ = hooks::call_op(HookOp::IrqRestorePreemptEnable { flags });
            None
        }
    }
}

impl<'a, T> SpinGuard<'a, T> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.tok@.instance_id() == self.lock.spec_id()
            && self.perm@.id() == self.lock.spec_cell_id()
    }

    pub closed spec fn view(&self) -> T {
        *self.perm@.value()
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn borrow(&self) -> (r: &T)
        ensures
            *r == self@,
    {
        proof { use_type_invariant(self); }
        self.lock.data.borrow(Tracked(self.perm.borrow()))
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn borrow_mut(&mut self) -> (r: &mut T)
        ensures
            *r == old(self)@,
            final(self)@ == *final(r),
    {
        proof { use_type_invariant(&*self); }
        self.lock.data.borrow_mut(Tracked(self.perm.borrow_mut()))
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn release_parts(
        lock: &'a SpinLock<T, TrueInv>,
        irq: Option<usize>,
        acq_ns: u64,
        tok: Tracked<ticket_proto::holder<T, TrueInv>>,
        perm: Tracked<PointsTo<T>>,
    )
        requires
            tok@.instance_id() == lock.spec_id(),
            perm@.id() == lock.spec_cell_id(),
    {
        proof { use_type_invariant(lock); }
        lock.raw.unlock_tok(tok, perm);
        if acq_ns != 0 && lockdep::lockstat_enabled() {
            let now = hooks::call_op(HookOp::NowNs) as u64;
            lockdep::lockstat_record_release(lock.class, now.saturating_sub(acq_ns));
        }
        // spin_unlock_irqrestore()'s order: release lockdep, restore interrupts,
        // then re-enable preemption so a reschedule runs with caller IRQ state.
        match irq {
            Some(f) => lockdep::spin_irq_exit(lock.class, &lock.id, f),
            None => lockdep::spin_exit(lock.class, &lock.id),
        }
    }
}

impl<'a, T, I: LockInv<T>> InvSpinGuard<'a, T, I> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.tok@.instance_id() == self.lock.spec_id()
            && self.perm@.id() == self.lock.spec_cell_id()
    }

    pub closed spec fn view(&self) -> T {
        *self.perm@.value()
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn borrow(&self) -> (r: &T)
        ensures
            *r == self@,
    {
        proof { use_type_invariant(self); }
        self.lock.data.borrow(Tracked(self.perm.borrow()))
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn borrow_mut(&mut self) -> (r: &mut T)
        ensures
            *r == old(self)@,
            final(self)@ == *final(r),
    {
        proof { use_type_invariant(&*self); }
        self.lock.data.borrow_mut(Tracked(self.perm.borrow_mut()))
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn release_parts(
        lock: &'a SpinLock<T, I>,
        irq: Option<usize>,
        tok: Tracked<ticket_proto::holder<T, I>>,
        perm: Tracked<PointsTo<T>>,
    )
        requires
            tok@.instance_id() == lock.spec_id(),
            perm@.id() == lock.spec_cell_id(),
            I::inv(perm@.value()),
    {
        proof { use_type_invariant(lock); }
        lock.raw.unlock_tok(tok, perm);
        match irq {
            Some(f) if f == usize::MAX => {}
            Some(f) => lockdep::spin_irq_exit(lock.class, &lock.id, f),
            None => lockdep::spin_exit(lock.class, &lock.id),
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn unlock(mut self)
        requires
            I::inv(&self@),
    {
        proof { use_type_invariant(&self); }
        Self::release_parts(self.lock, self.irq, self.tok, self.perm);
        #[cfg(not(verus_keep_ghost))]
        {
            self.released = true;
        }
    }
}

impl<T> Deref for SpinGuard<'_, T> {
    type Target = T;
    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn deref(&self) -> &T {
        proof { use_type_invariant(self); }
        self.lock.data.borrow(Tracked(self.perm.borrow()))
    }
}

impl<T> DerefMut for SpinGuard<'_, T> {
    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn deref_mut(&mut self) -> &mut T {
        proof { use_type_invariant(&*self); }
        self.lock.data.borrow_mut(Tracked(self.perm.borrow_mut()))
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Drop for SpinGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        Self::release_parts(self.lock, self.irq, self.acq_ns, self.tok, self.perm);
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T, I: LockInv<T>> Drop for InvSpinGuard<'_, T, I> {
    #[inline]
    fn drop(&mut self) {
        if !self.released {
            Self::release_parts(self.lock, self.irq, self.tok, self.perm);
        }
    }
}

} // verus!

// SAFETY: `SpinLock<T, I>` serialises every access to its `PCell<T>` via the
// verified `ticket_proto` protocol, so `&SpinLock<T, I>` is `Sync` when `T: Send`.
unsafe impl<T: Send, I: LockInv<T>> Sync for SpinLock<T, I> {}
// SAFETY: `SpinLock<T, I>` exclusively owns its inner `T` across moves when `T: Send`.
unsafe impl<T: Send, I: LockInv<T>> Send for SpinLock<T, I> {}
