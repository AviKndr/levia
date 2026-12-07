// SPDX-License-Identifier: Apache-2.0
//! A sleeping lock usable from crates that cannot see the scheduler: the
//! filesystems, whose operations wait for disk I/O while holding it.
//!
//! Contended lockers sleep on the lock's address through two hooks -- `wait`
//! and `wake` -- which the image implements with hashed wait queues, the
//! shape of the C's `wait_on_bit()` / `bit_waitqueue()`. The host tests'
//! default hooks yield the thread instead.
use crate::hooks::{self, AtomicU32Cell, AtomicU64Cell, HookOp};
use crate::lockdep::{self, LockClass};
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

/// Pure mutual-exclusion lock state model.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MutexState {
    pub locked: bool,
}

impl MutexState {
    pub open spec fn spec_is_locked(self) -> bool {
        self.locked
    }

    pub open spec fn spec_holders(self) -> nat {
        if self.locked { 1 } else { 0 }
    }

    pub open spec fn spec_try_lock(self) -> Option<Self> {
        if !self.locked {
            Some(MutexState { locked: true })
        } else {
            None
        }
    }

    pub open spec fn spec_unlock(self) -> Self {
        MutexState { locked: false }
    }

    pub const fn new() -> (s: Self)
        ensures
            !s.spec_is_locked(),
            s.spec_holders() == 0,
    {
        MutexState { locked: false }
    }

    pub const fn from_bool(locked: bool) -> (s: Self)
        ensures
            s.locked == locked,
    {
        MutexState { locked }
    }

    pub const fn is_locked(self) -> (ok: bool)
        ensures
            ok == self.spec_is_locked(),
    {
        self.locked
    }

    pub const fn can_wait_pass(self) -> (ok: bool)
        ensures
            ok == !self.spec_is_locked(),
    {
        !self.locked
    }

    pub const fn try_lock(self) -> (res: Option<Self>)
        ensures
            res == self.spec_try_lock(),
            res.is_some() <==> !self.spec_is_locked(),
            res.is_some() ==> (res.unwrap().spec_is_locked() && res.unwrap().spec_holders() == 1),
    {
        if !self.locked {
            Some(MutexState { locked: true })
        } else {
            None
        }
    }

    pub const fn unlock(self) -> (res: Self)
        requires
            self.spec_is_locked(),
        ensures
            res == self.spec_unlock(),
            !res.spec_is_locked(),
            res.spec_holders() == 0,
    {
        MutexState { locked: false }
    }
}

pub proof fn lemma_mutex_exclusivity(s: MutexState)
    ensures
        s.spec_holders() <= 1,
        s.spec_is_locked() ==> s.spec_try_lock().is_none(),
        !s.spec_is_locked() ==> (s.spec_try_lock().is_some()
            && s.spec_try_lock().unwrap().spec_unlock() == s),
{
}

pub trait LockInv<T> {
    spec fn inv(v: &T) -> bool;
}

pub struct TrueInv;

impl<T> LockInv<T> for TrueInv {
    open spec fn inv(_v: &T) -> bool {
        true
    }
}

tokenized_state_machine! {
    #[verifier::reject_recursive_types_in_ground_variants(T)]
    mutex_proto<T, I: LockInv<T>> {
        fields {
            #[sharding(constant)]
            pub cell_id: CellId,
            #[sharding(variable)]
            pub locked: bool,
            #[sharding(option)]
            pub holder: Option<()>,
            #[sharding(storage_option)]
            pub storage: Option<PointsTo<T>>,
            #[sharding(constant)]
            pub _inv: core::marker::PhantomData<I>,
        }
        init! {
            initialize(cell_id: CellId, perm: PointsTo<T>) {
                require(perm.id() == cell_id && I::inv(perm.value()));
                init cell_id = cell_id;
                init locked = false;
                init holder = Option::None;
                init storage = Option::Some(perm);
                init _inv = core::marker::PhantomData;
            }
        }
        transition! {
            acquire() {
                require(!pre.locked);
                birds_eye let p = pre.storage.unwrap();
                withdraw storage -= Some(p);
                assert(p.id() == pre.cell_id && I::inv(p.value()));
                update locked = true;
                add holder += Some(());
            }
        }
        transition! {
            release(p: PointsTo<T>) {
                remove holder -= Some(());
                require(p.id() == pre.cell_id && I::inv(p.value()));
                deposit storage += Some(p);
                update locked = false;
            }
        }
        property! {
            holder_implies_locked() {
                have holder >= Some(());
                assert(pre.locked);
            }
        }
        #[invariant] pub fn state_inv(&self) -> bool {
            &&& (self.locked <==> self.holder.is_some())
            &&& (self.holder.is_some() ==> self.storage.is_none())
            &&& (self.holder.is_none() ==> (
                self.storage.is_some()
                && self.storage.unwrap().id() == self.cell_id
                && I::inv(self.storage.unwrap().value())
            ))
        }
        #[inductive(initialize)] fn init_ind(post: Self, cell_id: CellId, perm: PointsTo<T>) {}
        #[inductive(acquire)] fn acq_ind(pre: Self, post: Self) {}
        #[inductive(release)] fn rel_ind(pre: Self, post: Self, p: PointsTo<T>) {}
    }
}

struct_with_invariants! {
    #[verifier::reject_recursive_types_in_ground_variants(T)]
    pub struct RawMutexData<T, I: LockInv<T>> {
        locked: AtomicBool<_, mutex_proto::locked<T, I>, _>,
        #[allow(dead_code)]
        inst: Tracked<mutex_proto::Instance<T, I>>,
    }

    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        invariant on locked with (inst) is (v: bool, g: mutex_proto::locked<T, I>) {
            g.instance_id() == inst@.id() && g.value() == v
        }
    }
}

pub type RawMutex = RawMutexData<(), TrueInv>;

impl<T, I: LockInv<T>> RawMutexData<T, I> {
    pub closed spec fn spec_id(&self) -> vstd::resource::Loc {
        self.inst@.id()
    }

    pub closed spec fn spec_cell_id(&self) -> CellId {
        self.inst@.cell_id()
    }

    pub const fn new_with_cell(_cell_id: Ghost<CellId>, Tracked(perm): Tracked<PointsTo<T>>) -> (m: Self)
        requires
            perm.id() == _cell_id@,
            I::inv(perm.value()),
        ensures
            m.spec_cell_id() == _cell_id@,
    {
        let init_state = MutexState::new();
        let tracked (Tracked(inst), Tracked(locked_tok), _) = mutex_proto::Instance::initialize(_cell_id@, perm, Some(perm));
        let locked = AtomicBool::new(Ghost(Tracked(inst)), init_state.locked, Tracked(locked_tok));
        RawMutexData { locked, inst: Tracked(inst) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn try_take(&self) -> (res: Option<(Tracked<mutex_proto::holder<T, I>>, Tracked<PointsTo<T>>)>)
        ensures
            res.is_some() ==> (
                res.unwrap().0@.instance_id() == self.spec_id()
                && res.unwrap().1@.id() == self.spec_cell_id()
                && I::inv(res.unwrap().1@.value())
            ),
    {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            let next = MutexState::from_bool(false).try_lock();
            if let Some(n) = next {
                let tracked mut tok: Option<mutex_proto::holder<T, I>> = None;
                let tracked mut perm: Option<PointsTo<T>> = None;
                let res = atomic_with_ghost!(
                    &self.locked => compare_exchange(false, n.locked);
                    update prev -> next_v;
                    returning ret;
                    ghost g => {
                        if ret.is_ok() {
                            let tracked (Tracked(t), _, Tracked(p)) = self.inst.borrow().acquire(&mut g);
                            tok = Some(t);
                            perm = Some(p);
                        }
                    }
                );
                match res {
                    Ok(_) => Some((Tracked(tok.tracked_unwrap()), Tracked(perm.tracked_unwrap()))),
                    Err(_) => None,
                }
            } else {
                None
            }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            match self.locked.inner.compare_exchange(
                false,
                true,
                core::sync::atomic::Ordering::Acquire,
                core::sync::atomic::Ordering::Relaxed,
            ) {
                Ok(_) => Some((Tracked::assume_new(), Tracked::assume_new())),
                Err(_) => None,
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn unlock(&self, Tracked(tok): Tracked<mutex_proto::holder<T, I>>, Tracked(perm): Tracked<PointsTo<T>>)
        requires
            tok.instance_id() == self.spec_id(),
            perm.id() == self.spec_cell_id(),
            I::inv(perm.value()),
    {
        proof { use_type_invariant(self); }
        let unlocked = MutexState::from_bool(true).unlock().locked;
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(
                &self.locked => store(unlocked);
                ghost g => {
                    self.inst.borrow().release(perm, &mut g, tok, perm);
                }
            );
        }
        #[cfg(not(verus_keep_ghost))]
        {
            // SeqCst (`STLRB`) pairs with `waiters.load_seq_cst()` (`LDAR`) for
            // ARMv8.3+/v8.4+ RCsc Store-Load ordering under `FEAT_RCPC`/`FEAT_LRCPC2`.
            self.locked.inner.store(unlocked, core::sync::atomic::Ordering::SeqCst);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn is_locked(&self) -> (locked: bool) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            let v = atomic_with_ghost!(&self.locked => load(); ghost g => {});
            MutexState::from_bool(v).is_locked()
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.locked.inner.load(core::sync::atomic::Ordering::Relaxed)
        }
    }

    pub fn can_wait_pass(&self) -> (ok: bool) {
        proof { use_type_invariant(self); }
        let v = atomic_with_ghost!(&self.locked => load(); ghost g => {});
        MutexState::from_bool(v).can_wait_pass()
    }
}

impl RawMutexData<(), TrueInv> {
    pub const fn new() -> (m: Self) {
        let (_cell, perm) = PCell::new(());
        Self::new_with_cell(Ghost(_cell.id()), perm)
    }
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct Mutex<T, I: LockInv<T> = TrueInv> {
    raw: RawMutexData<T, I>,
    class: &'static LockClass,
    id: AtomicU64Cell,
    waiters: AtomicU32Cell,
    tag: u64,
    data: PCell<T>,
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
struct MutexReady<'a, T, I: LockInv<T>> {
    m: &'a Mutex<T, I>,
}

impl<'a, T, I: LockInv<T>> hooks::WaitPred for MutexReady<'a, T, I> {
    fn ready(&self) -> (ok: bool) {
        self.m.raw.can_wait_pass()
    }
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct MutexGuard<'a, T> {
    m: &'a Mutex<T, TrueInv>,
    acq_ns: u64,
    tok: Tracked<mutex_proto::holder<T, TrueInv>>,
    perm: Tracked<PointsTo<T>>,
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct InvMutexGuard<'a, T, I: LockInv<T>> {
    m: &'a Mutex<T, I>,
    tok: Tracked<mutex_proto::holder<T, I>>,
    perm: Tracked<PointsTo<T>>,
    #[cfg(not(verus_keep_ghost))]
    released: bool,
}

impl<T, I: LockInv<T>> Mutex<T, I> {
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

    pub const fn new_inv(class: &'static LockClass, data: T) -> (m: Mutex<T, I>)
        requires
            I::inv(&data),
    {
        #[cfg(verus_keep_ghost)]
        {
            let (cell, perm) = PCell::new(data);
            let raw = RawMutexData::new_with_cell(Ghost(cell.id()), perm);
            Mutex { raw, class, id: AtomicU64Cell::new(0), waiters: AtomicU32Cell::new(0), tag: 0, data: cell }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            let raw = RawMutexData::new_with_cell(Ghost::assume_new(), Tracked::assume_new());
            Mutex { raw, class, id: AtomicU64Cell::new(0), waiters: AtomicU32Cell::new(0), tag: 0, data: PCell::from_inner(data) }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn lock_inv(&self) -> (g: InvMutexGuard<'_, T, I>)
        ensures
            I::inv(&g@),
    {
        proof { use_type_invariant(self); }
        lockdep::mutex_enter(self.class, &self.id);
        if let Some((tok, perm)) = self.raw.try_take() {
            return InvMutexGuard {
                m: self,
                tok,
                perm,
                #[cfg(not(verus_keep_ghost))]
                released: false,
            };
        }
        let mut spins: usize = 0;
        while spins < 256
            invariant
                self.wf(),
                0 <= spins <= 256,
            decreases 256usize - spins,
        {
            if !self.raw.is_locked() {
                if let Some((tok, perm)) = self.raw.try_take() {
                    return InvMutexGuard {
                        m: self,
                        tok,
                        perm,
                        #[cfg(not(verus_keep_ghost))]
                        released: false,
                    };
                }
            }
            #[cfg(not(verus_keep_ghost))]
            core::hint::spin_loop();
            spins += 1;
        }
        let lid = hooks::lock_id_of(&self.id);
        let _ = self.waiters.fetch_add(1);
        let pred = MutexReady { m: self };
        loop
            invariant
                self.wf(),
                pred.m == self,
        {
            if let Some((tok, perm)) = self.raw.try_take() {
                let _ = self.waiters.fetch_sub(1);
                return InvMutexGuard {
                    m: self,
                    tok,
                    perm,
                    #[cfg(not(verus_keep_ghost))]
                    released: false,
                };
            }
            hooks::wait(lid, &pred);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn try_lock_inv(&self) -> (res: Option<InvMutexGuard<'_, T, I>>)
        ensures
            res matches Some(g) ==> I::inv(&g@),
    {
        proof { use_type_invariant(self); }
        if let Some((tok, perm)) = self.raw.try_take() {
            let lid = hooks::lock_id_of(&self.id);
            lockdep::acquire_trylock(self.class, lockdep::Kind::Mutex, lid);
            Some(InvMutexGuard {
                m: self,
                tok,
                perm,
                #[cfg(not(verus_keep_ghost))]
                released: false,
            })
        } else {
            None
        }
    }

    pub fn tag(&self) -> (t: u64) {
        self.tag
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn is_locked(&self) -> (locked: bool) {
        self.raw.is_locked()
    }
}

impl<T> Mutex<T, TrueInv> {
    pub const fn new(class: &'static LockClass, data: T) -> (m: Mutex<T, TrueInv>) {
        Self::new_with_tag(class, data, 0)
    }

    pub const fn new_with_tag(class: &'static LockClass, data: T, tag: u64) -> (m: Mutex<T, TrueInv>) {
        #[cfg(verus_keep_ghost)]
        {
            let (cell, perm) = PCell::new(data);
            let raw = RawMutexData::new_with_cell(Ghost(cell.id()), perm);
            Mutex { raw, class, id: AtomicU64Cell::new(0), waiters: AtomicU32Cell::new(0), tag, data: cell }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            let raw = RawMutexData::new_with_cell(Ghost::assume_new(), Tracked::assume_new());
            Mutex { raw, class, id: AtomicU64Cell::new(0), waiters: AtomicU32Cell::new(0), tag, data: PCell::from_inner(data) }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn lock(&self) -> (g: MutexGuard<'_, T>) {
        proof { use_type_invariant(self); }
        lockdep::mutex_enter(self.class, &self.id);
        let lstat = lockdep::lockstat_enabled();
        let t0 = if lstat { hooks::call_op(HookOp::NowNs) as u64 } else { 0 };
        if let Some((tok, perm)) = self.raw.try_take() {
            if lstat {
                lockdep::lockstat_record_acquire(self.class, 0, false);
            }
            return MutexGuard { m: self, acq_ns: t0, tok, perm };
        }
        let mut spins: usize = 0;
        while spins < 512
            invariant
                self.wf(),
                0 <= spins <= 512,
            decreases 512usize - spins,
        {
            if !self.raw.is_locked() {
                if let Some((tok, perm)) = self.raw.try_take() {
                    let acq_ns = if lstat {
                        let t1 = hooks::call_op(HookOp::NowNs) as u64;
                        lockdep::lockstat_record_acquire(self.class, t1.saturating_sub(t0), true);
                        t1
                    } else {
                        0
                    };
                    return MutexGuard { m: self, acq_ns, tok, perm };
                }
            }
            #[cfg(not(verus_keep_ghost))]
            core::hint::spin_loop();
            spins += 1;
        }
        let lid = hooks::lock_id_of(&self.id);
        let _ = self.waiters.fetch_add(1);
        let pred = MutexReady { m: self };
        loop
            invariant
                self.wf(),
                pred.m == self,
        {
            if let Some((tok, perm)) = self.raw.try_take() {
                let _ = self.waiters.fetch_sub(1);
                let acq_ns = if lstat {
                    let t1 = hooks::call_op(HookOp::NowNs) as u64;
                    lockdep::lockstat_record_acquire(self.class, t1.saturating_sub(t0), true);
                    t1
                } else {
                    0
                };
                return MutexGuard { m: self, acq_ns, tok, perm };
            }
            hooks::wait(lid, &pred);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    pub fn try_lock(&self) -> (res: Option<MutexGuard<'_, T>>) {
        proof { use_type_invariant(self); }
        if let Some((tok, perm)) = self.raw.try_take() {
            let lid = hooks::lock_id_of(&self.id);
            lockdep::acquire_trylock(self.class, lockdep::Kind::Mutex, lid);
            let acq_ns = if lockdep::lockstat_enabled() {
                let t = hooks::call_op(HookOp::NowNs) as u64;
                lockdep::lockstat_record_acquire(self.class, 0, false);
                t
            } else {
                0
            };
            Some(MutexGuard { m: self, acq_ns, tok, perm })
        } else {
            None
        }
    }
}

impl<'a, T> MutexGuard<'a, T> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.tok@.instance_id() == self.m.spec_id()
            && self.perm@.id() == self.m.spec_cell_id()
    }

    pub closed spec fn view(&self) -> T {
        *self.perm@.value()
    }

    pub fn borrow(&self) -> (r: &T)
        ensures
            *r == self@,
    {
        proof { use_type_invariant(self); }
        self.m.data.borrow(Tracked(self.perm.borrow()))
    }

    pub fn borrow_mut(&mut self) -> (r: &mut T)
        ensures
            *r == old(self)@,
            final(self)@ == *final(r),
    {
        proof { use_type_invariant(&*self); }
        self.m.data.borrow_mut(Tracked(self.perm.borrow_mut()))
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn release_parts(
        m: &'a Mutex<T, TrueInv>,
        acq_ns: u64,
        tok: Tracked<mutex_proto::holder<T, TrueInv>>,
        perm: Tracked<PointsTo<T>>,
    )
        requires
            tok@.instance_id() == m.spec_id(),
            perm@.id() == m.spec_cell_id(),
    {
        proof { use_type_invariant(m); }
        if acq_ns != 0 && lockdep::lockstat_enabled() {
            let now = hooks::call_op(HookOp::NowNs) as u64;
            lockdep::lockstat_record_release(m.class, now.saturating_sub(acq_ns));
        }
        lockdep::mutex_exit(m.class, &m.id);
        m.raw.unlock(tok, perm);
        if m.waiters.load_seq_cst() != 0 {
            let lid = hooks::lock_id_of(&m.id);
            let _ = hooks::call_op(HookOp::Wake { addr: lid });
        }
    }
}

impl<'a, T, I: LockInv<T>> InvMutexGuard<'a, T, I> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.tok@.instance_id() == self.m.spec_id()
            && self.perm@.id() == self.m.spec_cell_id()
    }

    pub closed spec fn view(&self) -> T {
        *self.perm@.value()
    }

    pub fn borrow(&self) -> (r: &T)
        ensures
            *r == self@,
    {
        proof { use_type_invariant(self); }
        self.m.data.borrow(Tracked(self.perm.borrow()))
    }

    pub fn borrow_mut(&mut self) -> (r: &mut T)
        ensures
            *r == old(self)@,
            final(self)@ == *final(r),
    {
        proof { use_type_invariant(&*self); }
        self.m.data.borrow_mut(Tracked(self.perm.borrow_mut()))
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn release_parts(
        m: &'a Mutex<T, I>,
        tok: Tracked<mutex_proto::holder<T, I>>,
        perm: Tracked<PointsTo<T>>,
    )
        requires
            tok@.instance_id() == m.spec_id(),
            perm@.id() == m.spec_cell_id(),
            I::inv(perm@.value()),
    {
        proof { use_type_invariant(m); }
        lockdep::mutex_exit(m.class, &m.id);
        m.raw.unlock(tok, perm);
        if m.waiters.load_seq_cst() != 0 {
            let lid = hooks::lock_id_of(&m.id);
            let _ = hooks::call_op(HookOp::Wake { addr: lid });
        }
    }

    pub fn unlock(mut self)
        requires
            I::inv(&self@),
    {
        proof { use_type_invariant(&self); }
        Self::release_parts(self.m, self.tok, self.perm);
        #[cfg(not(verus_keep_ghost))]
        {
            self.released = true;
        }
    }
}

impl<T> Deref for MutexGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        proof { use_type_invariant(self); }
        self.m.data.borrow(Tracked(self.perm.borrow()))
    }
}

impl<T> DerefMut for MutexGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        proof { use_type_invariant(&*self); }
        self.m.data.borrow_mut(Tracked(self.perm.borrow_mut()))
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Drop for MutexGuard<'_, T> {
    fn drop(&mut self) {
        Self::release_parts(self.m, self.acq_ns, self.tok, self.perm);
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T, I: LockInv<T>> Drop for InvMutexGuard<'_, T, I> {
    fn drop(&mut self) {
        if !self.released {
            Self::release_parts(self.m, self.tok, self.perm);
        }
    }
}

} // verus!

// SAFETY: `Mutex<T, I>` serialises every access to its `PCell<T>` via the
// verified `mutex_proto` protocol, so `&Mutex<T, I>` is `Sync` when `T: Send`.
unsafe impl<T: Send, I: LockInv<T>> Sync for Mutex<T, I> {}
// SAFETY: `Mutex<T, I>` exclusively owns its inner `T` across moves when `T: Send`.
unsafe impl<T: Send, I: LockInv<T>> Send for Mutex<T, I> {}
