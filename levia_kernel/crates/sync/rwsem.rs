// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Sleeping reader-writer lock (`struct rw_semaphore`), matching Linux
//! `down_read` / `down_read_trylock` / `down_write` / `down_write_trylock`.
use crate::hooks::{self, AtomicU32Cell, AtomicU64Cell, HookOp};
use crate::lockdep::{self, Kind, LockClass};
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
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::{tokenized_state_machine, verus};

verus! {

/// Pure reader-writer semaphore state: `0` = unlocked, `n > 0` = `n` readers, `-1` = writer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RwSemState {
    pub raw: i32,
}

#[cfg(verus_keep_ghost)]
pub enum RwOp {
    TryRead,
    ReleaseRead,
    TryWrite,
    ReleaseWrite,
}

impl RwSemState {
    pub open spec fn wf(self) -> bool {
        self.raw >= -1i32
    }

    pub open spec fn is_unlocked(self) -> bool {
        self.raw == 0i32
    }

    pub open spec fn is_read_locked(self) -> bool {
        self.raw > 0i32
    }

    pub open spec fn is_write_locked(self) -> bool {
        self.raw == -1i32
    }

    pub open spec fn reader_count(self) -> nat {
        if self.raw > 0i32 { self.raw as nat } else { 0 }
    }

    pub open spec fn writer_count(self) -> nat {
        if self.raw == -1i32 { 1 } else { 0 }
    }

    pub open spec fn spec_try_read(self) -> Option<Self> {
        if self.raw >= 0i32 && self.raw < i32::MAX {
            Some(RwSemState { raw: (self.raw + 1) as i32 })
        } else {
            None
        }
    }

    pub open spec fn spec_release_read(self) -> Self {
        RwSemState { raw: (self.raw - 1) as i32 }
    }

    pub open spec fn spec_try_write(self) -> Option<Self> {
        if self.raw == 0i32 {
            Some(RwSemState { raw: -1i32 })
        } else {
            None
        }
    }

    pub open spec fn spec_release_write(self) -> Self {
        RwSemState { raw: 0i32 }
    }

    pub const fn new() -> (s: Self)
        ensures
            s.wf(),
            s.is_unlocked(),
            s.reader_count() == 0,
            s.writer_count() == 0,
    {
        RwSemState { raw: 0 }
    }

    pub const fn from_raw(raw: i32) -> (s: Self)
        ensures
            s.raw == raw,
    {
        RwSemState { raw }
    }

    pub const fn can_read(self) -> (ok: bool)
        ensures
            ok == (self.raw >= 0i32),
            self.wf() ==> (ok == !self.is_write_locked()),
    {
        self.raw >= 0
    }

    pub const fn is_free(self) -> (ok: bool)
        ensures
            ok == self.is_unlocked(),
    {
        self.raw == 0
    }

    /// Try acquiring a shared read lock; rejects writers (`raw < 0`) and `i32::MAX` overflow.
    pub const fn try_read(self) -> (res: Option<Self>)
        ensures
            res == self.spec_try_read(),
            self.wf() ==> (res.is_some() <==> (!self.is_write_locked() && self.raw < i32::MAX)),
            res.is_some() ==> ({
                let ns = res.unwrap();
                ns.wf() && ns.is_read_locked() && !ns.is_write_locked()
                    && ns.writer_count() == 0
                    && ns.reader_count() == self.reader_count() + 1
            }),
    {
        if self.raw >= 0 && self.raw < i32::MAX {
            Some(RwSemState { raw: self.raw + 1 })
        } else {
            None
        }
    }

    /// Release one shared read lock.
    pub const fn release_read(self) -> (res: Self)
        requires
            self.is_read_locked(),
        ensures
            res == self.spec_release_read(),
            res.wf(),
            res.writer_count() == 0,
            res.reader_count() == self.reader_count() - 1,
            res.is_unlocked() <==> self.reader_count() == 1,
    {
        RwSemState { raw: self.raw - 1 }
    }

    /// Try acquiring an exclusive write lock; succeeds only when completely unlocked.
    pub const fn try_write(self) -> (res: Option<Self>)
        ensures
            res == self.spec_try_write(),
            res.is_some() <==> self.is_unlocked(),
            res.is_some() ==> ({
                let ns = res.unwrap();
                ns.wf() && ns.is_write_locked() && !ns.is_read_locked()
                    && ns.writer_count() == 1 && ns.reader_count() == 0
            }),
    {
        if self.raw == 0 {
            Some(RwSemState { raw: -1 })
        } else {
            None
        }
    }

    /// Release the exclusive write lock.
    pub const fn release_write(self) -> (res: Self)
        requires
            self.is_write_locked(),
        ensures
            res == self.spec_release_write(),
            res.wf(),
            res.is_unlocked(),
            res.writer_count() == 0,
            res.reader_count() == 0,
    {
        RwSemState { raw: 0 }
    }
}

pub proof fn lemma_rwsem_exclusion(s: RwSemState)
    requires
        s.wf(),
    ensures
        s.writer_count() <= 1,
        s.writer_count() > 0 ==> s.reader_count() == 0,
        s.reader_count() > 0 ==> s.writer_count() == 0,
        s.is_unlocked() <==> (s.reader_count() == 0 && s.writer_count() == 0),
        s.is_write_locked() ==> (s.spec_try_read().is_none() && s.spec_try_write().is_none()),
        s.is_read_locked() ==> s.spec_try_write().is_none(),
{
}

pub open spec fn spec_step_rwsem(s: RwSemState, op: RwOp) -> RwSemState {
    match op {
        RwOp::TryRead => match s.spec_try_read() {
            Some(ns) => ns,
            None => s,
        },
        RwOp::ReleaseRead => if s.is_read_locked() { s.spec_release_read() } else { s },
        RwOp::TryWrite => match s.spec_try_write() {
            Some(ns) => ns,
            None => s,
        },
        RwOp::ReleaseWrite => if s.is_write_locked() { s.spec_release_write() } else { s },
    }
}

pub open spec fn spec_apply_rwsem_trace(s0: RwSemState, ops: Seq<RwOp>) -> RwSemState
    decreases ops.len(),
{
    if ops.len() == 0 {
        s0
    } else {
        spec_step_rwsem(spec_apply_rwsem_trace(s0, ops.drop_last()), ops.last())
    }
}

pub proof fn lemma_rwsem_trace_invariant(s0: RwSemState, ops: Seq<RwOp>)
    requires
        s0.wf(),
    ensures
        ({
            let sf = spec_apply_rwsem_trace(s0, ops);
            sf.wf() && sf.writer_count() <= 1
                && (sf.writer_count() > 0 ==> sf.reader_count() == 0)
                && (sf.reader_count() > 0 ==> sf.writer_count() == 0)
        }),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_rwsem_trace_invariant(s0, ops.drop_last());
    }
}

tokenized_state_machine! {
    #[verifier::reject_recursive_types_in_ground_variants(T)]
    rwsem_proto<T> {
        fields {
            #[sharding(constant)]
            pub cell_id: CellId,
            #[sharding(variable)]
            pub state: i32,
            #[sharding(multiset)]
            pub readers: Multiset<PointsTo<T>>,
            #[sharding(option)]
            pub writer: Option<()>,
            #[sharding(storage_option)]
            pub storage: Option<PointsTo<T>>,
        }
        init! {
            initialize(cell_id: CellId, perm: PointsTo<T>) {
                require(perm.id() == cell_id);
                init cell_id = cell_id;
                init state = 0i32;
                init readers = Multiset::empty();
                init writer = Option::None;
                init storage = Option::Some(perm);
            }
        }
        transition! {
            acquire_read(ns: i32) {
                require(0i32 <= pre.state && pre.state < i32::MAX && ns == pre.state + 1);
                birds_eye let p = pre.storage.unwrap();
                update state = ns;
                add readers += { p };
            }
        }
        transition! {
            release_read(ns: i32, p: PointsTo<T>) {
                remove readers -= { p };
                require(ns == pre.state - 1);
                update state = ns;
            }
        }
        transition! {
            acquire_write() {
                require(pre.state == 0i32);
                birds_eye let p = pre.storage.unwrap();
                withdraw storage -= Some(p);
                assert(p.id() == pre.cell_id);
                update state = -1i32;
                add writer += Some(());
            }
        }
        transition! {
            release_write(p: PointsTo<T>) {
                remove writer -= Some(());
                require(p.id() == pre.cell_id);
                deposit storage += Some(p);
                update state = 0i32;
            }
        }
        property! {
            reader_positive(p: PointsTo<T>) {
                have readers >= { p };
                assert(pre.state >= 1i32);
            }
        }
        property! {
            borrow_reader(p: PointsTo<T>) {
                have readers >= { p };
                guard storage >= Some(p);
                assert(p.id() == pre.cell_id);
            }
        }
        #[invariant] pub fn inv(&self) -> bool {
            &&& (self.state >= -1i32)
            &&& (self.writer.is_some() <==> self.state == -1i32)
            &&& (self.writer.is_some() ==> self.storage.is_none() && self.readers.len() == 0)
            &&& (self.state >= 0i32 ==> self.storage.is_some() && self.storage.unwrap().id() == self.cell_id)
            &&& (self.readers.len() == if self.state > 0i32 { self.state as nat } else { 0nat })
            &&& (forall|p: PointsTo<T>| #[trigger] self.readers.count(p) > 0 ==> (self.state > 0i32 && self.storage == Some(p) && p.id() == self.cell_id))
        }
        #[inductive(initialize)] fn init_ind(post: Self, cell_id: CellId, perm: PointsTo<T>) {}
        #[inductive(acquire_read)] fn acq_r_ind(pre: Self, post: Self, ns: i32) {
            let p = pre.storage.unwrap();
            assert(post.readers == pre.readers.insert(p));
        }
        #[inductive(release_read)] fn rel_r_ind(pre: Self, post: Self, ns: i32, p: PointsTo<T>) {
            assert(pre.readers.count(p) > 0);
            assert(post.readers == pre.readers.remove(p));
        }
        #[inductive(acquire_write)] fn acq_w_ind(pre: Self, post: Self) {}
        #[inductive(release_write)] fn rel_w_ind(pre: Self, post: Self, p: PointsTo<T>) {}
    }
}

struct_with_invariants! {
    #[verifier::reject_recursive_types_in_ground_variants(T)]
    pub struct RawRwSemData<T> {
        state: AtomicI32<_, rwsem_proto::state<T>, _>,
        #[allow(dead_code)]
        inst: Tracked<rwsem_proto::Instance<T>>,
    }

    #[verifier::type_invariant]
    pub closed spec fn wf(&self) -> bool {
        invariant on state with (inst) is (v: i32, g: rwsem_proto::state<T>) {
            g.instance_id() == inst@.id() && g.value() == v && v >= -1i32
        }
    }
}

pub type RawRwSem = RawRwSemData<()>;

impl<T> RawRwSemData<T> {
    pub closed spec fn spec_id(&self) -> vstd::resource::Loc {
        self.inst@.id()
    }

    pub closed spec fn spec_cell_id(&self) -> CellId {
        self.inst@.cell_id()
    }

    pub const fn new_with_cell(_cell_id: Ghost<CellId>, Tracked(perm): Tracked<PointsTo<T>>) -> (r: Self)
        requires
            perm.id() == _cell_id@,
        ensures
            r.spec_cell_id() == _cell_id@,
    {
        let init_state = RwSemState::new();
        let tracked (Tracked(inst), Tracked(st_tok), _, _) = rwsem_proto::Instance::initialize(_cell_id@, perm, Some(perm));
        let state = AtomicI32::new(Ghost(Tracked(inst)), init_state.raw, Tracked(st_tok));
        RawRwSemData { state, inst: Tracked(inst) }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn try_take_read(&self) -> (res: Option<Tracked<rwsem_proto::readers<T>>>)
        ensures
            res.is_some() ==> res.unwrap()@.instance_id() == self.spec_id(),
    {
        proof { use_type_invariant(self); }
        let mut s = atomic_with_ghost!(&self.state => load(); ghost g => {});
        while let Some(next) = RwSemState::from_raw(s).try_read()
            invariant
                self.wf(),
        {
            let tracked mut tok: Option<rwsem_proto::readers<T>> = None;
            let res = atomic_with_ghost!(
                &self.state => compare_exchange_weak(s, next.raw);
                update prev -> next_v;
                returning ret;
                ghost g => {
                    if ret.is_ok() {
                        let tracked (Tracked(t), _) = self.inst.borrow().acquire_read(next.raw, &mut g);
                        tok = Some(t);
                    }
                }
            );
            match res {
                Ok(_) => return Some(Tracked(tok.tracked_unwrap())),
                Err(cur) => s = cur,
            }
        }
        None
    }

    pub fn try_take_write(&self) -> (res: Option<(Tracked<rwsem_proto::writer<T>>, Tracked<PointsTo<T>>)>)
        ensures
            res.is_some() ==> (
                res.unwrap().0@.instance_id() == self.spec_id()
                && res.unwrap().1@.id() == self.spec_cell_id()
            ),
    {
        proof { use_type_invariant(self); }
        let next = match RwSemState::new().try_write() {
            Some(n) => n,
            None => return None,
        };
        let tracked mut tok: Option<rwsem_proto::writer<T>> = None;
        let tracked mut perm: Option<PointsTo<T>> = None;
        let res = atomic_with_ghost!(
            &self.state => compare_exchange(0, next.raw);
            update prev -> next_v;
            returning ret;
            ghost g => {
                if ret.is_ok() {
                    let tracked (Tracked(t), _, Tracked(p)) = self.inst.borrow().acquire_write(&mut g);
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

    pub fn read_deref<'a>(&'a self, cell: &'a PCell<T>, _tok: &'a Tracked<rwsem_proto::readers<T>>) -> (r: &'a T)
        requires
            _tok@.instance_id() == self.spec_id(),
            cell.id() == self.spec_cell_id(),
    {
        proof { use_type_invariant(self); }
        let tracked mut perm_opt: Option<&PointsTo<T>> = None;
        let _ = atomic_with_ghost!(
            &self.state => no_op();
            ghost g => {
                let tracked t = _tok.borrow();
                let ghost pv = t.element();
                let tracked perm = self.inst.borrow().borrow_reader(pv, t);
                perm_opt = Some(perm);
            }
        );
        cell.borrow(Tracked(perm_opt.tracked_unwrap()))
    }

    pub fn read_unlock(&self, Tracked(tok): Tracked<rwsem_proto::readers<T>>) -> (was_last: bool)
        requires
            tok.instance_id() == self.spec_id(),
    {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        let prev = atomic_with_ghost!(
            &self.state => fetch_sub(1);
            update p -> n;
            returning ret;
            ghost g => {
                let ghost p_val = tok.element();
                self.inst.borrow().reader_positive(p_val, &g, &tok);
                self.inst.borrow().release_read(n as i32, p_val, &mut g, tok);
            }
        );
        #[cfg(not(verus_keep_ghost))]
        let prev = self.state.inner.fetch_sub(1, core::sync::atomic::Ordering::SeqCst);
        RwSemState::from_raw(prev).release_read().is_free()
    }

    pub fn write_unlock(&self, Tracked(tok): Tracked<rwsem_proto::writer<T>>, Tracked(_perm): Tracked<PointsTo<T>>)
        requires
            tok.instance_id() == self.spec_id(),
            _perm.id() == self.spec_cell_id(),
    {
        proof { use_type_invariant(self); }
        let unlocked = RwSemState::from_raw(-1).release_write().raw;
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(
                &self.state => store(unlocked);
                ghost g => {
                    self.inst.borrow().release_write(_perm, &mut g, tok, _perm);
                }
            );
        }
        #[cfg(not(verus_keep_ghost))]
        {
            // SeqCst (`STLR`) pairs with `waiters.load_seq_cst()` (`LDAR`) for
            // ARMv8.3+/v8.4+ RCsc Store-Load ordering under `FEAT_RCPC`/`FEAT_LRCPC2`.
            self.state.inner.store(unlocked, core::sync::atomic::Ordering::SeqCst);
        }
    }

    pub fn can_read(&self) -> (ok: bool) {
        proof { use_type_invariant(self); }
        let s = atomic_with_ghost!(&self.state => load(); ghost g => {});
        RwSemState::from_raw(s).can_read()
    }

    pub fn is_free(&self) -> (ok: bool) {
        proof { use_type_invariant(self); }
        let s = atomic_with_ghost!(&self.state => load(); ghost g => {});
        RwSemState::from_raw(s).is_free()
    }
}

impl RawRwSemData<()> {
    pub const fn new() -> (r: Self) {
        let (_cell, perm) = PCell::new(());
        Self::new_with_cell(Ghost(_cell.id()), perm)
    }
}

/// `state`: `0` = unlocked, `n > 0` = `n` concurrent readers, `-1` = writer.
#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct RwSem<T> {
    raw: RawRwSemData<T>,
    class: &'static LockClass,
    id: AtomicU64Cell,
    waiters: AtomicU32Cell,
    data: PCell<T>,
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
struct ReadReady<'a, T> {
    rw: &'a RwSem<T>,
}

impl<'a, T> hooks::WaitPred for ReadReady<'a, T> {
    fn ready(&self) -> (ok: bool) {
        self.rw.raw.can_read()
    }
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
struct WriteReady<'a, T> {
    rw: &'a RwSem<T>,
}

impl<'a, T> hooks::WaitPred for WriteReady<'a, T> {
    fn ready(&self) -> (ok: bool) {
        self.rw.raw.is_free()
    }
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct ReadGuard<'a, T> {
    rw: &'a RwSem<T>,
    tok: Tracked<rwsem_proto::readers<T>>,
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct WriteGuard<'a, T> {
    rw: &'a RwSem<T>,
    tok: Tracked<rwsem_proto::writer<T>>,
    perm: Tracked<PointsTo<T>>,
}

impl<T> RwSem<T> {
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

    pub const fn new(class: &'static LockClass, data: T) -> (r: RwSem<T>) {
        #[cfg(verus_keep_ghost)]
        {
            let (cell, perm) = PCell::new(data);
            let raw = RawRwSemData::new_with_cell(Ghost(cell.id()), perm);
            RwSem { raw, class, id: AtomicU64Cell::new(0), waiters: AtomicU32Cell::new(0), data: cell }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            let raw = RawRwSemData::new_with_cell(Ghost::assume_new(), Tracked::assume_new());
            RwSem { raw, class, id: AtomicU64Cell::new(0), waiters: AtomicU32Cell::new(0), data: PCell::from_inner(data) }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn read(&self) -> (g: ReadGuard<'_, T>) {
        proof { use_type_invariant(self); }
        lockdep::rwread_enter(self.class, &self.id);
        if let Some(tok) = self.raw.try_take_read() {
            return ReadGuard { rw: self, tok };
        }
        let mut spins: usize = 0;
        while spins < 32
            invariant
                self.wf(),
                0 <= spins <= 32,
            decreases 32usize - spins,
        {
            #[cfg(not(verus_keep_ghost))]
            core::hint::spin_loop();
            if let Some(tok) = self.raw.try_take_read() {
                return ReadGuard { rw: self, tok };
            }
            spins += 1;
        }
        let lid = hooks::lock_id_of(&self.id);
        let _ = self.waiters.fetch_add(1);
        let pred = ReadReady { rw: self };
        loop
            invariant
                self.wf(),
                pred.rw == self,
        {
            if let Some(tok) = self.raw.try_take_read() {
                let _ = self.waiters.fetch_sub(1);
                return ReadGuard { rw: self, tok };
            }
            hooks::wait(lid, &pred);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    pub fn try_read(&self) -> (res: Option<ReadGuard<'_, T>>) {
        proof { use_type_invariant(self); }
        if let Some(tok) = self.raw.try_take_read() {
            let lid = hooks::lock_id_of(&self.id);
            lockdep::acquire_trylock(self.class, Kind::RwRead, lid);
            Some(ReadGuard { rw: self, tok })
        } else {
            None
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn write(&self) -> (g: WriteGuard<'_, T>) {
        proof { use_type_invariant(self); }
        lockdep::mutex_enter(self.class, &self.id);
        if let Some((tok, perm)) = self.raw.try_take_write() {
            return WriteGuard { rw: self, tok, perm };
        }
        let mut spins: usize = 0;
        while spins < 32
            invariant
                self.wf(),
                0 <= spins <= 32,
            decreases 32usize - spins,
        {
            #[cfg(not(verus_keep_ghost))]
            core::hint::spin_loop();
            if let Some((tok, perm)) = self.raw.try_take_write() {
                return WriteGuard { rw: self, tok, perm };
            }
            spins += 1;
        }
        let lid = hooks::lock_id_of(&self.id);
        let _ = self.waiters.fetch_add(1);
        let pred = WriteReady { rw: self };
        loop
            invariant
                self.wf(),
                pred.rw == self,
        {
            if let Some((tok, perm)) = self.raw.try_take_write() {
                let _ = self.waiters.fetch_sub(1);
                return WriteGuard { rw: self, tok, perm };
            }
            hooks::wait(lid, &pred);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    pub fn try_write(&self) -> (res: Option<WriteGuard<'_, T>>) {
        proof { use_type_invariant(self); }
        if let Some((tok, perm)) = self.raw.try_take_write() {
            let lid = hooks::lock_id_of(&self.id);
            lockdep::acquire_trylock(self.class, Kind::Mutex, lid);
            Some(WriteGuard { rw: self, tok, perm })
        } else {
            None
        }
    }
}

impl<'a, T> ReadGuard<'a, T> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.tok@.instance_id() == self.rw.spec_id()
            && self.rw.wf()
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn release_parts(rw: &'a RwSem<T>, tok: Tracked<rwsem_proto::readers<T>>)
        requires
            tok@.instance_id() == rw.spec_id(),
    {
        lockdep::rwread_exit(rw.class, &rw.id);
        if rw.raw.read_unlock(tok) && rw.waiters.load_seq_cst() != 0 {
            let lid = hooks::lock_id_of(&rw.id);
            let _ = hooks::call_op(HookOp::Wake { addr: lid });
        }
    }
}

impl<T> Deref for ReadGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        proof {
            use_type_invariant(self);
            use_type_invariant(self.rw);
        }
        self.rw.raw.read_deref(&self.rw.data, &self.tok)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Drop for ReadGuard<'_, T> {
    fn drop(&mut self) {
        Self::release_parts(self.rw, self.tok);
    }
}

impl<'a, T> WriteGuard<'a, T> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.tok@.instance_id() == self.rw.spec_id()
            && self.perm@.id() == self.rw.spec_cell_id()
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn release_parts(
        rw: &'a RwSem<T>,
        tok: Tracked<rwsem_proto::writer<T>>,
        perm: Tracked<PointsTo<T>>,
    )
        requires
            tok@.instance_id() == rw.spec_id(),
            perm@.id() == rw.spec_cell_id(),
    {
        proof { use_type_invariant(rw); }
        lockdep::mutex_exit(rw.class, &rw.id);
        rw.raw.write_unlock(tok, perm);
        if rw.waiters.load_seq_cst() != 0 {
            let lid = hooks::lock_id_of(&rw.id);
            let _ = hooks::call_op(HookOp::Wake { addr: lid });
        }
    }
}

impl<T> Deref for WriteGuard<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        proof { use_type_invariant(self); }
        self.rw.data.borrow(Tracked(self.perm.borrow()))
    }
}

impl<T> DerefMut for WriteGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        proof { use_type_invariant(&*self); }
        self.rw.data.borrow_mut(Tracked(self.perm.borrow_mut()))
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T> Drop for WriteGuard<'_, T> {
    fn drop(&mut self) {
        Self::release_parts(self.rw, self.tok, self.perm);
    }
}

} // verus!

// SAFETY: `RwSem<T>` owns its `PCell<T>` via `rwsem_proto`, so moving it across threads is safe when `T: Send`.
unsafe impl<T: Send> Send for RwSem<T> {}
