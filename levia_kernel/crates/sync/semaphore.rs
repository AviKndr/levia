// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Counting semaphore (`struct semaphore`), matching Linux `sema_init`,
//! `down`, `down_trylock`, and `up`.
use crate::hooks;
#[cfg(not(verus_keep_ghost))]
use crate::vshim::*;
#[cfg(verus_keep_ghost)]
use verus_state_machines_macros::tokenized_state_machine;
#[cfg(verus_keep_ghost)]
use vstd::atomic_ghost::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::{tokenized_state_machine, verus};

verus! {

/// Pure counting-semaphore state model: `count` in `0..=u32::MAX`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SemState {
    pub count: u32,
}

impl SemState {
    pub open spec fn spec_count(self) -> nat {
        self.count as nat
    }

    pub open spec fn can_down(self) -> bool {
        self.count > 0
    }

    pub open spec fn can_up(self) -> bool {
        self.count < u32::MAX
    }

    pub open spec fn spec_try_down(self) -> Option<Self> {
        if self.can_down() {
            Some(SemState { count: (self.count - 1) as u32 })
        } else {
            None
        }
    }

    pub open spec fn spec_try_up(self) -> Option<Self> {
        if self.can_up() {
            Some(SemState { count: (self.count + 1) as u32 })
        } else {
            None
        }
    }

    pub const fn new(count: u32) -> (s: Self)
        ensures
            s.count == count,
    {
        SemState { count }
    }

    pub const fn is_available(self) -> (ok: bool)
        ensures
            ok == self.can_down(),
    {
        self.count > 0
    }

    /// Attempt one `down` step without underflowing `0`.
    pub const fn try_down(self) -> (res: Option<Self>)
        ensures
            res == self.spec_try_down(),
            res.is_some() == self.can_down(),
            res.is_some() ==> res.unwrap().count == self.count - 1,
    {
        if self.count > 0 {
            Some(SemState { count: self.count - 1 })
        } else {
            None
        }
    }

    /// Attempt one `up` step without overflowing `u32::MAX`.
    pub const fn try_up(self) -> (res: Option<Self>)
        ensures
            res == self.spec_try_up(),
            res.is_some() == self.can_up(),
            res.is_some() ==> res.unwrap().count == self.count + 1,
    {
        if self.count < u32::MAX {
            Some(SemState { count: self.count + 1 })
        } else {
            None
        }
    }

    pub const fn trylock_code(acquired: bool) -> (code: i32)
        ensures
            acquired ==> code == 0i32,
            !acquired ==> code == 1i32,
    {
        if acquired { 0 } else { 1 }
    }
}

pub proof fn lemma_sem_down_up_roundtrip(s: SemState)
    ensures
        s.can_down() ==> (s.spec_try_down().unwrap().can_up()
            && s.spec_try_down().unwrap().spec_try_up().unwrap().count == s.count),
        s.can_up() ==> (s.spec_try_up().unwrap().can_down()
            && s.spec_try_up().unwrap().spec_try_down().unwrap().count == s.count),
        !s.can_down() ==> s.spec_try_down().is_none(),
        !s.can_up() ==> s.spec_try_up().is_none(),
{
}

pub open spec fn spec_apply_sem_trace(s0: SemState, ops: Seq<bool>) -> (res: (SemState, int))
    decreases ops.len(),
{
    if ops.len() == 0 {
        (s0, 0)
    } else {
        let (prev, delta) = spec_apply_sem_trace(s0, ops.drop_last());
        let is_up = ops.last();
        if is_up {
            match prev.spec_try_up() {
                Some(next) => (next, delta + 1),
                None => (prev, delta),
            }
        } else {
            match prev.spec_try_down() {
                Some(next) => (next, delta - 1),
                None => (prev, delta),
            }
        }
    }
}

pub proof fn lemma_sem_trace_bounds_and_conservation(s0: SemState, ops: Seq<bool>)
    ensures
        ({
            let (sf, delta) = spec_apply_sem_trace(s0, ops);
            0 <= sf.spec_count() && sf.spec_count() <= (u32::MAX as nat)
                && (sf.spec_count() as int) == (s0.spec_count() as int) + delta
        }),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_sem_trace_bounds_and_conservation(s0, ops.drop_last());
    }
}

tokenized_state_machine! {
    sem_proto {
        fields {
            #[sharding(constant)]
            pub init_count: u32,
            #[sharding(variable)]
            pub count: u32,
            #[sharding(count)]
            pub ups: nat,
            #[sharding(count)]
            pub downs: nat,
        }
        init! {
            initialize(c: u32) {
                init init_count = c;
                init count = c;
                init ups = 0;
                init downs = 0;
            }
        }
        transition! {
            try_down(nc: u32) {
                require(pre.count > 0 && nc == pre.count - 1);
                update count = nc;
                add downs += (1);
            }
        }
        transition! {
            try_up(nc: u32) {
                require(pre.count < u32::MAX && nc == pre.count + 1);
                update count = nc;
                add ups += (1);
            }
        }
        #[invariant] pub fn inv(&self) -> bool {
            (self.count as int) == (self.init_count as int) + (self.ups as int) - (self.downs as int)
                && 0 <= (self.count as int)
                && (self.count as int) <= (u32::MAX as int)
        }
        #[inductive(initialize)] fn init_ind(post: Self, c: u32) {}
        #[inductive(try_down)] fn down_ind(pre: Self, post: Self, nc: u32) {}
        #[inductive(try_up)] fn up_ind(pre: Self, post: Self, nc: u32) {}
    }
}

struct_with_invariants! {
    pub struct Semaphore {
        count: AtomicU32<_, sem_proto::count, _>,
        #[allow(dead_code)]
        inst: Tracked<sem_proto::Instance>,
    }

    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        invariant on count with (inst) is (v: u32, g: sem_proto::count) {
            g.instance_id() == inst@.id() && g.value() == v
        }
    }
}

impl Semaphore {
    pub closed spec fn spec_id(&self) -> vstd::resource::Loc {
        self.inst@.id()
    }

    pub const fn new(count: u32) -> (s: Semaphore) {
        let init_c = SemState::new(count).count;
        let tracked (Tracked(inst), Tracked(c_tok), _, _) = sem_proto::Instance::initialize(init_c);
        let count = AtomicU32::new(Ghost(Tracked(inst)), init_c, Tracked(c_tok));
        Semaphore { count, inst: Tracked(inst) }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn down_trylock_tok(&self) -> (res: Option<Tracked<sem_proto::downs>>)
        ensures
            res.is_some() ==> (res.unwrap()@.instance_id() == self.spec_id() && res.unwrap()@.count() == 1),
    {
        proof { use_type_invariant(self); }
        let mut c = atomic_with_ghost!(&self.count => load(); ghost g => {});
        while let Some(next) = SemState::new(c).try_down()
            invariant
                self.wf(),
        {
            let tracked mut tok: Option<sem_proto::downs> = None;
            let res = atomic_with_ghost!(
                &self.count => compare_exchange_weak(c, next.count);
                update prev -> next_v;
                returning ret;
                ghost g => {
                    if ret.is_ok() {
                        tok = Some(self.inst.borrow().try_down(next.count, &mut g));
                    }
                }
            );
            match res {
                Ok(_) => return Some(Tracked(tok.tracked_unwrap())),
                Err(cur) => c = cur,
            }
        }
        None
    }

    /// Returns `0` if acquired, non-zero (`-EBUSY`-style / `1`) if exhausted.
    pub fn down_trylock(&self) -> (code: i32)
        ensures
            code == 0i32 || code == 1i32,
    {
        SemState::trylock_code(self.down_trylock_tok().is_some())
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn try_up_tok(&self) -> (res: Option<Tracked<sem_proto::ups>>)
        ensures
            res.is_some() ==> (res.unwrap()@.instance_id() == self.spec_id() && res.unwrap()@.count() == 1),
    {
        proof { use_type_invariant(self); }
        let mut c = atomic_with_ghost!(&self.count => load(); ghost g => {});
        while let Some(next) = SemState::new(c).try_up()
            invariant
                self.wf(),
        {
            let tracked mut tok: Option<sem_proto::ups> = None;
            let res = atomic_with_ghost!(
                &self.count => compare_exchange_weak(c, next.count);
                update prev -> next_v;
                returning ret;
                ghost g => {
                    if ret.is_ok() {
                        tok = Some(self.inst.borrow().try_up(next.count, &mut g));
                    }
                }
            );
            match res {
                Ok(_) => return Some(Tracked(tok.tracked_unwrap())),
                Err(cur) => c = cur,
            }
        }
        None
    }

    pub fn is_available(&self) -> (ok: bool) {
        proof { use_type_invariant(self); }
        let c = atomic_with_ghost!(&self.count => load(); ghost g => {});
        SemState::new(c).is_available()
    }

    pub fn count(&self) -> (c: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.count => load(); ghost g => {})
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn down(&self) {
        crate::lockdep::might_sleep("semaphore_down");
        let pred = SemReady { sem: self };
        while self.down_trylock() != 0 {
            hooks::wait(0, &pred);
        }
    }

    pub fn up(&self) {
        let _ = self.try_up_tok();
        let _ = hooks::call_op(hooks::HookOp::Wake { addr: 0 });
    }
}

struct SemReady<'a> {
    sem: &'a Semaphore,
}

impl<'a> hooks::WaitPred for SemReady<'a> {
    fn ready(&self) -> (ok: bool) {
        self.sem.is_available()
    }
}

} // verus!
