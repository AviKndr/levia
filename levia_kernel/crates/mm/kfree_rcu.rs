// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Grace periods, as the allocator sees them.
//!
//! `kfree_rcu()` does not free: it queues the object, and the object is freed
//! once a grace period has elapsed -- once every reader that might still hold
//! a pointer to it has finished. That queue, and the barrier
//! `kmem_cache_destroy()` runs over it, are allocator code (`kvfree_rcu` in
//! `mm/slab_common.c`); only *knowing when a grace period has elapsed* is
//! RCU's. So the allocator asks through the same three calls the C uses, and
//! RCU (M4) answers them:
//!
//!   get_state   `get_state_synchronize_rcu()`: a cookie naming "a full grace
//!               period that starts after now"
//!   poll_state  `poll_state_synchronize_rcu(cookie)`: has it elapsed
//!   synchronize `synchronize_rcu()`: wait until one has
//!
//! Until M4 there is exactly one answer that is true, and `Uniprocessor` gives
//! it: one CPU, no preemption, and no RCU read-side critical sections exist
//! yet, so every point between two calls is a quiescent state and a grace
//! period elapses the moment one is asked for. That is Tiny RCU's reasoning,
//! not a stub -- it stops being true the day a reader can exist, which is the
//! day M4 replaces it.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub trait GracePeriods {
    fn get_state(&self) -> u64;
    fn poll_state(&self, cookie: u64) -> bool;
    fn synchronize(&mut self);
}

/// Grace periods on one CPU with no readers: `synchronize()` completes one.
pub struct Uniprocessor {
    completed: u64,
}

impl Uniprocessor {
    pub closed spec fn spec_completed(&self) -> u64 {
        self.completed
    }

    pub const fn new() -> (u: Uniprocessor)
        ensures
            u.spec_completed() == 0u64,
    {
        Uniprocessor { completed: 0 }
    }
}

impl GracePeriods for Uniprocessor {
    fn get_state(&self) -> (cookie: u64)
        ensures
            self.spec_completed() < u64::MAX ==> cookie == self.spec_completed() + 1,
            self.spec_completed() == u64::MAX ==> cookie == u64::MAX,
    {
        self.completed.saturating_add(1)
    }

    fn poll_state(&self, cookie: u64) -> (elapsed: bool)
        ensures
            elapsed <==> self.spec_completed() >= cookie,
    {
        self.completed >= cookie
    }

    fn synchronize(&mut self)
        ensures
            old(self).spec_completed() < u64::MAX ==> final(self).spec_completed() == old(self).spec_completed() + 1,
            old(self).spec_completed() == u64::MAX ==> final(self).spec_completed() == u64::MAX,
    {
        self.completed = self.completed.saturating_add(1);
    }
}

pub proof fn lemma_uniprocessor_grace_period(before: &Uniprocessor, after: &Uniprocessor, cookie: u64)
    requires
        before.spec_completed() < u64::MAX,
        cookie == before.spec_completed() + 1,
        after.spec_completed() == before.spec_completed() + 1,
    ensures
        before.spec_completed() < cookie,
        after.spec_completed() >= cookie,
{
}

} // verus!
