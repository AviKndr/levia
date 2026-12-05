// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `kmalloc_nolock()` and `kfree_nolock()`: allocation from a context that
//! may have interrupted the allocator itself.
//!
//! The C's reason for these is NMI context -- a perf overflow handler, a BPF
//! program attached to one -- which arrives even with interrupts disabled, so
//! it can land in the middle of kmalloc() with the per-CPU slab lock held.
//! Taking that lock would deadlock; touching the free lists without it would
//! corrupt them. SLUB's answer, and this one:
//!
//!   kmalloc_nolock  trylock. If the interrupted context holds the lock, fail
//!                   -- return NULL, which callers in that context must
//!                   already handle -- and never touch the allocator's state.
//!   kfree_nolock    trylock. If held, push the object onto a lock-free list
//!                   (through the object's own first word, as SLUB's
//!                   defer_free() does) and return; whoever releases the lock
//!                   next frees it.
//!
//! The lock is `NolockGate`: every ordinary allocation takes it for the
//! duration (`Kmalloc` is used through `with_lock`), which in the image is
//! also the section interrupts are off for. It is separate from `Kmalloc` so
//! that an interrupting context only ever touches the gate's atomics while
//! the interrupted one holds `&mut Kmalloc` -- the nolock paths dereference
//! the allocator only after winning the trylock, when nobody else can hold it.
use crate::buddy::Zone;
use crate::raw_mem::{addr_to_ptr, phys_read, phys_write, PhysAtomic};
use crate::slab::{class_index, Kmalloc};
#[cfg(verus_keep_ghost)]
use crate::slab::CLASSES;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// Abstract model of `NolockGate` protocol states (mutual exclusion and draining).
pub open spec fn spec_gate_try_lock(holder_active: bool, deferred_len: nat) -> (bool, nat, bool) {
    if holder_active {
        (true, deferred_len, false)
    } else {
        (true, deferred_len, true)
    }
}

pub open spec fn spec_gate_defer(holder_active: bool, deferred_len: nat) -> (bool, nat) {
    (holder_active, deferred_len + 1)
}

pub open spec fn spec_gate_drain_one(holder_active: bool, deferred_len: nat) -> (bool, nat) {
    (holder_active, if deferred_len > 0 { (deferred_len - 1) as nat } else { 0 })
}

pub open spec fn spec_gate_is_idle(holder_active: bool, deferred_len: nat) -> bool {
    !holder_active && deferred_len == 0
}

pub proof fn lemma_gate_mutual_exclusion(holder_active: bool, deferred_len: nat)
    ensures
        holder_active ==> !spec_gate_try_lock(holder_active, deferred_len).2,
        !holder_active ==> (spec_gate_try_lock(holder_active, deferred_len).2
            && spec_gate_try_lock(holder_active, deferred_len).0),
        spec_gate_defer(holder_active, deferred_len).1 == deferred_len + 1,
        deferred_len == 1 ==> spec_gate_is_idle(
            false,
            spec_gate_drain_one(true, deferred_len).1,
        ),
{
}

/// Verified size-class lookup for nolock callers: returns `Some(ci)` iff `1 <= size <= 8192`.
pub fn nolock_class_for(size: usize) -> (res: Option<usize>)
    ensures
        size == 0 ==> res.is_none(),
        size > 8192 ==> res.is_none(),
        (1 <= size && size <= 8192) <==> res.is_some(),
        res.is_some() ==> ({
            let ci = res.unwrap();
            ci < CLASSES.len()
                && CLASSES[ci as int] >= size
                && (ci == 0 || CLASSES[(ci - 1) as int] < size)
        }),
{
    if size == 0 {
        return None;
    }
    class_index(size)
}

pub struct NolockGate {
    busy: PhysAtomic,
    deferred: PhysAtomic,
    /// How many frees were deferred, for tests and /proc-style accounting.
    pub deferred_frees: PhysAtomic,
}

impl NolockGate {
    pub const fn new() -> NolockGate {
        NolockGate {
            busy: PhysAtomic::new(0),
            deferred: PhysAtomic::new(0),
            deferred_frees: PhysAtomic::new(0),
        }
    }

    pub fn try_lock(&self) -> bool {
        self.busy.swap(1) == 0
    }

    fn take_deferred_head(&self) -> *mut usize {
        addr_to_ptr(self.deferred.swap(0)) as *mut usize
    }

    fn release_and_needs_relock(&self) -> bool {
        let _ = self.busy.swap(0);
        self.deferred.load() != 0
    }

    unsafe fn read_deferred_next(p: *mut usize) -> *mut usize {
        addr_to_ptr(phys_read::<usize>(p as usize)) as *mut usize
    }

    /// Release, freeing whatever was deferred while the lock was held --
    /// including anything deferred during the drain, and anything that
    /// arrives between the drain and the release.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn unlock(&self, km: &mut Kmalloc, zone: &mut Zone)
        requires
            old(km).spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(km).spec_wf(),
            final(zone).spec_wf(),
    {
        loop
            invariant
                km.spec_wf(),
                zone.spec_wf(),
        {
            let mut p = self.take_deferred_head();
            while (p as usize) != 0
                invariant
                    km.spec_wf(),
                    zone.spec_wf(),
            {
                // SAFETY: pushed by kfree_nolock, which owned the object.
                let next = unsafe { Self::read_deferred_next(p) };
                km.kfree(zone, p as *mut u8);
                p = next;
            }
            if !self.release_and_needs_relock() || !self.try_lock() {
                return;
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn defer(&self, p: *mut u8) {
        let obj_addr = p as usize;
        let mut head = self.deferred.load();
        loop {
            // SAFETY: the caller gave the object up; its first word is ours.
            unsafe { phys_write::<usize>(obj_addr, head) };
            match self.deferred.cas_weak(head, obj_addr) {
                Ok(_) => break,
                Err(h) => head = h,
            }
        }
        loop {
            let cur = self.deferred_frees.load();
            if self.deferred_frees.cas_weak(cur, cur.wrapping_add(1)).is_ok() {
                break;
            }
        }
    }

    pub fn is_idle(&self) -> bool {
        self.busy.load() == 0 && self.deferred.load() == 0
    }
}

/// `kmalloc_nolock(size)`. NULL when the allocator is busy under us.
pub fn kmalloc_nolock(
    gate: &NolockGate,
    km: &mut Kmalloc,
    zone: &mut Zone,
    size: usize,
) -> (res: Option<*mut u8>)
    requires
        old(km).spec_wf(),
        old(zone).spec_wf(),
    ensures
        final(km).spec_wf(),
        final(zone).spec_wf(),
        size == 0 ==> res.is_none(),
{
    if size == 0 {
        return None;
    }
    if !gate.try_lock() {
        return None;
    }
    let r = km.kmalloc(zone, size);
    gate.unlock(km, zone);
    r
}

/// `kfree_nolock(p)`. Never fails: deferred when the allocator is busy.
pub fn kfree_nolock(gate: &NolockGate, km: &mut Kmalloc, zone: &mut Zone, p: *mut u8)
    requires
        old(km).spec_wf(),
        old(zone).spec_wf(),
    ensures
        final(km).spec_wf(),
        final(zone).spec_wf(),
{
    if (p as usize) == 0 {
        return;
    }
    if !gate.try_lock() {
        gate.defer(p);
        return;
    }
    km.kfree(zone, p);
    gate.unlock(km, zone);
}

} // verus!
