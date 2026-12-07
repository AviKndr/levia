// SPDX-License-Identifier: Apache-2.0
//! Host/kernel hooks and verified atomic/hook primitives for `sync`.
use crate::lockdep::{HeldLocks, Kind, Report};
#[cfg(not(verus_keep_ghost))]
use crate::vshim::*;
#[cfg(verus_keep_ghost)]
use vstd::atomic_ghost::*;
#[cfg(verus_keep_ghost)]
use vstd::cell::pcell::{PCell, PointsTo};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

struct_with_invariants! {
    pub struct AtomicBoolCell {
        val: AtomicBool<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: bool, g: ()) { true }
    }
}

impl AtomicBoolCell {
    pub const fn new(v: bool) -> (s: Self) {
        AtomicBoolCell { val: AtomicBool::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: bool) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_relaxed(&self) -> (v: bool) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.load(core::sync::atomic::Ordering::Relaxed)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: bool) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store_relaxed(&self, v: bool) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => store(v); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.store(v, core::sync::atomic::Ordering::Relaxed);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: bool) -> (old: bool) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: bool, new: bool) -> (res: Result<bool, bool>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: bool, new: bool) -> (res: Result<bool, bool>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, v: bool) -> (old: bool) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, v: bool) -> (old: bool) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(v); ghost g => {})
    }
}

struct_with_invariants! {
    pub struct AtomicU32Cell {
        val: AtomicU32<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: u32, g: ()) { true }
    }
}

impl AtomicU32Cell {
    pub const fn new(v: u32) -> (s: Self) {
        AtomicU32Cell { val: AtomicU32::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_relaxed(&self) -> (v: u32) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.load(core::sync::atomic::Ordering::Relaxed)
        }
    }

    /// Sequentially-consistent load (`LDAR` on ARMv8.3+/v8.4+, never `LDAPR`/`LDAPUR`).
    /// Required for Dekker Store-Load ordering after a `SeqCst` release store (e.g.,
    /// mutex/rwsem unlock checking waiter count under `FEAT_RCPC`/`FEAT_LRCPC2`).
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_seq_cst(&self) -> (v: u32) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.load(core::sync::atomic::Ordering::SeqCst)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store_relaxed(&self, v: u32) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => store(v); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.store(v, core::sync::atomic::Ordering::Relaxed);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add(&self, n: u32) -> (old: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_sub(&self, n: u32) -> (old: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_sub_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: u32) -> (old: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: u32, new: u32) -> (res: Result<u32, u32>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: u32, new: u32) -> (res: Result<u32, u32>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, mask: u32) -> (old: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, mask: u32) -> (old: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_max(&self, v: u32) -> (old: u32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_max(v); ghost g => {})
    }
}

struct_with_invariants! {
    pub struct AtomicU64Cell {
        val: AtomicU64<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: u64, g: ()) { true }
    }
}

impl AtomicU64Cell {
    pub const fn new(v: u64) -> (s: Self) {
        AtomicU64Cell { val: AtomicU64::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_relaxed(&self) -> (v: u64) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.load(core::sync::atomic::Ordering::Relaxed)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store_relaxed(&self, v: u64) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => store(v); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.store(v, core::sync::atomic::Ordering::Relaxed);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add(&self, n: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add_relaxed(&self, n: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.fetch_add(n, core::sync::atomic::Ordering::Relaxed)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_sub(&self, n: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_sub_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: u64, new: u64) -> (res: Result<u64, u64>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: u64, new: u64) -> (res: Result<u64, u64>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, mask: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, mask: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_max(&self, v: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_max(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn fetch_xor(&self, mask: u64) -> (old: u64) {
        proof { use_type_invariant(self); }
        let mut cur = self.load();
        loop
            invariant
                self.wf(),
        {
            match self.compare_exchange(cur, cur ^ mask) {
                Ok(_) => return cur,
                Err(obs) => cur = obs,
            }
        }
    }
}

struct_with_invariants! {
    pub struct AtomicUsizeCell {
        val: AtomicUsize<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: usize, g: ()) { true }
    }
}

impl AtomicUsizeCell {
    pub const fn new(v: usize) -> (s: Self) {
        AtomicUsizeCell { val: AtomicUsize::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_relaxed(&self) -> (v: usize) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.load(core::sync::atomic::Ordering::Relaxed)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store_relaxed(&self, v: usize) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => store(v); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.store(v, core::sync::atomic::Ordering::Relaxed);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: usize) -> (old: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: usize, new: usize) -> (res: Result<usize, usize>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: usize, new: usize) -> (res: Result<usize, usize>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add(&self, n: usize) -> (old: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_sub(&self, n: usize) -> (old: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_sub_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, mask: usize) -> (old: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, mask: usize) -> (old: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_max(&self, v: usize) -> (old: usize) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_max(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn fetch_dec_sat(&self) {
        proof { use_type_invariant(self); }
        let mut cur = atomic_with_ghost!(&self.val => load(); ghost g => {});
        loop
            invariant
                self.wf(),
        {
            let next = cur.saturating_sub(1);
            let res = atomic_with_ghost!(&self.val => compare_exchange_weak(cur, next); ghost g => {});
            match res {
                Ok(_) => break,
                Err(v) => cur = v,
            }
        }
    }
}

struct_with_invariants! {
    pub struct AtomicU8Cell {
        val: AtomicU8<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: u8, g: ()) { true }
    }
}

impl AtomicU8Cell {
    pub const fn new(v: u8) -> (s: Self) {
        AtomicU8Cell { val: AtomicU8::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: u8) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: u8) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: u8) -> (old: u8) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: u8, new: u8) -> (res: Result<u8, u8>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: u8, new: u8) -> (res: Result<u8, u8>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add(&self, n: u8) -> (old: u8) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_sub(&self, n: u8) -> (old: u8) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_sub_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, mask: u8) -> (old: u8) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, mask: u8) -> (old: u8) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {})
    }
}

struct_with_invariants! {
    pub struct AtomicU16Cell {
        val: AtomicU16<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: u16, g: ()) { true }
    }
}

impl AtomicU16Cell {
    pub const fn new(v: u16) -> (s: Self) {
        AtomicU16Cell { val: AtomicU16::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: u16) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_relaxed(&self) -> (v: u16) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.load(core::sync::atomic::Ordering::Relaxed)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: u16) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store_relaxed(&self, v: u16) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => store(v); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.store(v, core::sync::atomic::Ordering::Relaxed);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: u16) -> (old: u16) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: u16, new: u16) -> (res: Result<u16, u16>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: u16, new: u16) -> (res: Result<u16, u16>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add(&self, n: u16) -> (old: u16) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_sub(&self, n: u16) -> (old: u16) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_sub_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, mask: u16) -> (old: u16) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, mask: u16) -> (old: u16) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {})
    }
}

struct_with_invariants! {
    pub struct AtomicI32Cell {
        val: AtomicI32<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: i32, g: ()) { true }
    }
}

impl AtomicI32Cell {
    pub const fn new(v: i32) -> (s: Self) {
        AtomicI32Cell { val: AtomicI32::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: i32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_relaxed(&self) -> (v: i32) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.load(core::sync::atomic::Ordering::Relaxed)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: i32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store_relaxed(&self, v: i32) {
        proof { use_type_invariant(self); }
        #[cfg(verus_keep_ghost)]
        {
            atomic_with_ghost!(&self.val => store(v); ghost g => {})
        }
        #[cfg(not(verus_keep_ghost))]
        {
            self.val.inner.store(v, core::sync::atomic::Ordering::Relaxed);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: i32) -> (old: i32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: i32, new: i32) -> (res: Result<i32, i32>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: i32, new: i32) -> (res: Result<i32, i32>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add(&self, n: i32) -> (old: i32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_sub(&self, n: i32) -> (old: i32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_sub_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, mask: i32) -> (old: i32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, mask: i32) -> (old: i32) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {})
    }
}

struct_with_invariants! {
    pub struct AtomicI64Cell {
        val: AtomicI64<_, (), _>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on val is (v: i64, g: ()) { true }
    }
}

impl AtomicI64Cell {
    pub const fn new(v: i64) -> (s: Self) {
        AtomicI64Cell { val: AtomicI64::new(Ghost(()), v, Tracked(())) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load(&self) -> (v: i64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => load(); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn store(&self, v: i64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => store(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn swap(&self, v: i64) -> (old: i64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => swap(v); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange(&self, cur: i64, new: i64) -> (res: Result<i64, i64>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn compare_exchange_weak(&self, cur: i64, new: i64) -> (res: Result<i64, i64>) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => compare_exchange_weak(cur, new); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_add(&self, n: i64) -> (old: i64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_add_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_sub(&self, n: i64) -> (old: i64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_sub_wrapping(n); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_and(&self, mask: i64) -> (old: i64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_and(mask); ghost g => {})
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn fetch_or(&self, mask: i64) -> (old: i64) {
        proof { use_type_invariant(self); }
        atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {})
    }
}

type OnceSlotState<T> = (
    Option<PointsTo<T>>,
    Option<Shared<PointsTo<T>>>,
);

struct_with_invariants! {
    /// Generic write-once atomic slot backed by `PCell<T>` + `Shared<PointsTo<T>>`.
    pub struct OnceSlot<T: Copy + Send + Sync> {
        state: AtomicU32<_, OnceSlotState<T>, _>,
        cell: PCell<T>,
        default_val: T,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on state with (cell) is (v: u32, g: OnceSlotState<T>) {
            &&& (v == 0u32 ==> g.0.is_some() && g.0.unwrap().id() == cell.id() && g.1.is_none())
            &&& (v == 1u32 ==> g.0.is_none() && g.1.is_none())
            &&& (v == 2u32 ==> g.0.is_none() && g.1.is_some() && g.1.unwrap()@.id() == cell.id())
            &&& (v <= 2u32)
        }
    }
}

impl<T: Copy + Send + Sync> OnceSlot<T> {
    pub const fn new(default_val: T) -> (s: Self) {
        #[cfg(verus_keep_ghost)]
        {
            let (cell, Tracked(perm)) = PCell::new(default_val);
            let state = AtomicU32::new(Ghost(cell), 0u32, Tracked((Some(perm), None)));
            OnceSlot { state, cell, default_val }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            let state = AtomicU32::new(Ghost::assume_new(), 0u32, Tracked::assume_new());
            OnceSlot { state, cell: PCell::from_inner(default_val), default_val }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn set(&self, val: T) {
        proof { use_type_invariant(self); }
        let tracked mut perm_opt: Option<PointsTo<T>> = None;
        let res = atomic_with_ghost!(
            &self.state => compare_exchange(0u32, 1u32);
            ghost g => {
                if let Some(p) = g.0 {
                    g = (None, None);
                    perm_opt = Some(p);
                }
            }
        );
        if res.is_ok() {
            let tracked mut perm = perm_opt.tracked_unwrap();
            let _old = self.cell.replace(Tracked(&mut perm), val);
            let tracked sh = Shared::new(perm);
            atomic_with_ghost!(
                &self.state => store(2u32);
                ghost g => {
                    g = (None, Some(sh));
                }
            );
        } else {
            loop
                invariant
                    self.wf(),
            {
                let st = atomic_with_ghost!(&self.state => load(); ghost g => {});
                if st == 2u32 {
                    break;
                }
                #[cfg(not(verus_keep_ghost))]
                core::hint::spin_loop();
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn get(&self) -> (val: T) {
        proof { use_type_invariant(self); }
        let tracked mut sh_opt: Option<Shared<PointsTo<T>>> = None;
        let st = atomic_with_ghost!(
            &self.state => load();
            returning v;
            ghost g => {
                if let Some(ref s) = g.1 {
                    sh_opt = Some(s.clone());
                }
            }
        );
        if st == 2u32 {
            let tracked sh = sh_opt.tracked_unwrap();
            let tracked perm: &PointsTo<T> = sh.borrow();
            *self.cell.borrow(Tracked(perm))
        } else {
            self.default_val
        }
    }
}

pub trait WaitPred {
    fn ready(&self) -> (ok: bool);
}

pub struct WaitPredRef<'a> {
    inner: &'a dyn WaitPred,
}

impl<'a> WaitPredRef<'a> {
    pub fn ready(&self) -> (ok: bool) {
        self.inner.ready()
    }
}

#[derive(Clone, Copy)]
pub enum HookOp {
    IrqSave,
    IrqRestore { flags: usize },
    PreemptDisable,
    PreemptEnable,
    IrqSavePreemptDisable,
    IrqRestorePreemptEnable { flags: usize },
    InAtomic,
    Wake { addr: usize },
    HeldPush { class: u32, kind: Kind, instance: usize },
    HeldPushIfEmpty { class: u32, kind: Kind, instance: usize },
    HeldPopMatching { class: u32, instance: usize },
    HeldSpinlocks,
    HeldCount,
    /// Fused spin_lock_irqsave enter: masks IRQs, increments preempt_count, and
    /// if `class != 0` and held stack is empty pushes `(class, Spin, instance)`.
    /// Returns `(flags & 0xffff) | ((need_slow_deps as usize) << 16)`.
    SpinIrqEnter { class: u32, instance: usize },
    /// Fused spin_unlock_irqrestore exit: pops `(class, instance)` if `class != 0`,
    /// decrements preempt_count, restores IRQs, and reschedules if needed.
    /// Returns `0` ONLY on BadUnlock when `class != 0`.
    SpinIrqExit { class: u32, instance: usize, flags: usize },
    /// Fused spin_lock enter (preempt_disable + HeldPushIfEmpty).
    /// Returns `0` if done/unregistered, `1` if `need_slow_deps`.
    SpinEnter { class: u32, instance: usize },
    /// Fused spin_unlock exit (HeldPopMatching + preempt_enable).
    /// Returns `0` ONLY on BadUnlock when `class != 0`.
    SpinExit { class: u32, instance: usize },
    /// Fused mutex_lock enter: checks might_sleep and pushes `(class, Mutex, instance)`
    /// if held stack is empty. Returns bit 0 = need_slow_deps, bit 1 = sleeping_in_atomic,
    /// bits 8.. = spinlocks_held (when sleeping_in_atomic).
    MutexEnter { class: u32, instance: usize },
    /// Fused mutex_unlock exit (HeldPopMatching without redundant DAIF ops).
    /// Returns `0` ONLY on BadUnlock when `class != 0`.
    MutexExit { class: u32, instance: usize },
    /// Low-power wait hint for sustained spinlock contention (ARM64 `WFE` + timer event stream).
    SpinWait,
    /// Monotonic timestamp in nanoseconds since boot (must be lock-free).
    NowNs,
    /// Trace lock acquisition / contention event (must be recursion-guarded in implementer).
    LockTrace { class_id: u32, wait_ns: u64, contended: bool },
}

pub trait SyncHooks: Sync {
    fn call_op(&self, op: HookOp) -> (res: usize);
    fn held_snapshot(&self, out: &mut HeldLocks) -> (active: bool);
    fn held_classes_fast(&self, out: &mut [u32; 8]) -> (n: usize)
        requires
            old(out)@.len() == 8,
        ensures
            final(out)@.len() == 8;
    fn report(&self, r: &Report);
    fn wait(&self, addr: usize, pred: WaitPredRef<'_>);
}

pub struct DefaultHooks;

impl SyncHooks for DefaultHooks {
    fn call_op(&self, op: HookOp) -> (res: usize) {
        match op {
            // `2` marks "no held tracker registered" so early boot unlocks do not
            // emit spurious `BadUnlock` reports before `hooks::set`.
            HookOp::HeldPopMatching { .. }
            | HookOp::SpinIrqExit { .. }
            | HookOp::SpinExit { .. }
            | HookOp::MutexExit { .. } => 2,
            HookOp::HeldCount | HookOp::HeldPushIfEmpty { .. } => usize::MAX,
            HookOp::SpinWait => {
                #[cfg(not(verus_keep_ghost))]
                core::hint::spin_loop();
                0
            }
            _ => 0,
        }
    }

    fn held_snapshot(&self, out: &mut HeldLocks) -> (active: bool) {
        out.n = 0;
        false
    }

    fn held_classes_fast(&self, _out: &mut [u32; 8]) -> (n: usize) {
        usize::MAX
    }

    fn report(&self, _r: &Report) {}

    #[verifier::exec_allows_no_decreases_clause]
    fn wait(&self, _addr: usize, pred: WaitPredRef<'_>) {
        while !pred.ready() {
            #[cfg(not(verus_keep_ghost))]
            core::hint::spin_loop();
        }
    }
}

pub exec static DEFAULT_HOOKS: DefaultHooks = DefaultHooks;

type OnceState = (
    Option<PointsTo<&'static dyn SyncHooks>>,
    Option<Shared<PointsTo<&'static dyn SyncHooks>>>,
);

struct_with_invariants! {
    pub struct OnceHooks {
        state: AtomicU32<_, OnceState, _>,
        cell: PCell<&'static dyn SyncHooks>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        invariant on state with (cell) is (v: u32, g: OnceState) {
            &&& (v == 0u32 ==> g.0.is_some() && g.0.unwrap().id() == cell.id() && g.1.is_none())
            &&& (v == 1u32 ==> g.0.is_none() && g.1.is_none())
            &&& (v == 2u32 ==> g.0.is_none() && g.1.is_some() && g.1.unwrap()@.id() == cell.id())
            &&& (v <= 2u32)
        }
    }
}

impl OnceHooks {
    pub const fn new() -> (s: Self) {
        let (cell, Tracked(perm)) = PCell::new(&DEFAULT_HOOKS as &'static dyn SyncHooks);
        let state = AtomicU32::new(Ghost(cell), 0u32, Tracked((Some(perm), None)));
        OnceHooks { state, cell }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn set(&self, h: &'static dyn SyncHooks) {
        proof { use_type_invariant(self); }
        let tracked mut perm_opt: Option<PointsTo<&'static dyn SyncHooks>> = None;
        let res = atomic_with_ghost!(
            &self.state => compare_exchange(0u32, 1u32);
            ghost g => {
                if let Some(p) = g.0 {
                    g = (None, None);
                    perm_opt = Some(p);
                }
            }
        );
        if res.is_ok() {
            let tracked mut perm = perm_opt.tracked_unwrap();
            let _old = self.cell.replace(Tracked(&mut perm), h);
            let tracked sh = Shared::new(perm);
            atomic_with_ghost!(
                &self.state => store(2u32);
                ghost g => {
                    g = (None, Some(sh));
                }
            );
        } else {
            loop
                invariant
                    self.wf(),
            {
                let st = atomic_with_ghost!(&self.state => load(); ghost g => {});
                if st == 2u32 {
                    break;
                }
                #[cfg(not(verus_keep_ghost))]
                core::hint::spin_loop();
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn get(&self) -> (h: &'static dyn SyncHooks) {
        proof { use_type_invariant(self); }
        let tracked mut sh_opt: Option<Shared<PointsTo<&'static dyn SyncHooks>>> = None;
        let st = atomic_with_ghost!(
            &self.state => load();
            returning v;
            ghost g => {
                if let Some(ref s) = g.1 {
                    sh_opt = Some(s.clone());
                }
            }
        );
        if st == 2u32 {
            let tracked sh = sh_opt.tracked_unwrap();
            let tracked perm: &PointsTo<&'static dyn SyncHooks> = sh.borrow();
            *self.cell.borrow(Tracked(perm))
        } else {
            &DEFAULT_HOOKS
        }
    }
}

pub exec static HOOKS_STORE: OnceHooks = OnceHooks::new();
pub exec static NEXT_LOCK_ID: AtomicU64Cell = AtomicU64Cell::new(1);

pub fn set<H: SyncHooks + 'static>(h: &'static H) {
    HOOKS_STORE.set(h as &'static dyn SyncHooks);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn get() -> (h: &'static dyn SyncHooks) {
    HOOKS_STORE.get()
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn in_atomic() -> (ok: bool) {
    HOOKS_STORE.get().call_op(HookOp::InAtomic) != 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn call_op(op: HookOp) -> (res: usize) {
    HOOKS_STORE.get().call_op(op)
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn held_snapshot(out: &mut HeldLocks) -> (active: bool) {
    HOOKS_STORE.get().held_snapshot(out)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn held_classes_fast(out: &mut [u32; 8]) -> (n: usize)
    requires
        old(out)@.len() == 8,
    ensures
        final(out)@.len() == 8,
{
    HOOKS_STORE.get().held_classes_fast(out)
}

pub(crate) fn report(r: &Report) {
    HOOKS_STORE.get().report(r);
}

pub(crate) fn wait(addr: usize, pred: &dyn WaitPred) {
    HOOKS_STORE.get().wait(addr, WaitPredRef { inner: pred });
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn alloc_lock_id_slow(slot: &AtomicU64Cell) -> (id: usize) {
    let mut fresh = NEXT_LOCK_ID.fetch_add(1);
    if fresh == 0 {
        fresh = 1;
    }
    let res = slot.compare_exchange(0, fresh);
    let id = match res {
        Ok(_) => fresh,
        Err(existing) => existing,
    };
    id as usize
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn lock_id_of(slot: &AtomicU64Cell) -> (id: usize) {
    let cur = slot.load_relaxed();
    if cur != 0 {
        return cur as usize;
    }
    alloc_lock_id_slow(slot)
}

} // verus!
