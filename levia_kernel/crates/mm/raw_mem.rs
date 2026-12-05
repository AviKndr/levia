// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Irreducible physical-RAM and atomic TCB primitives for `crates/mm`.
//!
//! All allocator algorithms (buddy split/coalesce, 4-level page-table walks,
//! slab/SLUB freelists and redzone/poison validation, and nolock Treiber drain
//! loops) verify inside `verus!` on top of these primitives.
use core::sync::atomic::{AtomicUsize, Ordering};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

/// Read a `Copy` value from physical-alias / arena address `addr`.
///
/// # Safety
/// `addr` must be properly aligned, valid for reads of `size_of::<T>()`, and
/// initialized for `T`.
#[verifier::external_body]
#[inline]
pub unsafe fn phys_read<T: Copy>(addr: usize) -> T {
    core::ptr::read_volatile(addr as *const T)
}

/// Write `val` to physical-alias / arena address `addr`.
///
/// # Safety
/// `addr` must be properly aligned and valid for writes of `size_of::<T>()`.
#[verifier::external_body]
#[inline]
pub unsafe fn phys_write<T>(addr: usize, val: T) {
    core::ptr::write_volatile(addr as *mut T, val)
}

/// Convert an identity/linear-map virtual address to a byte pointer.
#[verifier::external_body]
#[inline]
pub fn addr_to_ptr(addr: usize) -> (p: *mut u8)
    ensures
        (p as usize) == addr,
{
    addr as *mut u8
}

/// Write `count` bytes of `val` starting at `addr` (verified over `phys_write`).
///
/// # Safety
/// `[addr, addr + count)` must be valid for byte writes.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub unsafe fn phys_write_bytes(addr: usize, val: u8, count: usize)
    requires
        addr + count <= usize::MAX,
{
    #[cfg(verus_keep_ghost)]
    {
        let mut i: usize = 0;
        while i < count
            invariant
                0 <= i <= count,
                addr + count <= usize::MAX,
            decreases count - i,
        {
            phys_write::<u8>(addr + i, val);
            i += 1;
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        core::ptr::write_bytes(addr as *mut u8, val, count);
    }
}

/// Copy `count` non-overlapping bytes from `src` to `dst` (verified over `phys_read`/`phys_write`).
///
/// # Safety
/// `[src, src + count)` and `[dst, dst + count)` must be valid and non-overlapping.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub unsafe fn phys_copy_bytes(src: usize, dst: usize, count: usize)
    requires
        src + count <= usize::MAX,
        dst + count <= usize::MAX,
{
    #[cfg(verus_keep_ghost)]
    {
        let mut i: usize = 0;
        while i < count
            invariant
                0 <= i <= count,
                src + count <= usize::MAX,
                dst + count <= usize::MAX,
            decreases count - i,
        {
            let b: u8 = phys_read::<u8>(src + i);
            phys_write::<u8>(dst + i, b);
            i += 1;
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        core::ptr::copy_nonoverlapping(src as *const u8, dst as *mut u8, count);
    }
}

/// Word-sized atomic primitive backing `NolockGate` in `#![no_std]` code.
#[verifier::external_body]
pub struct PhysAtomic(AtomicUsize);

impl PhysAtomic {
    #[verifier::external_body]
    #[inline]
    pub const fn new(v: usize) -> Self {
        Self(AtomicUsize::new(v))
    }

    #[verifier::external_body]
    #[inline]
    pub fn load(&self) -> usize {
        self.0.load(Ordering::Acquire)
    }

    #[verifier::external_body]
    #[inline]
    pub fn swap(&self, v: usize) -> usize {
        self.0.swap(v, Ordering::AcqRel)
    }

    #[verifier::external_body]
    #[inline]
    pub fn cas_weak(&self, cur: usize, new: usize) -> Result<usize, usize> {
        self.0.compare_exchange_weak(cur, new, Ordering::Release, Ordering::Relaxed)
    }
}

} // verus!
