// SPDX-License-Identifier: Apache-2.0
//! Irreducible physical-RAM TCB primitives for `crates/mm`.
//!
//! Buddy split/coalesce, 4-level page-table walks, and slab freelists verify
//! inside `verus!` on top of these primitives.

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

} // verus!
