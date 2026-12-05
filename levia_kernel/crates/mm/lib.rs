// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Lane B, milestone M3: the memory manager's core, written to be tested on
//! the host over a byte arena and used in the image over real RAM.
//!
//! Three layers, the same three the C tree has, each with the C's name so a
//! reader can follow the two side by side:
//!
//!   memblock   boot-time regions: what RAM exists, what is already spoken
//!              for (the image, the device tree, the initrd), and a bump
//!              allocator for the few things needed before the page allocator
//!              exists -- chiefly the page allocator's own metadata.
//!   buddy      the page allocator: power-of-two blocks up to order 10
//!              (4 MiB), free lists threaded through the free pages
//!              themselves, one `Page` of metadata per page frame.
//!   slab       `kmalloc`/`kfree`: size classes on top of the buddy, each
//!              slab a page block with a free list threaded through its free
//!              objects, the owning class recorded in the page metadata so
//!              `kfree` needs only the pointer.
//!
//! No `alloc` crate: this IS the allocator. `unsafe` is confined to the
//! places that treat page memory as list links, and each says why it is
//! sound.
#![cfg_attr(not(test), no_std)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub mod buddy;
pub mod kfree_rcu;
pub mod kmem_cache;
pub mod memblock;
pub mod nolock;
pub mod pgtable;
pub(crate) mod raw_mem;
pub mod slab;

pub use raw_mem::addr_to_ptr;

verus! {

global size_of usize == 8;

pub const PAGE_SHIFT: usize = 12;
pub const PAGE_SIZE: usize = 1 << PAGE_SHIFT;

/// Physical frame number: physical address >> 12. The unit every layer
/// speaks, so an address is never confused with a count.
pub type Pfn = usize;

} // verus!

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
