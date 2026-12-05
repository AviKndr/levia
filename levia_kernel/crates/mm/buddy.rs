// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The page allocator.
//!
//! One `Page` of metadata per frame, allocated from memblock before the
//! buddy exists. Free blocks are threaded through the free pages themselves:
//! a free block's first page holds a doubly-linked list node, so free memory
//! costs nothing to track -- the C tree does exactly this with
//! `struct page::buddy_list`. Blocks are powers of two up to `MAX_ORDER - 1`
//! (order 10, 4 MiB), split on allocation and merged with their buddy --
//! the block whose frame number differs in exactly bit `order` -- on free.
use crate::raw_mem::{addr_to_ptr, phys_read, phys_write};
use crate::{Pfn, PAGE_SHIFT, PAGE_SIZE};
use core::ptr;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::set_int_range;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_ORDER: usize = 11;

const FREE: u8 = 1 << 0;
const HEAD: u8 = 1 << 1; // first page of an allocated block, `order` valid

/// Per-frame metadata. Eight bytes: 2 GiB of RAM costs 4 MiB of these.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct Page {
    pub flags: u8,
    pub order: u8,
    /// For slab pages: the size class, `SLAB_NONE` otherwise.
    pub slab_class: u8,
    pub _pad: u8,
    /// For a tail page of a block: pages back to the head.
    pub head_offset: u32,
}

global size_of Page == 8;

pub const SLAB_NONE: u8 = 0xff;

#[repr(C)]
#[derive(Clone, Copy)]
struct Node {
    next: *mut Node,
    prev: *mut Node,
}

#[derive(Clone, Copy)]
struct FreeList {
    head: *mut Node,
    count: usize,
}

pub open spec fn spec_order_pages(order: usize) -> usize {
    1usize << order
}

pub open spec fn spec_order_mask(order: usize) -> usize {
    ((1usize << order) - 1) as usize
}

pub open spec fn spec_is_order_aligned(pfn: Pfn, order: usize) -> bool {
    (pfn & spec_order_mask(order)) == 0
}

pub open spec fn spec_min_pfn(a: Pfn, b: Pfn) -> Pfn {
    if a < b { a } else { b }
}

pub open spec fn spec_max_pfn(a: Pfn, b: Pfn) -> Pfn {
    if a < b { b } else { a }
}

pub open spec fn spec_buddy_pfn(pfn: Pfn, order: usize) -> Pfn {
    pfn ^ (1usize << order)
}

pub open spec fn spec_buddy_addr(addr: usize, order: usize) -> usize {
    addr ^ (PAGE_SIZE << order)
}

pub open spec fn spec_block_frames(pfn: Pfn, order: usize) -> Set<int> {
    set_int_range(pfn as int, (pfn as int) + ((1usize << order) as int))
}

pub open spec fn spec_zone_frames(base_pfn: Pfn, nr_pages: usize) -> Set<int> {
    set_int_range(base_pfn as int, (base_pfn as int) + (nr_pages as int))
}

/// Live theorem: splitting `(pfn, order + 1)` yields two disjoint order-`order`
/// blocks whose union equals the parent block `(pfn, order + 1)`.
pub proof fn theorem_buddy_split_disjoint(pfn: Pfn, order: usize)
    requires
        order + 1 < MAX_ORDER,
        spec_is_order_aligned(pfn, (order + 1) as usize),
        pfn <= usize::MAX - (1usize << ((order + 1) as usize)),
    ensures
        spec_block_frames(pfn, order).disjoint(
            spec_block_frames((pfn + (1usize << order)) as usize, order)
        ),
        spec_block_frames(pfn, order).union(
            spec_block_frames((pfn + (1usize << order)) as usize, order)
        ) =~= spec_block_frames(pfn, (order + 1) as usize),
{
    lemma_order_powers(order);
    lemma_order_powers((order + 1) as usize);
    lemma_buddy_split(pfn, order);
}

/// Live theorem: coalescing a block `(pfn, order)` with its buddy produces
/// disjoint half-blocks whose union equals the parent `(min(pfn, buddy), order + 1)`.
pub proof fn theorem_buddy_coalesce_disjoint(pfn: Pfn, order: usize)
    requires
        order + 1 < MAX_ORDER,
        spec_is_order_aligned(pfn, order),
        pfn <= usize::MAX - (1usize << order),
        spec_buddy_pfn(pfn, order) <= usize::MAX - (1usize << order),
    ensures
        spec_block_frames(pfn, order).disjoint(spec_block_frames(spec_buddy_pfn(pfn, order), order)),
        spec_block_frames(pfn, order).union(spec_block_frames(spec_buddy_pfn(pfn, order), order))
            =~= spec_block_frames(spec_min_pfn(pfn, spec_buddy_pfn(pfn, order)), (order + 1) as usize),
{
    lemma_order_powers(order);
    lemma_order_powers((order + 1) as usize);
    lemma_buddy_coalesce(pfn, order);
}

pub proof fn lemma_page_constants()
    ensures
        PAGE_SHIFT == 12usize,
        PAGE_SIZE == 4096usize,
        MAX_ORDER == 11usize,
{
    assert(PAGE_SIZE == 4096usize) by (bit_vector);
}

pub proof fn lemma_order_powers(order: usize)
    requires
        order < MAX_ORDER,
    ensures
        (1usize << order) >= 1usize,
        (1usize << order) <= 1024usize,
        order == 0 ==> (1usize << order) == 1usize,
        order + 1 < MAX_ORDER ==> (1usize << ((order + 1) as usize)) == 2 * (1usize << order),
        order > 0 ==> (1usize << order) == 2 * (1usize << ((order - 1) as usize)),
{
    assert((1usize << order) >= 1usize && (1usize << order) <= 1024usize) by (bit_vector)
        requires order < 11usize;
    if order == 0 {
        assert((1usize << order) == 1usize) by (bit_vector)
            requires order == 0usize;
    }
    if order + 1 < MAX_ORDER {
        let next = (order + 1) as usize;
        assert((1usize << next) == 2 * (1usize << order)) by (bit_vector)
            requires order < 10usize, next == (order + 1) as usize;
    }
    if order > 0 {
        let prev = (order - 1) as usize;
        assert((1usize << order) == 2 * (1usize << prev)) by (bit_vector)
            requires 0 < order && order < 11usize, prev == (order - 1) as usize;
    }
}

pub proof fn lemma_buddy_split(pfn: Pfn, order: usize)
    requires
        order + 1 < MAX_ORDER,
        spec_is_order_aligned(pfn, (order + 1) as usize),
    ensures
        spec_is_order_aligned(pfn, order),
        pfn <= usize::MAX - (1usize << order) ==> spec_is_order_aligned((pfn + (1usize << order)) as usize, order),
        pfn <= usize::MAX - (1usize << order) ==> spec_buddy_pfn(pfn, order) == (pfn + (1usize << order)) as usize,
        pfn <= usize::MAX - (1usize << order) ==> spec_buddy_pfn((pfn + (1usize << order)) as usize, order) == pfn,
{
    let next = (order + 1) as usize;
    assert((pfn & ((1usize << order) - 1) as usize) == 0usize) by (bit_vector)
        requires order < 10usize, next == (order + 1) as usize, (pfn & ((1usize << next) - 1) as usize) == 0usize;
    if pfn <= usize::MAX - (1usize << order) {
        let hi = (pfn + (1usize << order)) as usize;
        assert((hi & ((1usize << order) - 1) as usize) == 0usize) by (bit_vector)
            requires
                order < 10usize,
                next == (order + 1) as usize,
                (pfn & ((1usize << next) - 1) as usize) == 0usize,
                pfn <= usize::MAX - (1usize << order),
                hi == (pfn + (1usize << order)) as usize;
        assert((pfn ^ (1usize << order)) == hi) by (bit_vector)
            requires
                order < 10usize,
                next == (order + 1) as usize,
                (pfn & ((1usize << next) - 1) as usize) == 0usize,
                pfn <= usize::MAX - (1usize << order),
                hi == (pfn + (1usize << order)) as usize;
        assert((hi ^ (1usize << order)) == pfn) by (bit_vector)
            requires (pfn ^ (1usize << order)) == hi;
    }
}

pub proof fn lemma_buddy_coalesce(pfn: Pfn, order: usize)
    requires
        order + 1 < MAX_ORDER,
        spec_is_order_aligned(pfn, order),
    ensures
        spec_buddy_pfn(pfn, order) != pfn,
        spec_buddy_pfn(spec_buddy_pfn(pfn, order), order) == pfn,
        spec_is_order_aligned(spec_buddy_pfn(pfn, order), order),
        spec_is_order_aligned(
            spec_min_pfn(pfn, spec_buddy_pfn(pfn, order)),
            (order + 1) as usize,
        ),
        spec_min_pfn(pfn, spec_buddy_pfn(pfn, order))
            + (1usize << order)
            == spec_max_pfn(pfn, spec_buddy_pfn(pfn, order)),
        pfn <= usize::MAX - (1usize << order) && spec_buddy_pfn(pfn, order) <= usize::MAX - (1usize << order) ==>
            spec_min_pfn(pfn, spec_buddy_pfn(pfn, order))
                + (1usize << ((order + 1) as usize))
                == spec_max_pfn(pfn, spec_buddy_pfn(pfn, order))
                    + (1usize << order),
{
    let b = spec_buddy_pfn(pfn, order);
    let m = if pfn < b { pfn } else { b };
    let hi = if pfn < b { b } else { pfn };
    let next = (order + 1) as usize;
    assert(b != pfn && (b ^ (1usize << order)) == pfn) by (bit_vector)
        requires order < 10usize, b == (pfn ^ (1usize << order));
    assert((b & ((1usize << order) - 1) as usize) == 0usize) by (bit_vector)
        requires
            order < 10usize,
            (pfn & ((1usize << order) - 1) as usize) == 0usize,
            b == (pfn ^ (1usize << order));
    assert((m & ((1usize << next) - 1) as usize) == 0usize) by (bit_vector)
        requires
            order < 10usize,
            next == (order + 1) as usize,
            (pfn & ((1usize << order) - 1) as usize) == 0usize,
            b == (pfn ^ (1usize << order)),
            m == if pfn < b { pfn } else { b };
    assert(m + (1usize << order) == hi) by (bit_vector)
        requires
            order < 10usize,
            b == (pfn ^ (1usize << order)),
            m == if pfn < b { pfn } else { b },
            hi == if pfn < b { b } else { pfn };
    if pfn <= usize::MAX - (1usize << order) && b <= usize::MAX - (1usize << order) {
        assert((m + (1usize << next)) == (hi + (1usize << order))) by (bit_vector)
            requires
                order < 10usize,
                next == (order + 1) as usize,
                b == (pfn ^ (1usize << order)),
                m == if pfn < b { pfn } else { b },
                hi == if pfn < b { b } else { pfn },
                hi <= usize::MAX - (1usize << order);
    }
}

/// Compute the buddy PFN for block `(pfn, order)`: flips bit `order`.
pub fn buddy_pfn(pfn: Pfn, order: usize) -> (b: Pfn)
    requires
        order < MAX_ORDER,
    ensures
        b == spec_buddy_pfn(pfn, order),
        spec_buddy_pfn(b, order) == pfn,
        b != pfn,
        spec_is_order_aligned(pfn, order) ==> spec_is_order_aligned(b, order),
        order + 1 < MAX_ORDER && spec_is_order_aligned(pfn, order) ==> spec_is_order_aligned(
            spec_min_pfn(pfn, b),
            (order + 1) as usize,
        ),
{
    let b = pfn ^ (1usize << order);
    proof {
        assert(b != pfn && (b ^ (1usize << order)) == pfn) by (bit_vector)
            requires order < 11usize, b == (pfn ^ (1usize << order));
        assert((pfn & ((1usize << order) - 1) as usize) == 0usize ==> (b & ((1usize << order) - 1) as usize) == 0usize) by (bit_vector)
            requires order < 11usize, b == (pfn ^ (1usize << order));
        if order + 1 < MAX_ORDER && spec_is_order_aligned(pfn, order) {
            lemma_buddy_coalesce(pfn, order);
        }
    }
    b
}

/// Compute the buddy virtual/physical address for an order-`order` block.
pub fn buddy_addr(addr: usize, order: usize) -> (b: usize)
    requires
        order < MAX_ORDER,
    ensures
        b == spec_buddy_addr(addr, order),
        spec_buddy_addr(b, order) == addr,
        b != addr,
        (addr & (((PAGE_SIZE << order) - 1) as usize)) == 0
            ==> (b & (((PAGE_SIZE << order) - 1) as usize)) == 0,
{
    let b = addr ^ (PAGE_SIZE << order);
    proof {
        lemma_page_constants();
        assert(b != addr && (b ^ (4096usize << order)) == addr) by (bit_vector)
            requires order < 11usize, b == (addr ^ (4096usize << order));
        assert((addr & ((4096usize << order) - 1) as usize) == 0usize ==> (b & ((4096usize << order) - 1) as usize) == 0usize) by (bit_vector)
            requires order < 11usize, b == (addr ^ (4096usize << order));
    }
    b
}

/// Number of 4 KiB pages in a block of `order`.
pub const fn order_pages(order: usize) -> (n: usize)
    requires
        order < MAX_ORDER,
    ensures
        n == (1usize << order),
        1 <= n && n <= 1024,
{
    proof {
        lemma_order_powers(order);
    }
    1usize << order
}

/// A contiguous range of frames with one set of free lists.
pub struct Zone {
    base_pfn: Pfn,
    nr_pages: usize,
    pages: *mut Page,
    /// Virtual address of frame `base_pfn`; identity in M3, so `pfn << 12`.
    va_base: usize,
    free: [FreeList; MAX_ORDER],
    nr_free: usize,
}

impl Zone {
    pub closed spec fn spec_base_pfn(&self) -> Pfn {
        self.base_pfn
    }

    pub closed spec fn spec_nr_pages(&self) -> usize {
        self.nr_pages
    }

    pub closed spec fn spec_va_base(&self) -> usize {
        self.va_base
    }

    pub closed spec fn spec_nr_free(&self) -> usize {
        self.nr_free
    }

    pub closed spec fn spec_free_count(&self, o: int) -> usize {
        self.free[o].count
    }

    pub open spec fn spec_free_frames_from(&self, o: int) -> int
        decreases MAX_ORDER - o,
    {
        if o < 0 || o >= MAX_ORDER as int {
            0
        } else {
            (self.spec_free_count(o) as int) * ((1usize << (o as usize)) as int)
                + self.spec_free_frames_from(o + 1)
        }
    }

    pub open spec fn spec_free_list_frames(&self) -> int {
        self.spec_free_frames_from(0)
    }

    pub open spec fn spec_wf(&self) -> bool {
        self.spec_base_pfn() + self.spec_nr_pages() <= usize::MAX
            && (self.spec_va_base() as int) + (self.spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int
            && self.spec_nr_free() <= self.spec_nr_pages()
            && self.spec_free_list_frames() == self.spec_nr_free() as int
    }

    /// Build over frames `[base_pfn, base_pfn + nr_pages)`, all initially
    /// reserved. `pages` must point at `nr_pages` `Page`s that outlive the
    /// zone; `va_base` is where frame `base_pfn` is mapped.
    ///
    /// # Safety
    /// `pages` is valid and exclusively ours; frames the caller later frees
    /// are mapped, writable, and not used for anything else.
    pub unsafe fn new(base_pfn: Pfn, nr_pages: usize, pages: *mut Page, va_base: usize) -> (z: Zone)
        requires
            base_pfn + nr_pages <= usize::MAX,
            (va_base as int) + (nr_pages as int) * (PAGE_SIZE as int) <= usize::MAX as int,
        ensures
            z.spec_wf(),
            z.spec_base_pfn() == base_pfn,
            z.spec_nr_pages() == nr_pages,
            z.spec_va_base() == va_base,
            z.spec_nr_free() == 0,
            forall|o: int| 0 <= o < MAX_ORDER ==> z.spec_free_count(o) == 0,
    {
        let pages_addr = pages as usize;
        let mut i: usize = 0;
        while i < nr_pages
            invariant
                0 <= i <= nr_pages,
            decreases nr_pages - i,
        {
            phys_write::<Page>(
                pages_addr.wrapping_add(i.wrapping_mul(8)),
                Page { flags: 0, order: 0, slab_class: SLAB_NONE, _pad: 0, head_offset: 0 },
            );
            i += 1;
        }
        let empty = FreeList { head: ptr::null_mut(), count: 0 };
        let z = Zone { base_pfn, nr_pages, pages, va_base, free: [empty; MAX_ORDER], nr_free: 0 };
        proof {
            z.lemma_zero_free_lists(0);
        }
        z
    }

    proof fn lemma_zero_free_lists(&self, from: int)
        requires
            0 <= from <= MAX_ORDER as int,
            forall|o: int| 0 <= o < MAX_ORDER ==> self.spec_free_count(o) == 0,
        ensures
            self.spec_free_frames_from(from) == 0,
        decreases MAX_ORDER - from,
    {
        if from < MAX_ORDER as int {
            self.lemma_zero_free_lists(from + 1);
        }
    }

    #[inline]
    fn page_addr(&self, pfn: Pfn) -> usize
        requires
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
    {
        let off = pfn - self.base_pfn;
        (self.pages as usize).wrapping_add(off.wrapping_mul(8))
    }

    #[inline]
    pub(crate) fn read_page_meta(&self, pfn: Pfn) -> Page
        requires
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
    {
        // SAFETY: `pages` covers every frame `[base_pfn, base_pfn + nr_pages)`; see `new`.
        unsafe { phys_read::<Page>(self.page_addr(pfn)) }
    }

    #[inline]
    pub(crate) fn write_page_meta(&mut self, pfn: Pfn, pg: Page)
        requires
            old(self).spec_base_pfn() <= pfn,
            pfn < old(self).spec_base_pfn() + old(self).spec_nr_pages(),
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            forall|o: int| 0 <= o < MAX_ORDER ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
            final(self).spec_free_list_frames() == old(self).spec_free_list_frames(),
    {
        // SAFETY: `pages` covers every frame `[base_pfn, base_pfn + nr_pages)`; see `new`.
        unsafe { phys_write::<Page>(self.page_addr(pfn), pg) };
    }

    fn fl_is_empty(&self, order: usize) -> (empty: bool)
        requires
            order < MAX_ORDER,
        ensures
            empty <==> self.spec_free_count(order as int) == 0,
    {
        self.free[order].count == 0
    }

    fn page_is_free_at_order(&self, pfn: Pfn, order: usize) -> (ok: bool)
        requires
            order < MAX_ORDER,
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
        ensures
            ok ==> self.spec_free_count(order as int) >= 1,
    {
        let bp = self.read_page_meta(pfn);
        (bp.flags & FREE) != 0 && (bp.order as usize) == order && self.free[order].count >= 1
    }

    fn set_alloc_block_meta(&mut self, pfn: Pfn, order: usize)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() <= pfn,
            old(self).spec_base_pfn() + old(self).spec_nr_pages() <= usize::MAX,
            pfn + (1usize << order) <= old(self).spec_base_pfn() + old(self).spec_nr_pages(),
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            forall|o: int| 0 <= o < MAX_ORDER ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
            final(self).spec_free_list_frames() == old(self).spec_free_list_frames(),
    {
        proof {
            lemma_order_powers(order);
        }
        let n = 1usize << order;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == (1usize << order),
                n <= 1024usize,
                order < MAX_ORDER,
                self.spec_base_pfn() == old(self).spec_base_pfn(),
                self.spec_nr_pages() == old(self).spec_nr_pages(),
                self.spec_va_base() == old(self).spec_va_base(),
                self.spec_nr_free() == old(self).spec_nr_free(),
                forall|o: int| 0 <= o < MAX_ORDER ==> self.spec_free_count(o) == old(self).spec_free_count(o),
                self.spec_free_list_frames() == old(self).spec_free_list_frames(),
                self.spec_base_pfn() <= pfn,
                self.spec_base_pfn() + self.spec_nr_pages() <= usize::MAX,
                pfn + n <= self.spec_base_pfn() + self.spec_nr_pages(),
            decreases n - i,
        {
            let mut p = self.read_page_meta(pfn + i);
            p.flags = if i == 0 { HEAD } else { 0 };
            p.order = order as u8;
            p.head_offset = i as u32;
            p.slab_class = SLAB_NONE;
            self.write_page_meta(pfn + i, p);
            i += 1;
        }
    }

    fn mark_free_head(&mut self, pfn: Pfn, order: usize)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() <= pfn,
            pfn < old(self).spec_base_pfn() + old(self).spec_nr_pages(),
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            forall|o: int| 0 <= o < MAX_ORDER ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
            final(self).spec_free_list_frames() == old(self).spec_free_list_frames(),
    {
        let mut p = self.read_page_meta(pfn);
        p.flags = HEAD;
        p.order = order as u8;
        self.write_page_meta(pfn, p);
    }

    fn check_free_precond(&self, pfn: Pfn, _order: usize)
        requires
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
    {
        let _ = self.read_page_meta(pfn);
    }

    fn read_block_of(&self, pfn: Pfn) -> (res: (Pfn, usize))
        requires
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
    {
        let p = self.read_page_meta(pfn);
        let hoff = p.head_offset as usize;
        if hoff > pfn - self.base_pfn {
            return (pfn, 0);
        }
        let head = pfn - hoff;
        let hp = self.read_page_meta(head);
        (head, hp.order as usize)
    }

    #[inline]
    fn ptr_from_addr(addr: usize) -> (p: *mut u8)
        ensures
            (p as usize) == addr,
    {
        addr_to_ptr(addr)
    }

    #[inline]
    pub fn va_addr(&self, pfn: Pfn) -> (addr: usize)
        requires
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
            (self.spec_va_base() as int) + (self.spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
        ensures
            addr == self.spec_va_base() + ((pfn - self.spec_base_pfn()) as usize) * PAGE_SIZE,
    {
        let off = pfn - self.base_pfn;
        let _np = self.nr_pages;
        proof {
            lemma_page_constants();
            assert((_np as int) * 4096 <= usize::MAX as int);
            assert((_np << 12usize) == (_np * 4096) as usize
                && (off << 12usize) == (off * 4096) as usize
                && (off << 12usize) <= (_np << 12usize)) by (bit_vector)
                requires off < _np, (_np as int) * 4096 <= usize::MAX as int;
        }
        self.va_base + (off << PAGE_SHIFT)
    }

    #[inline]
    pub fn va(&self, pfn: Pfn) -> *mut u8
        requires
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
            (self.spec_va_base() as int) + (self.spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
    {
        Self::ptr_from_addr(self.va_addr(pfn))
    }

    #[inline]
    pub fn pfn_of_va(&self, va: usize) -> (res: Option<Pfn>)
        requires
            self.spec_base_pfn() + self.spec_nr_pages() <= usize::MAX,
            (self.spec_va_base() as int) + (self.spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
        ensures
            res.is_some() ==> {
                let p = res.unwrap();
                self.spec_base_pfn() <= p && p < self.spec_base_pfn() + self.spec_nr_pages()
            },
    {
        let np = self.nr_pages;
        proof {
            lemma_page_constants();
            assert((np << 12usize) == (np * 4096) as usize) by (bit_vector)
                requires (np as int) * 4096 <= usize::MAX as int;
        }
        let span = np << PAGE_SHIFT;
        if va < self.va_base || va >= self.va_base + span {
            return None;
        }
        let diff = va - self.va_base;
        let off = diff >> PAGE_SHIFT;
        proof {
            assert(off < np) by (bit_vector)
                requires
                    (np as int) * 4096 <= usize::MAX as int,
                    span == (np << 12usize),
                    diff < span,
                    off == (diff >> 12usize);
        }
        Some(self.base_pfn + off)
    }

    pub fn base_pfn(&self) -> (p: Pfn)
        ensures p == self.spec_base_pfn(),
    { self.base_pfn }

    pub fn nr_pages(&self) -> (n: usize)
        ensures n == self.spec_nr_pages(),
    { self.nr_pages }

    pub fn va_base(&self) -> (v: usize)
        ensures v == self.spec_va_base(),
    { self.va_base }

    pub fn nr_free(&self) -> (n: usize)
        ensures n == self.spec_nr_free(),
    { self.nr_free }

    pub fn free_per_order(&self) -> (out: [usize; MAX_ORDER])
        ensures
            forall|i: int| 0 <= i < MAX_ORDER ==> out[i] == self.spec_free_count(i),
    {
        let mut out = [0; MAX_ORDER];
        let mut i: usize = 0;
        while i < MAX_ORDER
            invariant
                0 <= i <= MAX_ORDER,
                forall|k: int| 0 <= k < i ==> out[k] == self.spec_free_count(k),
            decreases MAX_ORDER - i,
        {
            out[i] = self.free[i].count;
            i += 1;
        }
        out
    }

    unsafe fn list_push(&mut self, order: usize, pfn: Pfn)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() <= pfn,
            pfn + (1usize << order) <= old(self).spec_base_pfn() + old(self).spec_nr_pages(),
            (old(self).spec_va_base() as int) + (old(self).spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
            old(self).spec_free_count(order as int) < usize::MAX,
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            final(self).spec_free_count(order as int) == old(self).spec_free_count(order as int) + 1,
            forall|o: int| 0 <= o < MAX_ORDER && o != order as int
                ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
    {
        proof { lemma_order_powers(order); }
        let node_addr = self.va_addr(pfn);
        let node = Self::ptr_from_addr(node_addr) as *mut Node;
        let head = self.free[order].head;
        // SAFETY: a free frame's memory is ours to write; the list is
        // consistent by construction.
        phys_write::<Node>(node_addr, Node { next: head, prev: ptr::null_mut() });
        if (head as usize) != 0 {
            let mut hn = phys_read::<Node>(head as usize);
            hn.prev = node;
            phys_write::<Node>(head as usize, hn);
        }
        let cur = self.free[order];
        self.free[order] = FreeList { head: node, count: cur.count + 1 };
        let mut p = self.read_page_meta(pfn);
        p.flags = FREE;
        p.order = order as u8;
        self.write_page_meta(pfn, p);
    }

    unsafe fn list_remove(&mut self, order: usize, pfn: Pfn)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() <= pfn,
            pfn < old(self).spec_base_pfn() + old(self).spec_nr_pages(),
            (old(self).spec_va_base() as int) + (old(self).spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
            old(self).spec_free_count(order as int) >= 1,
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            final(self).spec_free_count(order as int) == old(self).spec_free_count(order as int) - 1,
            forall|o: int| 0 <= o < MAX_ORDER && o != order as int
                ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
    {
        proof { lemma_order_powers(order); }
        let node_addr = self.va_addr(pfn);
        let nd = phys_read::<Node>(node_addr);
        let next = nd.next;
        let prev = nd.prev;
        if (prev as usize) != 0 {
            let mut pn = phys_read::<Node>(prev as usize);
            pn.next = next;
            phys_write::<Node>(prev as usize, pn);
        } else {
            let cur = self.free[order];
            self.free[order] = FreeList { head: next, count: cur.count };
        }
        if (next as usize) != 0 {
            let mut nn = phys_read::<Node>(next as usize);
            nn.prev = prev;
            phys_write::<Node>(next as usize, nn);
        }
        let cur = self.free[order];
        self.free[order] = FreeList { head: cur.head, count: cur.count - 1 };
        let mut pg = self.read_page_meta(pfn);
        pg.flags = pg.flags & !FREE;
        self.write_page_meta(pfn, pg);
    }

    unsafe fn list_pop(&mut self, order: usize) -> (res: Option<Pfn>)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() + old(self).spec_nr_pages() <= usize::MAX,
            (old(self).spec_va_base() as int) + (old(self).spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
            old(self).spec_free_count(order as int) >= 1,
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            res.is_none() ==> (forall|o: int| 0 <= o < MAX_ORDER ==> final(self).spec_free_count(o) == old(self).spec_free_count(o)),
            res.is_some() ==> ({
                let p = res.unwrap();
                final(self).spec_free_count(order as int) == old(self).spec_free_count(order as int) - 1
                    && (forall|o: int| 0 <= o < MAX_ORDER && o != order as int ==> final(self).spec_free_count(o) == old(self).spec_free_count(o))
                    && old(self).spec_base_pfn() <= p
                    && p + (1usize << order) <= old(self).spec_base_pfn() + old(self).spec_nr_pages()
                    && spec_is_order_aligned(p, order)
            }),
    {
        let head = self.free[order].head;
        if (head as usize) == 0 {
            return None;
        }
        let pfn = match self.pfn_of_va(head as usize) {
            Some(p) => p,
            None => return None,
        };
        proof { lemma_order_powers(order); }
        let n = 1usize << order;
        if n > self.nr_pages - (pfn - self.base_pfn) || (pfn & (n - 1)) != 0 {
            return None;
        }
        self.list_remove(order, pfn);
        Some(pfn)
    }

    proof fn lemma_free_frames_nonneg_from(&self, from: int)
        requires
            0 <= from <= MAX_ORDER as int,
        ensures
            self.spec_free_frames_from(from) >= 0,
            forall|k: int| from <= k < MAX_ORDER as int ==>
                (self.spec_free_count(k) as int) * ((1usize << (k as usize)) as int) <= self.spec_free_frames_from(from),
        decreases MAX_ORDER - from,
    {
        if from < MAX_ORDER as int {
            self.lemma_free_frames_nonneg_from(from + 1);
            lemma_order_powers(from as usize);
        }
    }

    proof fn lemma_free_frames_delta(&self, other: &Zone, order: usize, delta: int)
        requires
            order < MAX_ORDER,
            other.spec_free_count(order as int) as int == self.spec_free_count(order as int) as int + delta,
            forall|o: int| 0 <= o < MAX_ORDER && o != order as int ==> other.spec_free_count(o) == self.spec_free_count(o),
        ensures
            other.spec_free_list_frames() == self.spec_free_list_frames() + delta * ((1usize << order) as int),
    {
        lemma_free_frames_delta_from(self, other, order, delta, 0);
    }

    unsafe fn list_push_checked(&mut self, order: usize, pfn: Pfn)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() <= pfn,
            pfn + (1usize << order) <= old(self).spec_base_pfn() + old(self).spec_nr_pages(),
            (old(self).spec_va_base() as int) + (old(self).spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
            old(self).spec_free_count(order as int) < usize::MAX,
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            final(self).spec_free_count(order as int) == old(self).spec_free_count(order as int) + 1,
            forall|o: int| 0 <= o < MAX_ORDER && o != order as int
                ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
            final(self).spec_free_list_frames() == old(self).spec_free_list_frames() + ((1usize << order) as int),
    {
        self.list_push(order, pfn);
        proof {
            old(self).lemma_free_frames_delta(self, order, 1);
        }
    }

    unsafe fn list_remove_checked(&mut self, order: usize, pfn: Pfn)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() <= pfn,
            pfn < old(self).spec_base_pfn() + old(self).spec_nr_pages(),
            (old(self).spec_va_base() as int) + (old(self).spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
            old(self).spec_free_count(order as int) >= 1,
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            final(self).spec_free_count(order as int) == old(self).spec_free_count(order as int) - 1,
            forall|o: int| 0 <= o < MAX_ORDER && o != order as int
                ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
            final(self).spec_free_list_frames() == old(self).spec_free_list_frames() - ((1usize << order) as int),
    {
        self.list_remove(order, pfn);
        proof {
            old(self).lemma_free_frames_delta(self, order, -1);
        }
    }

    unsafe fn list_pop_checked(&mut self, order: usize) -> (res: Option<Pfn>)
        requires
            order < MAX_ORDER,
            old(self).spec_base_pfn() + old(self).spec_nr_pages() <= usize::MAX,
            (old(self).spec_va_base() as int) + (old(self).spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
            old(self).spec_free_count(order as int) >= 1,
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free(),
            res.is_none() ==> (
                (forall|o: int| 0 <= o < MAX_ORDER ==> final(self).spec_free_count(o) == old(self).spec_free_count(o))
                    && final(self).spec_free_list_frames() == old(self).spec_free_list_frames()
            ),
            res.is_some() ==> ({
                let p = res.unwrap();
                final(self).spec_free_count(order as int) == old(self).spec_free_count(order as int) - 1
                    && (forall|o: int| 0 <= o < MAX_ORDER && o != order as int ==> final(self).spec_free_count(o) == old(self).spec_free_count(o))
                    && old(self).spec_base_pfn() <= p
                    && p + (1usize << order) <= old(self).spec_base_pfn() + old(self).spec_nr_pages()
                    && spec_is_order_aligned(p, order)
                    && final(self).spec_free_list_frames() == old(self).spec_free_list_frames() - ((1usize << order) as int)
            }),
    {
        let res = self.list_pop(order);
        proof {
            if res.is_some() {
                old(self).lemma_free_frames_delta(self, order, -1);
            } else {
                old(self).lemma_free_frames_delta(self, order, 0);
            }
        }
        res
    }

    #[inline]
    fn sub_nr_free(&mut self, delta: usize)
        requires
            delta <= old(self).spec_nr_free(),
        ensures
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            final(self).spec_nr_free() == old(self).spec_nr_free() - delta,
            forall|o: int| 0 <= o < MAX_ORDER ==> final(self).spec_free_count(o) == old(self).spec_free_count(o),
            final(self).spec_free_list_frames() == old(self).spec_free_list_frames(),
    {
        self.nr_free -= delta;
        proof {
            old(self).lemma_free_frames_delta(self, 0, 0);
        }
    }

    /// Allocate `1 << order` contiguous frames. Returns the first frame.
    pub fn alloc_pages(&mut self, order: usize) -> (res: Option<Pfn>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            res.is_none() ==> (final(self).spec_nr_free() == old(self).spec_nr_free()
                && forall|o: int| 0 <= o < MAX_ORDER ==> final(self).spec_free_count(o) == old(self).spec_free_count(o)),
            res.is_some() ==> ({
                let p = res.unwrap();
                order < MAX_ORDER
                    && old(self).spec_base_pfn() <= p
                    && p < old(self).spec_base_pfn() + old(self).spec_nr_pages()
                    && p + (1usize << order) <= old(self).spec_base_pfn() + old(self).spec_nr_pages()
                    && spec_is_order_aligned(p, order)
                    && spec_block_frames(p, order).subset_of(
                        spec_zone_frames(old(self).spec_base_pfn(), old(self).spec_nr_pages())
                    )
                    && final(self).spec_nr_free() == old(self).spec_nr_free() - (1usize << order)
            }),
    {
        if order >= MAX_ORDER {
            return None;
        }
        let mut cur = order;
        while cur < MAX_ORDER && self.fl_is_empty(cur)
            invariant
                order <= cur <= MAX_ORDER,
                self.spec_wf(),
                self.spec_base_pfn() == old(self).spec_base_pfn(),
                self.spec_nr_pages() == old(self).spec_nr_pages(),
                self.spec_va_base() == old(self).spec_va_base(),
                self.spec_nr_free() == old(self).spec_nr_free(),
                forall|o: int| 0 <= o < MAX_ORDER ==> self.spec_free_count(o) == old(self).spec_free_count(o),
            decreases MAX_ORDER - cur,
        {
            cur += 1;
        }
        if cur == MAX_ORDER {
            return None;
        }
        // SAFETY: list operations over frames the zone owns.
        let pfn = match unsafe { self.list_pop_checked(cur) } {
            Some(p) => p,
            None => return None,
        };
        proof {
            lemma_order_powers(cur);
            self.lemma_free_frames_nonneg_from(0);
        }
        // split down, returning the upper halves to the lists
        while cur > order
            invariant
                order <= cur < MAX_ORDER,
                self.spec_base_pfn() == old(self).spec_base_pfn(),
                self.spec_nr_pages() == old(self).spec_nr_pages(),
                self.spec_va_base() == old(self).spec_va_base(),
                self.spec_nr_free() == old(self).spec_nr_free(),
                self.spec_base_pfn() + self.spec_nr_pages() <= usize::MAX,
                (self.spec_va_base() as int) + (self.spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
                self.spec_nr_free() <= self.spec_nr_pages(),
                self.spec_base_pfn() <= pfn,
                pfn + (1usize << cur) <= self.spec_base_pfn() + self.spec_nr_pages(),
                spec_is_order_aligned(pfn, cur),
                self.spec_free_list_frames() == (self.spec_nr_free() as int) - ((1usize << cur) as int),
            decreases cur - order,
        {
            cur -= 1;
            proof {
                lemma_order_powers(cur);
                lemma_order_powers((cur + 1) as usize);
                lemma_buddy_split(pfn, cur);
                theorem_buddy_split_disjoint(pfn, cur);
                self.lemma_free_frames_nonneg_from(0);
                assert((self.spec_free_count(cur as int) as int) * ((1usize << cur) as int) <= self.spec_free_list_frames());
                assert(self.spec_free_count(cur as int) < usize::MAX);
            }
            let hi = pfn + (1 << cur);
            unsafe { self.list_push_checked(cur, hi) };
        }
        proof {
            self.lemma_free_frames_nonneg_from(0);
            lemma_order_powers(order);
        }
        self.sub_nr_free(1usize << order);
        self.set_alloc_block_meta(pfn, order);
        Some(pfn)
    }

    /// Free the block that `alloc_pages(order)` returned as `pfn`.
    pub fn free_pages(&mut self, mut pfn: Pfn, order: usize)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            order < MAX_ORDER
                && old(self).spec_base_pfn() <= pfn
                && (pfn - old(self).spec_base_pfn()) <= old(self).spec_nr_pages()
                && (1usize << order) <= old(self).spec_nr_pages() - (pfn - old(self).spec_base_pfn())
                && (1usize << order) <= old(self).spec_nr_pages() - old(self).spec_nr_free()
                && spec_is_order_aligned(pfn, order)
                ==> final(self).spec_nr_free() == old(self).spec_nr_free() + (1usize << order),
    {
        if order >= MAX_ORDER {
            return;
        }
        proof {
            lemma_order_powers(order);
            lemma_page_constants();
        }
        if pfn < self.base_pfn
            || (pfn - self.base_pfn) > self.nr_pages
            || (1usize << order) > self.nr_pages - (pfn - self.base_pfn)
            || (1usize << order) > self.nr_pages - self.nr_free
            || (pfn & ((1usize << order) - 1)) != 0
        {
            return;
        }
        self.check_free_precond(pfn, order);
        let mut cur_order = order;
        self.nr_free += 1 << cur_order;
        proof {
            old(self).lemma_free_frames_delta(self, 0, 0);
        }
        while cur_order + 1 < MAX_ORDER
            invariant
                cur_order < MAX_ORDER,
                self.spec_base_pfn() == old(self).spec_base_pfn(),
                self.spec_nr_pages() == old(self).spec_nr_pages(),
                self.spec_va_base() == old(self).spec_va_base(),
                self.spec_nr_free() == old(self).spec_nr_free() + (1usize << order),
                self.spec_base_pfn() + self.spec_nr_pages() <= usize::MAX,
                (self.spec_va_base() as int) + (self.spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
                self.spec_nr_free() <= self.spec_nr_pages(),
                self.spec_base_pfn() <= pfn,
                pfn + (1usize << cur_order) <= self.spec_base_pfn() + self.spec_nr_pages(),
                spec_is_order_aligned(pfn, cur_order),
                self.spec_free_list_frames() == (self.spec_nr_free() as int) - ((1usize << cur_order) as int),
            decreases MAX_ORDER - cur_order,
        {
            proof {
                lemma_order_powers(cur_order);
            }
            let buddy = buddy_pfn(pfn, cur_order);
            let n = 1usize << cur_order;
            if buddy < self.base_pfn || (buddy - self.base_pfn) > self.nr_pages || n > self.nr_pages - (buddy - self.base_pfn) {
                break;
            }
            if !self.page_is_free_at_order(buddy, cur_order) {
                break;
            }
            // SAFETY: the buddy is on the order's list; take it and merge.
            unsafe { self.list_remove_checked(cur_order, buddy) };
            proof {
                lemma_order_powers(cur_order);
                lemma_buddy_coalesce(pfn, cur_order);
                theorem_buddy_coalesce_disjoint(pfn, cur_order);
            }
            pfn = if pfn < buddy { pfn } else { buddy };
            cur_order += 1;
        }
        proof {
            self.lemma_free_frames_nonneg_from(0);
            lemma_order_powers(cur_order);
            assert((self.spec_free_count(cur_order as int) as int) * ((1usize << cur_order) as int) <= self.spec_free_list_frames());
            let cnt = self.spec_free_count(cur_order as int) as int;
            let pow = (1usize << cur_order) as int;
            assert(cnt <= cnt * pow) by (nonlinear_arith)
                requires cnt >= 0, pow >= 1;
            assert(self.spec_free_count(cur_order as int) < usize::MAX);
        }
        unsafe { self.list_push_checked(cur_order, pfn) };
    }

    /// Hand a range of frames to the allocator as free, in the largest
    /// aligned blocks that fit -- what `memblock_free_all` does at boot.
    pub fn free_range(&mut self, start: Pfn, n: usize)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_base_pfn() == old(self).spec_base_pfn(),
            final(self).spec_nr_pages() == old(self).spec_nr_pages(),
            final(self).spec_va_base() == old(self).spec_va_base(),
            old(self).spec_base_pfn() <= start
                && n <= old(self).spec_nr_pages() - (start - old(self).spec_base_pfn())
                && n <= old(self).spec_nr_pages() - old(self).spec_nr_free()
                ==> final(self).spec_nr_free() == old(self).spec_nr_free() + n,
    {
        if start < self.base_pfn || (start - self.base_pfn) > self.nr_pages
            || n > self.nr_pages - (start - self.base_pfn)
            || n > self.nr_pages - self.nr_free
        {
            return;
        }
        let mut pfn = start;
        let end = start + n;
        while pfn < end
            invariant
                self.spec_wf(),
                self.spec_base_pfn() == old(self).spec_base_pfn(),
                self.spec_nr_pages() == old(self).spec_nr_pages(),
                self.spec_va_base() == old(self).spec_va_base(),
                self.spec_base_pfn() <= start <= pfn <= end <= self.spec_base_pfn() + self.spec_nr_pages(),
                self.spec_nr_free() == old(self).spec_nr_free() + (pfn - start),
                end - pfn <= self.spec_nr_pages() - self.spec_nr_free(),
            decreases end - pfn,
        {
            let mut order = MAX_ORDER - 1;
            proof {
                lemma_order_powers(order);
            }
            while order > 0 && ((pfn & ((1usize << order) - 1)) != 0 || (1usize << order) > end - pfn)
                invariant
                    0 <= order < MAX_ORDER,
                    pfn < end,
                    (1usize << order) >= 1usize,
                decreases order,
            {
                order -= 1;
                proof {
                    lemma_order_powers(order);
                }
            }
            proof {
                lemma_order_powers(order);
                if order == 0 {
                    assert((pfn & (((1usize << 0usize) - 1usize) as usize)) == 0usize) by (bit_vector);
                }
                assert(spec_is_order_aligned(pfn, order));
                assert((1usize << order) <= end - pfn);
                assert((1usize << order) <= self.spec_nr_pages() - (pfn - self.spec_base_pfn()));
                assert((1usize << order) <= self.spec_nr_pages() - self.spec_nr_free());
            }
            // mark it as an allocated head so free_pages' accounting is right
            self.mark_free_head(pfn, order);
            self.free_pages(pfn, order);
            pfn += 1 << order;
        }
    }

    /// The head frame of the block containing `pfn`, and that block's order.
    pub fn block_of(&self, pfn: Pfn) -> (res: (Pfn, usize))
        requires
            self.spec_base_pfn() <= pfn,
            pfn < self.spec_base_pfn() + self.spec_nr_pages(),
    {
        self.read_block_of(pfn)
    }

    /// Bytes the metadata for `nr_pages` frames needs.
    pub const fn metadata_bytes(nr_pages: usize) -> (b: usize)
        requires
            nr_pages <= usize::MAX / 8,
        ensures
            b == nr_pages * 8,
    {
        nr_pages * core::mem::size_of::<Page>()
    }

    /// True when every frame is on a free list -- the state after everything
    /// allocated has been freed, and a check that merging works.
    pub fn is_fully_free(&self) -> (ok: bool)
        ensures
            ok <==> self.spec_nr_free() == self.spec_nr_pages(),
    {
        self.nr_free == self.nr_pages
    }

    /// Count of frames the free lists account for; must equal `nr_free`.
    pub fn free_list_frames(&self) -> (total: usize)
        requires
            self.spec_wf(),
        ensures
            total == self.spec_nr_free(),
    {
        proof {
            self.lemma_free_frames_nonneg_from(0);
        }
        let mut total: usize = 0;
        let mut o: usize = 0;
        while o < MAX_ORDER
            invariant
                0 <= o <= MAX_ORDER,
                self.spec_wf(),
                total as int + self.spec_free_frames_from(o as int) == self.spec_nr_free() as int,
                self.spec_free_frames_from(o as int) >= 0,
            decreases MAX_ORDER - o,
        {
            proof {
                self.lemma_free_frames_nonneg_from((o + 1) as int);
                lemma_order_powers(o);
                let c = self.spec_free_count(o as int);
                let w = 1usize << o;
                assert((c as int) * (w as int) <= self.spec_nr_free() as int);
                assert((c << o) == c * w) by (bit_vector)
                    requires o < 11usize, w == (1usize << o), (c as int) * (w as int) <= usize::MAX as int;
            }
            total += self.free[o].count << o;
            o += 1;
        }
        total
    }

    pub const PAGE_SIZE: usize = PAGE_SIZE;
}

proof fn lemma_free_frames_delta_from(z1: &Zone, z2: &Zone, order: usize, delta: int, from: int)
    requires
        0 <= from <= MAX_ORDER as int,
        order < MAX_ORDER,
        z2.spec_free_count(order as int) as int == z1.spec_free_count(order as int) as int + delta,
        forall|o: int| 0 <= o < MAX_ORDER && o != order as int ==> z2.spec_free_count(o) == z1.spec_free_count(o),
    ensures
        from <= order as int ==> z2.spec_free_frames_from(from) == z1.spec_free_frames_from(from) + delta * ((1usize << order) as int),
        from > order as int ==> z2.spec_free_frames_from(from) == z1.spec_free_frames_from(from),
    decreases MAX_ORDER - from,
{
    if from < MAX_ORDER as int {
        lemma_free_frames_delta_from(z1, z2, order, delta, from + 1);
        if from == order as int {
            let c1 = z1.spec_free_count(from) as int;
            let c2 = z2.spec_free_count(from) as int;
            let w = (1usize << (from as usize)) as int;
            assert(c2 * w == c1 * w + delta * w) by (nonlinear_arith)
                requires c2 == c1 + delta;
        }
    }
}

/// Return the highest buddy order (`0..MAX_ORDER`) that has at least one free block.
pub fn zone_max_free_order(z: &Zone) -> (ord: usize)
    requires
        z.spec_wf(),
    ensures
        ord < MAX_ORDER,
{
    let counts = z.free_per_order();
    let mut o: usize = MAX_ORDER;
    while o > 0
        invariant
            o <= MAX_ORDER,
        decreases o,
    {
        o -= 1;
        if counts[o] > 0 {
            return o;
        }
    }
    0
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<Page>() == 8);
