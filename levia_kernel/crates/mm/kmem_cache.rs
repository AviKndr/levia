// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Dedicated caches with SLUB's debug facilities: red zones, poisoning,
//! free-list validation, leak detection on destroy, and `krealloc`.
//!
//! `lib/tests/slub_kunit.c` is written against these facilities, and the
//! port of that suite (`slub_tests.rs`) is the specification here: each test
//! corrupts memory in a particular way and expects `validate()` to count a
//! particular number of errors. The counting rule is SLUB's exactly -- one
//! for each detection, one for each repair -- because the tests encode it.
//!
//! Slot layout, for an object of `size` bytes:
//!
//!   [left red zone 8][object, size rounded to 8][right red zone 8]
//!   [free pointer 8][original kmalloc size 8]
//!
//! The free pointer lives outside the object, as SLUB puts it when poisoning
//! or red-zoning, so a freed object's whole body can be poisoned and checked.
use crate::buddy::{Zone, SLAB_NONE};
use crate::kfree_rcu::GracePeriods;
use crate::raw_mem::{addr_to_ptr, phys_copy_bytes, phys_read, phys_write, phys_write_bytes};
use crate::{Pfn, PAGE_SIZE};
use core::ptr;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const SLAB_RED_ZONE: u32 = 1 << 0;
pub const SLAB_POISON: u32 = 1 << 1;
pub const SLAB_KMALLOC: u32 = 1 << 2;
pub const SLAB_STORE_USER: u32 = 1 << 3; // accepted; tracking is not modelled
pub const SLAB_NO_MERGE: u32 = 1 << 4;

pub const SLUB_RED_INACTIVE: u8 = 0xbb;
pub const SLUB_RED_ACTIVE: u8 = 0xcc;
pub const POISON_FREE: u8 = 0x6b;
pub const POISON_END: u8 = 0xa5;

pub const RED: usize = 8;
pub const KMEM_CLASS: u8 = 0xfd; // page metadata class for dedicated caches
pub const KMEM_HEADER_BYTES: usize = 64;
pub const MAX_CACHE_ORDER: usize = 4;
pub const MAX_CACHE_OBJ_SIZE: usize = 65440;
pub const MAX_FREELIST_MAP: usize = 512;

#[repr(C)]
#[derive(Clone, Copy)]
struct Slab {
    next: *mut Slab,
    objects: u32,
    inuse: u32,
    freelist: *mut u8, // an object pointer, or null
}

#[repr(C)]
#[derive(Clone, Copy)]
struct RcuNode {
    next: *mut u8,
    cookie: u64,
}

global size_of Slab == 24;

pub open spec fn spec_align8(size: int) -> int {
    ((size + 7) / 8) * 8
}

pub open spec fn spec_slot_bytes(size: int) -> int {
    (RED as int) + spec_align8(size) + (RED as int) + 16
}

pub open spec fn spec_kmem_objects_per_slab(slot: int, order: int) -> int {
    (((PAGE_SIZE as int) * ((1usize << (order as usize)) as int)) - (KMEM_HEADER_BYTES as int)) / slot
}

pub proof fn lemma_kmem_constants()
    ensures
        PAGE_SIZE == 4096usize,
        RED == 8usize,
        KMEM_HEADER_BYTES == 64usize,
        MAX_CACHE_ORDER == 4usize,
        MAX_CACHE_OBJ_SIZE == 65440usize,
        MAX_FREELIST_MAP == 512usize,
        core::mem::size_of::<Slab>() == 24usize,
        (((core::mem::size_of::<Slab>() + 63usize) as usize) & !63usize) == 64usize,
{
    assert(PAGE_SIZE == 4096usize) by (bit_vector);
    assert((((24usize + 63usize) as usize) & !63usize) == 64usize) by (bit_vector);
}

pub proof fn lemma_kmem_order_pow(order: usize)
    requires
        order <= MAX_CACHE_ORDER,
    ensures
        (1usize << order) >= 1usize,
        (1usize << order) <= 16usize,
        (PAGE_SIZE << order) == PAGE_SIZE * (1usize << order),
        (PAGE_SIZE << order) >= 4096usize,
        (PAGE_SIZE << order) <= 65536usize,
        order == 0 ==> (PAGE_SIZE << order) == 4096usize,
        order == 4 ==> (PAGE_SIZE << order) == 65536usize,
        order > 0 ==> (PAGE_SIZE << order) == 2 * (PAGE_SIZE << ((order - 1) as usize)),
{
    lemma_kmem_constants();
    assert(
        (1usize << order) >= 1usize
            && (1usize << order) <= 16usize
            && (4096usize << order) == 4096usize * (1usize << order)
            && (order == 0usize ==> (4096usize << order) == 4096usize)
            && (order == 4usize ==> (4096usize << order) == 65536usize)
    ) by (bit_vector)
        requires order <= 4usize;
    if order > 0 {
        let prev = (order - 1) as usize;
        assert((4096usize << order) == 2 * (4096usize << prev)) by (bit_vector)
            requires 0usize < order && order <= 4usize, prev == (order - 1) as usize;
    }
}

pub proof fn lemma_align8_bounds(size: usize)
    requires
        1 <= size && size <= MAX_CACHE_OBJ_SIZE,
    ensures
        (((size + 7usize) as usize) & !7usize) == spec_align8(size as int) as usize,
        spec_align8(size as int) >= size as int,
        spec_align8(size as int) < (size as int) + 8,
        spec_align8(size as int) >= 8,
        spec_align8(size as int) <= MAX_CACHE_OBJ_SIZE as int,
        spec_align8(size as int) % 8 == 0,
        spec_slot_bytes(size as int) >= 40,
        spec_slot_bytes(size as int) <= 65472,
{
    let a = ((size + 7usize) as usize) & !7usize;
    assert(
        a >= size
            && a < size + 8
            && a >= 8usize
            && a <= 65440usize
            && (a % 8usize) == 0usize
    ) by (bit_vector)
        requires
            1usize <= size && size <= 65440usize,
            a == (((size + 7usize) as usize) & !7usize);
    assert(
        (a as int) == ((size as int + 7) / 8) * 8
    ) by (nonlinear_arith)
        requires
            a >= size,
            a < size + 8,
            (a as int) % 8 == 0;
}

pub proof fn lemma_kmem_objects_bounds(size: usize, aligned: usize, slot: usize, order: usize)
    requires
        1 <= size && size <= MAX_CACHE_OBJ_SIZE,
        aligned == spec_align8(size as int),
        slot == RED + aligned + RED + 16,
        order <= MAX_CACHE_ORDER,
        order == 4 || ((PAGE_SIZE << order) - 64 >= slot * 8),
        order == 0 || ((PAGE_SIZE << ((order - 1) as usize)) - 64 < slot * 8),
    ensures
        spec_kmem_objects_per_slab(slot as int, order as int) >= 1,
        spec_kmem_objects_per_slab(slot as int, order as int) <= 126,
        spec_kmem_objects_per_slab(slot as int, order as int) < MAX_FREELIST_MAP as int,
        size <= PAGE_SIZE ==> spec_kmem_objects_per_slab(slot as int, order as int) >= 8,
        KMEM_HEADER_BYTES + spec_kmem_objects_per_slab(slot as int, order as int) * (slot as int)
            <= (PAGE_SIZE << order) as int,
{
    lemma_kmem_order_pow(order);
    lemma_align8_bounds(size);
    let slab_bytes = (PAGE_SIZE << order) as int;
    let hdr = KMEM_HEADER_BYTES as int;
    let avail = slab_bytes - hdr;
    let n = avail / (slot as int);
    assert(40 <= slot && slot <= 65472);
    if order < 4 {
        assert(avail >= (slot as int) * 8);
        assert(n >= 8 && n >= 1) by (nonlinear_arith)
            requires avail >= (slot as int) * 8, slot >= 40, n == avail / (slot as int);
    } else {
        assert((1usize << 4usize) == 16usize) by (bit_vector);
        assert(slab_bytes == 65536);
        assert(avail == 65472 >= slot as int);
        assert(n >= 1) by (nonlinear_arith)
            requires avail >= slot as int, slot >= 40, n == avail / (slot as int);
        if size <= 4096 {
            assert((aligned as int) <= 4096) by (nonlinear_arith)
                requires
                    1 <= size && size <= 4096,
                    aligned == ((size + 7) / 8) * 8;
            assert(slot <= 4128);
            assert(avail >= (slot as int) * 8);
            assert(n >= 8) by (nonlinear_arith)
                requires avail >= (slot as int) * 8, slot >= 40, n == avail / (slot as int);
        }
    }
    if order == 0 {
        assert(avail == 4032);
        assert(n <= 100) by (nonlinear_arith)
            requires avail == 4032, slot >= 40, n == avail / (slot as int);
    } else {
        lemma_kmem_order_pow((order - 1) as usize);
        let prev_bytes = (PAGE_SIZE << ((order - 1) as usize)) as int;
        assert(slab_bytes == 2 * prev_bytes);
        assert(prev_bytes - 64 < (slot as int) * 8);
        assert(avail < (slot as int) * 16 + 64);
        assert(n <= 17) by (nonlinear_arith)
            requires avail < (slot as int) * 16 + 64, slot >= 40, n == avail / (slot as int);
    }
    assert(hdr + n * (slot as int) <= slab_bytes) by (nonlinear_arith)
        requires
            hdr == 64,
            avail == slab_bytes - hdr,
            slot >= 40,
            n == avail / (slot as int);
}

pub struct KmemCache {
    pub size: usize,       // object_size
    pub flags: u32,
    pub errors: u32,       // SLUB's slab_errors
    aligned: usize,        // object size rounded to 8
    slot: usize,           // whole slot, header of every object
    order: usize,
    slabs: *mut Slab,
    pub name: &'static str,
    /// Objects handed to `kfree_rcu()` and not yet freed, linked through the
    /// `rcu_head` at the start of each: word 0 the next object, word 1 the
    /// grace-period cookie it waits for (where the C keeps the callback).
    rcu_pending: *mut u8,
    pub rcu_pending_count: u32,
}

impl KmemCache {
    pub closed spec fn spec_aligned(&self) -> usize {
        self.aligned
    }

    pub closed spec fn spec_slot(&self) -> usize {
        self.slot
    }

    pub closed spec fn spec_order(&self) -> usize {
        self.order
    }

    pub closed spec fn spec_size(&self) -> usize {
        self.size
    }

    pub closed spec fn spec_errors(&self) -> u32 {
        self.errors
    }

    pub closed spec fn spec_rcu_pending_count(&self) -> u32 {
        self.rcu_pending_count
    }

    pub open spec fn spec_objects_per_slab(&self) -> int {
        spec_kmem_objects_per_slab(self.spec_slot() as int, self.spec_order() as int)
    }

    pub open spec fn spec_wf(&self) -> bool {
        1 <= self.spec_size() && self.spec_size() <= MAX_CACHE_OBJ_SIZE
            && self.spec_aligned() == spec_align8(self.spec_size() as int)
            && self.spec_slot() == RED + self.spec_aligned() + RED + 16
            && self.spec_order() <= MAX_CACHE_ORDER
            && 1 <= self.spec_objects_per_slab()
            && self.spec_objects_per_slab() <= 126
            && self.spec_objects_per_slab() < MAX_FREELIST_MAP as int
            && KMEM_HEADER_BYTES + self.spec_objects_per_slab() * (self.spec_slot() as int)
                <= (PAGE_SIZE << self.spec_order()) as int
    }

    pub fn create(name: &'static str, size: usize, flags: u32) -> (c: KmemCache)
        requires
            1 <= size && size <= MAX_CACHE_OBJ_SIZE,
        ensures
            c.spec_wf(),
            c.spec_size() == size,
            c.spec_aligned() == spec_align8(size as int),
            c.spec_slot() == RED + c.spec_aligned() + RED + 16,
            c.spec_order() <= MAX_CACHE_ORDER,
            c.spec_objects_per_slab() >= 1,
            c.spec_objects_per_slab() <= 126,
            c.spec_objects_per_slab() < MAX_FREELIST_MAP,
            size <= PAGE_SIZE ==> c.spec_objects_per_slab() >= 8,
            c.spec_errors() == 0u32,
            c.spec_rcu_pending_count() == 0u32,
    {
        proof {
            lemma_kmem_constants();
            lemma_align8_bounds(size);
            lemma_kmem_order_pow(0);
        }
        let aligned = (size + 7) & !7;
        let slot = RED + aligned + RED + 8 + 8;
        let mut order: usize = 0;
        while (PAGE_SIZE << order) - 64 < slot * 8 && order < MAX_CACHE_ORDER
            invariant
                0 <= order <= MAX_CACHE_ORDER,
                40 <= slot && slot <= 65472,
                (PAGE_SIZE << order) >= 4096usize,
                order == 0 || ((PAGE_SIZE << ((order - 1) as usize)) - 64 < slot * 8),
            ensures
                order == 4 || ((PAGE_SIZE << order) - 64 >= slot * 8),
                order == 0 || ((PAGE_SIZE << ((order - 1) as usize)) - 64 < slot * 8),
            decreases MAX_CACHE_ORDER - order,
        {
            order += 1;
            proof { lemma_kmem_order_pow(order); }
        }
        proof {
            lemma_kmem_objects_bounds(size, aligned, slot, order);
        }
        KmemCache {
            size,
            flags,
            errors: 0,
            aligned,
            slot,
            order,
            slabs: ptr::null_mut(),
            name,
            rcu_pending: ptr::null_mut(),
            rcu_pending_count: 0,
        }
    }

    /// Where the free pointer is, relative to the object: SLUB's `s->offset`.
    pub fn offset(&self) -> (off: usize)
        requires
            self.spec_wf(),
        ensures
            off == self.spec_aligned() + RED,
            off + 16 <= self.spec_slot(),
    {
        self.aligned + RED
    }

    fn header_bytes() -> (hb: usize)
        ensures
            hb == KMEM_HEADER_BYTES,
    {
        proof { lemma_kmem_constants(); }
        (core::mem::size_of::<Slab>() + 63) & !63
    }

    pub fn objects_per_slab(&self) -> (n: usize)
        requires
            self.spec_wf(),
        ensures
            n == self.spec_objects_per_slab(),
            1 <= n && n <= 126,
            n < MAX_FREELIST_MAP,
            KMEM_HEADER_BYTES + n * self.spec_slot() <= PAGE_SIZE << self.spec_order(),
    {
        proof { lemma_kmem_order_pow(self.order); }
        ((PAGE_SIZE << self.order) - Self::header_bytes()) / self.slot
    }

    /// Byte offset of slot `i` from the start of the slab frame.
    pub fn slot_offset(i: usize, slot: usize, _n: usize, _order: usize) -> (off: usize)
        requires
            _order <= MAX_CACHE_ORDER,
            40 <= slot && slot <= 65472,
            i < _n,
            KMEM_HEADER_BYTES + _n * slot <= PAGE_SIZE << _order,
        ensures
            off == KMEM_HEADER_BYTES + i * slot,
            off >= KMEM_HEADER_BYTES,
            off + slot <= PAGE_SIZE << _order,
    {
        proof {
            lemma_kmem_order_pow(_order);
            assert(i * slot + slot == (i + 1) * slot) by (nonlinear_arith);
            assert((i + 1) * slot <= _n * slot) by (nonlinear_arith)
                requires i < _n, slot >= 40;
        }
        Self::header_bytes() + i * slot
    }

    /// Resolve a candidate freelist pointer `cur_addr` against slab object slots `[0, n)`.
    pub fn freelist_slot_index(cur_addr: usize, base_addr: usize, slot: usize, n: usize) -> (res: Option<usize>)
        requires
            40 <= slot && slot <= 65472,
            n <= MAX_FREELIST_MAP,
        ensures
            res.is_some() ==> ({
                let idx = res.unwrap();
                idx < n
                    && idx < MAX_FREELIST_MAP
                    && base_addr <= usize::MAX - RED
                    && cur_addr >= base_addr + RED
                    && cur_addr - (base_addr + RED) == idx * slot
            }),
    {
        if base_addr > usize::MAX - RED {
            return None;
        }
        let start = base_addr + RED;
        if cur_addr < start {
            return None;
        }
        let off = cur_addr - start;
        if off % slot != 0 {
            return None;
        }
        let idx = off / slot;
        if idx >= n {
            return None;
        }
        proof {
            assert(off == idx * slot) by (nonlinear_arith)
                requires off % slot == 0usize, idx == off / slot, slot >= 40usize;
        }
        Some(idx)
    }

    fn mark_kmem_pages(zone: &mut Zone, pfn: Pfn, nr: usize)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(zone).spec_base_pfn() == old(zone).spec_base_pfn(),
            final(zone).spec_nr_pages() == old(zone).spec_nr_pages(),
            final(zone).spec_va_base() == old(zone).spec_va_base(),
    {
        let base = zone.base_pfn();
        let np = zone.nr_pages();
        if pfn < base || pfn - base > np || nr > np - (pfn - base) {
            return;
        }
        let mut i: usize = 0;
        while i < nr
            invariant
                0 <= i <= nr,
                zone.spec_wf(),
                zone.spec_base_pfn() == old(zone).spec_base_pfn(),
                zone.spec_nr_pages() == old(zone).spec_nr_pages(),
                zone.spec_va_base() == old(zone).spec_va_base(),
                base == zone.spec_base_pfn(),
                np == zone.spec_nr_pages(),
                base <= pfn,
                pfn - base <= np,
                nr <= np - (pfn - base),
            decreases nr - i,
        {
            let mut p = zone.read_page_meta(pfn + i);
            p.slab_class = KMEM_CLASS;
            p.head_offset = i as u32;
            zone.write_page_meta(pfn + i, p);
            i += 1;
        }
    }

    fn clear_kmem_pages(zone: &mut Zone, head: Pfn, nr: usize)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(zone).spec_base_pfn() == old(zone).spec_base_pfn(),
            final(zone).spec_nr_pages() == old(zone).spec_nr_pages(),
            final(zone).spec_va_base() == old(zone).spec_va_base(),
    {
        let base = zone.base_pfn();
        let np = zone.nr_pages();
        if head < base || head - base > np || nr > np - (head - base) {
            return;
        }
        let mut i: usize = 0;
        while i < nr
            invariant
                0 <= i <= nr,
                zone.spec_wf(),
                zone.spec_base_pfn() == old(zone).spec_base_pfn(),
                zone.spec_nr_pages() == old(zone).spec_nr_pages(),
                zone.spec_va_base() == old(zone).spec_va_base(),
                base == zone.spec_base_pfn(),
                np == zone.spec_nr_pages(),
                base <= head,
                head - base <= np,
                nr <= np - (head - base),
            decreases nr - i,
        {
            let mut p = zone.read_page_meta(head + i);
            p.slab_class = SLAB_NONE;
            zone.write_page_meta(head + i, p);
            i += 1;
        }
    }

    #[inline]
    fn zone_va_slab(zone: &Zone, pfn: Pfn) -> *mut Slab
        requires
            zone.spec_wf(),
            zone.spec_base_pfn() <= pfn,
            pfn < zone.spec_base_pfn() + zone.spec_nr_pages(),
    {
        addr_to_ptr(zone.va_addr(pfn)) as *mut Slab
    }

    #[inline]
    fn slot_addr(slab_addr: usize, i: usize, slot: usize) -> usize {
        slab_addr.wrapping_add(Self::header_bytes().wrapping_add(i.wrapping_mul(slot)))
    }

    #[inline]
    fn freeptr_addr(&self, obj_addr: usize) -> usize
        requires
            self.spec_wf(),
    {
        obj_addr.wrapping_add(self.offset())
    }

    #[inline]
    fn orig_size_addr(&self, obj_addr: usize) -> usize
        requires
            self.spec_wf(),
    {
        obj_addr.wrapping_add(self.offset() + 8)
    }

    unsafe fn paint(&self, obj: *mut u8, active: bool)
        requires
            self.spec_wf(),
    {
        let obj_addr = obj as usize;
        let val = if active { SLUB_RED_ACTIVE } else { SLUB_RED_INACTIVE };
        if self.flags & SLAB_RED_ZONE != 0 {
            let left_addr = obj_addr.wrapping_sub(RED);
            if left_addr <= usize::MAX - RED {
                phys_write_bytes(left_addr, val, RED);
            }
            let right_addr = obj_addr.wrapping_add(self.size);
            let right_len = (self.aligned - self.size) + RED;
            if right_addr <= usize::MAX - right_len {
                phys_write_bytes(right_addr, val, right_len);
            }
        }
        if self.flags & SLAB_POISON != 0 && !active && self.size > 0 {
            let plen = self.size - 1;
            if obj_addr <= usize::MAX - plen {
                phys_write_bytes(obj_addr, POISON_FREE, plen);
            }
            phys_write::<u8>(obj_addr.wrapping_add(self.size - 1), POISON_END);
        }
    }

    unsafe fn init_new_slab_mem(&mut self, slab: *mut Slab, n: usize)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_aligned() == old(self).spec_aligned(),
            final(self).spec_slot() == old(self).spec_slot(),
            final(self).spec_order() == old(self).spec_order(),
            final(self).spec_wf(),
    {
        let slab_addr = slab as usize;
        let mut free: *mut u8 = ptr::null_mut();
        let mut i = n;
        while i > 0
            invariant
                0 <= i <= n,
                self.spec_wf(),
            decreases i,
        {
            i -= 1;
            let obj_addr = Self::slot_addr(slab_addr, i, self.slot).wrapping_add(RED);
            let obj = addr_to_ptr(obj_addr);
            self.paint(obj, false);
            phys_write::<*mut u8>(self.freeptr_addr(obj_addr), free);
            phys_write::<usize>(self.orig_size_addr(obj_addr), 0);
            free = obj;
        }
        phys_write::<Slab>(
            slab_addr,
            Slab { next: self.slabs, objects: n as u32, inuse: 0, freelist: free },
        );
        self.slabs = slab;
    }

    #[verifier::exec_allows_no_decreases_clause]
    unsafe fn find_available_slab(&self) -> *mut Slab {
        let mut s = self.slabs;
        while (s as usize) != 0 {
            let hdr = phys_read::<Slab>(s as usize);
            if (hdr.freelist as usize) != 0 {
                break;
            }
            s = hdr.next;
        }
        s
    }

    unsafe fn alloc_from_slab(&mut self, s: *mut Slab, req: usize) -> *mut u8
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_aligned() == old(self).spec_aligned(),
            final(self).spec_slot() == old(self).spec_slot(),
            final(self).spec_order() == old(self).spec_order(),
            final(self).spec_wf(),
    {
        let s_addr = s as usize;
        let mut hdr = phys_read::<Slab>(s_addr);
        let obj = hdr.freelist;
        let obj_addr = obj as usize;
        hdr.freelist = phys_read::<*mut u8>(self.freeptr_addr(obj_addr));
        hdr.inuse = hdr.inuse.wrapping_add(1);
        phys_write::<Slab>(s_addr, hdr);
        self.paint(obj, true);
        if self.flags & SLAB_POISON != 0 {
            if obj_addr <= usize::MAX - self.size {
                phys_write_bytes(obj_addr, 0x5a, self.size); // POISON_INUSE
            }
        }
        let orig = if self.flags & SLAB_KMALLOC != 0 {
            if req < self.size { req } else { self.size }
        } else {
            self.size
        };
        phys_write::<usize>(self.orig_size_addr(obj_addr), orig);
        if self.flags & SLAB_RED_ZONE != 0 && orig < self.size {
            let tail_addr = obj_addr.wrapping_add(orig);
            let tail_len = self.size - orig;
            if tail_addr <= usize::MAX - tail_len {
                phys_write_bytes(tail_addr, SLUB_RED_ACTIVE, tail_len);
            }
        }
        obj
    }

    pub fn alloc(&mut self, zone: &mut Zone) -> Option<*mut u8>
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(zone).spec_wf(),
    {
        self.kmalloc(zone, self.size)
    }

    /// `__kmalloc_cache(s, size)`: an object with the requested size
    /// remembered, so the tail beyond it is a red zone too.
    pub fn kmalloc(&mut self, zone: &mut Zone, req: usize) -> Option<*mut u8>
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(zone).spec_wf(),
    {
        proof { lemma_kmem_order_pow(self.order); }
        // SAFETY: slab memory the zone gave this cache.
        unsafe {
            let mut s = self.find_available_slab();
            if (s as usize) == 0 {
                let pfn = match zone.alloc_pages(self.order) {
                    Some(p) => p,
                    None => return None,
                };
                Self::mark_kmem_pages(zone, pfn, 1usize << self.order);
                s = Self::zone_va_slab(zone, pfn);
                let n = self.objects_per_slab();
                self.init_new_slab_mem(s, n);
            }
            Some(self.alloc_from_slab(s, req))
        }
    }

    unsafe fn slab_of(&self, zone: &Zone, obj: *mut u8) -> Option<*mut Slab>
        requires
            zone.spec_wf(),
    {
        let pfn = zone.pfn_of_va(obj as usize)?;
        let meta = zone.read_page_meta(pfn);
        if meta.slab_class != KMEM_CLASS {
            return None;
        }
        let hoff = meta.head_offset as usize;
        if hoff > pfn - zone.base_pfn() {
            return None;
        }
        Some(Self::zone_va_slab(zone, pfn - hoff))
    }

    unsafe fn free_to_slab(&mut self, s: *mut Slab, obj: *mut u8)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_aligned() == old(self).spec_aligned(),
            final(self).spec_slot() == old(self).spec_slot(),
            final(self).spec_order() == old(self).spec_order(),
            final(self).spec_wf(),
    {
        let s_addr = s as usize;
        let obj_addr = obj as usize;
        self.paint(obj, false);
        let mut hdr = phys_read::<Slab>(s_addr);
        phys_write::<*mut u8>(self.freeptr_addr(obj_addr), hdr.freelist);
        hdr.freelist = obj;
        hdr.inuse = hdr.inuse.wrapping_sub(1);
        phys_write::<Slab>(s_addr, hdr);
    }

    pub fn free(&mut self, zone: &mut Zone, obj: *mut u8)
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(zone).spec_wf(),
    {
        // SAFETY: as alloc.
        unsafe {
            let s = match self.slab_of(zone, obj) {
                Some(s) => s,
                None => return,
            };
            self.free_to_slab(s, obj);
        }
    }

    unsafe fn read_orig_size(&self, obj: *mut u8) -> usize
        requires
            self.spec_wf(),
    {
        phys_read::<usize>(self.orig_size_addr(obj as usize))
    }

    unsafe fn resize_in_place(&self, obj: *mut u8, old: usize, new: usize)
        requires
            self.spec_wf(),
            new <= self.spec_size(),
    {
        let obj_addr = obj as usize;
        if new > old {
            let dst = obj_addr.wrapping_add(old);
            let len = new - old;
            if dst <= usize::MAX - len {
                phys_write_bytes(dst, 0, len);
            }
        } else if self.flags & SLAB_RED_ZONE != 0 {
            let dst = obj_addr.wrapping_add(new);
            let len = self.size - new;
            if dst <= usize::MAX - len {
                phys_write_bytes(dst, SLUB_RED_ACTIVE, len);
            }
        }
        phys_write::<usize>(self.orig_size_addr(obj_addr), new);
    }

    unsafe fn copy_extended_obj(old_obj: *mut u8, new_obj: *mut u8, old_size: usize, new_size: usize)
        requires
            old_size <= new_size,
    {
        let old_addr = old_obj as usize;
        let new_addr = new_obj as usize;
        if old_addr <= usize::MAX - old_size && new_addr <= usize::MAX - old_size {
            phys_copy_bytes(old_addr, new_addr, old_size);
        }
        let tail = new_addr.wrapping_add(old_size);
        let zlen = new_size - old_size;
        if tail <= usize::MAX - zlen {
            phys_write_bytes(tail, 0, zlen);
        }
    }

    fn is_wf(&self) -> (ok: bool)
        ensures
            ok <==> self.spec_wf(),
    {
        if self.size == 0 || self.size > MAX_CACHE_OBJ_SIZE {
            return false;
        }
        proof { lemma_align8_bounds(self.size); }
        let exp_aligned = (self.size + 7) & !7;
        if self.aligned != exp_aligned || self.slot != RED + self.aligned + RED + 16 || self.order > MAX_CACHE_ORDER {
            return false;
        }
        let n = self.objects_per_slab_raw();
        if n < 1 || n > 126 {
            return false;
        }
        proof {
            lemma_kmem_constants();
            lemma_kmem_order_pow(self.order);
            assert(KMEM_HEADER_BYTES + n * (self.slot as int) <= (PAGE_SIZE << self.order) as int) by (nonlinear_arith)
                requires
                    n == (((((PAGE_SIZE << self.order) as int) - 64) / (self.slot as int))),
                    self.slot >= 40usize,
                    64usize <= (PAGE_SIZE << self.order);
        }
        true
    }

    /// `krealloc(p, new, __GFP_ZERO)`: within the object when it fits, the
    /// bytes between the old and new size zeroed or turned back into red
    /// zone; otherwise a bigger object from `bigger`, copied.
    pub fn krealloc(
        &mut self,
        zone: &mut Zone,
        obj: *mut u8,
        new: usize,
        bigger: Option<&mut KmemCache>,
    ) -> Option<*mut u8>
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(zone).spec_wf(),
    {
        unsafe {
            let old_sz = self.read_orig_size(obj);
            if new <= self.size {
                self.resize_in_place(obj, old_sz, new);
                return Some(obj);
            }
            let big = match bigger {
                Some(b) => b,
                None => return None,
            };
            if !big.is_wf() {
                return None;
            }
            let p = match big.kmalloc(zone, new) {
                Some(p) => p,
                None => return None,
            };
            if new >= old_sz {
                Self::copy_extended_obj(obj, p, old_sz, new);
            }
            self.free(zone, obj);
            Some(p)
        }
    }

    fn objects_per_slab_raw(&self) -> (n: usize)
        ensures
            self.spec_order() <= MAX_CACHE_ORDER && self.spec_slot() >= 40 ==> (
                n == spec_kmem_objects_per_slab(self.spec_slot() as int, self.spec_order() as int)
            ),
    {
        if self.order > MAX_CACHE_ORDER || self.slot < 40 {
            return 0;
        }
        proof {
            lemma_kmem_constants();
            lemma_kmem_order_pow(self.order);
        }
        let bytes = PAGE_SIZE << self.order;
        let hdr = Self::header_bytes();
        if bytes <= hdr {
            return 0;
        }
        (bytes - hdr) / self.slot
    }

    // ---- kfree_rcu: mm/slab_common.c's kvfree_rcu, for one cache ----

    unsafe fn rcu_write_node(node: *mut u8, next: *mut u8, cookie: u64) {
        phys_write::<RcuNode>(node as usize, RcuNode { next, cookie });
    }

    unsafe fn rcu_read_node(node: *mut u8) -> (*mut u8, u64) {
        let rn = phys_read::<RcuNode>(node as usize);
        (rn.next, rn.cookie)
    }

    unsafe fn rcu_write_next(node: *mut u8, next: *mut u8) {
        phys_write::<*mut u8>(node as usize, next);
    }

    /// `kfree_rcu(obj, rcu)`: free `obj` after a grace period. The object
    /// must begin with a `struct rcu_head` (16 bytes), as the C requires of
    /// every type passed to it; the queue is threaded through that head, so
    /// queuing allocates nothing and cannot fail.
    pub fn kfree_rcu(&mut self, obj: *mut u8, gp: &impl GracePeriods)
        requires
            old(self).spec_wf(),
            old(self).spec_size() >= 16,
        ensures
            final(self).spec_wf(),
    {
        if self.size < 16 {
            return;
        }
        let cookie = gp.get_state();
        // SAFETY: an object of this cache, at least 16 bytes, which the
        // caller gives up here exactly as it would to kfree().
        unsafe {
            Self::rcu_write_node(obj, self.rcu_pending, cookie);
        }
        self.rcu_pending = obj;
        if self.rcu_pending_count < u32::MAX {
            self.rcu_pending_count += 1;
        }
    }

    /// The batch work kvfree_rcu runs when RCU callbacks are processed: free
    /// every queued object whose grace period has elapsed, keep the rest.
    /// Returns how many were freed.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn rcu_reclaim(&mut self, zone: &mut Zone, gp: &impl GracePeriods) -> usize
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(zone).spec_wf(),
    {
        let mut freed: usize = 0;
        let mut keep: *mut u8 = ptr::null_mut();
        let mut cur = self.rcu_pending;
        self.rcu_pending = ptr::null_mut();
        // SAFETY: every object on the list was queued by kfree_rcu above.
        unsafe {
            while (cur as usize) != 0
                invariant
                    self.spec_wf(),
                    zone.spec_wf(),
            {
                let (next, cookie) = Self::rcu_read_node(cur);
                if gp.poll_state(cookie) {
                    self.free(zone, cur);
                    if self.rcu_pending_count > 0 {
                        self.rcu_pending_count -= 1;
                    }
                    if freed < usize::MAX {
                        freed += 1;
                    }
                } else {
                    Self::rcu_write_next(cur, keep);
                    keep = cur;
                }
                cur = next;
            }
        }
        self.rcu_pending = keep;
        freed
    }

    /// `kvfree_rcu_barrier_on_cache()`: return only when everything this
    /// cache handed to kfree_rcu() has been freed -- waiting for as many
    /// grace periods as that takes.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn kvfree_rcu_barrier(&mut self, zone: &mut Zone, gp: &mut impl GracePeriods)
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(zone).spec_wf(),
    {
        while (self.rcu_pending as usize) != 0
            invariant
                self.spec_wf(),
                zone.spec_wf(),
        {
            gp.synchronize();
            self.rcu_reclaim(zone, gp);
        }
    }

    /// `kmem_cache_destroy()` as the C has it since kfree_rcu learned to
    /// outlive its cache's last user: the kfree_rcu barrier first, then
    /// shutdown. Plain `destroy()` below is the shutdown alone, and counts a
    /// still-queued object as a leak -- which is what test_kfree_rcu checks
    /// the barrier prevents.
    pub fn destroy_rcu(mut self, zone: &mut Zone, gp: &mut impl GracePeriods) -> u32
        requires
            self.spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        self.kvfree_rcu_barrier(zone, gp);
        self.destroy(zone)
    }

    // ---- validation: SLUB's check_object / on_freelist / validate_slab ----

    /// One detection, then one repair, each counted -- SLUB's
    /// `check_bytes_and_report` followed by `restore_bytes`.
    unsafe fn check_bytes(&mut self, start_addr: usize, val: u8, n: usize) -> bool
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_aligned() == old(self).spec_aligned(),
            final(self).spec_slot() == old(self).spec_slot(),
            final(self).spec_order() == old(self).spec_order(),
            final(self).spec_wf(),
    {
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                self.spec_wf(),
                self.spec_size() == old(self).spec_size(),
                self.spec_aligned() == old(self).spec_aligned(),
                self.spec_slot() == old(self).spec_slot(),
                self.spec_order() == old(self).spec_order(),
            decreases n - i,
        {
            if phys_read::<u8>(start_addr.wrapping_add(i)) != val {
                if self.errors < u32::MAX {
                    self.errors += 1;                    // object_err
                }
                if start_addr <= usize::MAX - n {
                    phys_write_bytes(start_addr, val, n);     // restore_bytes ...
                }
                if self.errors < u32::MAX {
                    self.errors += 1;                    // ... reported by slab_fix
                }
                return false;
            }
            i += 1;
        }
        true
    }

    unsafe fn check_object(&mut self, obj_addr: usize, active: bool) -> bool
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_aligned() == old(self).spec_aligned(),
            final(self).spec_slot() == old(self).spec_slot(),
            final(self).spec_order() == old(self).spec_order(),
            final(self).spec_wf(),
    {
        let val = if active { SLUB_RED_ACTIVE } else { SLUB_RED_INACTIVE };
        let mut ok = true;
        if self.flags & SLAB_RED_ZONE != 0 {
            if !self.check_bytes(obj_addr.wrapping_sub(RED), val, RED) { ok = false; }
            if !self.check_bytes(obj_addr.wrapping_add(self.size), val, (self.aligned - self.size) + RED) { ok = false; }
            if active && self.flags & SLAB_KMALLOC != 0 {
                let orig = phys_read::<usize>(self.orig_size_addr(obj_addr));
                if orig < self.size && !self.check_bytes(obj_addr.wrapping_add(orig), val, self.size - orig) { ok = false; }
            }
        }
        if self.flags & SLAB_POISON != 0 && !active && self.size > 0 {
            if !self.check_bytes(obj_addr, POISON_FREE, self.size - 1) { ok = false; }
            if !self.check_bytes(obj_addr.wrapping_add(self.size - 1), POISON_END, 1) { ok = false; }
        }
        ok
    }

    unsafe fn read_slab_header(s: *mut Slab) -> (*mut Slab, u32, u32, *mut u8) {
        let hdr = phys_read::<Slab>(s as usize);
        (hdr.next, hdr.objects, hdr.inuse, hdr.freelist)
    }

    unsafe fn truncate_freelist(&self, s: *mut Slab, prev: *mut u8)
        requires
            self.spec_wf(),
    {
        if (prev as usize) == 0 {
            let mut hdr = phys_read::<Slab>(s as usize);
            hdr.freelist = ptr::null_mut();
            phys_write::<Slab>(s as usize, hdr);
        } else {
            phys_write::<*mut u8>(self.freeptr_addr(prev as usize), ptr::null_mut());
        }
    }

    unsafe fn read_freeptr(&self, cur: *mut u8) -> *mut u8
        requires
            self.spec_wf(),
    {
        phys_read::<*mut u8>(self.freeptr_addr(cur as usize))
    }

    unsafe fn set_slab_inuse(s: *mut Slab, inuse: u32) {
        let mut hdr = phys_read::<Slab>(s as usize);
        hdr.inuse = inuse;
        phys_write::<Slab>(s as usize, hdr);
    }

    unsafe fn check_slab_slot(&mut self, s: *mut Slab, i: usize, active: bool) -> bool
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_size() == old(self).spec_size(),
            final(self).spec_aligned() == old(self).spec_aligned(),
            final(self).spec_slot() == old(self).spec_slot(),
            final(self).spec_order() == old(self).spec_order(),
            final(self).spec_wf(),
    {
        let obj_addr = Self::slot_addr(s as usize, i, self.slot).wrapping_add(RED);
        self.check_object(obj_addr, active)
    }

    /// `validate_slab_cache`: every slab, every object.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn validate(&mut self)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        let mut free_map = [false; 512];
        unsafe {
            let mut s = self.slabs;
            while (s as usize) != 0
                invariant
                    self.spec_wf(),
            {
                let (next, n_u32, slab_inuse, mut cur) = Self::read_slab_header(s);
                let n = n_u32 as usize;
                let max_n = self.objects_per_slab();
                let n_clamped = if n <= max_n { n } else { max_n };
                let mut k: usize = 0;
                while k < n_clamped
                    invariant
                        0 <= k <= n_clamped <= MAX_FREELIST_MAP,
                    decreases n_clamped - k,
                {
                    free_map[k] = false;
                    k += 1;
                }
                let base = Self::slot_addr(s as usize, 0, self.slot);
                let mut prev: *mut u8 = ptr::null_mut();
                let mut count: usize = 0;
                while (cur as usize) != 0 && count <= n_clamped
                    invariant
                        self.spec_wf(),
                        0 <= count <= n_clamped <= max_n < MAX_FREELIST_MAP,
                    decreases n_clamped - count + 1,
                {
                    let slot_idx = if count < n_clamped {
                        Self::freelist_slot_index(cur as usize, base, self.slot, n_clamped)
                    } else {
                        None
                    };
                    let valid = match slot_idx {
                        Some(idx) => !free_map[idx],
                        None => false,
                    };
                    if !valid {
                        if self.errors < u32::MAX {
                            self.errors += 1; // "Freechain corrupt"
                        }
                        self.truncate_freelist(s, prev);
                        break;
                    }
                    let idx = slot_idx.unwrap();
                    free_map[idx] = true;
                    count += 1;
                    prev = cur;
                    cur = self.read_freeptr(cur);
                }
                let inuse = n_clamped - count;
                let freelist_ok = if (slab_inuse as usize) != inuse {
                    if self.errors < u32::MAX {
                        self.errors += 1; // "Wrong object count"
                    }
                    Self::set_slab_inuse(s, inuse as u32);
                    if self.errors < u32::MAX {
                        self.errors += 1; // slab_fix "Object count adjusted"
                    }
                    false
                } else {
                    true
                };
                if freelist_ok {
                    let mut i: usize = 0;
                    while i < n_clamped
                        invariant
                            self.spec_wf(),
                            0 <= i <= n_clamped <= max_n < MAX_FREELIST_MAP,
                            max_n == self.spec_objects_per_slab(),
                        decreases n_clamped - i,
                    {
                        let _off = Self::slot_offset(i, self.slot, max_n, self.order);
                        if !self.check_slab_slot(s, i, !free_map[i]) {
                            break;
                        }
                        i += 1;
                    }
                }
                s = next;
            }
        }
    }

    #[inline]
    fn pfn_of_slab(zone: &Zone, s: *mut Slab) -> Option<Pfn>
        requires
            zone.spec_wf(),
    {
        zone.pfn_of_va(s as usize)
    }

    /// `kmem_cache_destroy`: objects still allocated are a bug, counted once
    /// for the report and once per object, then the pages go back.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn destroy(mut self, zone: &mut Zone) -> u32
        requires
            self.spec_wf(),
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        proof { lemma_kmem_order_pow(self.order); }
        unsafe {
            let mut s = self.slabs;
            while (s as usize) != 0
                invariant
                    self.spec_wf(),
                    zone.spec_wf(),
            {
                let (next, _objects, slab_inuse, _fl) = Self::read_slab_header(s);
                if slab_inuse != 0 {
                    if self.errors < u32::MAX {
                        self.errors += 1; // "Objects remaining on __kmem_cache_shutdown()"
                    }
                    self.errors = self.errors.saturating_add(slab_inuse); // one per leaked object
                }
                if let Some(pfn) = Self::pfn_of_slab(zone, s) {
                    Self::clear_kmem_pages(zone, pfn, 1usize << self.order);
                    zone.free_pages(pfn, self.order);
                }
                s = next;
            }
        }
        self.slabs = ptr::null_mut();
        self.errors
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<Slab>() == 24);
