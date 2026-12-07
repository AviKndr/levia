// SPDX-License-Identifier: Apache-2.0
//! `kmalloc` and `kfree`: size classes over the page allocator.
//!
//! Each class owns slabs -- page blocks whose first bytes are a `SlabHdr`,
//! the rest cut into objects of the class size, free objects threaded into
//! a singly-linked list through their own first word. The page metadata of
//! every frame in a slab records the class and the distance to the head
//! frame, so `kfree(ptr)` finds its slab from the pointer alone, as the C's
//! `virt_to_folio` does. Requests above the largest class go straight to the
//! buddy and are recorded the same way.
//!
//! The classes are the C's `kmalloc-8` .. `kmalloc-8k`, with 96 and 192
//! where the C has them, because the boot-time object sizes the kernel
//! allocates cluster there and a power-of-two-only table wastes a third.
use crate::buddy::{Zone, MAX_ORDER, SLAB_NONE};
use crate::raw_mem::{addr_to_ptr, phys_read, phys_write};
use crate::{Pfn, PAGE_SHIFT, PAGE_SIZE};
use core::ptr;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const CLASSES: [usize; 13] = [8, 16, 32, 64, 96, 128, 192, 256, 512, 1024, 2048, 4096, 8192];
pub const LARGE: u8 = 0xfe; // page metadata class for direct page allocations
pub const SLAB_HDR_SIZE: usize = 40;
pub const MAX_SLAB_ORDER: usize = 4;

#[repr(C)]
#[derive(Clone, Copy)]
struct SlabHdr {
    next: *mut SlabHdr,   // the class's partial list
    prev: *mut SlabHdr,
    free: *mut usize,     // first free object, its first word is the next
    inuse: u32,
    total: u32,
    class: u8,
    order: u8,
    on_list: bool,
}

global size_of SlabHdr == 40;

pub open spec fn spec_hdr_bytes(size: int) -> int {
    ((SLAB_HDR_SIZE as int + size - 1) / size) * size
}

pub open spec fn spec_objects_per_slab(size: int, order: int) -> int {
    (((PAGE_SIZE as int) * ((1usize << (order as usize)) as int)) - spec_hdr_bytes(size)) / size
}

pub open spec fn spec_is_class_size(size: int) -> bool {
    exists|i: int| 0 <= i < CLASSES.len() as int && CLASSES[i] as int == size
}

pub proof fn lemma_slab_constants()
    ensures
        PAGE_SHIFT == 12usize,
        PAGE_SIZE == 4096usize,
        MAX_ORDER == 11usize,
        SLAB_HDR_SIZE == 40usize,
        core::mem::size_of::<SlabHdr>() == 40usize,
        CLASSES.len() == 13usize,
        CLASSES[12] == 8192usize,
{
    assert(PAGE_SIZE == 4096usize) by (bit_vector);
}

pub proof fn lemma_order_pow_bounds(order: usize)
    requires
        order < MAX_ORDER,
    ensures
        (1usize << order) >= 1usize,
        (1usize << order) <= 1024usize,
        (PAGE_SIZE << order) == PAGE_SIZE * (1usize << order),
        (PAGE_SIZE << order) >= 4096usize,
        (PAGE_SIZE << order) <= 4096usize * 1024usize,
        order <= 4 ==> (1usize << order) <= 16usize && (PAGE_SIZE << order) <= 65536usize,
{
    lemma_slab_constants();
    assert(
        (1usize << order) >= 1usize
            && (1usize << order) <= 1024usize
            && (4096usize << order) == 4096usize * (1usize << order)
            && (order <= 4usize ==> (1usize << order) <= 16usize)
    ) by (bit_vector)
        requires order < 11usize;
}

pub proof fn lemma_hdr_stride_bounds(size: usize)
    requires
        1 <= size <= 8192,
    ensures
        spec_hdr_bytes(size as int) >= SLAB_HDR_SIZE as int,
        spec_hdr_bytes(size as int) < SLAB_HDR_SIZE as int + size as int,
        spec_hdr_bytes(size as int) % (size as int) == 0,
        spec_hdr_bytes(size as int) + size as int <= 40 + 2 * 8192,
{
    lemma_slab_constants();
    assert(
        (((40 + size as int - 1) / (size as int)) * (size as int)) >= 40
            && (((40 + size as int - 1) / (size as int)) * (size as int)) < 40 + size as int
            && (((40 + size as int - 1) / (size as int)) * (size as int)) % (size as int) == 0
    ) by (nonlinear_arith)
        requires 1 <= size && size <= 8192;
}

pub proof fn lemma_objects_per_slab_valid(size: usize, order: usize)
    requires
        1 <= size <= 8192,
        order < MAX_ORDER,
        (PAGE_SIZE << order) >= spec_hdr_bytes(size as int) + size as int,
    ensures
        spec_objects_per_slab(size as int, order as int) >= 1,
        spec_objects_per_slab(size as int, order as int) <= (PAGE_SIZE << order) as int,
        spec_hdr_bytes(size as int) + spec_objects_per_slab(size as int, order as int) * (size as int)
            <= (PAGE_SIZE << order) as int,
{
    lemma_order_pow_bounds(order);
    lemma_hdr_stride_bounds(size);
    let slab_bytes = (PAGE_SIZE << order) as int;
    let hdr = spec_hdr_bytes(size as int);
    let n = (slab_bytes - hdr) / (size as int);
    assert(
        n >= 1
            && n <= slab_bytes
            && hdr + n * (size as int) <= slab_bytes
    ) by (nonlinear_arith)
        requires
            1 <= size && size <= 8192,
            hdr >= 40,
            slab_bytes >= hdr + (size as int),
            n == (slab_bytes - hdr) / (size as int);
}

pub proof fn lemma_all_classes_ordered()
    ensures
        forall|i: int| 0 <= i < CLASSES.len() as int ==> 8 <= CLASSES[i] && CLASSES[i] <= 8192,
        forall|i: int, j: int| 0 <= i < j < CLASSES.len() as int ==> CLASSES[i] < CLASSES[j],
{
    assert(CLASSES[0] == 8 && CLASSES[1] == 16 && CLASSES[2] == 32 && CLASSES[3] == 64
        && CLASSES[4] == 96 && CLASSES[5] == 128 && CLASSES[6] == 192 && CLASSES[7] == 256
        && CLASSES[8] == 512 && CLASSES[9] == 1024 && CLASSES[10] == 2048
        && CLASSES[11] == 4096 && CLASSES[12] == 8192);
}

fn pages_to_order(pages: usize) -> (order: usize)
    requires
        1 <= pages <= 1024,
    ensures
        order < MAX_ORDER,
        (1usize << order) >= pages,
        order == 0 || (1usize << ((order - 1) as usize)) < pages,
{
    proof { lemma_order_pow_bounds(0); }
    let mut order: usize = 0;
    while (1usize << order) < pages && order < MAX_ORDER - 1
        invariant
            0 <= order < MAX_ORDER,
            (1usize << order) >= 1usize,
            order == 0 || (1usize << ((order - 1) as usize)) < pages,
        decreases (MAX_ORDER - 1) - order,
    {
        order += 1;
        proof {
            lemma_order_pow_bounds(order);
            let prev = (order - 1) as usize;
            assert((1usize << order) == 2 * (1usize << prev)) by (bit_vector)
                requires 0 < order && order < 11usize, prev == (order - 1) as usize;
        }
    }
    proof {
        if order == MAX_ORDER - 1 {
            assert((1usize << 10usize) == 1024usize) by (bit_vector);
        }
    }
    order
}

#[derive(Clone, Copy)]
pub struct Cache {
    size: usize,
    order: usize,
    partial: *mut SlabHdr,
    pub slabs: usize,
    pub slab_pages: usize,
    pub objects_in_use: usize,
}

impl Cache {
    pub closed spec fn spec_size(&self) -> usize {
        self.size
    }

    pub closed spec fn spec_order(&self) -> usize {
        self.order
    }

    pub open spec fn spec_wf(&self) -> bool {
        1 <= self.spec_size() && self.spec_size() <= 8192
            && self.spec_order() <= MAX_SLAB_ORDER
            && (PAGE_SIZE << self.spec_order()) >= spec_hdr_bytes(self.spec_size() as int) + (self.spec_size() as int)
            && spec_objects_per_slab(self.spec_size() as int, self.spec_order() as int) >= 1
    }

    const fn new(size: usize) -> (c: Cache)
        requires
            1 <= size && size <= 8192,
        ensures
            c.spec_size() == size,
            c.spec_order() <= MAX_SLAB_ORDER,
            c.spec_wf(),
            c.slabs == 0usize,
            c.slab_pages == 0usize,
            c.objects_in_use == 0usize,
    {
        // enough frames that a slab holds at least eight objects
        let mut order: usize = 0;
        proof { lemma_order_pow_bounds(0); }
        while (PAGE_SIZE << order) < size * 8 + 64 && order < MAX_SLAB_ORDER
            invariant
                0 <= order <= MAX_SLAB_ORDER,
                1 <= size && size <= 8192,
            decreases MAX_SLAB_ORDER - order,
        {
            order += 1;
            proof { lemma_order_pow_bounds(order); }
        }
        proof {
            lemma_order_pow_bounds(order);
            lemma_hdr_stride_bounds(size);
            if order < MAX_SLAB_ORDER {
                assert((PAGE_SIZE << order) >= size * 8 + 64);
            } else {
                assert((PAGE_SIZE << 4usize) == 65536usize) by (bit_vector);
                assert(spec_hdr_bytes(size as int) + (size as int) <= 40 + 2 * 8192);
            }
            lemma_objects_per_slab_valid(size, order);
        }
        Cache { size, order, partial: ptr::null_mut(), slabs: 0, slab_pages: 0, objects_in_use: 0 }
    }
}

pub struct Kmalloc {
    caches: [Cache; CLASSES.len()],
}

impl Kmalloc {
    pub open spec fn spec_wf(&self) -> bool {
        forall|i: int| 0 <= i < CLASSES.len() as int ==> (
            self.spec_cache_size(i) == CLASSES[i]
                && self.spec_cache_wf(i)
        )
    }

    pub closed spec fn spec_cache_size(&self, i: int) -> usize {
        self.caches[i].spec_size()
    }

    pub closed spec fn spec_cache_order(&self, i: int) -> usize {
        self.caches[i].spec_order()
    }

    pub closed spec fn spec_cache_wf(&self, i: int) -> bool {
        self.caches[i].spec_wf()
    }

    pub closed spec fn spec_cache_slabs(&self, i: int) -> usize {
        self.caches[i].slabs
    }

    pub closed spec fn spec_cache_slab_pages(&self, i: int) -> usize {
        self.caches[i].slab_pages
    }

    pub closed spec fn spec_cache_objects_in_use(&self, i: int) -> usize {
        self.caches[i].objects_in_use
    }

    pub const fn new() -> (km: Kmalloc)
        ensures
            km.spec_wf(),
            forall|i: int| 0 <= i < CLASSES.len() as int ==> (
                km.spec_cache_slabs(i) == 0usize
                    && km.spec_cache_slab_pages(i) == 0usize
                    && km.spec_cache_objects_in_use(i) == 0usize
            ),
    {
        proof { lemma_all_classes_ordered(); }
        Kmalloc {
            caches: [
                Cache::new(CLASSES[0]),
                Cache::new(CLASSES[1]),
                Cache::new(CLASSES[2]),
                Cache::new(CLASSES[3]),
                Cache::new(CLASSES[4]),
                Cache::new(CLASSES[5]),
                Cache::new(CLASSES[6]),
                Cache::new(CLASSES[7]),
                Cache::new(CLASSES[8]),
                Cache::new(CLASSES[9]),
                Cache::new(CLASSES[10]),
                Cache::new(CLASSES[11]),
                Cache::new(CLASSES[12]),
            ],
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn class_for(size: usize) -> (res: Option<usize>)
        ensures
            res.is_some() <==> size <= 8192,
            res.is_some() ==> ({
                let ci = res.unwrap();
                ci < CLASSES.len()
                    && CLASSES[ci as int] >= size
                    && (ci == 0 || CLASSES[(ci - 1) as int] < size)
            }),
    {
        proof { lemma_all_classes_ordered(); }
        let mut i: usize = 0;
        while i < CLASSES.len()
            invariant
                0 <= i <= CLASSES.len(),
                forall|k: int| 0 <= k < i as int ==> CLASSES[k] < size,
            decreases CLASSES.len() - i,
        {
            if CLASSES[i] >= size {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Header stride aligned up to a multiple of `size`.
    fn hdr_bytes(size: usize) -> (hdr: usize)
        requires
            1 <= size && size <= 8192,
        ensures
            hdr == spec_hdr_bytes(size as int),
            hdr >= SLAB_HDR_SIZE,
            hdr < SLAB_HDR_SIZE + size,
            hdr % size == 0usize,
    {
        proof {
            lemma_slab_constants();
            lemma_hdr_stride_bounds(size);
        }
        (core::mem::size_of::<SlabHdr>() + size - 1) / size * size
    }

    /// Minimum order so a slab fits both its header stride and at least one object.
    fn min_order_for(size: usize) -> (min_ord: usize)
        requires
            1 <= size && size <= 8192,
        ensures
            min_ord <= MAX_SLAB_ORDER,
            (PAGE_SIZE << min_ord) >= spec_hdr_bytes(size as int) + (size as int),
            spec_objects_per_slab(size as int, min_ord as int) >= 1,
    {
        proof { lemma_slab_constants(); }
        let hdr = Self::hdr_bytes(size);
        let bytes = hdr + size;
        let pages = (bytes + PAGE_SIZE - 1) >> PAGE_SHIFT;
        proof {
            assert(41usize <= bytes && bytes <= 20519usize);
            assert(1usize <= (((bytes + 4095usize) as usize) >> 12usize)
                && (((bytes + 4095usize) as usize) >> 12usize) <= 16usize) by (bit_vector)
                requires 41usize <= bytes && bytes <= 20519usize;
        }
        let ord = pages_to_order(pages);
        proof {
            lemma_order_pow_bounds(ord);
            assert(ord <= 4usize) by (bit_vector)
                requires
                    ord < 11usize,
                    ord == 0usize || (1usize << ((ord - 1) as usize)) < pages,
                    pages <= 16usize;
            assert((((bytes + 4095usize) as usize) >> 12usize) == pages);
            assert(4096usize * pages >= bytes) by (bit_vector)
                requires
                    41usize <= bytes && bytes <= 20519usize,
                    pages == (((bytes + 4095usize) as usize) >> 12usize);
            assert((4096usize << ord) >= 4096usize * pages) by (nonlinear_arith)
                requires (1usize << ord) >= pages, (4096usize << ord) == 4096usize * (1usize << ord);
            lemma_objects_per_slab_valid(size, ord);
        }
        ord
    }

    /// Objects per slab for class `c` and `order`, after the header.
    pub fn objects_per_slab(size: usize, order: usize) -> (n: usize)
        requires
            1 <= size && size <= 8192,
            order < MAX_ORDER,
            (PAGE_SIZE << order) >= spec_hdr_bytes(size as int) + (size as int),
        ensures
            n == spec_objects_per_slab(size as int, order as int),
            n >= 1,
            spec_hdr_bytes(size as int) + (n as int) * (size as int) <= (PAGE_SIZE << order) as int,
    {
        proof {
            lemma_order_pow_bounds(order);
            lemma_hdr_stride_bounds(size);
            lemma_objects_per_slab_valid(size, order);
        }
        let hdr = Self::hdr_bytes(size);
        ((PAGE_SIZE << order) - hdr) / size
    }

    fn mark_slab_pages(zone: &mut Zone, pfn: Pfn, nr: usize, class: u8)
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
            p.slab_class = class;
            p.head_offset = i as u32;
            zone.write_page_meta(pfn + i, p);
            i += 1;
        }
    }

    fn clear_slab_pages(zone: &mut Zone, head: Pfn, nr: usize)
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

    fn read_ptr_meta(zone: &Zone, pfn: Pfn) -> (u8, u32, u8)
        requires
            zone.spec_base_pfn() <= pfn,
            pfn < zone.spec_base_pfn() + zone.spec_nr_pages(),
    {
        let meta = zone.read_page_meta(pfn);
        let hoff = meta.head_offset as usize;
        if hoff > pfn - zone.base_pfn() {
            return (SLAB_NONE, meta.head_offset, 0);
        }
        let head = pfn - hoff;
        let head_order = zone.read_page_meta(head).order;
        (meta.slab_class, meta.head_offset, head_order)
    }

    unsafe fn init_slab_freelist(
        base: *mut u8,
        hdr_bytes: usize,
        size: usize,
        n: usize,
        class: u8,
        order: usize,
    ) -> *mut SlabHdr
        requires
            1 <= size && size <= 8192,
            n >= 1,
            hdr_bytes == spec_hdr_bytes(size as int),
            order < MAX_ORDER,
            hdr_bytes + n * size <= PAGE_SIZE << order,
            (base as usize) + (PAGE_SIZE << order) <= usize::MAX,
    {
        proof {
            lemma_slab_constants();
            lemma_order_pow_bounds(order);
            assert(PAGE_SIZE << order <= 536_870_912usize) by (bit_vector)
                requires order < 18usize, PAGE_SIZE == 4096usize;
            assert(n <= 536_870_912usize) by (nonlinear_arith)
                requires
                    n >= 1usize,
                    size >= 1usize,
                    hdr_bytes + n * size <= PAGE_SIZE << order,
                    PAGE_SIZE << order <= 536_870_912usize;
        }
        let base_addr = base as usize;
        // thread the free list through the objects, in address order
        let mut free: *mut usize = ptr::null_mut();
        let mut i = n;
        while i > 0
            invariant
                0 <= i <= n,
                1 <= size && size <= 8192,
                hdr_bytes + n * size <= PAGE_SIZE << order,
                base_addr + (PAGE_SIZE << order) <= usize::MAX,
            decreases i,
        {
            i -= 1;
            proof {
                assert(i * size + size <= n * size) by (nonlinear_arith)
                    requires 0 <= i && i < n, size >= 1usize;
            }
            let obj_addr = base_addr + hdr_bytes + i * size;
            phys_write::<usize>(obj_addr, free as usize);
            free = addr_to_ptr(obj_addr) as *mut usize;
        }
        phys_write::<SlabHdr>(
            base_addr,
            SlabHdr {
                next: ptr::null_mut(),
                prev: ptr::null_mut(),
                free,
                inuse: 0,
                total: n as u32,
                class,
                order: order as u8,
                on_list: false,
            },
        );
        addr_to_ptr(base_addr) as *mut SlabHdr
    }

    fn cache_partial_is_null(&self, ci: usize) -> bool
        requires
            ci < CLASSES.len(),
    {
        (self.caches[ci].partial as usize) == 0
    }

    unsafe fn cache_insert_slab(&mut self, ci: usize, s: *mut SlabHdr, order: usize)
        requires
            ci < CLASSES.len(),
            order < MAX_ORDER,
        ensures
            forall|i: int| 0 <= i < CLASSES.len() as int ==> (
                final(self).spec_cache_size(i) == old(self).spec_cache_size(i)
                    && final(self).spec_cache_order(i) == old(self).spec_cache_order(i)
            ),
    {
        proof { lemma_order_pow_bounds(order); }
        let mut c = self.caches[ci];
        c.slabs = c.slabs.wrapping_add(1);
        c.slab_pages = c.slab_pages.wrapping_add(1usize << order);
        Self::list_add(&mut c, s);
        self.caches[ci] = c;
    }

    unsafe fn cache_pop_partial_obj(&mut self, ci: usize) -> Option<*mut u8>
        requires
            ci < CLASSES.len(),
        ensures
            forall|i: int| 0 <= i < CLASSES.len() as int ==> (
                final(self).spec_cache_size(i) == old(self).spec_cache_size(i)
                    && final(self).spec_cache_order(i) == old(self).spec_cache_order(i)
            ),
    {
        let mut c = self.caches[ci];
        let s = c.partial;
        if (s as usize) == 0 {
            return None;
        }
        let mut sh = phys_read::<SlabHdr>(s as usize);
        let obj = sh.free;
        if (obj as usize) == 0 {
            return None;
        }
        let next_addr = phys_read::<usize>(obj as usize);
        sh.free = addr_to_ptr(next_addr) as *mut usize;
        sh.inuse = sh.inuse.wrapping_add(1);
        phys_write::<SlabHdr>(s as usize, sh);
        c.objects_in_use = c.objects_in_use.wrapping_add(1);
        if (sh.free as usize) == 0 {
            Self::list_del(&mut c, s); // full: off the partial list
        }
        self.caches[ci] = c;
        Some(obj as *mut u8)
    }

    unsafe fn cache_push_obj(&mut self, zone: &mut Zone, ci: usize, head: Pfn, p: *mut u8)
        requires
            ci < CLASSES.len(),
            old(zone).spec_wf(),
            old(zone).spec_base_pfn() <= head,
            head < old(zone).spec_base_pfn() + old(zone).spec_nr_pages(),
        ensures
            final(zone).spec_wf(),
            forall|i: int| 0 <= i < CLASSES.len() as int ==> (
                final(self).spec_cache_size(i) == old(self).spec_cache_size(i)
                    && final(self).spec_cache_order(i) == old(self).spec_cache_order(i)
            ),
    {
        let s_addr = zone.va_addr(head);
        let s = addr_to_ptr(s_addr) as *mut SlabHdr;
        let mut sh = phys_read::<SlabHdr>(s_addr);
        let obj_addr = p as usize;
        phys_write::<usize>(obj_addr, sh.free as usize);
        let was_full = (sh.free as usize) == 0;
        sh.free = p as *mut usize;
        sh.inuse = sh.inuse.wrapping_sub(1);
        phys_write::<SlabHdr>(s_addr, sh);
        let mut c = self.caches[ci];
        c.objects_in_use = c.objects_in_use.wrapping_sub(1);
        if was_full {
            Self::list_add(&mut c, s);
        }
        if sh.inuse == 0 {
            // empty: give the frames back
            Self::list_del(&mut c, s);
            let order = sh.order as usize;
            if order < MAX_ORDER {
                proof { lemma_order_pow_bounds(order); }
                Self::clear_slab_pages(zone, head, 1usize << order);
                zone.free_pages(head, order);
                c.slabs = c.slabs.wrapping_sub(1);
                c.slab_pages = c.slab_pages.wrapping_sub(1usize << order);
            }
        }
        self.caches[ci] = c;
    }

    unsafe fn list_add(c: &mut Cache, s: *mut SlabHdr)
        ensures
            final(c).spec_size() == old(c).spec_size(),
            final(c).spec_order() == old(c).spec_order(),
    {
        let mut sh = phys_read::<SlabHdr>(s as usize);
        sh.next = c.partial;
        sh.prev = ptr::null_mut();
        sh.on_list = true;
        phys_write::<SlabHdr>(s as usize, sh);
        if (c.partial as usize) != 0 {
            let mut ph = phys_read::<SlabHdr>(c.partial as usize);
            ph.prev = s;
            phys_write::<SlabHdr>(c.partial as usize, ph);
        }
        c.partial = s;
    }

    unsafe fn list_del(c: &mut Cache, s: *mut SlabHdr)
        ensures
            final(c).spec_size() == old(c).spec_size(),
            final(c).spec_order() == old(c).spec_order(),
    {
        let mut sh = phys_read::<SlabHdr>(s as usize);
        let n = sh.next;
        let p = sh.prev;
        if (p as usize) != 0 {
            let mut ph = phys_read::<SlabHdr>(p as usize);
            ph.next = n;
            phys_write::<SlabHdr>(p as usize, ph);
        } else {
            c.partial = n;
        }
        if (n as usize) != 0 {
            let mut nh = phys_read::<SlabHdr>(n as usize);
            nh.prev = p;
            phys_write::<SlabHdr>(n as usize, nh);
        }
        sh.on_list = false;
        phys_write::<SlabHdr>(s as usize, sh);
    }

    /// Allocate `size` bytes. Alignment is the class size up to 8 KiB, so
    /// power-of-two requests are naturally aligned, as with the C.
    pub fn kmalloc(&mut self, zone: &mut Zone, size: usize) -> Option<*mut u8>
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            old(self).spec_wf() ==> final(self).spec_wf(),
    {
        if size == 0 {
            return None;
        }
        proof {
            lemma_slab_constants();
            lemma_order_pow_bounds(10);
        }
        let ci = match Self::class_for(size) {
            Some(i) => i,
            None => {
                // large: whole page blocks
                if size > (PAGE_SIZE << (MAX_ORDER - 1)) {
                    return None;
                }
                let pages = (size + PAGE_SIZE - 1) >> PAGE_SHIFT;
                proof {
                    assert(1usize <= (((size + 4095usize) as usize) >> 12usize)
                        && (((size + 4095usize) as usize) >> 12usize) <= 1024usize) by (bit_vector)
                        requires 8192usize < size && size <= (4096usize << 10usize);
                }
                let order = pages_to_order(pages);
                let pfn = match zone.alloc_pages(order) {
                    Some(p) => p,
                    None => return None,
                };
                proof { lemma_order_pow_bounds(order); }
                Self::mark_slab_pages(zone, pfn, 1usize << order, LARGE);
                return Some(Self::zone_va_of(zone, pfn));
            }
        };
        // SAFETY: slab headers and free lists live in frames the zone gave
        // this cache and nobody else.
        unsafe {
            if self.cache_partial_is_null(ci) {
                let csize = self.caches[ci].size;
                let mut order = self.caches[ci].order;
                if csize == 0 || csize > 8192 || order > MAX_SLAB_ORDER {
                    return None;
                }
                let min_order = Self::min_order_for(csize);
                if order < min_order {
                    order = min_order;
                }
                let mut pfn: Pfn = 0;
                let mut got = false;
                while !got
                    invariant
                        zone.spec_wf(),
                        min_order <= order <= MAX_SLAB_ORDER,
                        1 <= csize && csize <= 8192,
                        got ==> (zone.spec_base_pfn() <= pfn
                            && pfn + (1usize << order) <= zone.spec_base_pfn() + zone.spec_nr_pages()),
                    decreases (if got { 0int } else { (order - min_order + 1) as int }),
                {
                    if let Some(p) = zone.alloc_pages(order) {
                        pfn = p;
                        got = true;
                    } else {
                        if order <= min_order {
                            return None;
                        }
                        order -= 1;
                    }
                }
                proof {
                    lemma_order_pow_bounds(order);
                    lemma_order_pow_bounds(min_order);
                    assert((PAGE_SIZE << order) >= (PAGE_SIZE << min_order)) by (bit_vector)
                        requires min_order <= order && order <= 4usize;
                    lemma_objects_per_slab_valid(csize, order);
                }
                let hdr_bytes = Self::hdr_bytes(csize);
                let n = Self::objects_per_slab(csize, order);
                Self::mark_slab_pages(zone, pfn, 1usize << order, ci as u8);
                let base = Self::zone_va_of(zone, pfn);
                proof {
                    lemma_slab_constants();
                    lemma_order_pow_bounds(order);
                    let ghost base_addr = base as int;
                    let ghost p_off = (pfn - zone.spec_base_pfn()) as int;
                    assert(p_off >= 0);
                    assert(pfn + (1usize << order) <= zone.spec_base_pfn() + zone.spec_nr_pages());
                    assert(base_addr + ((PAGE_SIZE << order) as int) <= usize::MAX as int) by (nonlinear_arith)
                        requires
                            base_addr == (zone.spec_va_base() as int) + p_off * 4096,
                            p_off + ((1usize << order) as int) <= zone.spec_nr_pages() as int,
                            (zone.spec_va_base() as int) + (zone.spec_nr_pages() as int) * 4096 <= usize::MAX as int,
                            (PAGE_SIZE << order) as int == 4096 * ((1usize << order) as int);
                }
                let s = Self::init_slab_freelist(base, hdr_bytes, csize, n, ci as u8, order);
                self.cache_insert_slab(ci, s, order);
            }
            self.cache_pop_partial_obj(ci)
        }
    }

    #[inline]
    fn zone_va_of(zone: &Zone, pfn: Pfn) -> (p: *mut u8)
        requires
            zone.spec_base_pfn() <= pfn,
            pfn < zone.spec_base_pfn() + zone.spec_nr_pages(),
            (zone.spec_va_base() as int) + (zone.spec_nr_pages() as int) * (PAGE_SIZE as int) <= usize::MAX as int,
        ensures
            (p as usize) == zone.spec_va_base() + ((pfn - zone.spec_base_pfn()) as usize) * PAGE_SIZE,
    {
        addr_to_ptr(zone.va_addr(pfn))
    }

    #[inline]
    fn pfn_of_ptr(zone: &Zone, p: *mut u8) -> (res: Option<Pfn>)
        requires
            zone.spec_wf(),
        ensures
            res.is_some() ==> {
                let f = res.unwrap();
                zone.spec_base_pfn() <= f && f < zone.spec_base_pfn() + zone.spec_nr_pages()
            },
    {
        zone.pfn_of_va(p as usize)
    }

    /// Free what `kmalloc` returned. Returns false for a pointer that is not
    /// an allocation, which is a caller bug the C would turn into a crash.
    pub fn kfree(&mut self, zone: &mut Zone, p: *mut u8) -> bool
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            old(self).spec_wf() ==> final(self).spec_wf(),
    {
        let pfn = match Self::pfn_of_ptr(zone, p) {
            Some(f) => f,
            None => return false,
        };
        let (slab_class, head_offset, head_order) = Self::read_ptr_meta(zone, pfn);
        if (head_offset as usize) > pfn - zone.base_pfn() {
            return false;
        }
        let head = pfn - head_offset as usize;
        if slab_class == SLAB_NONE {
            false
        } else if slab_class == LARGE {
            let order = head_order as usize;
            if order >= MAX_ORDER {
                return false;
            }
            proof { lemma_order_pow_bounds(order); }
            Self::clear_slab_pages(zone, head, 1usize << order);
            zone.free_pages(head, order);
            true
        } else {
            let ci = slab_class as usize;
            if ci >= CLASSES.len() {
                return false;
            }
            // SAFETY: `ci < CLASSES.len()`, `head` belongs to this slab class.
            unsafe {
                self.cache_push_obj(zone, ci, head, p);
            }
            true
        }
    }

    /// What `/proc/meminfo`'s `Slab:` would report: bytes in slab pages.
    pub fn slab_bytes(&self) -> usize {
        let mut total: usize = 0;
        let mut i: usize = 0;
        while i < CLASSES.len()
            invariant
                0 <= i <= CLASSES.len(),
            decreases CLASSES.len() - i,
        {
            let pages = self.caches[i].slab_pages;
            let bytes = pages.saturating_mul(PAGE_SIZE);
            total = total.saturating_add(bytes);
            i += 1;
        }
        total
    }

    /// Kernel metadata slab bytes (`caches[0..11]`, 8B..2048B), excluding 4K/8K block/page buffers.
    pub fn slab_meta_bytes(&self) -> usize {
        let mut total: usize = 0;
        let mut i: usize = 0;
        while i < 11usize
            invariant
                0 <= i <= 11usize,
                11usize <= CLASSES.len(),
            decreases 11usize - i,
        {
            let pages = self.caches[i].slab_pages;
            let bytes = pages.saturating_mul(PAGE_SIZE);
            total = total.saturating_add(bytes);
            i += 1;
        }
        total
    }

    pub fn objects_in_use(&self) -> usize {
        let mut total: usize = 0;
        let mut i: usize = 0;
        while i < CLASSES.len()
            invariant
                0 <= i <= CLASSES.len(),
            decreases CLASSES.len() - i,
        {
            total = total.saturating_add(self.caches[i].objects_in_use);
            i += 1;
        }
        total
    }

    pub fn class_size(ci: usize) -> (sz: usize)
        requires
            ci < CLASSES.len(),
        ensures
            sz == CLASSES[ci as int],
            8 <= sz && sz <= 8192,
    {
        proof { lemma_all_classes_ordered(); }
        CLASSES[ci]
    }
}

/// The class index `kmalloc(size)` uses, for tests and accounting.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn class_index(size: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> size <= 8192,
        res.is_some() ==> ({
            let ci = res.unwrap();
            ci < CLASSES.len()
                && CLASSES[ci as int] >= size
                && (ci == 0 || CLASSES[(ci - 1) as int] < size)
        }),
{
    Kmalloc::class_for(size)
}

pub const PCP_MAG_CAP: usize = 128;
pub const PCP_MAG_BATCH: usize = 64;
pub const SLAB_NUM_CLASSES: usize = 13;
pub const SLAB_MAG_CAP: usize = 128;
pub const SLAB_MAG_BATCH: usize = 64;

/// Verified per-CPU order-0 page magazine (LIFO stack of physical addresses).
///
/// Reduces contention on the global buddy `Zone` lock by batching order-0
/// allocations and frees per CPU.
pub struct PcpPageMag {
    addrs: [u64; PCP_MAG_CAP],
    len: usize,
    pub hits: u64,
    pub misses: u64,
    pub drains: u64,
}

impl PcpPageMag {
    pub closed spec fn spec_len(&self) -> usize {
        self.len
    }

    pub closed spec fn spec_wf(&self) -> bool {
        self.len <= PCP_MAG_CAP
    }

    pub const fn new() -> (m: Self)
        ensures
            m.spec_wf(),
            m.spec_len() == 0,
    {
        PcpPageMag {
            addrs: [0u64; PCP_MAG_CAP],
            len: 0,
            hits: 0,
            misses: 0,
            drains: 0,
        }
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.spec_wf(),
        ensures
            n == self.spec_len(),
            n <= PCP_MAG_CAP,
    {
        self.len
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.spec_wf(),
        ensures
            empty <==> (self.spec_len() == 0),
    {
        self.len == 0
    }

    pub fn is_full(&self) -> (full: bool)
        requires
            self.spec_wf(),
        ensures
            full <==> (self.spec_len() == PCP_MAG_CAP),
    {
        self.len == PCP_MAG_CAP
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn pop(&mut self) -> (res: Option<u64>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            old(self).spec_len() == 0 ==> res.is_none() && final(self).spec_len() == 0,
            old(self).spec_len() > 0 ==> res.is_some() && final(self).spec_len() == old(self).spec_len() - 1,
    {
        if self.len == 0 {
            if self.misses < u64::MAX {
                self.misses += 1;
            }
            return None;
        }
        self.len -= 1;
        if self.hits < u64::MAX {
            self.hits += 1;
        }
        Some(self.addrs[self.len])
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn push(&mut self, addr: u64) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            ok <==> (old(self).spec_len() < PCP_MAG_CAP),
            ok ==> final(self).spec_len() == old(self).spec_len() + 1,
            !ok ==> final(self).spec_len() == old(self).spec_len(),
    {
        if self.len >= PCP_MAG_CAP {
            return false;
        }
        self.addrs[self.len] = addr;
        self.len += 1;
        true
    }

    pub fn pop_batch(&mut self, out: &mut [u64], max_n: usize) -> (got: usize)
        requires
            old(self).spec_wf(),
            max_n <= old(out).len(),
        ensures
            final(self).spec_wf(),
            got <= max_n,
            final(out).len() == old(out).len(),
            final(self).spec_len() <= old(self).spec_len(),
    {
        let mut got: usize = 0;
        while got < max_n && self.len > 0
            invariant
                self.spec_wf(),
                got <= max_n,
                max_n <= out.len(),
                out.len() == old(out).len(),
                self.len <= old(self).len,
            decreases max_n - got,
        {
            self.len -= 1;
            out[got] = self.addrs[self.len];
            got += 1;
        }
        if got > 0 && self.drains < u64::MAX {
            self.drains += 1;
        }
        got
    }

    pub fn push_batch(&mut self, addrs: &[u64], n: usize) -> (pushed: usize)
        requires
            old(self).spec_wf(),
            n <= addrs.len(),
        ensures
            final(self).spec_wf(),
            pushed <= n,
    {
        let mut i: usize = 0;
        while i < n && self.len < PCP_MAG_CAP
            invariant
                self.spec_wf(),
                i <= n,
                n <= addrs.len(),
            decreases n - i,
        {
            self.addrs[self.len] = addrs[i];
            self.len += 1;
            i += 1;
        }
        i
    }
}

/// Verified per-CPU slab object magazine covering all `SLAB_NUM_CLASSES` size classes.
///
/// Stores raw object pointer addresses (`usize`) so `PcpSlabMag` stays 100% safe and
/// verified while eliminating global `Kmalloc` lock contention on common fast paths.
pub struct PcpSlabMag {
    ptrs: [usize; SLAB_NUM_CLASSES * SLAB_MAG_CAP],
    lens: [u8; SLAB_NUM_CLASSES],
    pub hits: u64,
    pub misses: u64,
}

impl PcpSlabMag {
    pub closed spec fn spec_wf(&self) -> bool {
        forall|i: int| 0 <= i < SLAB_NUM_CLASSES ==> (self.lens[i] as usize) <= SLAB_MAG_CAP
    }

    pub const fn new() -> (m: Self)
        ensures
            m.spec_wf(),
    {
        PcpSlabMag {
            ptrs: [0usize; SLAB_NUM_CLASSES * SLAB_MAG_CAP],
            lens: [0u8; SLAB_NUM_CLASSES],
            hits: 0,
            misses: 0,
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn class_len(&self, ci: usize) -> (n: usize)
        requires
            self.spec_wf(),
            ci < SLAB_NUM_CLASSES,
        ensures
            n <= SLAB_MAG_CAP,
    {
        self.lens[ci] as usize
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn pop(&mut self, ci: usize) -> (res: Option<usize>)
        requires
            old(self).spec_wf(),
            ci < SLAB_NUM_CLASSES,
        ensures
            final(self).spec_wf(),
    {
        let cur = self.lens[ci] as usize;
        if cur == 0 {
            if self.misses < u64::MAX {
                self.misses += 1;
            }
            return None;
        }
        let ncur = cur - 1;
        self.lens[ci] = ncur as u8;
        let idx = ci * SLAB_MAG_CAP + ncur;
        if self.hits < u64::MAX {
            self.hits += 1;
        }
        Some(self.ptrs[idx])
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn push(&mut self, ci: usize, ptr_addr: usize) -> (ok: bool)
        requires
            old(self).spec_wf(),
            ci < SLAB_NUM_CLASSES,
        ensures
            final(self).spec_wf(),
    {
        let cur = self.lens[ci] as usize;
        if cur >= SLAB_MAG_CAP {
            return false;
        }
        let idx = ci * SLAB_MAG_CAP + cur;
        self.ptrs[idx] = ptr_addr;
        self.lens[ci] = (cur + 1) as u8;
        true
    }

    pub fn pop_batch(&mut self, ci: usize, out: &mut [usize], max_n: usize) -> (got: usize)
        requires
            old(self).spec_wf(),
            ci < SLAB_NUM_CLASSES,
            max_n <= old(out).len(),
        ensures
            final(self).spec_wf(),
            got <= max_n,
            final(out).len() == old(out).len(),
    {
        let mut got: usize = 0;
        while got < max_n && (self.lens[ci] as usize) > 0
            invariant
                self.spec_wf(),
                ci < SLAB_NUM_CLASSES,
                got <= max_n,
                max_n <= out.len(),
                out.len() == old(out).len(),
            decreases max_n - got,
        {
            let cur = (self.lens[ci] as usize) - 1;
            self.lens[ci] = cur as u8;
            let idx = ci * SLAB_MAG_CAP + cur;
            out[got] = self.ptrs[idx];
            got += 1;
        }
        got
    }

    pub fn cached_objects(&self) -> (total: usize)
        requires
            self.spec_wf(),
    {
        let mut total: usize = 0;
        let mut i: usize = 0;
        while i < SLAB_NUM_CLASSES
            invariant
                self.spec_wf(),
                i <= SLAB_NUM_CLASSES,
                total <= i * SLAB_MAG_CAP,
            decreases SLAB_NUM_CLASSES - i,
        {
            total += self.lens[i] as usize;
            i += 1;
        }
        total
    }
}

pub fn _pfn(_: Pfn) {}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SlabHdr>() == 40);
