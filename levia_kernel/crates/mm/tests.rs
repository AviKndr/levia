// SPDX-License-Identifier: Apache-2.0
//! Host tests: the allocators over a byte arena, with the invariants the
//! image will rely on stated as assertions.
use crate::buddy::{Zone, MAX_ORDER};
use crate::memblock::{Memblock, Region};
use crate::slab::{class_index, Kmalloc, CLASSES};
use crate::{PAGE_SIZE, PAGE_SHIFT};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12; self.0 ^= self.0 << 25; self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

/// A zone over `n` pages of heap, page-aligned, with its metadata beside it.
struct Arena {
    _mem: Vec<u8>,
    _meta: Vec<crate::buddy::Page>,
    zone: Zone,
}

fn arena(n: usize) -> Arena {
    let mut mem = vec![0u8; (n + 1) * PAGE_SIZE];
    let base = (mem.as_mut_ptr() as usize + PAGE_SIZE - 1) & !(PAGE_SIZE - 1);
    let mut meta = vec![crate::buddy::Page::default(); n];
    // frames are numbered from 0x40000 so a pfn is never a small integer by accident
    let zone = unsafe { Zone::new(0x40000, n, meta.as_mut_ptr(), base) };
    let mut a = Arena { _mem: mem, _meta: meta, zone };
    a.zone.free_range(0x40000, n);
    a
}

#[test]
fn memblock_reports_the_gaps_between_reservations_in_whole_pages() {
    let mut mb = Memblock::new();
    assert!(mb.memory.add(0x4000_0000, 0x1000_0000)); // 256 MiB
    assert!(mb.reserved.add(0x4020_0000, 0x0003_1000)); // an image at +2 MiB
    assert!(mb.reserved.add(0x4800_0000, 0x0010_0000)); // a device tree
    let mut gaps = Vec::new();
    let mut it = mb.free_regions();
    while let Some(g) = it.next_region() {
        gaps.push(g);
    }
    assert_eq!(gaps, vec![
        Region { base: 0x4000_0000, size: 0x0020_0000 },
        Region { base: 0x4023_1000, size: 0x4800_0000 - 0x4023_1000 },
        Region { base: 0x4810_0000, size: 0x5000_0000 - 0x4810_0000 },
    ]);
    // overlapping / adjacent memory regions merge; reservations sort
    assert!(mb.memory.add(0x5000_0000, 0x1000));
    assert!(mb.memory.add(0x4fff_f000, 0x2000));
    assert_eq!(mb.memory.region_count(), 1);
    assert_eq!(mb.memory.total(), 0x1000_1000);
}

#[test]
fn memblock_allocates_top_down_and_the_result_is_then_reserved() {
    let mut mb = Memblock::new();
    mb.memory.add(0x4000_0000, 0x0100_0000);
    let before = mb.free_pages();
    let a = mb.alloc(0x8000, 0x1000).unwrap();
    assert_eq!(a, 0x4100_0000 - 0x8000, "from the top of RAM");
    let b = mb.alloc(0x1000, 0x10000).unwrap();
    assert!(b < a && b % 0x10000 == 0);
    // eight pages for `a`, one for `b`; the gap between them stays free
    assert_eq!(mb.free_pages(), before - 8 - 1);
    assert!((0..mb.reserved.region_count()).any(|i| mb.reserved.region_at(i).base == b));
}

#[test]
fn buddy_starts_fully_free_in_maximal_blocks() {
    let a = arena(1 << 12); // 4096 pages = 16 MiB
    assert!(a.zone.is_fully_free());
    assert_eq!(a.zone.free_list_frames(), 1 << 12);
    let per = a.zone.free_per_order();
    assert_eq!(per[MAX_ORDER - 1], 4, "16 MiB is four 4 MiB blocks");
    assert!(per[..MAX_ORDER - 1].iter().all(|&c| c == 0));
}

#[test]
fn buddy_splits_and_merges_back_exactly() {
    let mut a = arena(1 << 10);
    let p = a.zone.alloc_pages(0).unwrap();
    let per = a.zone.free_per_order();
    // one page taken out of a 4 MiB block: one free block at every lower order
    assert!(per[..MAX_ORDER - 1].iter().all(|&c| c == 1));
    assert_eq!(a.zone.nr_free(), (1 << 10) - 1);
    a.zone.free_pages(p, 0);
    assert!(a.zone.is_fully_free());
    assert_eq!(a.zone.free_per_order()[MAX_ORDER - 1], 1);
}

#[test]
fn buddy_stress_never_overlaps_and_conserves_frames() {
    let n = 1 << 11;
    let mut a = arena(n);
    let mut rng = Rng(0x1234_5678);
    let mut live: Vec<(usize, usize)> = Vec::new(); // (pfn, order)
    let mut owner = vec![0u8; n];
    for _ in 0..20_000 {
        if live.is_empty() || (rng.below(3) != 0 && live.len() < 500) {
            let order = rng.below(6) as usize;
            if let Some(pfn) = a.zone.alloc_pages(order) {
                assert_eq!(pfn & ((1 << order) - 1), 0, "block aligned to its order");
                for i in 0..(1 << order) {
                    let idx = pfn - 0x40000 + i;
                    assert_eq!(owner[idx], 0, "frame handed out twice");
                    owner[idx] = 1;
                }
                // the block is writable and independent of every other one
                unsafe { a.zone.va(pfn).write_bytes(0xa5, PAGE_SIZE << order) };
                live.push((pfn, order));
            }
        } else {
            let i = rng.below(live.len() as u64) as usize;
            let (pfn, order) = live.swap_remove(i);
            for i in 0..(1 << order) { owner[pfn - 0x40000 + i] = 0; }
            a.zone.free_pages(pfn, order);
        }
        assert_eq!(a.zone.free_list_frames(), a.zone.nr_free(), "lists and counter agree");
        assert_eq!(a.zone.nr_free() + owner.iter().filter(|&&o| o == 1).count(), n, "frames conserved");
    }
    for (pfn, order) in live.drain(..) { a.zone.free_pages(pfn, order); }
    assert!(a.zone.is_fully_free(), "everything merges back");
    assert_eq!(a.zone.free_per_order()[MAX_ORDER - 1], n >> (MAX_ORDER - 1));
}

#[test]
fn buddy_refuses_what_it_cannot_satisfy() {
    let mut a = arena(8);
    assert!(a.zone.alloc_pages(4).is_none(), "16 pages from 8");
    assert!(a.zone.alloc_pages(MAX_ORDER).is_none());
    let p = a.zone.alloc_pages(3).unwrap();
    assert!(a.zone.alloc_pages(0).is_none(), "all eight are taken");
    a.zone.free_pages(p, 3);
    assert!(a.zone.is_fully_free());
}

#[test]
fn kmalloc_classes_are_the_kernels() {
    assert_eq!(class_index(1), Some(0));
    assert_eq!(class_index(8), Some(0));
    assert_eq!(class_index(9), Some(1));
    assert_eq!(class_index(65), Some(4));   // kmalloc-96
    assert_eq!(class_index(97), Some(5));   // kmalloc-128
    assert_eq!(class_index(129), Some(6));  // kmalloc-192
    assert_eq!(class_index(8192), Some(12));
    assert_eq!(class_index(8193), None, "large: straight to the buddy");
    assert_eq!(CLASSES.len(), 13);
}

#[test]
fn kmalloc_stress_with_pattern_verification() {
    let n = 1 << 11;
    let mut a = arena(n);
    let mut km = Kmalloc::new();
    let mut rng = Rng(99);
    let mut live: Vec<(*mut u8, usize, u8)> = Vec::new();
    for step in 0..30_000u32 {
        if live.is_empty() || (rng.below(3) != 0 && live.len() < 2000) {
            // sizes across every class and into the large path
            let size = match rng.below(10) {
                0 => 1 + rng.below(8) as usize,
                1..=6 => 1 + rng.below(2048) as usize,
                7 => 2049 + rng.below(6144) as usize,
                _ => 8193 + rng.below(40_000) as usize,
            };
            if let Some(p) = km.kmalloc(&mut a.zone, size) {
                let tag = (step % 251) as u8 + 1;
                unsafe { p.write_bytes(tag, size) };
                if size <= 8192 {
                    // power-of-two classes are aligned to their size (kmalloc's
                    // promise); 96 and 192 only to ARCH_KMALLOC_MINALIGN, as in C
                    let class = CLASSES[class_index(size).unwrap()];
                    let want = if class.is_power_of_two() { class.min(PAGE_SIZE) } else { 8 };
                    assert_eq!(p as usize % want, 0, "class {class} alignment");
                } else {
                    assert_eq!(p as usize % PAGE_SIZE, 0);
                }
                live.push((p, size, tag));
            }
        } else {
            let i = rng.below(live.len() as u64) as usize;
            let (p, size, tag) = live.swap_remove(i);
            // nothing else wrote here in the meantime
            let bytes = unsafe { core::slice::from_raw_parts(p, size) };
            assert!(bytes.iter().all(|&b| b == tag), "object overwritten while live");
            assert!(km.kfree(&mut a.zone, p));
        }
        assert_eq!(a.zone.free_list_frames(), a.zone.nr_free());
    }
    // objects_in_use counts slab objects; large allocations are whole page blocks
    assert_eq!(km.objects_in_use(), live.iter().filter(|(_, s, _)| *s <= 8192).count());
    for (p, _, _) in live.drain(..) { assert!(km.kfree(&mut a.zone, p)); }
    assert_eq!(km.objects_in_use(), 0);
    assert_eq!(km.slab_bytes(), 0, "empty slabs go back to the buddy");
    assert!(a.zone.is_fully_free());
}

#[test]
fn kfree_of_a_non_allocation_is_refused_not_crashed() {
    let mut a = arena(64);
    let mut km = Kmalloc::new();
    let p = km.kmalloc(&mut a.zone, 100).unwrap();
    assert!(!km.kfree(&mut a.zone, 0x1234 as *mut u8), "outside the zone");
    let fresh = a.zone.alloc_pages(0).unwrap();
    let fresh_va = a.zone.va(fresh);
    assert!(!km.kfree(&mut a.zone, fresh_va), "a page that is not a slab");
    a.zone.free_pages(fresh, 0);
    assert!(km.kfree(&mut a.zone, p));
    assert!(a.zone.is_fully_free());
    let _ = PAGE_SHIFT;
}

#[test]
fn zone_per_order_counts_and_max_free_order() {
    use crate::buddy::zone_max_free_order;
    let mut a = arena(512);
    let f0 = a.zone.free_per_order();
    assert_eq!(f0[9], 1);
    assert_eq!(zone_max_free_order(&a.zone), 9);

    let p = a.zone.alloc_pages(0).unwrap();
    let f1 = a.zone.free_per_order();
    for ord in 0..9 {
        assert_eq!(f1[ord], 1, "split should leave 1 buddy block at order {ord}");
    }
    assert_eq!(f1[9], 0);
    assert_eq!(zone_max_free_order(&a.zone), 8);

    a.zone.free_pages(p, 0);
    let f2 = a.zone.free_per_order();
    assert_eq!(f2[9], 1);
    assert_eq!(zone_max_free_order(&a.zone), 9);
}

#[test]
fn pcp_page_and_slab_magazines_push_pop_batch() {
    use crate::slab::{PcpPageMag, PcpSlabMag, PCP_MAG_BATCH, PCP_MAG_CAP, SLAB_MAG_CAP, SLAB_NUM_CLASSES};

    let mut pm = PcpPageMag::new();
    assert!(pm.is_empty());
    assert!(!pm.is_full());
    assert_eq!(pm.pop(), None);
    assert_eq!(pm.misses, 1);

    for i in 0..PCP_MAG_CAP {
        assert!(pm.push(0x4000_0000 + (i as u64) * 0x1000));
    }
    assert!(pm.is_full());
    assert!(!pm.push(0xdead_0000));
    assert_eq!(pm.len(), PCP_MAG_CAP);
    assert_eq!(pm.pop(), Some(0x4000_0000 + ((PCP_MAG_CAP - 1) as u64) * 0x1000));
    assert_eq!(pm.hits, 1);

    let mut drain = [0u64; PCP_MAG_BATCH];
    let got = pm.pop_batch(&mut drain, PCP_MAG_BATCH);
    assert_eq!(got, PCP_MAG_BATCH);
    assert_eq!(pm.drains, 1);
    assert_eq!(pm.push_batch(&drain, got), got);
    assert_eq!(pm.len(), PCP_MAG_CAP - 1);

    let mut sm = PcpSlabMag::new();
    assert_eq!(sm.cached_objects(), 0);
    assert_eq!(sm.pop(0), None);
    assert_eq!(sm.misses, 1);
    for i in 0..SLAB_MAG_CAP {
        assert!(sm.push(0, 0x1000 + i * 16));
    }
    assert!(!sm.push(0, 0x9999));
    assert_eq!(sm.class_len(0), SLAB_MAG_CAP);
    assert!(sm.push(SLAB_NUM_CLASSES - 1, 0x8000_0000));
    assert_eq!(sm.cached_objects(), SLAB_MAG_CAP + 1);
    assert_eq!(sm.pop(SLAB_NUM_CLASSES - 1), Some(0x8000_0000));
    let mut sbuf = [0usize; 8];
    assert_eq!(sm.pop_batch(0, &mut sbuf, 8), 8);
    assert_eq!(sm.class_len(0), SLAB_MAG_CAP - 8);
}

#[test]
fn thp_2m_map_split_empty_l3_and_swap_pte_desc() {
    use crate::pgtable::{Attrs, PageTables, LINEAR_BASE};
    let mut a = arena(128);
    let mut pt = PageTables::new(&mut a.zone).unwrap();
    let va_2m = LINEAR_BASE + 0x4020_0000;
    let pa_2m = 0x4020_0000u64;

    assert!(pt.map_huge_2m(&mut a.zone, va_2m, pa_2m, Attrs::normal(false)));
    let d2 = pt.read_l2_or_l3_desc(&a.zone, va_2m + 0x1_2000).unwrap();
    assert_eq!(d2.0, 2);
    assert_eq!(pt.translate(&a.zone, va_2m + 0x1f_f000), Some(pa_2m + 0x1f_f000));

    let tables_before = pt.tables;
    assert!(pt.split_huge_2m(&mut a.zone, va_2m));
    assert_eq!(pt.tables, tables_before + 1);
    let d3 = pt.read_l2_or_l3_desc(&a.zone, va_2m + 0x1_2000).unwrap();
    assert_eq!(d3.0, 3);
    assert_eq!(pt.translate(&a.zone, va_2m), Some(pa_2m));
    assert_eq!(pt.translate(&a.zone, va_2m + 511 * PAGE_SIZE as u64), Some(pa_2m + 511 * PAGE_SIZE as u64));

    assert!(pt.unmap_page(&mut a.zone, va_2m));
    assert!(!pt.free_empty_l3_at(&mut a.zone, va_2m), "511 pages still mapped");
    for i in 1..512u64 {
        assert!(pt.unmap_page(&mut a.zone, va_2m + i * PAGE_SIZE as u64));
    }
    assert!(pt.free_empty_l3_at(&mut a.zone, va_2m));
    assert_eq!(pt.tables, tables_before);

    let swap_pte = 0x0042_0000_0006u64; // non-present (VALID=0, SWAP_PTE_MARKER=2)
    assert!(pt.write_l3_raw(&mut a.zone, va_2m, swap_pte));
    assert_eq!(pt.translate(&a.zone, va_2m), None);
    assert_eq!(pt.read_l2_or_l3_desc(&a.zone, va_2m), Some((3, swap_pte)));
    assert!(pt.write_l3_raw(&mut a.zone, va_2m, 0));
    assert_eq!(pt.read_l2_or_l3_desc(&a.zone, va_2m), None);
}

#[test]
fn thp_split_preserves_ng_and_detach_empty_l3_defers_free() {
    use crate::pgtable::{Attrs, PageTables, AF, AP_USER, NG, PXN, UXN};
    let mut a = arena(128);
    let mut pt = PageTables::new(&mut a.zone).unwrap();
    let va_2m = 0x20_0000u64;
    let pa_2m = 0x4020_0000u64;
    let user_ng = Attrs((3 << 8) | AF | NG | AP_USER | PXN | UXN);
    assert!(pt.map_huge_2m(&mut a.zone, va_2m, pa_2m, user_ng));

    let (l2_tbl, idx2, l3) = pt.split_huge_2m_break(&mut a.zone, va_2m).unwrap();
    pt.split_huge_2m_make(&mut a.zone, l2_tbl, idx2, l3);
    for idx in [0u64, 1, 255, 511] {
        let (lvl, desc) = pt.read_l2_or_l3_desc(&a.zone, va_2m + idx * PAGE_SIZE as u64).unwrap();
        assert_eq!(lvl, 3);
        assert_ne!(desc & NG, 0, "split L3 entry must preserve nG bit");
        assert_ne!(desc & AP_USER, 0, "split L3 entry must preserve AP_USER bit");
    }

    for i in 0..512u64 {
        assert!(pt.unmap_page(&mut a.zone, va_2m + i * PAGE_SIZE as u64));
    }
    let free_before_detach = a.zone.nr_free();
    let tables_before_detach = pt.tables;
    let detached = pt.detach_empty_l3_at(&mut a.zone, va_2m).unwrap();
    assert_eq!(detached, l3);
    assert_eq!(pt.tables, tables_before_detach - 1);
    assert_eq!(a.zone.nr_free(), free_before_detach);
    a.zone.free_pages(detached, 0);
    assert_eq!(a.zone.nr_free(), free_before_detach + 1);
}

#[test]
fn vmalloc_guarded_kstack_and_va_recycling_coalescing() {
    use crate::pgtable::{PageTables, Vmalloc, LINEAR_BASE};
    let mut a = arena(256);
    let mut pt = PageTables::new(&mut a.zone).unwrap();
    let vbase = LINEAR_BASE + (1 << 40);
    let mut vm = Vmalloc::new(vbase, vbase + (16 << 20));

    let free_after_pt = a.zone.nr_free();
    let tables0 = pt.tables;
    let s1 = vm.alloc_kstack_guarded(&mut pt, &mut a.zone, 4).unwrap();
    assert_eq!(s1, vbase + PAGE_SIZE as u64);
    assert_eq!(pt.translate(&a.zone, s1 - PAGE_SIZE as u64), None, "bottom guard unmapped");
    assert_eq!(pt.translate(&a.zone, s1 + 4 * PAGE_SIZE as u64), None, "top guard unmapped");
    for i in 0..4u64 {
        assert!(pt.translate(&a.zone, s1 + i * PAGE_SIZE as u64).is_some());
    }

    let s2 = vm.alloc_kstack_guarded(&mut pt, &mut a.zone, 4).unwrap();
    assert!(s2 >= s1 + 5 * PAGE_SIZE as u64);
    vm.free_kstack_guarded(&mut pt, &mut a.zone, s1, 4);
    let (mapped, free_cnt, _) = vm.vmalloc_stats();
    assert_eq!(mapped, 4);
    assert_eq!(free_cnt, 1);

    let s3 = vm.alloc_kstack_guarded(&mut pt, &mut a.zone, 4).unwrap();
    assert_eq!(s3, s1, "recycled freed guarded VA span");

    vm.free_kstack_guarded(&mut pt, &mut a.zone, s3, 4);
    vm.free_kstack_guarded(&mut pt, &mut a.zone, s2, 4);
    let (mapped2, free_cnt2, used_va2) = vm.vmalloc_stats();
    assert_eq!((mapped2, free_cnt2, used_va2), (0, 0, 0), "tail coalescing shrinks bump pointer");
    assert_eq!(a.zone.nr_free(), free_after_pt - (pt.tables - tables0), "zero physical page leaks");
}

mod pgtable_tests {
    // SPDX-License-Identifier: Apache-2.0
    //! The page-table builder against a software walk, on the host.
    use crate::buddy::{Page, Zone};
    use crate::pgtable::*;
    use crate::PAGE_SIZE;

    struct Arena { _mem: Vec<u8>, _meta: Vec<Page>, zone: Zone }

    fn arena(n: usize) -> Arena {
        let mut mem = vec![0u8; (n + 1) * PAGE_SIZE];
        let base = (mem.as_mut_ptr() as usize + PAGE_SIZE - 1) & !(PAGE_SIZE - 1);
        let mut meta = vec![Page::default(); n];
        let zone = unsafe { Zone::new(0x40000, n, meta.as_mut_ptr(), base) };
        let mut a = Arena { _mem: mem, _meta: meta, zone };
        a.zone.free_range(0x40000, n);
        a
    }

    #[test]
    fn a_page_maps_and_translates_and_unmaps() {
        let mut a = arena(64);
        let mut pt = PageTables::new(&mut a.zone).unwrap();
        assert!(pt.map(&mut a.zone, 0xffff_0000_4020_0000, 0x4020_0000, PAGE_SIZE as u64, Attrs::normal(false)));
        assert_eq!(pt.tables, 4, "root plus one table per lower level");
        assert_eq!(pt.translate(&a.zone, 0xffff_0000_4020_0000), Some(0x4020_0000));
        assert_eq!(pt.translate(&a.zone, 0xffff_0000_4020_0123), Some(0x4020_0123), "offset within the page");
        assert_eq!(pt.translate(&a.zone, 0xffff_0000_4020_1000), None, "the next page is not mapped");
        assert_eq!(pt.translate(&a.zone, 0x4020_0000), Some(0x4020_0000));
        assert_eq!(pt.translate(&a.zone, 0), None);
        assert!(pt.unmap_page(&mut a.zone, 0xffff_0000_4020_0000));
        assert_eq!(pt.translate(&a.zone, 0xffff_0000_4020_0000), None);
    }

    #[test]
    fn aligned_ranges_use_blocks_and_translate_throughout() {
        let mut a = arena(64);
        let mut pt = PageTables::new(&mut a.zone).unwrap();
        assert!(pt.map(&mut a.zone, LINEAR_BASE + 0x4000_0000, 0x4000_0000, 2 << 30, Attrs::normal(false)));
        assert_eq!(pt.tables, 2, "root and one level-1 table");
        for off in [0u64, 0x1234, 0x3fff_ffff, 0x4000_0000, 0x7fff_ffff] {
            assert_eq!(pt.translate(&a.zone, LINEAR_BASE + 0x4000_0000 + off), Some(0x4000_0000 + off), "offset {off:#x}");
        }
        assert_eq!(pt.translate(&a.zone, LINEAR_BASE + 0xc000_0000), None);
        let before = pt.tables;
        assert!(pt.map(&mut a.zone, LINEAR_BASE + 0x1_0020_0000, 0x1_0020_0000, 4 << 20, Attrs::device()));
        assert_eq!(pt.tables, before + 1, "one level-2 table, no level-3");
        assert_eq!(pt.translate(&a.zone, LINEAR_BASE + 0x1_003f_ffff), Some(0x1_003f_ffff));
    }

    #[test]
    fn unaligned_tails_fall_back_to_pages() {
        let mut a = arena(64);
        let mut pt = PageTables::new(&mut a.zone).unwrap();
        assert!(pt.map(&mut a.zone, LINEAR_BASE + 0x4020_0000, 0x4020_0000, (2 << 20) + 3 * PAGE_SIZE as u64, Attrs::normal(true)));
        assert_eq!(pt.translate(&a.zone, LINEAR_BASE + 0x4040_2fff), Some(0x4040_2fff));
        assert_eq!(pt.translate(&a.zone, LINEAR_BASE + 0x4040_3000), None);
    }

    #[test]
    fn protect_updates_attrs_preserves_pa_and_enforces_wx() {
        let mut a = arena(128);
        let mut pt = PageTables::new(&mut a.zone).unwrap();
        let va_2m = LINEAR_BASE + 0x4020_0000;
        let pa_2m = 0x4020_0000u64;
        assert!(pt.map_huge_2m(&mut a.zone, va_2m, pa_2m, Attrs::normal(false)));
        let ro_nx = Attrs::normal(true).ro();
        assert!(ro_nx.is_wx_safe());
        assert!(pt.protect(&mut a.zone, va_2m, PAGE_SIZE as u64 * 2, ro_nx));
        let (_lvl, d0) = pt.read_l2_or_l3_desc(&a.zone, va_2m).unwrap();
        let (_lvl1, d1) = pt.read_l2_or_l3_desc(&a.zone, va_2m + PAGE_SIZE as u64).unwrap();
        assert_eq!(d0 & ADDR_MASK, pa_2m);
        assert_eq!(d1 & ADDR_MASK, pa_2m + PAGE_SIZE as u64);
        assert!(Attrs::from_desc(d0).is_wx_safe());
        assert!(Attrs::from_desc(d1).is_wx_safe());
        assert_eq!(pt.translate(&a.zone, va_2m + 0x123), Some(pa_2m + 0x123));
        assert_eq!(pt.translate(&a.zone, va_2m + PAGE_SIZE as u64 * 2), Some(pa_2m + PAGE_SIZE as u64 * 2));
    }

    #[test]
    fn vmalloc_gives_virtually_contiguous_pages_with_guards_and_frees_them() {
        let mut a = arena(256);
        let free0 = a.zone.nr_free();
        let mut pt = PageTables::new(&mut a.zone).unwrap();
        let mut vm = Vmalloc::new(LINEAR_BASE + (1 << 40), LINEAR_BASE + (2 << 40));
        let va = vm.alloc(&mut pt, &mut a.zone, 5 * PAGE_SIZE).unwrap();
        assert_eq!(va, LINEAR_BASE + (1 << 40));
        let pas: Vec<u64> = (0..5).map(|i| pt.translate(&a.zone, va + i * PAGE_SIZE as u64).unwrap()).collect();
        assert!(pas.windows(2).all(|w| w[0] != w[1]), "distinct frames");
        assert_eq!(pt.translate(&a.zone, va + 5 * PAGE_SIZE as u64), None, "guard page");
        let va2 = vm.alloc(&mut pt, &mut a.zone, 1).unwrap();
        assert_eq!(va2, va + 6 * PAGE_SIZE as u64, "after the guard");
        vm.free(&mut pt, &mut a.zone, va, 5 * PAGE_SIZE);
        vm.free(&mut pt, &mut a.zone, va2, 1);
        assert_eq!(vm.pages_mapped, 0);
        assert_eq!(pt.translate(&a.zone, va), None);
        assert_eq!(a.zone.nr_free(), free0 - pt.tables);
    }

    #[test]
    fn arm84_pgtable_16k_granule_dbm_cont_gp() {
        assert_eq!(granule_level_shift_16k(0), 36);
        assert_eq!(granule_level_shift_16k(1), 25);
        assert_eq!(granule_level_shift_16k(2), 14);
        let va = (123u64 << 36) | (456u64 << 25) | (789u64 << 14) | 0x3fff;
        assert_eq!(granule_index_16k(va, 0), 123);
        assert_eq!(granule_index_16k(va, 1), 456);
        assert_eq!(granule_index_16k(va, 2), 789);
        assert!(pte_hw_dirty(VALID | DBM));
        assert!(!pte_hw_dirty(VALID | DBM | AP_RO));
        assert!(!pte_hw_dirty(DBM));
        assert!(is_cont_64k_aligned(0x10_0000, 0x4001_0000));
        assert!(!is_cont_64k_aligned(0x10_1000, 0x4001_0000));
        assert_eq!(Attrs::normal(false).ro().gp().0 & GP, GP);
    }
}
