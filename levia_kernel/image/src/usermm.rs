// SPDX-License-Identifier: Apache-2.0
//! A process's memory: its page tables (TTBR0 with hardware ASIDs), its merged VMAs,
//! unified `AddressSpace` page cache, true CoW `fork()`, shared zero page, THP 2 MiB
//! mappings & splits, KSM deduplication, active/inactive LRU reclaim with compressed zram
//! swapping, overcommit accounting, and badness-scored OOM killer.
extern crate alloc;
use crate::memory::{p2v, v2p};
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use mm::pgtable::{Attrs, PageTables};
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use uapi::PtRegs;
use vfs::vops;
use vfs::vops::PagedVec;
use vfs::{FileSystem, Ino};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_mm_sched::usermm::*;

verus! {

pub const LINUX_RLIMIT_AS: usize = 9;

pub const ADV_DONTFORK: u32 = 1 << 0;
pub const ADV_MERGEABLE: u32 = 1 << 1;
pub const ADV_HUGEPAGE: u32 = 1 << 2;
pub const ADV_NOHUGEPAGE: u32 = 1 << 3;
pub const ADV_SEQUENTIAL: u32 = 1 << 4;
pub const ADV_RANDOM: u32 = 1 << 5;
pub const ADV_COLD: u32 = 1 << 6;
pub const ADV_FORKED_ANON: u32 = 1 << 7;

const SIG_OOM_RETRY: u32 = u32::MAX;
const SIG_COLD_IO_RETRY: u32 = u32::MAX - 1;

pub struct ColdFileIoReq {
    file: Arc<FileRef>,
    foff: u64,
    ra_pages: usize,
    need_size_check: bool,
}

pub struct WillneedSpan {
    pub file: Arc<FileRef>,
    pub foff: u64,
    pub pages: usize,
}

fn user_attrs(prot: u32) -> (a: Attrs)
    ensures
        // PXN (bit 53) is ALWAYS set on user mappings (EL1 cannot execute user memory).
        (a.0 & (1u64 << 53u64)) != 0u64,
        // nG (bit 11) is ALWAYS set for hardware ASID isolation.
        (a.0 & (1u64 << 11u64)) != 0u64,
        // PROT_NONE clears AP[1] (bit 6), making the page inaccessible from EL0.
        ((prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) == 0u32) ==> ((a.0 & (1u64 << 6u64)) == 0u64),
        // Non-writable mappings ALWAYS set AP[2] (bit 7 = RO).
        ((prot & PROT_WRITE) == 0u32) ==> ((a.0 & (1u64 << 7u64)) != 0u64),
        // Non-executable mappings ALWAYS set UXN (bit 54).
        ((prot & PROT_EXEC) == 0u32) ==> ((a.0 & (1u64 << 54u64)) != 0u64),
{
    let has_el0 = (prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) != 0u32;
    let is_ro = (prot & PROT_WRITE) == 0u32;
    let is_nx = (prot & PROT_EXEC) == 0u32;
    let add_dbm = !is_ro && crate::mmu::hafdbs_level() >= 2u8;
    let set_gp = (prot & 0x10u32) != 0u32 && crate::numa_mm::hw_bti_supported();
    let base: u64 = (3u64 << 8u64) | (1u64 << 10u64) | (1u64 << 11u64) | (1u64 << 53u64);
    let a0: u64 = if has_el0 { base | (1u64 << 6u64) } else { base };
    let a1: u64 = if is_ro { a0 | (1u64 << 7u64) } else if add_dbm { a0 | mm::pgtable::DBM } else { a0 };
    let a2: u64 = if is_nx { a1 | (1u64 << 54u64) } else { a1 };
    let a: u64 = if set_gp { a2 | (1u64 << 50u64) } else { a2 };
    proof {
        assert(
            (a & (1u64 << 53u64)) != 0u64
            && (a & (1u64 << 11u64)) != 0u64
            && (!has_el0 ==> (a & (1u64 << 6u64)) == 0u64)
            && (is_ro ==> (a & (1u64 << 7u64)) != 0u64)
            && (is_nx ==> (a & (1u64 << 54u64)) != 0u64)
        ) by (bit_vector)
            requires
                base == ((3u64 << 8u64) | (1u64 << 10u64) | (1u64 << 11u64) | (1u64 << 53u64)),
                a0 == (if has_el0 { base | (1u64 << 6u64) } else { base }),
                a1 == (if is_ro { a0 | (1u64 << 7u64) } else if add_dbm { a0 | (1u64 << 51u64) } else { a0 }),
                a2 == (if is_nx { a1 | (1u64 << 54u64) } else { a1 }),
                a == (if set_gp { a2 | (1u64 << 50u64) } else { a2 });
    }
    Attrs(a)
}

fn pt_unmap_batch_lockless(pt: &mut PageTables, vas: &PagedVec<u64>) {
    let mut bi: usize = 0;
    while bi < usize::MAX
        decreases usize::MAX - bi,
    {
        let Some(b) = vas.block(bi) else { return };
        pt_unmap_slice_lockless(pt, b.as_slice());
        bi += 1;
    }
}

fn pt_unmap_slice_lockless(pt: &mut PageTables, vas: &[u64]) {
    let (zb, znp, zva) = crate::memory::zone_geom();
    if znp == 0 {
        return;
    }
    let mut cached_2m: u64 = u64::MAX;
    let mut cached_l3: Option<usize> = None;
    let mut pi: usize = 0;
    while pi < vas.len()
        invariant
            0 <= pi <= vas@.len(),
        decreases vas@.len() - pi,
    {
        let va = vas[pi];
        let b2m = va & !(HUGE_PAGE_SIZE - 1);
        if b2m != cached_2m {
            cached_2m = b2m;
            cached_l3 = pt.find_l3_table_geom(zb, znp, zva, va);
        }
        if let Some(l3) = cached_l3 {
            pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
        }
        pi += 1;
    }
}

fn pt_unmap_contig_lockless(pt: &mut PageTables, start: u64, n_pages: usize) {
    let (zb, znp, zva) = crate::memory::zone_geom();
    if znp == 0 || n_pages == 0 {
        return;
    }
    let mut cached_2m: u64 = u64::MAX;
    let mut cached_l3: Option<usize> = None;
    let mut pi: usize = 0;
    while pi < n_pages
        invariant
            0 <= pi <= n_pages,
        decreases n_pages - pi,
    {
        let va = start.saturating_add((pi as u64).saturating_mul(PAGE));
        let b2m = va & !(HUGE_PAGE_SIZE - 1);
        if b2m != cached_2m {
            cached_2m = b2m;
            cached_l3 = pt.find_l3_table_geom(zb, znp, zva, va);
        }
        if let Some(l3) = cached_l3 {
            pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
        }
        pi += 1;
    }
}

fn pt_map_adj_batch_from(
    pt: &mut PageTables,
    z: &mut mm::buddy::Zone,
    adj: &Vec<(u64, Shared<Frame>)>,
    start: usize,
    attrs: Attrs,
) -> (res: usize)
    requires
        old(z).spec_wf(),
        start <= adj@.len(),
    ensures
        final(z).spec_wf(),
        res <= adj@.len(),
{
    let mut cached_2m: u64 = u64::MAX;
    let mut cached_l3: Option<usize> = None;
    let mut mapped_n: usize = start;
    while mapped_n < adj.len()
        invariant
            z.spec_wf(),
            start <= mapped_n <= adj@.len(),
        decreases adj@.len() - mapped_n,
    {
        let va = adj[mapped_n].0;
        let pa = adj[mapped_n].1.pa();
        let b2m = va & !(HUGE_PAGE_SIZE - 1);
        if b2m != cached_2m {
            cached_2m = b2m;
            cached_l3 = pt.ensure_l3_table(z, va);
        }
        if let Some(l3) = cached_l3 {
            if !pt.write_l3_leaf_if_empty(z, l3, va, pa, attrs) {
                break;
            }
        } else if pt.read_l2_or_l3_desc(z, va).is_some() || !pt.map(z, va, pa, PAGE, attrs) {
            break;
        }
        mapped_n += 1;
    }
    mapped_n
}

fn pt_map_adj_batch_fast(pt: &mut PageTables, adj: &Vec<(u64, Shared<Frame>)>, attrs: Attrs) -> (res: usize)
    ensures
        res <= adj@.len(),
{
    let (zb, znp, zva) = crate::memory::zone_geom();
    let mut mapped_n: usize = 0;
    let mut stopped_nonempty = false;
    if znp > 0 {
        let mut cached_2m: u64 = u64::MAX;
        let mut cached_l3: Option<usize> = None;
        while mapped_n < adj.len()
            invariant
                0 <= mapped_n <= adj@.len(),
            decreases adj@.len() - mapped_n,
        {
            let va = adj[mapped_n].0;
            let pa = adj[mapped_n].1.pa();
            let b2m = va & !(HUGE_PAGE_SIZE - 1);
            if b2m != cached_2m {
                cached_2m = b2m;
                cached_l3 = pt.find_l3_table_geom(zb, znp, zva, va);
            }
            if let Some(l3) = cached_l3 {
                if pt.write_l3_leaf_if_empty_geom(zb, znp, zva, l3, va, pa, attrs) {
                    mapped_n += 1;
                } else {
                    stopped_nonempty = true;
                    break;
                }
            } else {
                break;
            }
        }
    }
    if mapped_n < adj.len() && !stopped_nonempty {
        crate::memory::with_zone!(|z| pt_map_adj_batch_from(pt, z, adj, mapped_n, attrs))
    } else {
        mapped_n
    }
}

fn pt_map_adj_opt_slice_from(
    pt: &mut PageTables,
    z: &mut mm::buddy::Zone,
    base_va: u64,
    adj: &[Option<Shared<Frame>>],
    start: usize,
    count: usize,
    attrs: Attrs,
) -> (res: usize)
    requires
        old(z).spec_wf(),
        start <= count <= adj@.len(),
    ensures
        final(z).spec_wf(),
        res <= count,
{
    let mut cached_2m: u64 = u64::MAX;
    let mut cached_l3: Option<usize> = None;
    let mut mapped_n: usize = start;
    while mapped_n < count
        invariant
            z.spec_wf(),
            start <= mapped_n <= count <= adj@.len(),
        decreases count - mapped_n,
    {
        let Some(ref fr) = adj[mapped_n] else { break };
        let va = base_va.saturating_add((mapped_n as u64).saturating_mul(PAGE));
        let pa = fr.pa();
        let b2m = va & !(HUGE_PAGE_SIZE - 1);
        if b2m != cached_2m {
            cached_2m = b2m;
            cached_l3 = pt.ensure_l3_table(z, va);
        }
        if let Some(l3) = cached_l3 {
            if !pt.write_l3_leaf_if_empty(z, l3, va, pa, attrs) {
                break;
            }
        } else if pt.read_l2_or_l3_desc(z, va).is_some() || !pt.map(z, va, pa, PAGE, attrs) {
            break;
        }
        mapped_n += 1;
    }
    mapped_n
}

fn pt_map_adj_opt_slice_fast(
    pt: &mut PageTables,
    base_va: u64,
    adj: &[Option<Shared<Frame>>],
    count: usize,
    attrs: Attrs,
    last_l3_2m: &mut u64,
    last_l3_pfn: &mut usize,
) -> (res: usize)
    requires
        count <= adj@.len(),
    ensures
        res <= count,
{
    let (zb, znp, zva) = crate::memory::zone_geom();
    let mut mapped_n: usize = 0;
    let mut stopped_nonempty = false;
    if znp > 0 {
        let mut cached_2m: u64 = *last_l3_2m;
        let mut cached_l3: Option<usize> = if cached_2m != u64::MAX && *last_l3_pfn != 0 {
            Some(*last_l3_pfn)
        } else {
            None
        };
        while mapped_n < count
            invariant
                0 <= mapped_n <= count <= adj@.len(),
            decreases count - mapped_n,
        {
            let Some(ref fr) = adj[mapped_n] else { break };
            let va = base_va.saturating_add((mapped_n as u64).saturating_mul(PAGE));
            let pa = fr.pa();
            let b2m = va & !(HUGE_PAGE_SIZE - 1);
            if b2m != cached_2m || cached_l3.is_none() {
                cached_2m = b2m;
                cached_l3 = pt.find_l3_table_geom(zb, znp, zva, va);
            }
            if let Some(l3) = cached_l3 {
                if pt.write_l3_leaf_if_empty_geom(zb, znp, zva, l3, va, pa, attrs) {
                    mapped_n += 1;
                } else {
                    stopped_nonempty = true;
                    break;
                }
            } else {
                break;
            }
        }
        if let Some(l3) = cached_l3 {
            *last_l3_2m = cached_2m;
            *last_l3_pfn = l3;
        }
    }
    if mapped_n < count && !stopped_nonempty {
        crate::memory::with_zone!(|z| pt_map_adj_opt_slice_from(pt, z, base_va, adj, mapped_n, count, attrs))
    } else {
        mapped_n
    }
}

fn pt_map_pfn_slice_from(
    pt: &mut PageTables,
    z: &mut mm::buddy::Zone,
    base_va: u64,
    pfns: &[usize],
    start: usize,
    count: usize,
    attrs: Attrs,
) -> (res: usize)
    requires
        old(z).spec_wf(),
        start <= count <= pfns@.len(),
    ensures
        final(z).spec_wf(),
        res <= count,
{
    let mut cached_2m: u64 = u64::MAX;
    let mut cached_l3: Option<usize> = None;
    let mut mapped_n: usize = start;
    while mapped_n < count
        invariant
            z.spec_wf(),
            start <= mapped_n <= count <= pfns@.len(),
        decreases count - mapped_n,
    {
        let va = base_va.saturating_add((mapped_n as u64).saturating_mul(PAGE));
        let pa = (pfns[mapped_n] as u64).saturating_mul(PAGE);
        let b2m = va & !(HUGE_PAGE_SIZE - 1);
        if b2m != cached_2m {
            cached_2m = b2m;
            cached_l3 = pt.ensure_l3_table(z, va);
        }
        if let Some(l3) = cached_l3 {
            if !pt.write_l3_leaf_if_empty(z, l3, va, pa, attrs) {
                break;
            }
        } else if pt.read_l2_or_l3_desc(z, va).is_some() || !pt.map(z, va, pa, PAGE, attrs) {
            break;
        }
        mapped_n += 1;
    }
    mapped_n
}

fn pt_map_pfn_slice_fast(
    pt: &mut PageTables,
    base_va: u64,
    pfns: &[usize],
    count: usize,
    attrs: Attrs,
    last_l3_2m: &mut u64,
    last_l3_pfn: &mut usize,
) -> (res: usize)
    requires
        count <= pfns@.len(),
    ensures
        res <= count,
{
    let (zb, znp, zva) = crate::memory::zone_geom();
    let mut mapped_n: usize = 0;
    let mut stopped_nonempty = false;
    if znp > 0 {
        let mut cached_2m: u64 = *last_l3_2m;
        let mut cached_l3: Option<usize> = if cached_2m != u64::MAX && *last_l3_pfn != 0 {
            Some(*last_l3_pfn)
        } else {
            None
        };
        while mapped_n < count
            invariant
                0 <= mapped_n <= count <= pfns@.len(),
            decreases count - mapped_n,
        {
            let va = base_va.saturating_add((mapped_n as u64).saturating_mul(PAGE));
            let pa = (pfns[mapped_n] as u64).saturating_mul(PAGE);
            let b2m = va & !(HUGE_PAGE_SIZE - 1);
            if b2m != cached_2m || cached_l3.is_none() {
                cached_2m = b2m;
                cached_l3 = pt.find_l3_table_geom(zb, znp, zva, va);
            }
            if let Some(l3) = cached_l3 {
                if pt.write_l3_leaf_if_empty_geom(zb, znp, zva, l3, va, pa, attrs) {
                    mapped_n += 1;
                } else {
                    stopped_nonempty = true;
                    break;
                }
            } else {
                break;
            }
        }
        if let Some(l3) = cached_l3 {
            *last_l3_2m = cached_2m;
            *last_l3_pfn = l3;
        }
    }
    if mapped_n < count && !stopped_nonempty {
        crate::memory::with_zone!(|z| pt_map_pfn_slice_from(pt, z, base_va, pfns, mapped_n, count, attrs))
    } else {
        mapped_n
    }
}

fn cow_ro_prot(prot: u32) -> (res: u32)
    ensures
        res & PROT_WRITE == 0,
        prot & (PROT_READ | PROT_WRITE | PROT_EXEC) != 0 ==> res & PROT_READ == PROT_READ,
{
    proof {
        assert((prot & !2u32) & 2u32 == 0 && ((prot & !2u32) | 1u32) & 2u32 == 0 && ((prot & !2u32) | 1u32) & 1u32 == 1u32) by (bit_vector);
    }
    if (prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) != 0u32 {
        (prot & !PROT_WRITE) | PROT_READ
    } else {
        prot & !PROT_WRITE
    }
}

fn make_vma_span(
    start: u64,
    end: u64,
    prot: u32,
    locked: bool,
    sealed: bool,
    hugetlb: bool,
    grows_down: bool,
) -> (s: VmaSpan)
    ensures
        s.start == start,
        s.end == end,
        s.prot == prot,
        s.locked == locked,
        s.sealed == sealed,
        s.hugetlb == hugetlb,
        s.grows_down == grows_down,
{
    VmaSpan { start, end, prot, locked, sealed, hugetlb, grows_down }
}

pub const fn pc_key_parts(fs_ptr: usize, ino: Ino, off: u64) -> (res: (usize, Ino, u64)) {
    (fs_ptr, ino, off & !0xfffu64)
}

#[allow(dead_code)]
pub const fn should_dirty_throttle(dirty_pages: usize, total_ram_pages: usize) -> (ok: bool) {
    if total_ram_pages == 0 {
        return false;
    }
    dirty_pages > (total_ram_pages / 100usize) * 40usize + ((total_ram_pages % 100usize) * 40usize) / 100usize
}

pub fn parse_u64_ascii(raw: &[u8]) -> (res: Option<u64>) {
    let mut s: usize = 0;
    let mut e: usize = raw.len();
    while s < e && (raw[s] == b' ' || raw[s] == b'\t' || raw[s] == b'\n' || raw[s] == b'\r')
        invariant 0 <= s <= e <= raw.len()
        decreases e - s,
    {
        s += 1;
    }
    while e > s && (raw[e - 1] == b' ' || raw[e - 1] == b'\t' || raw[e - 1] == b'\n' || raw[e - 1] == b'\r')
        invariant 0 <= s <= e <= raw.len()
        decreases e - s,
    {
        e -= 1;
    }
    if s >= e {
        return None;
    }
    let mut val: u64 = 0;
    let mut i = s;
    while i < e
        invariant s <= i <= e <= raw.len()
        decreases e - i,
    {
        let ch = raw[i];
        if ch < b'0' || ch > b'9' {
            return None;
        }
        let d = (ch - b'0') as u64;
        if val > (u64::MAX - d) / 10u64 {
            return None;
        }
        val = val * 10u64 + d;
        i += 1;
    }
    Some(val)
}

#[derive(Clone, Copy)]
pub struct OvercommitSysctl {
    pub mode: u32,
    pub ratio: u64,
    pub kbytes: u64,
}

impl OvercommitSysctl {
    pub const fn new() -> (s: Self) {
        OvercommitSysctl { mode: 0, ratio: 50, kbytes: 0 }
    }

    pub const fn get(&self, which: u32) -> (v: u64) {
        match which {
            0 => self.mode as u64,
            1 => self.ratio,
            _ => self.kbytes,
        }
    }

    pub fn set(&mut self, which: u32, val: u64) -> (ok: bool) {
        if which == 0 {
            if val > 2 {
                return false;
            }
            self.mode = val as u32;
            true
        } else if which == 1 {
            if val > 1000 {
                return false;
            }
            self.ratio = val;
            true
        } else if which == 2 {
            self.kbytes = val;
            true
        } else {
            false
        }
    }
}

#[derive(Clone, Copy)]
pub struct ThpSysctl {
    pub enabled: u32,
    pub defrag: u32,
    pub pmd_size: u64,
    pub anon_alloc: u64,
    pub anon_fallback: u64,
    pub anon_split: u64,
    pub anon_collapse: u64,
}

impl ThpSysctl {
    pub const fn new() -> (s: Self) {
        ThpSysctl {
            enabled: THP_MADVISE,
            defrag: 3,
            pmd_size: 2_097_152,
            anon_alloc: 0,
            anon_fallback: 0,
            anon_split: 0,
            anon_collapse: 0,
        }
    }
}

#[derive(Clone, Copy)]
pub struct KsmSysctl {
    pub run: u32,
    pub pages_to_scan: u32,
    pub sleep_millisecs: u32,
    pub pages_shared: u64,
    pub pages_sharing: u64,
    pub pages_unshared: u64,
    pub full_scans: u64,
    pub pages_volatile: u64,
    pub pages_skipped: u64,
    pub smart_scan: u32,
    pub max_page_sharing: u32,
    pub merge_across_nodes: u32,
}

impl KsmSysctl {
    pub const fn new() -> (s: Self) {
        KsmSysctl {
            run: 0,
            pages_to_scan: 100,
            sleep_millisecs: 20,
            pages_shared: 0,
            pages_sharing: 0,
            pages_unshared: 0,
            full_scans: 0,
            pages_volatile: 0,
            pages_skipped: 0,
            smart_scan: 1,
            max_page_sharing: 256,
            merge_across_nodes: 1,
        }
    }
}

#[derive(Clone, Copy)]
pub struct MeminfoStats {
    pub total_kb: u64,
    pub free_kb: u64,
    pub available_kb: u64,
    pub cached_kb: u64,
    pub dirty_kb: u64,
    pub anon_pages_kb: u64,
    pub mapped_kb: u64,
    pub shmem_kb: u64,
    pub slab_kb: u64,
    pub buffers_kb: u64,
    pub page_tables_kb: u64,
    pub commit_limit_kb: u64,
    pub committed_as_kb: u64,
    pub swap_total_kb: u64,
    pub swap_free_kb: u64,
    pub anon_hugepages_kb: u64,
    pub active_file_kb: u64,
    pub inactive_file_kb: u64,
}

impl MeminfoStats {
    pub const fn zeroed() -> (s: Self)
        ensures
            s.total_kb == 0 && s.free_kb == 0 && s.cached_kb == 0,
    {
        MeminfoStats {
            total_kb: 0, free_kb: 0, available_kb: 0, cached_kb: 0, dirty_kb: 0,
            anon_pages_kb: 0, mapped_kb: 0, shmem_kb: 0, slab_kb: 0, buffers_kb: 0, page_tables_kb: 0,
            commit_limit_kb: 0, committed_as_kb: 0, swap_total_kb: 0, swap_free_kb: 0, anon_hugepages_kb: 0,
            active_file_kb: 0, inactive_file_kb: 0,
        }
    }
}

#[derive(Clone, Copy)]
pub struct SmapsVmaStats {
    pub size_kb: u64,
    pub rss_kb: u64,
    pub pss_kb: u64,
    pub shared_clean_kb: u64,
    pub shared_dirty_kb: u64,
    pub private_clean_kb: u64,
    pub private_dirty_kb: u64,
    pub referenced_kb: u64,
    pub anonymous_kb: u64,
    pub anon_hugepages_kb: u64,
    pub swap_kb: u64,
}

impl SmapsVmaStats {
    pub const fn zeroed() -> (s: Self) {
        SmapsVmaStats {
            size_kb: 0, rss_kb: 0, pss_kb: 0, shared_clean_kb: 0, shared_dirty_kb: 0,
            private_clean_kb: 0, private_dirty_kb: 0, referenced_kb: 0, anonymous_kb: 0,
            anon_hugepages_kb: 0, swap_kb: 0,
        }
    }
}

/// 2 MiB physically contiguous Transparent Huge Page (order-9 buddy block).
pub struct ThpBlock {
    pub base_pfn: usize,
}

impl ThpBlock {
    fn cleanup(&mut self) {
        crate::memory::free_pages(p2v((self.base_pfn as u64).wrapping_mul(PAGE)), 9);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for ThpBlock {
    fn drop(&mut self) {
        self.cleanup();
    }
}

/// A file behind a mapping, kept alive (even unlinked) while mapped.
pub struct FileRef {
    pub fs: vfs::FsHandle,
    pub ino: Ino,
    pub dev: usize,
    pub path: alloc::string::String,
    /// The file was open for writing (FMODE_WRITE).
    pub fwrite: bool,
}

impl FileRef {
    pub fn new(fs: vfs::FsHandle, ino: Ino, dev: usize, path: alloc::string::String, fwrite: bool) -> Arc<FileRef> {
        fs.open_ref(ino);
        file_vma_track_inc(fs.sb_id(), ino);
        Arc::new(FileRef { fs, ino, dev, path, fwrite })
    }

    fn drop_inner(&mut self) {
        file_vma_track_dec(self.fs.sb_id(), self.ino);
        self.fs.release(self.ino);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for FileRef {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

/// Where a shared file page's contents go back to when the last mapping of
/// it goes: the file, from `off`, never past its size at that moment.
pub struct Backing {
    pub file: Arc<FileRef>,
    pub off: u64,
}

/// One physical frame; freed when the last reference goes. A page of a
/// shared file mapping carries its backing and is written back first.
/// Field `.2` holds an immutable `RamFs` backing `Arc<Vec<u8>>` for zero-copy
/// `tmpfs` read/CoW mappings (avoiding buddy allocation and memcpy); `.3` marks
/// page-cache file frames for O(1) `/proc/meminfo` accounting; `.4` mirrors
/// Linux `PG_arch_1` (I-cache clean bit) so warm `.so` exec faults skip redundant
/// `dc cvau` + `ic ivau` cache maintenance; `.5` tracks `PageChunk` slot mapcount
/// for exact unique-page `Mapped` / `AnonPages` `/proc/meminfo` accounting.
pub struct Frame(pub usize, pub Option<Backing>, pub(crate) Option<Arc<Vec<u8>>>, pub(crate) bool, pub(crate) AtomicBoolCell, pub(crate) AtomicU32Cell);

exec static ZERO_PAGE_BUF: [u8; PAGE as usize] = [0u8; PAGE as usize];
exec static NR_FILE_MAPPED: AtomicU64Cell = AtomicU64Cell::new(0);
exec static NR_ANON_MAPPED: AtomicU64Cell = AtomicU64Cell::new(0);
exec static RECLAIM_IN_PROGRESS: AtomicBoolCell = AtomicBoolCell::new(false);
exec static RECLAIM_MM_START: AtomicU64Cell = AtomicU64Cell::new(0);
exec static RECLAIM_BACKOFF_UNTIL_NS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static DEAD_MM_CLASS: LockClass = LockClass::new("dead_mm");
exec static DEAD_MM: SpinLock<Option<MmRef>> = SpinLock::new(&DEAD_MM_CLASS, None);

#[repr(C, align(128))]
pub struct VmEventCounters {
    pub pgfault: AtomicU64Cell,
    pub pgmajfault: AtomicU64Cell,
    pub pgalloc: AtomicU64Cell,
    pub pgfree: AtomicU64Cell,
    pub pgscan: AtomicU64Cell,
    pub pgsteal: AtomicU64Cell,
    pub refault_anon: AtomicU64Cell,
    pub refault_file: AtomicU64Cell,
}

pub exec static VM_EVENTS: VmEventCounters = VmEventCounters {
    pgfault: AtomicU64Cell::new(0),
    pgmajfault: AtomicU64Cell::new(0),
    pgalloc: AtomicU64Cell::new(0),
    pgfree: AtomicU64Cell::new(0),
    pgscan: AtomicU64Cell::new(0),
    pgsteal: AtomicU64Cell::new(0),
    refault_anon: AtomicU64Cell::new(0),
    refault_file: AtomicU64Cell::new(0),
};

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn zone_watermarks() -> (usize, usize, usize) {
    let total_p = crate::memory::total_kb() / 4;
    let min_raw = total_p / 32;
    let min_rsv = if min_raw < 4096 { min_raw } else { 4096 };
    let wstep_raw = total_p / 32;
    let wstep = if wstep_raw < 16384 { wstep_raw } else { 16384 };
    let low_wmark = min_rsv.saturating_add(wstep);
    let high_wmark = low_wmark.saturating_add(wstep);
    (min_rsv, low_wmark, high_wmark)
}

impl Frame {
    pub fn new_uninit() -> Option<Frame> {
        let (min_rsv, low_wmark, high_wmark) = zone_watermarks();
        let cur_free = crate::memory::ZONE_FREE_PAGES.load_relaxed();
        if min_rsv > 0 && cur_free <= low_wmark {
            if !crate::sysreg::irqs_disabled() && !sync::hooks::in_atomic() {
                if cur_free > min_rsv {
                    if !RECLAIM_IN_PROGRESS.load_relaxed()
                        && crate::time::now_ns() >= RECLAIM_BACKOFF_UNTIL_NS.load_relaxed()
                    {
                        let need0 = high_wmark.saturating_sub(cur_free);
                        let need = if need0 < 1024 { 1024 } else if need0 > RECLAIM_ALLOC_MAX { RECLAIM_ALLOC_MAX } else { need0 };
                        let _ = crate::memory::invoke_reclaim_hook(need);
                    }
                } else {
                    crate::memory::drain_all_pcp();
                    let mut wait_steps: usize = 0;
                    let mut reclaim_tries: usize = 0;
                    let mut zero_streak: usize = 0;
                    while wait_steps < 2000
                        && reclaim_tries < 16
                        && crate::memory::ZONE_FREE_PAGES.load_relaxed() <= min_rsv
                        invariant
                            0usize <= wait_steps <= 2000usize,
                            0usize <= reclaim_tries <= 16usize,
                        decreases 2000usize - wait_steps,
                    {
                        wait_steps += 1;
                        if RECLAIM_IN_PROGRESS.load_relaxed() {
                            if crate::sched::locks_held() == 0 {
                                crate::time::sleep_ns(1_000_000);
                            } else {
                                break;
                            }
                            continue;
                        }
                        reclaim_tries += 1;
                        let req = RECLAIM_ALLOC_MAX;
                        let got = crate::memory::invoke_reclaim_hook(req);
                        if crate::memory::ZONE_FREE_PAGES.load_relaxed() > min_rsv {
                            break;
                        }
                        if got == 0 {
                            zero_streak = zero_streak.saturating_add(1);
                            if zero_streak >= 4 {
                                break;
                            }
                            if crate::sched::locks_held() == 0 {
                                crate::time::sleep_ns(1_000_000);
                            } else {
                                break;
                            }
                        } else {
                            zero_streak = 0;
                        }
                    }
                    if crate::memory::ZONE_FREE_PAGES.load_relaxed() <= min_rsv {
                        crate::memory::drain_all_pcp();
                    }
                }
            }
            if crate::memory::ZONE_FREE_PAGES.load_relaxed() <= min_rsv {
                return None;
            }
        }
        let va = match crate::memory::alloc_pages(0) {
            Some(v) => v,
            None => return None,
        };
        let _ = VM_EVENTS.pgalloc.fetch_add_relaxed(1);
        let pfn = (v2p(va) / PAGE) as usize;
        Some(Frame(pfn, None, None, false, AtomicBoolCell::new(false), AtomicU32Cell::new(0)))
    }

    pub fn new_uninit_file() -> Option<Frame> {
        let mut f = Self::new_uninit()?;
        f.3 = true;
        Some(f)
    }

    pub(crate) fn new_zeroed_file() -> Option<Frame> {
        let f = Self::new_uninit_file()?;
        f.zero_all();
        Some(f)
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn is_file_backed(&self) -> (res: bool)
        ensures
            res == (self.1.is_some() || self.2.is_some() || self.3),
    {
        self.1.is_some() || self.2.is_some() || self.3
    }

    pub fn try_from_ram_page(p: Arc<Vec<u8>>) -> core::result::Result<Frame, Arc<Vec<u8>>> {
        if p.len() != PAGE as usize {
            return Err(p);
        }
        #[cfg(not(verus_keep_ghost))]
        let va = p.as_slice().as_ptr() as usize as u64;
        #[cfg(verus_keep_ghost)]
        let va = crate::sched::slice_ptr_addr(p.as_slice());
        if (va & (PAGE - 1)) != 0 || va < crate::memory::LINEAR {
            return Err(p);
        }
        let pfn = (v2p(va) / PAGE) as usize;
        Ok(Frame(pfn, None, Some(p), true, AtomicBoolCell::new(false), AtomicU32Cell::new(0)))
    }

    pub fn new_zeroed() -> Option<Frame> {
        let f = Self::new_uninit()?;
        f.zero_all();
        Some(f)
    }

    pub fn va(&self) -> *mut u8 {
        mm::addr_to_ptr(p2v((self.0 as u64).wrapping_mul(PAGE)) as usize)
    }

    pub fn pa(&self) -> u64 {
        (self.0 as u64).wrapping_mul(PAGE)
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn sync_icache_if_needed(&self) {
        if !self.4.load_relaxed() {
            sync_icache(self.va() as u64, PAGE);
            self.4.store(true);
        }
    }

    pub fn zero_all(&self) {
        self.4.store_relaxed(false);
        crate::sched::zero_frame_page(self.va());
    }

    pub fn zero_tail(&self, off: usize) {
        if off < PAGE as usize {
            self.4.store_relaxed(false);
            let _ = frame_write_bytes_checked(self.va(), off, &ZERO_PAGE_BUF[..(PAGE as usize - off)]);
        }
    }

    pub fn copy_from(&self, src: &Frame) {
        self.4.store_relaxed(false);
        crate::sched::copy_frame_page(self.va(), src.va());
    }

    pub fn copy_from_pfn(&self, pfn: usize) {
        self.4.store_relaxed(false);
        crate::sched::copy_frame_page(
            self.va(),
            mm::addr_to_ptr(p2v((pfn as u64).saturating_mul(PAGE)) as usize) as *const u8,
        );
    }

    pub fn read_bytes(&self, off: usize, out: &mut [u8])
        ensures
            final(out)@.len() == old(out)@.len(),
    {
        if !frame_read_bytes_checked(self.va(), off, out) {
            crate::memory::fatal_halt("Frame read out of bounds");
        }
    }

    pub fn write_bytes(&self, off: usize, data: &[u8]) {
        self.4.store_relaxed(false);
        if !frame_write_bytes_checked(self.va(), off, data) {
            crate::memory::fatal_halt("Frame write out of bounds");
        }
    }

    pub fn load_u32_acquire(&self, off: usize) -> u32 {
        match frame_load_u32_acquire_checked(self.va(), off) {
            Some(v) => v,
            None => crate::memory::fatal_halt("Frame u32 read out of bounds"),
        }
    }

    pub fn store_u32_release(&self, off: usize, val: u32) {
        self.4.store_relaxed(false);
        if !frame_store_u32_release_checked(self.va(), off, val) {
            crate::memory::fatal_halt("Frame u32 write out of bounds");
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(never))]
    fn flush_backing_on_drop(&self, b: &Backing) {
        if let Ok(a) = b.file.fs.getattr(b.file.ino) {
            if b.off < a.size {
                let rem = a.size - b.off;
                let n = if rem < PAGE { rem as usize } else { PAGE as usize };
                let mut buf = [0u8; 4096];
                self.read_bytes(0, &mut buf[..n]);
                let _ = b.file.fs.write(b.file.ino, b.off, &buf[..n]);
            }
        }
    }

    fn drop_inner(&mut self) {
        if self.0 == 0 && self.1.is_none() && self.2.is_none() {
            return;
        }
        if let Some(ref b) = self.1 {
            self.flush_backing_on_drop(b);
        }
        if self.2.is_some() {
            self.2 = None;
            return;
        }
        let _ = VM_EVENTS.pgfree.fetch_add_relaxed(1);
        crate::memory::free_pages(p2v((self.0 as u64).wrapping_mul(PAGE)), 0);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Frame {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

pub struct AsidSlots {
    pub(crate) alloc: crate::mmu::AsidAllocator,
    pa_to_tok: BTreeMap<u64, u64>,
    asid_to_pa: BTreeMap<u16, u64>,
    cpu_pa: [u64; crate::percpu::MAX_CPUS],
    cpu_asid: [u16; crate::percpu::MAX_CPUS],
}

impl AsidSlots {
    pub closed spec fn spec_wf(&self) -> bool {
        self.alloc.spec_wf()
    }
}

pub(crate) struct AsidInv;
impl sync::spin::LockInv<AsidSlots> for AsidInv {
    open spec fn inv(v: &AsidSlots) -> bool {
        v.spec_wf()
    }
}

exec static ASID_CLASS: LockClass = LockClass::new("asid_slots");
exec static ASID_STATE: SpinLock<AsidSlots, AsidInv> = SpinLock::new_inv(&ASID_CLASS, AsidSlots {
    alloc: crate::mmu::AsidAllocator::new(),
    pa_to_tok: BTreeMap::new(),
    asid_to_pa: BTreeMap::new(),
    cpu_pa: [0u64; crate::percpu::MAX_CPUS],
    cpu_asid: [0u16; crate::percpu::MAX_CPUS],
});

exec static ASID_GEN_FAST: AtomicU64Cell = AtomicU64Cell::new(1);
exec static CPU_ACTIVE_PA: [AtomicU64Cell; crate::percpu::MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
pub fn cpu_active_pa(cpu: usize) -> u64 {
    if cpu < crate::percpu::MAX_CPUS {
        CPU_ACTIVE_PA[cpu].load()
    } else {
        0
    }
}
exec static CPU_ACTIVE_GEN: [AtomicU64Cell; crate::percpu::MAX_CPUS] = [
    AtomicU64Cell::new(u64::MAX), AtomicU64Cell::new(u64::MAX), AtomicU64Cell::new(u64::MAX), AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX), AtomicU64Cell::new(u64::MAX), AtomicU64Cell::new(u64::MAX), AtomicU64Cell::new(u64::MAX),
];

pub fn configure_asid_width() {
    if !crate::mmu::has_asid16() {
        let mut st = ASID_STATE.lock_irqsave_inv();
        st.borrow_mut().alloc = crate::mmu::AsidAllocator::new_with_max(crate::mmu::ASID_MAX_8);
        st.borrow_mut().pa_to_tok.clear();
        st.borrow_mut().asid_to_pa.clear();
        ASID_GEN_FAST.store(1);
        let mut c: usize = 0;
        while c < crate::percpu::MAX_CPUS
            invariant
                0 <= c <= crate::percpu::MAX_CPUS,
            decreases crate::percpu::MAX_CPUS - c,
        {
            CPU_ACTIVE_PA[c].store_relaxed(0);
            CPU_ACTIVE_GEN[c].store_relaxed(u64::MAX);
            c += 1;
        }
        st.unlock();
    }
}

fn asid_rollover_rebuild_locked(st: &mut AsidSlots, tok: u64)
    ensures
        final(st).alloc == old(st).alloc,
{
    let new_gen = crate::mmu::gen_of(tok);
    ASID_GEN_FAST.store(new_gen);
    st.pa_to_tok.clear();
    st.asid_to_pa.clear();
    let mut c: usize = 0;
    while c < crate::percpu::MAX_CPUS
        invariant
            0 <= c <= crate::percpu::MAX_CPUS,
            st.alloc == old(st).alloc,
        decreases crate::percpu::MAX_CPUS - c,
    {
        let cpa = st.cpu_pa[c];
        let ca = st.cpu_asid[c];
        if cpa != 0 && ca != 0 {
            let ctok = (new_gen << 16) | (ca as u64);
            st.pa_to_tok.insert(cpa, ctok);
            st.asid_to_pa.insert(ca, cpa);
        }
        c += 1;
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn asid_alloc_locked(st: &mut AsidSlots, pa: u64) -> (res: (u64, bool))
    requires
        old(st).alloc.spec_wf(),
    ensures
        final(st).alloc.spec_wf(),
{
    let (mut tok, mut rolled) = st.alloc.alloc();
    if rolled {
        asid_rollover_rebuild_locked(st, tok);
    }
    while st.asid_to_pa.contains_key(&crate::mmu::asid_of(tok))
        invariant
            st.alloc.spec_wf(),
    {
        let (t2, r2) = st.alloc.alloc();
        tok = t2;
        if r2 {
            rolled = true;
            asid_rollover_rebuild_locked(st, tok);
        }
    }
    let a = crate::mmu::asid_of(tok);
    st.pa_to_tok.insert(pa, tok);
    st.asid_to_pa.insert(a, pa);
    (tok, rolled)
}

exec static SYSCTL_VM_CLASS: LockClass = LockClass::new("sysctl_vm");
exec static OVERCOMMIT_SYSCTL: SpinLock<OvercommitSysctl> = SpinLock::new(&SYSCTL_VM_CLASS, OvercommitSysctl::new());
exec static OVERCOMMIT_MODE_FAST: AtomicU32Cell = AtomicU32Cell::new(0);
exec static OVERCOMMIT_RATIO_FAST: AtomicU64Cell = AtomicU64Cell::new(50);
exec static OVERCOMMIT_KBYTES_FAST: AtomicU64Cell = AtomicU64Cell::new(0);
exec static THP_SYSCTL: SpinLock<ThpSysctl> = SpinLock::new(&SYSCTL_VM_CLASS, ThpSysctl::new());
exec static THP_ENABLED_FAST: AtomicU32Cell = AtomicU32Cell::new(THP_MADVISE);
exec static KSM_SYSCTL: SpinLock<KsmSysctl> = SpinLock::new(&SYSCTL_VM_CLASS, KsmSysctl::new());
exec static KSM_WQ_CLASS: LockClass = LockClass::new("ksm_wq");
exec static KSM_WQ: crate::sched::WaitQueue = crate::sched::WaitQueue::with_class(&KSM_WQ_CLASS);
exec static KSM_SCAN_CLASS: LockClass = LockClass::new("ksm_scan");
exec static KSM_SCAN_LOCK: Mutex<()> = Mutex::new(&KSM_SCAN_CLASS, ());
exec static KSM_STARTED: AtomicBoolCell = AtomicBoolCell::new(false);

exec static MM_REG_CLASS: LockClass = LockClass::new("mm_registry");
exec static MM_REGISTRY: SpinLock<BTreeMap<u64, WeakShared<Mutex<Mm>>>> = SpinLock::new(&MM_REG_CLASS, BTreeMap::new());
exec static NEXT_MM_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static TOTAL_COMMITTED_PAGES: AtomicU64Cell = AtomicU64Cell::new(0);

exec static SWAP_REF_CLASS: LockClass = LockClass::new("swap_refs");
exec static SWAP_REFS: SpinLock<BTreeMap<u64, usize>> = SpinLock::new(&SWAP_REF_CLASS, BTreeMap::new());

exec static HOOKS_INIT: AtomicBoolCell = AtomicBoolCell::new(false);

pub exec static MAX_MAP_COUNT: AtomicU32Cell = AtomicU32Cell::new(65530);

pub(crate) struct HugePoolInv;
impl sync::spin::LockInv<HugetlbPool> for HugePoolInv {
    open spec fn inv(v: &HugetlbPool) -> bool {
        v.spec_wf()
    }
}

fn huge_pool_snap(l: &SpinLock<HugetlbPool, HugePoolInv>) -> (p: HugetlbPool)
    ensures
        p.spec_wf(),
{
    let g = l.lock_irqsave_inv();
    let p = *g.borrow();
    g.unlock();
    p
}

exec static HUGE_POOL_CLASS: LockClass = LockClass::new("huge_pool");
exec static HUGE_POOL: SpinLock<HugetlbPool, HugePoolInv> = SpinLock::new_inv(&HUGE_POOL_CLASS, HugetlbPool::new());
exec static HUGE_1G_POOL: SpinLock<HugetlbPool, HugePoolInv> = SpinLock::new_inv(&HUGE_POOL_CLASS, HugetlbPool::new());

pub struct HugeBackingPage {
    pub subpages: BTreeMap<u32, Shared<Frame>>,
}

struct HugeInode {
    reserved: BTreeMap<u64, ()>,
    allocated: BTreeMap<u64, Arc<SpinLock<HugeBackingPage>>>,
}

impl HugeInode {
    fn new() -> Self {
        HugeInode { reserved: BTreeMap::new(), allocated: BTreeMap::new() }
    }
}

exec static HUGE_INODES_CLASS: LockClass = LockClass::new("huge_inodes");
exec static HUGE_INODES: SpinLock<BTreeMap<(usize, Ino), HugeInode>> =
    SpinLock::new(&HUGE_INODES_CLASS, BTreeMap::new());
exec static HUGE_SUB_CLASS: LockClass = LockClass::new("huge_sub");

pub enum HugetlbOp {
    Pool { is_1g: bool, set_total: Option<u64>, set_oc: Option<u64> },
    CheckPrivCredit { need: u64, credit: u64 },
    ReservePriv(u64),
    ReleasePriv(u64, u64),
    ReserveInode(usize, Ino, u64, u64),
    FallocateInode(usize, Ino, u64, u64),
    TruncateInode(usize, Ino, u64, u64),
    ZeroSubrange(usize, Ino, u64, u64),
    DestroyFs(usize),
    UnmapInode(usize, Ino, u64, u64),
}

pub fn hugetlb_op(op: HugetlbOp) -> Result<HugetlbPool, i32> {
    match op {
        HugetlbOp::Pool { is_1g, set_total, set_oc } => {
            if is_1g {
                let (free_kb, _) = crate::memory::meminfo();
                let mut g = HUGE_1G_POOL.lock_irqsave_inv();
                if let Some(val) = set_total {
                    let avail = (free_kb / (1024 * 1024)) as u64;
                    let cur_tot = g.borrow().total;
                    let cap = if cur_tot > avail { cur_tot } else { avail };
                    g.borrow_mut().set_nr_hugepages(val, cap);
                }
                if set_oc.is_some() {
                    g.unlock();
                    return Err(vfs::errno::EINVAL);
                }
                let p = *g.borrow();
                g.unlock();
                Ok(p)
            } else {
                let mut g = HUGE_POOL.lock_irqsave_inv();
                if let Some(val) = set_total {
                    let cap = max_hugepages_cap(crate::memory::total_kb() as u64);
                    g.borrow_mut().set_nr_hugepages(val, cap);
                }
                if let Some(val) = set_oc {
                    g.borrow_mut().set_nr_overcommit(val, 1u64 << 30);
                }
                let p = *g.borrow();
                g.unlock();
                Ok(p)
            }
        }
        HugetlbOp::CheckPrivCredit { need, credit } => {
            let p = huge_pool_snap(&HUGE_POOL);
            if p.available_capacity().saturating_add(credit) >= need {
                Ok(p)
            } else {
                Err(vfs::errno::ENOMEM)
            }
        }
        HugetlbOp::ReservePriv(n) => {
            let mut g = HUGE_POOL.lock_irqsave_inv();
            let r = g.borrow_mut().reserve(n);
            let p = *g.borrow();
            g.unlock();
            r?;
            Ok(p)
        }
        HugetlbOp::ReleasePriv(alloc_cnt, resv_cnt) => {
            let mut pool = HUGE_POOL.lock_irqsave_inv();
            if alloc_cnt > 0 { pool.borrow_mut().free_pages(alloc_cnt); }
            if resv_cnt > 0 { pool.borrow_mut().unreserve(resv_cnt); }
            let p = *pool.borrow();
            pool.unlock();
            Ok(p)
        }
        HugetlbOp::ReserveInode(fs_key, ino, start_idx, end_idx) => {
            if start_idx < end_idx {
                let mut map = HUGE_INODES.lock_irqsave();
                if !map.contains_key(&(fs_key, ino)) {
                    map.insert((fs_key, ino), HugeInode::new());
                }
                if let Some(entry) = map.get_mut(&(fs_key, ino)) {
                    let mut need = 0u64;
                    let mut idx = start_idx;
                    while idx < end_idx
                        invariant
                            start_idx <= idx <= end_idx,
                        decreases end_idx - idx,
                    {
                        if !entry.allocated.contains_key(&idx) && !entry.reserved.contains_key(&idx) {
                            need = need.saturating_add(1);
                        }
                        idx += 1;
                    }
                    if need > 0 {
                        let r = {
                            let mut gp = HUGE_POOL.lock_irqsave_inv();
                            let r = gp.borrow_mut().reserve(need);
                            gp.unlock();
                            r
                        };
                        r?;
                        let mut idx2 = start_idx;
                        while idx2 < end_idx
                            invariant
                                start_idx <= idx2 <= end_idx,
                            decreases end_idx - idx2,
                        {
                            if !entry.allocated.contains_key(&idx2) {
                                entry.reserved.insert(idx2, ());
                            }
                            idx2 += 1;
                        }
                    }
                }
            }
            Ok(huge_pool_snap(&HUGE_POOL))
        }
        HugetlbOp::FallocateInode(fs_key, ino, start_idx, end_idx) => {
            if start_idx < end_idx {
                let mut map = HUGE_INODES.lock_irqsave();
                if !map.contains_key(&(fs_key, ino)) {
                    map.insert((fs_key, ino), HugeInode::new());
                }
                if let Some(entry) = map.get_mut(&(fs_key, ino)) {
                    let mut resv_use = 0u64;
                    let mut unresv_need = 0u64;
                    let mut idx = start_idx;
                    while idx < end_idx
                        invariant
                            start_idx <= idx <= end_idx,
                        decreases end_idx - idx,
                    {
                        if !entry.allocated.contains_key(&idx) {
                            if entry.reserved.contains_key(&idx) {
                                resv_use = resv_use.saturating_add(1);
                            } else {
                                unresv_need = unresv_need.saturating_add(1);
                            }
                        }
                        idx += 1;
                    }
                    if resv_use > 0 || unresv_need > 0 {
                        let r = {
                            let mut gp = HUGE_POOL.lock_irqsave_inv();
                            let avail_resv = gp.borrow().resv;
                            let resv_cap = if resv_use <= avail_resv { resv_use } else { avail_resv };
                            let unresv_adj = unresv_need.saturating_add(resv_use - resv_cap);
                            let r = gp.borrow_mut().alloc_batch(unresv_adj, resv_cap);
                            gp.unlock();
                            r
                        };
                        r?;
                        let mut idx2 = start_idx;
                        while idx2 < end_idx
                            invariant
                                start_idx <= idx2 <= end_idx,
                            decreases end_idx - idx2,
                        {
                            if !entry.allocated.contains_key(&idx2) {
                                entry.reserved.remove(&idx2);
                                entry.allocated.insert(
                                    idx2,
                                    Arc::new(SpinLock::new(&HUGE_SUB_CLASS, HugeBackingPage { subpages: BTreeMap::new() })),
                                );
                            }
                            idx2 += 1;
                        }
                    }
                }
            }
            Ok(huge_pool_snap(&HUGE_POOL))
        }
        HugetlbOp::TruncateInode(fs_key, ino, start_idx, end_idx) => {
            if start_idx >= end_idx {
                return Ok(huge_pool_snap(&HUGE_POOL));
            }
            let mut dropped_pages: Vec<Arc<SpinLock<HugeBackingPage>>> = Vec::new();
            let mut n_resv = 0u64;
            {
                let mut map = HUGE_INODES.lock_irqsave();
                if start_idx == 0 && end_idx == u64::MAX {
                    if let Some(entry) = map.remove(&(fs_key, ino)) {
                        n_resv = entry.reserved.len() as u64;
                        let akeys = vops::btree_keys(&entry.allocated);
                        let mut aki: usize = 0;
                        while aki < akeys.len()
                            decreases akeys@.len() - aki,
                        {
                            if let Some(pg) = entry.allocated.get(&akeys[aki]) {
                                dropped_pages.push(pg.clone());
                            }
                            aki += 1;
                        }
                    }
                } else if let Some(entry) = map.get_mut(&(fs_key, ino)) {
                    let mut r_rm: Vec<u64> = Vec::new();
                    {
                        let rkeys = vops::btree_keys(&entry.reserved);
                        let mut rki: usize = 0;
                        while rki < rkeys.len()
                            decreases rkeys@.len() - rki,
                        {
                            let k = rkeys[rki];
                            if k >= start_idx && k < end_idx { r_rm.push(k); }
                            rki += 1;
                        }
                    }
                    n_resv = r_rm.len() as u64;
                    let mut ri: usize = 0;
                    while ri < r_rm.len()
                        decreases r_rm@.len() - ri,
                    {
                        entry.reserved.remove(&r_rm[ri]);
                        ri += 1;
                    }
                    let mut a_rm: Vec<u64> = Vec::new();
                    {
                        let akeys = vops::btree_keys(&entry.allocated);
                        let mut aki: usize = 0;
                        while aki < akeys.len()
                            decreases akeys@.len() - aki,
                        {
                            let k = akeys[aki];
                            if k >= start_idx && k < end_idx { a_rm.push(k); }
                            aki += 1;
                        }
                    }
                    let mut ai: usize = 0;
                    while ai < a_rm.len()
                        decreases a_rm@.len() - ai,
                    {
                        if let Some(pg) = entry.allocated.remove(&a_rm[ai]) { dropped_pages.push(pg); }
                        ai += 1;
                    }
                }
            }
            let n_alloc = dropped_pages.len() as u64;
            vfs::vops::drop_val(dropped_pages);
            let mut pool = HUGE_POOL.lock_irqsave_inv();
            if n_alloc > 0 { pool.borrow_mut().free_pages(n_alloc); }
            if n_resv > 0 { pool.borrow_mut().unreserve(n_resv); }
            let p = *pool.borrow();
            pool.unlock();
            Ok(p)
        }
        HugetlbOp::ZeroSubrange(fs_key, ino, off, end) => {
            if off < end {
                let hp_idx = off / HUGE_PAGE_SIZE;
                let pg_lock = match HUGE_INODES.lock_irqsave().get(&(fs_key, ino)) {
                    Some(e) => e.allocated.get(&hp_idx).cloned(),
                    None => None,
                };
                if let Some(pg_lock) = pg_lock {
                    let hp_base = hp_idx.saturating_mul(HUGE_PAGE_SIZE);
                    #[verifier::truncate]
                    let first_sub = (off.saturating_sub(hp_base) / PAGE) as u32;
                    let last_off = if end > hp_base { end - 1 - hp_base } else { 0 };
                    #[verifier::truncate]
                    let last_sub = (last_off / PAGE) as u32;
                    let pg = pg_lock.lock_irqsave();
                    if first_sub <= last_sub {
                        let mut sub = first_sub;
                        loop
                            invariant
                                first_sub <= sub <= last_sub,
                            decreases last_sub - sub,
                        {
                            if let Some(fr) = pg.subpages.get(&sub) {
                                let sub_base = hp_base.saturating_add((sub as u64).saturating_mul(PAGE));
                                let lo = if off > sub_base { off } else { sub_base };
                                let sub_end = sub_base.saturating_add(PAGE);
                                let hi = if end < sub_end { end } else { sub_end };
                                if hi > lo {
                                    let off_sub = (lo - sub_base) as usize;
                                    let len = (hi - lo) as usize;
                                    if len <= ZERO_PAGE_BUF.len() {
                                        fr.write_bytes(off_sub, &ZERO_PAGE_BUF[0..len]);
                                    }
                                }
                            }
                            if sub >= last_sub { break; }
                            sub += 1;
                        }
                    }
                }
            }
            Ok(huge_pool_snap(&HUGE_POOL))
        }
        HugetlbOp::DestroyFs(fs_key) => {
            let mut dropped: Vec<Arc<SpinLock<HugeBackingPage>>> = Vec::new();
            let mut n_resv = 0u64;
            {
                let mut map = HUGE_INODES.lock_irqsave();
                let mut keys: Vec<(usize, Ino)> = Vec::new();
                {
                    let mkeys = vops::btree_keys(&*map);
                    let mut mki: usize = 0;
                    while mki < mkeys.len()
                        decreases mkeys@.len() - mki,
                    {
                        let k = mkeys[mki];
                        if k.0 == fs_key { keys.push(k); }
                        mki += 1;
                    }
                }
                let mut ki: usize = 0;
                while ki < keys.len()
                    decreases keys@.len() - ki,
                {
                    if let Some(entry) = map.remove(&keys[ki]) {
                        n_resv = n_resv.saturating_add(entry.reserved.len() as u64);
                        let akeys = vops::btree_keys(&entry.allocated);
                        let mut aki: usize = 0;
                        while aki < akeys.len()
                            decreases akeys@.len() - aki,
                        {
                            if let Some(pg) = entry.allocated.get(&akeys[aki]) {
                                dropped.push(pg.clone());
                            }
                            aki += 1;
                        }
                    }
                    ki += 1;
                }
            }
            let n_alloc = dropped.len() as u64;
            vfs::vops::drop_val(dropped);
            let mut pool = HUGE_POOL.lock_irqsave_inv();
            if n_alloc > 0 { pool.borrow_mut().free_pages(n_alloc); }
            if n_resv > 0 { pool.borrow_mut().unreserve(n_resv); }
            let p = *pool.borrow();
            pool.unlock();
            Ok(p)
        }
        HugetlbOp::UnmapInode(fs_key, ino, start_off, end_off) => {
            if start_off < end_off {
                let procs = crate::process::all_processes();
                let mut mms: Vec<MmRef> = Vec::new();
                let mut pi: usize = 0;
                while pi < procs.len()
                    decreases procs@.len() - pi,
                {
                    if !procs[pi].zombie.load() {
                        mms.push(procs[pi].mm.lock_irqsave().clone());
                    }
                    pi += 1;
                }
                let mut seen: BTreeMap<u64, ()> = BTreeMap::new();
                let mut mi: usize = 0;
                while mi < mms.len()
                    decreases mms@.len() - mi,
                {
                    let mm_arc = mms[mi].clone();
                    mi += 1;
                    let ptr = Shared::id(&mm_arc);
                    if seen.contains_key(&ptr) { continue; }
                    seen.insert(ptr, ());
                    let mut g = mm_arc.lock();
                    let mut vas_to_unmap: Vec<u64> = Vec::new();
                    let mut priv_hps: BTreeMap<u64, ()> = BTreeMap::new();
                    {
                        let mut pkeys: PagedVec<u64> = PagedVec::new();
                        g.pages.collect_all_keys(&mut pkeys);
                        let mut pki: usize = 0;
                        while pki < pkeys.len()
                            decreases pkeys.count() - pki,
                        {
                            let Some(&va) = pkeys.get(pki) else { break };
                            if let Some(v) = g.find(va) {
                                if v.hugetlb {
                                    if let Some((ref f, off)) = v.file {
                                        if f.fs.sb_id() == fs_key && f.ino == ino {
                                            let foff = off.saturating_add(va.saturating_sub(v.start));
                                            if foff >= start_off && foff < end_off { vas_to_unmap.push(va); }
                                        }
                                    }
                                }
                            }
                            pki += 1;
                        }
                    }
                    {
                        let vkeys = vops::btree_keys(&g.vmas);
                        let mut vki: usize = 0;
                        while vki < vkeys.len()
                            decreases vkeys@.len() - vki,
                        {
                            let vk = vkeys[vki];
                            vki += 1;
                            let info = match g.vmas.get(&vk) {
                                Some(v) if v.hugetlb && !v.shared => match &v.file {
                                    Some((f, off)) if f.fs.sb_id() == fs_key && f.ino == ino => Some((v.start, v.end, *off)),
                                    _ => None,
                                },
                                _ => None,
                            };
                            if let Some((vs, ve, off)) = info {
                                if vs < ve {
                                    let mut va_hp = vs;
                                    while va_hp < ve
                                        invariant
                                            vs <= va_hp <= ve,
                                        decreases ve - va_hp,
                                    {
                                        let foff = off.saturating_add(va_hp - vs);
                                        if foff >= start_off && foff < end_off { priv_hps.insert(va_hp, ()); }
                                        match va_hp.checked_add(HUGE_PAGE_SIZE) {
                                            Some(nxt) if nxt < ve => { va_hp = nxt; }
                                            _ => break,
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let mut ui: usize = 0;
                    while ui < vas_to_unmap.len()
                        decreases vas_to_unmap@.len() - ui,
                    {
                        g.unmap_frame(vas_to_unmap[ui]);
                        ui += 1;
                    }
                    let mut free_cnt = 0u64;
                    let mut unresv_cnt = 0u64;
                    {
                        let phkeys = vops::btree_keys(&priv_hps);
                        let mut phi: usize = 0;
                        while phi < phkeys.len()
                            decreases phkeys@.len() - phi,
                        {
                            let va_hp = phkeys[phi];
                            if g.hugetlb_priv_alloc.remove(&va_hp) { free_cnt = free_cnt.saturating_add(1); }
                            if g.hugetlb_priv_resv.remove(&va_hp) { unresv_cnt = unresv_cnt.saturating_add(1); }
                            phi += 1;
                        }
                    }
                    if free_cnt > 0 || unresv_cnt > 0 {
                        let mut pool = HUGE_POOL.lock_irqsave_inv();
                        if free_cnt > 0 { pool.borrow_mut().free_pages(free_cnt); }
                        if unresv_cnt > 0 { pool.borrow_mut().unreserve(unresv_cnt); }
                        pool.unlock();
                    }
                }
            }
            Ok(huge_pool_snap(&HUGE_POOL))
        }
    }
}

pub fn hugetlb_anon_mapping(size: u64, n_huge_reserve: u64) -> Option<Arc<FileRef>> {
    let (_v, fs, mnt) = crate::storage::hugetlb_fs();
    let mut n = String::from("huge");
    vops::push_dec_u64(&mut n, SHM_SEQ.fetch_add(1));
    let root = fs.root();
    let ino = match fs.create(root, &n, vfs::S_IFREG | 0o600, 0) {
        Ok(i) => i,
        Err(_) => return None,
    };
    let sa = vfs::SetAttr { mode: None, uid: None, gid: None, size: Some(size), atime: None, mtime: None };
    let _ = fs.setattr(ino, &sa);
    let r = FileRef::new(fs.clone(), ino, mnt, String::from("/anon_hugepage (deleted)"), true);
    let _ = fs.unlink(root, &n);
    if n_huge_reserve > 0 {
        if hugetlb_op(HugetlbOp::ReserveInode(fs.sb_id(), ino, 0, n_huge_reserve)).is_err() {
            return None;
        }
    }
    Some(r)
}

// ---- Unified AddressSpace Page Cache + Dirty Writeback & LRU Reclaim -------------------

struct KernelReclaimHook;
impl crate::memory::ReclaimHook for KernelReclaimHook {
    fn reclaim(&self, nr: usize) -> usize {
        reclaim_pages(nr)
    }
}
exec static KERNEL_RECLAIM_HOOK: KernelReclaimHook = KernelReclaimHook;

struct KernelCompactHook;
impl crate::memory::CompactHook for KernelCompactHook {
    fn compact(&self) -> usize {
        compact_zone()
    }
}
exec static KERNEL_COMPACT_HOOK: KernelCompactHook = KernelCompactHook;

fn swapoff_migrate(area_id: u16) -> Result<(), i32> {
    let mut pass: usize = 0;
    while pass < 8
        decreases 8usize - pass,
    {
        let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
        {
            let reg = MM_REGISTRY.lock_irqsave();
            let rkeys = vops::btree_keys(&*reg);
            let mut rki: usize = 0;
            while rki < rkeys.len()
                decreases rkeys@.len() - rki,
            {
                if let Some(w) = reg.get(&rkeys[rki]) {
                    mms.push(w.clone());
                }
                rki += 1;
            }
        }
        let mut had_any = false;
        let mut mi: usize = 0;
        while mi < mms.len()
            decreases mms@.len() - mi,
        {
            let Some(m) = mms[mi].upgrade() else { mi += 1; continue };
            mi += 1;
            let mut g = m.lock();
            let mut vas: Vec<(u64, u64)> = Vec::new();
            {
                let skeys = vops::btree_keys(&g.swap_pages);
                let mut ski: usize = 0;
                while ski < skeys.len()
                    decreases skeys@.len() - ski,
                {
                    let va = skeys[ski];
                    if let Some(&pte) = g.swap_pages.get(&va) {
                        if let Some((aid, _)) = decode_swap_pte(pte) {
                            if aid == area_id { vas.push((va, pte)); }
                        }
                    }
                    ski += 1;
                }
            }
            if !vas.is_empty() {
                had_any = true;
            }
            let mut vi: usize = 0;
            while vi < vas.len()
                decreases vas@.len() - vi,
            {
                let (va, pte) = vas[vi];
                vi += 1;
                if g.swap_pages.get(&va) != Some(&pte) {
                    continue;
                }
                let eff_prot = match g.find(va) {
                    Some(v) => g.eff_prot_for(va, v.prot),
                    None => PROT_READ | PROT_WRITE,
                };
                let Some(frame) = Frame::new_zeroed() else { return Err(vfs::errno::ENOMEM) };
                let mut buf = [0u8; PAGE as usize];
                if !crate::zram::swap_slot_io(pte, Some(&mut buf), false) {
                    return Err(vfs::errno::EIO);
                }
                frame.write_bytes(0, &buf);
                if !g.map_frame_ex(va, Shared::new(frame), eff_prot, (eff_prot & PROT_EXEC) != 0) {
                    return Err(vfs::errno::ENOMEM);
                }
            }
        }
        if !had_any {
            return Ok(());
        }
        pass += 1;
    }
    Err(vfs::errno::EBUSY)
}

struct UsermmSwapoffHook;
impl crate::zram::SwapoffHook for UsermmSwapoffHook {
    fn migrate(&self, swap_id: u16) -> Result<(), i32> {
        swapoff_migrate(swap_id)
    }
}
exec static USERMM_SWAPOFF_HOOK: UsermmSwapoffHook = UsermmSwapoffHook;

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn ensure_mm_hooks() {
    if !HOOKS_INIT.load_relaxed() && !HOOKS_INIT.swap(true) {
        crate::memory::set_reclaim_hook(&KERNEL_RECLAIM_HOOK);
        crate::memory::set_compact_hook(&KERNEL_COMPACT_HOOK);
        *crate::zram::SWAPOFF_HOOK.lock_irqsave() = Some(&USERMM_SWAPOFF_HOOK);
        let _ = dead_mm();
    }
}

pub fn dead_mm() -> Option<MmRef> {
    let existing = DEAD_MM.lock_irqsave().clone();
    if existing.is_some() {
        return existing;
    }
    let m = Mm::new_inner(false)?;
    let mut g = DEAD_MM.lock_irqsave();
    if g.is_none() {
        *g = Some(m.clone());
    }
    g.clone()
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn rmap_add_entry(_pfn: usize, _mm_id: u64, _va: u64) {}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn rmap_remove_entry(_pfn: usize, _mm_id: u64, _va: u64) {}

fn swap_ref_inc(pte: u64) {
    let mut sr = SWAP_REFS.lock_irqsave();
    let prev = match sr.get(&pte) { Some(&c) => c, None => 0 };
    sr.insert(pte, prev.saturating_add(1));
}

fn swap_ref_dec_free(pte: u64) {
    let last = {
        let mut sr = SWAP_REFS.lock_irqsave();
        if let Some(c) = sr.get_mut(&pte) {
            if *c <= 1 {
                sr.remove(&pte);
                true
            } else {
                *c -= 1;
                false
            }
        } else {
            true
        }
    };
    if last {
        crate::zram::swap_slot_io(pte, None, true);
    }
}

struct PageCacheEntry {
    frame: Shared<Frame>,
    dirty: bool,
    referenced: bool,
    active: bool,
}

const PC_FAST_SLOTS: usize = 256;

struct PageCacheEntries {
    fast: Vec<Option<PageCacheEntry>>,
    overflow: BTreeMap<u64, PageCacheEntry>,
    count: usize,
}

impl PageCacheEntries {
    fn new() -> Self {
        PageCacheEntries {
            fast: Vec::new(),
            overflow: BTreeMap::new(),
            count: 0,
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn fast_idx(po: u64) -> Option<usize> {
        if (po & (PAGE - 1)) == 0 {
            let pg = po >> 12u64;
            if pg < (PC_FAST_SLOTS as u64) {
                return Some(pg as usize);
            }
        }
        None
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn reserve_fast(&mut self, n: usize) {
        #[cfg(not(verus_keep_ghost))]
        {
            if n <= PC_FAST_SLOTS && self.fast.len() < n {
                self.fast.reserve(n - self.fast.len());
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            let _ = n;
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn contains_key(&self, po: &u64) -> bool {
        if let Some(idx) = Self::fast_idx(*po) {
            idx < self.fast.len() && self.fast[idx].is_some()
        } else {
            self.overflow.contains_key(po)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn get(&self, po: &u64) -> Option<&PageCacheEntry> {
        if let Some(idx) = Self::fast_idx(*po) {
            if idx < self.fast.len() {
                self.fast[idx].as_ref()
            } else {
                None
            }
        } else {
            self.overflow.get(po)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn get_mut(&mut self, po: &u64) -> Option<&mut PageCacheEntry> {
        if let Some(idx) = Self::fast_idx(*po) {
            if idx < self.fast.len() {
                self.fast[idx].as_mut()
            } else {
                None
            }
        } else {
            self.overflow.get_mut(po)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn insert(&mut self, po: u64, ent: PageCacheEntry) {
        if let Some(idx) = Self::fast_idx(po) {
            while self.fast.len() <= idx
                decreases (idx + 1) - self.fast@.len(),
            {
                self.fast.push(None);
            }
            if self.fast[idx].is_none() {
                self.count = self.count.saturating_add(1);
            }
            self.fast[idx] = Some(ent);
        } else if self.overflow.insert(po, ent).is_none() {
            self.count = self.count.saturating_add(1);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn remove(&mut self, po: &u64) -> Option<PageCacheEntry> {
        if let Some(idx) = Self::fast_idx(*po) {
            if idx < self.fast.len() {
                let prev = vops::mem_replace(&mut self.fast[idx], None);
                if prev.is_some() {
                    self.count = self.count.saturating_sub(1);
                }
                prev
            } else {
                None
            }
        } else {
            let prev = self.overflow.remove(po);
            if prev.is_some() {
                self.count = self.count.saturating_sub(1);
            }
            prev
        }
    }

    fn all_keys(&self) -> Vec<u64> {
        let mut out: Vec<u64> = Vec::with_capacity(self.count);
        let mut i: usize = 0;
        while i < self.fast.len()
            invariant 0 <= i <= self.fast@.len(),
            decreases self.fast@.len() - i,
        {
            if self.fast[i].is_some() {
                out.push((i as u64).saturating_mul(PAGE));
            }
            i += 1;
        }
        if !self.overflow.is_empty() {
            let ov = vops::btree_keys(&self.overflow);
            let mut j: usize = 0;
            while j < ov.len()
                invariant 0 <= j <= ov@.len(),
                decreases ov@.len() - j,
            {
                out.push(ov[j]);
                j += 1;
            }
        }
        out
    }

    fn keys_in_range(&self, lo: u64, hi: u64) -> Vec<u64> {
        let mut out: Vec<u64> = Vec::new();
        if lo > hi {
            return out;
        }
        let fast_len = self.fast.len();
        if fast_len > 0 {
            let p_lo = (lo >> 12u64) as usize;
            let p_hi_raw = (hi >> 12u64) as usize;
            let mut i = if p_lo < fast_len { p_lo } else { fast_len };
            let lim = if p_hi_raw < fast_len { p_hi_raw.saturating_add(1) } else { fast_len };
            while i < lim && i < fast_len
                invariant
                    0 <= i <= fast_len,
                    fast_len == self.fast@.len(),
                decreases fast_len - i,
            {
                if self.fast[i].is_some() {
                    let po = (i as u64).saturating_mul(PAGE);
                    if po >= lo && po <= hi {
                        out.push(po);
                    }
                }
                i += 1;
            }
        }
        if !self.overflow.is_empty() {
            let ov = vops::btree_keys(&self.overflow);
            let mut j: usize = 0;
            while j < ov.len()
                invariant 0 <= j <= ov@.len(),
                decreases ov@.len() - j,
            {
                let po = ov[j];
                if po >= lo && po <= hi {
                    out.push(po);
                }
                j += 1;
            }
        }
        out
    }
}

struct AddressSpace {
    fs: vfs::WeakFsHandle,
    #[allow(dead_code)]
    ino: Ino,
    fs_tag: u8, // 0 = other, 1 = memfs (tmpfs/ramfs/memfd), 2 = ext4
    entries: PageCacheEntries,
    dirty_count: usize,
    cached_size: Option<u64>,
}

const PC_LRU_CHUNK: usize = 128;

struct PageCacheLru {
    front: Vec<(usize, Ino, u64)>,
    front_idx: usize,
    mid: VecDeque<Vec<(usize, Ino, u64)>>,
    back: Vec<(usize, Ino, u64)>,
    count: usize,
}

impl PageCacheLru {
    const fn new() -> Self {
        PageCacheLru {
            front: Vec::new(),
            front_idx: 0,
            mid: VecDeque::new(),
            back: Vec::new(),
            count: 0,
        }
    }

    fn len(&self) -> (r: usize)
        ensures
            r == self.count,
    {
        self.count
    }

    fn front(&self) -> Option<(usize, Ino, u64)> {
        if self.front_idx < self.front.len() {
            return Some(self.front[self.front_idx]);
        }
        if let Some(v) = vops::vecdeque_front(&self.mid) {
            if !v.is_empty() {
                return Some(v[0]);
            }
        }
        if !self.back.is_empty() {
            return Some(self.back[0]);
        }
        None
    }

    fn push_back(&mut self, item: (usize, Ino, u64)) {
        if self.back.len() >= PC_LRU_CHUNK {
            let full = vops::mem_replace(&mut self.back, Vec::with_capacity(PC_LRU_CHUNK));
            if !full.is_empty() {
                self.mid.push_back(full);
            }
        }
        self.back.push(item);
        self.count = self.count.saturating_add(1);
    }

    fn pop_front(&mut self) -> (res: Option<(usize, Ino, u64)>)
        ensures
            res.is_some() ==> final(self).count < old(self).count,
            res.is_none() ==> final(self).count == 0usize,
    {
        if self.count == 0 {
            self.front = Vec::new();
            self.front_idx = 0;
            self.mid.clear();
            self.back.clear();
            return None;
        }
        if self.front_idx >= self.front.len() {
            self.front = Vec::new();
            self.front_idx = 0;
            while let Some(chunk) = self.mid.pop_front()
                invariant
                    self.front_idx == 0usize,
                    self.count == old(self).count,
                    self.count > 0usize,
                decreases self.mid@.len(),
            {
                if !chunk.is_empty() {
                    self.front = chunk;
                    break;
                }
            }
            if self.front.is_empty() && !self.back.is_empty() {
                self.front = vops::mem_replace(&mut self.back, Vec::new());
            }
        }
        if self.front_idx < self.front.len() {
            let item = self.front[self.front_idx];
            self.front_idx = self.front_idx + 1;
            if self.front_idx >= self.front.len() {
                self.front = Vec::new();
                self.front_idx = 0;
            }
            self.count = self.count - 1;
            Some(item)
        } else {
            self.count = 0;
            None
        }
    }
}

struct PageCacheState {
    spaces: BTreeMap<(usize, Ino), AddressSpace>,
    lru: PageCacheLru,
    mapped_lru: PageCacheLru,
    bloom_cnt: Vec<u16>,
    total_pages: usize,
    dirty_pages: usize,
    active_pages: usize,
    inactive_pages: usize,
    /// Pages reclaim took lately, so that reading one back is seen as a
    /// refault: one slot per hash of the page, holding its tag (high half) and
    /// the count of evictions when it went (low half). A newer eviction
    /// overwrites an older one with the same slot.
    shadow: Vec<u64>,
    evictions: u32,
}

exec static PC_CLASS: LockClass = LockClass::new("page_cache");
exec static PAGE_CACHE: SpinLock<PageCacheState> = SpinLock::new(&PC_CLASS, PageCacheState {
    spaces: BTreeMap::new(),
    lru: PageCacheLru::new(),
    mapped_lru: PageCacheLru::new(),
    bloom_cnt: Vec::new(),
    total_pages: 0,
    dirty_pages: 0,
    active_pages: 0,
    inactive_pages: 0,
    shadow: Vec::new(),
    evictions: 0,
});
struct FileCacheResident {
    by_file: BTreeMap<(usize, Ino), BTreeMap<u64, ()>>,
    total: usize,
}

impl FileCacheResident {
    const fn new() -> Self {
        FileCacheResident { by_file: BTreeMap::new(), total: 0 }
    }

    fn contains(&self, fp: usize, ino: Ino, po: u64) -> bool {
        match self.by_file.get(&(fp, ino)) {
            Some(sub) => sub.contains_key(&po),
            None => false,
        }
    }

    fn clear(&mut self) {
        self.by_file.clear();
        self.total = 0;
    }

    fn insert(&mut self, fp: usize, ino: Ino, po: u64) {
        if self.total >= 65536 {
            self.clear();
        }
        if !self.by_file.contains_key(&(fp, ino)) {
            self.by_file.insert((fp, ino), BTreeMap::new());
        }
        if let Some(sub) = self.by_file.get_mut(&(fp, ino)) {
            if sub.insert(po, ()).is_none() {
                self.total = self.total.saturating_add(1);
            }
        }
    }

    fn remove(&mut self, fp: usize, ino: Ino, po: u64) {
        let mut empty = false;
        if let Some(sub) = self.by_file.get_mut(&(fp, ino)) {
            if sub.remove(&po).is_some() {
                self.total = self.total.saturating_sub(1);
            }
            empty = sub.is_empty();
        }
        if empty {
            self.by_file.remove(&(fp, ino));
        }
    }

    fn remove_keys(&mut self, keys: &Vec<(usize, Ino, u64)>) {
        let mut i: usize = 0;
        while i < keys.len()
            invariant
                0 <= i <= keys@.len(),
            decreases keys@.len() - i,
        {
            let k = keys[i];
            self.remove(k.0, k.1, k.2);
            i += 1;
        }
    }

    fn evict_range(&mut self, fp: usize, ino: Ino, from_off: u64, end_off: u64) {
        if from_off == 0 && end_off == u64::MAX {
            if let Some(sub) = self.by_file.remove(&(fp, ino)) {
                self.total = self.total.saturating_sub(sub.len());
            }
            return;
        }
        let mut empty = false;
        if let Some(sub) = self.by_file.get_mut(&(fp, ino)) {
            let removed = vops::btree_remove_range_u64_inclusive(sub, from_off, end_off);
            self.total = self.total.saturating_sub(removed);
            empty = sub.is_empty();
        }
        if empty {
            self.by_file.remove(&(fp, ino));
        }
    }

    fn evict_sb(&mut self, fp: usize) {
        let removed = vops::btree_remove_submaps_by_first(&mut self.by_file, fp);
        self.total = self.total.saturating_sub(removed);
    }
}

exec static FCR_CLASS: LockClass = LockClass::new("file_cache_res");
exec static FILE_CACHE_RESIDENT: SpinLock<FileCacheResident> = SpinLock::new(&FCR_CLASS, FileCacheResident::new());

const PC_MAX_PAGES: usize = 16_384;
exec static PC_MAX_PAGES_CACHED: AtomicUsizeCell = AtomicUsizeCell::new(0);

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pc_max_pages() -> (r: usize)
    ensures r >= PC_MAX_PAGES,
{
    let c = PC_MAX_PAGES_CACHED.load_relaxed();
    if c >= PC_MAX_PAGES {
        return c;
    }
    let tot_pages = crate::memory::total_kb() / 4;
    let half = tot_pages / 2;
    let floor = if half > PC_MAX_PAGES { half } else { PC_MAX_PAGES };
    let v = if floor < 524_288 { floor } else { 524_288 };
    if tot_pages > 0 {
        PC_MAX_PAGES_CACHED.store_relaxed(v);
    }
    v
}

fn pc_lru_cap(max_p: usize) -> (r: usize)
    ensures r >= 32_767,
{
    let doubled = max_p.saturating_mul(2).saturating_add(1024);
    if doubled > 32_767 { doubled } else { 32_767 }
}

fn pc_spaces_has(spaces: &BTreeMap<(usize, Ino), AddressSpace>, efp: usize, eino: Ino, epo: u64) -> bool {
    match spaces.get(&(efp, eino)) {
        Some(sp) => sp.entries.contains_key(&epo),
        None => false,
    }
}

/// Slots of `PageCacheState::shadow`: one for each eight pages of memory, at most 1 MB.
fn pc_shadow_slots(total_pages: usize) -> (n: usize)
    ensures
        1024 <= n <= 131_072,
{
    let want = total_pages / 8;
    if want < 1024 { 1024 } else if want > 131_072 { 131_072 } else { want }
}

/// A page's hash and the tag its shadow carries, which is never 0.
fn pc_shadow_hash(fp: usize, ino: Ino, po: u64) -> (r: (usize, u64))
    ensures
        r.1 != 0,
        r.1 <= 0xffff_ffff,
{
    let a = (fp as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ ino.wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
    let b = (a ^ (a >> 29u64) ^ (po >> 12u64)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let h = b ^ (b >> 31u64);
    let tag = (h >> 32u64) | 1;
    proof {
        assert((h >> 32u64) | 1u64 != 0u64 && (h >> 32u64) | 1u64 <= 0xffff_ffffu64) by (bit_vector);
    }
    (h as usize, tag)
}

/// Reclaim takes the page (fp, ino, po): remember it.
fn pc_shadow_note(pc: &mut PageCacheState, fp: usize, ino: Ino, po: u64)
    ensures
        final(pc).total_pages == old(pc).total_pages,
        final(pc).evictions == vstd::wrapping::u32_specs::wrapping_add(old(pc).evictions, 1u32),
{
    pc.evictions = pc.evictions.wrapping_add(1);
    let n = pc.shadow.len();
    if n == 0 {
        return;
    }
    let (h, tag) = pc_shadow_hash(fp, ino, po);
    vops::vec_set(&mut pc.shadow, h % n, (tag << 32u64) | (pc.evictions as u64));
}

/// If reclaim took this page lately, forgets it and says how many others went after it.
fn pc_shadow_take(pc: &mut PageCacheState, fp: usize, ino: Ino, po: u64) -> (r: Option<u32>)
    ensures
        final(pc).total_pages == old(pc).total_pages,
        final(pc).evictions == old(pc).evictions,
        old(pc).shadow@.len() == 0 ==> r is None,
{
    let n = pc.shadow.len();
    if n == 0 {
        return None;
    }
    let (h, tag) = pc_shadow_hash(fp, ino, po);
    let e = pc.shadow[h % n];
    if e >> 32u64 != tag {
        return None;
    }
    vops::vec_set(&mut pc.shadow, h % n, 0);
    Some(pc.evictions.wrapping_sub((e & 0xffff_ffff) as u32))
}

/// Called before `n` pages from `off` are read from the disk. Counts those that
/// reclaim took lately. True, with a memory stall begun, if one of them went so
/// recently that a cache with room for the whole working set would still hold
/// it; the caller ends the stall when the read is done.
fn refault_begin(fs: &vfs::FsHandle, fp: usize, ino: Ino, off: u64, n: usize) -> (stalled: bool)
    ensures
        n == 0 ==> !stalled,
{
    // (a page of a memory file system does not come from a disk)
    if VM_EVENTS.pgsteal.load_relaxed() == 0 || pc_fs_tag(fs.name()) == 1u8 {
        return false;
    }
    let mut refaults: u64 = 0;
    let mut stalled = false;
    {
        let mut pc_g = PAGE_CACHE.lock_irqsave();
        let pc = &mut *pc_g;
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == 0 ==> !stalled,
            decreases n - i,
        {
            if let Some(d) = pc_shadow_take(pc, fp, ino, off.saturating_add((i as u64).saturating_mul(PAGE))) {
                refaults = refaults.saturating_add(1);
                if d as usize <= pc.total_pages {
                    stalled = true;
                }
            }
            i += 1;
        }
    }
    if refaults > 0 {
        let _ = VM_EVENTS.refault_file.fetch_add(refaults);
    }
    if stalled {
        crate::psi::memstall_enter();
    }
    stalled
}

fn pc_lru_push(
    pc_st: &mut PageCacheState,
    fp: usize,
    ino: Ino,
    po: u64,
    evicted_frames: &mut Vec<Shared<Frame>>,
    evicted_keys: &mut Vec<(usize, Ino, u64)>,
) {
    let mut si: usize = 0;
    while si < 8
        invariant
            0 <= si <= 8,
        decreases 8usize - si,
    {
        let stale = match pc_st.lru.front() {
            Some((efp, eino, epo)) => !pc_spaces_has(&pc_st.spaces, efp, eino, epo),
            None => false,
        };
        if stale {
            let _ = pc_st.lru.pop_front();
        } else {
            break;
        }
        si += 1;
    }
    let max_p = pc_max_pages();
    let lru_cap = pc_lru_cap(max_p);
    if pc_st.lru.len() >= lru_cap && pc_st.lru.len() > pc_st.total_pages.saturating_add(1024) {
        let mut keep = PageCacheLru::new();
        while let Some((efp, eino, epo)) = pc_st.lru.pop_front()
            decreases pc_st.lru.count,
        {
            if pc_spaces_has(&pc_st.spaces, efp, eino, epo) {
                keep.push_back((efp, eino, epo));
            }
        }
        pc_st.lru = keep;
    }
    if pc_st.total_pages >= max_p || pc_st.lru.len() >= lru_cap {
        let budget = if pc_st.lru.len() < 64 { pc_st.lru.len() } else { 64 };
        let mut evicted = 0usize;
        let mut bi: usize = 0;
        while bi < budget
            invariant
                0 <= bi <= budget,
            decreases budget - bi,
        {
            if pc_st.total_pages < max_p && pc_st.lru.len() < lru_cap && evicted >= 4 {
                break;
            }
            let Some((efp, eino, epo)) = pc_st.lru.pop_front() else { break };
            let (is_clean_unmapped, still_live) = match pc_st.spaces.get(&(efp, eino)) {
                Some(sp) => match sp.entries.get(&epo) {
                    Some(ent) => (!ent.dirty && Shared::strong_count(&ent.frame) == 1, true),
                    None => (false, false),
                },
                None => (false, false),
            };
            if is_clean_unmapped {
                let remove_sp = if let Some(sp) = pc_st.spaces.get_mut(&(efp, eino)) {
                    if let Some(ent) = sp.entries.remove(&epo) {
                        if ent.active {
                            pc_st.active_pages = pc_st.active_pages.saturating_sub(1);
                        } else {
                            pc_st.inactive_pages = pc_st.inactive_pages.saturating_sub(1);
                        }
                        pc_st.total_pages = pc_st.total_pages.saturating_sub(1);
                        evicted_frames.push(ent.frame);
                        evicted_keys.push((efp, eino, epo));
                        evicted = evicted.saturating_add(1);
                    }
                    sp.entries.is_empty()
                } else {
                    false
                };
                if remove_sp {
                    let _ = pc_remove_space(pc_st, &(efp, eino));
                }
            } else if still_live && pc_st.lru.len() < lru_cap {
                pc_st.lru.push_back((efp, eino, epo));
            }
            bi += 1;
        }
    }
    if pc_st.lru.len() < lru_cap {
        pc_st.lru.push_back((fp, ino, po));
    }
}

pub(crate) exec static PAGE_CACHE_TOTAL_SPACES: AtomicUsizeCell = AtomicUsizeCell::new(0);
pub(crate) exec static PAGE_CACHE_MEMFS_SPACES: AtomicUsizeCell = AtomicUsizeCell::new(0);
pub(crate) exec static PAGE_CACHE_EXT4_SPACES: AtomicUsizeCell = AtomicUsizeCell::new(0);
pub(crate) exec static PAGE_CACHE_DIRTY_PAGES: AtomicUsizeCell = AtomicUsizeCell::new(0);
/// 32,768-bit (512 x 64-bit) lock-free 2-hash Bloom filter over `(sb_id, ino)` keys present
/// in `PAGE_CACHE.spaces`, backed by exact per-bit reference counts in `PageCacheState::bloom_cnt`
/// updated under `PAGE_CACHE` lock on space insert/remove.
pub(crate) exec static PC_INODE_BLOOM_BITS: [sync::hooks::AtomicU64Cell; 512] = [
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
    sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0), sync::hooks::AtomicU64Cell::new(0),
];

exec static MEMFS_WR_MAP_CNT: [sync::hooks::AtomicU32Cell; 256] = [
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
];

exec static MEMFS_RO_RUN_CNT: [sync::hooks::AtomicU32Cell; 2048] = [
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
];

exec static MEMFS_RO_RUN_TOTAL: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static RO_RUN_INODES_CLASS: LockClass = LockClass::new("ro_run_inodes");
exec static RO_RUN_INODES: SpinLock<BTreeMap<(usize, Ino), u32>> = SpinLock::new(&RO_RUN_INODES_CLASS, BTreeMap::new());

exec static FILE_VMA_HASH_CNT: [sync::hooks::AtomicU32Cell; 2048] = [
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
    sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0), sync::hooks::AtomicU32Cell::new(0),
];
exec static FILE_VMA_TOTAL: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static FILE_VMA_INODES_CLASS: LockClass = LockClass::new("file_vma_inodes");
exec static FILE_VMA_INODES: SpinLock<BTreeMap<(usize, Ino), u32>> = SpinLock::new(&FILE_VMA_INODES_CLASS, BTreeMap::new());

pub open spec fn spec_pc_inode_bucket(fp: usize, ino: Ino) -> int {
    ((fp.wrapping_mul(31usize) ^ (ino as usize).wrapping_mul(131usize) ^ ((ino as usize) >> 8usize)) & 2047usize) as int
}

pub open spec fn spec_pc_inode_bucket2(fp: usize, ino: Ino) -> int {
    ((fp.wrapping_mul(1315423911usize) ^ (ino as usize).wrapping_mul(2654435761usize) ^ ((ino as usize) >> 13usize)) & 2047usize) as int
}

/// Speed/correctness fast-path invariant for the 2048-slot 2-hash page-cache counting Bloom filter:
/// if every bucket count dominates the indicator of any resident `(fp, ino)` hashing to it,
/// then incrementing on insert preserves soundness and guarantees zero false negatives
/// (`present ==> count[bucket(fp, ino)] > 0`).
pub proof fn theorem_bloom_zero_false_negatives(
    counts: Seq<u32>,
    fp: usize,
    ino: Ino,
)
    requires
        counts.len() == 2048,
        counts[spec_pc_inode_bucket(fp, ino)] < u32::MAX,
    ensures
        ({
            let b = spec_pc_inode_bucket(fp, ino);
            let next = counts.update(b, (counts[b] + 1) as u32);
            0 <= b < 2048
                && next.len() == 2048
                && next[b] > 0u32
                && (forall|k: int| 0 <= k < 2048 && k != b ==> next[k] == counts[k])
        }),
{
    let h = fp.wrapping_mul(31usize) ^ (ino as usize).wrapping_mul(131usize) ^ ((ino as usize) >> 8usize);
    assert((h & 2047usize) < 2048usize) by (bit_vector);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn pc_inode_bucket(fp: usize, ino: Ino) -> (b: usize)
    ensures
        b < 2048usize,
        (b as int) == spec_pc_inode_bucket(fp, ino),
{
    let h = fp.wrapping_mul(31usize) ^ (ino as usize).wrapping_mul(131usize) ^ ((ino as usize) >> 8usize);
    let b = h & 2047usize;
    proof {
        assert((h & 2047usize) < 2048usize) by (bit_vector);
    }
    b
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn pc_inode_bucket2(fp: usize, ino: Ino) -> (b: usize)
    ensures
        b < 2048usize,
        (b as int) == spec_pc_inode_bucket2(fp, ino),
{
    let h = fp.wrapping_mul(1315423911usize) ^ (ino as usize).wrapping_mul(2654435761usize) ^ ((ino as usize) >> 13usize);
    let b = h & 2047usize;
    proof {
        assert((h & 2047usize) < 2048usize) by (bit_vector);
    }
    b
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn pc_bloom_bit1(fp: usize, ino: Ino) -> (b: usize)
    ensures
        b < 32768usize,
{
    let h = fp.wrapping_mul(31usize) ^ (ino as usize).wrapping_mul(131usize) ^ ((ino as usize) >> 8usize);
    let b = h & 32767usize;
    proof {
        assert((h & 32767usize) < 32768usize) by (bit_vector);
    }
    b
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn pc_bloom_bit2(fp: usize, ino: Ino) -> (b: usize)
    ensures
        b < 32768usize,
{
    let h = fp.wrapping_mul(1315423911usize) ^ (ino as usize).wrapping_mul(2654435761usize) ^ ((ino as usize) >> 13usize);
    let b = h & 32767usize;
    proof {
        assert((h & 32767usize) < 32768usize) by (bit_vector);
    }
    b
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn pc_inode_maybe_cached(fp: usize, ino: Ino) -> bool {
    let b1 = pc_bloom_bit1(fp, ino);
    let b2 = pc_bloom_bit2(fp, ino);
    let w1 = b1 >> 6usize;
    let bit1 = (b1 & 63usize) as u64;
    let w2 = b2 >> 6usize;
    let bit2 = (b2 & 63usize) as u64;
    proof {
        assert((b1 >> 6usize) < 512usize) by (bit_vector) requires b1 < 32768usize;
        assert(((b1 & 63usize) as u64) < 64u64) by (bit_vector);
        assert((b2 >> 6usize) < 512usize) by (bit_vector) requires b2 < 32768usize;
        assert(((b2 & 63usize) as u64) < 64u64) by (bit_vector);
    }
    (PC_INODE_BLOOM_BITS[w1].load_relaxed() & (1u64 << bit1)) != 0
        && (PC_INODE_BLOOM_BITS[w2].load_relaxed() & (1u64 << bit2)) != 0
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pc_inode_bloom_inc(pc: &mut PageCacheState, fp: usize, ino: Ino) {
    if pc.bloom_cnt.len() < 32768usize {
        while pc.bloom_cnt.len() < 32768usize
            decreases 32768usize - pc.bloom_cnt.len(),
        {
            pc.bloom_cnt.push(0u16);
        }
    }
    let b1 = pc_bloom_bit1(fp, ino);
    let b2 = pc_bloom_bit2(fp, ino);
    let c1 = pc.bloom_cnt[b1];
    pc.bloom_cnt[b1] = c1.saturating_add(1u16);
    if c1 == 0u16 {
        let w1 = b1 >> 6usize;
        let bit1 = (b1 & 63usize) as u64;
        proof {
            assert((b1 >> 6usize) < 512usize) by (bit_vector) requires b1 < 32768usize;
            assert(((b1 & 63usize) as u64) < 64u64) by (bit_vector);
        }
        let cur = PC_INODE_BLOOM_BITS[w1].load_relaxed();
        PC_INODE_BLOOM_BITS[w1].store_relaxed(cur | (1u64 << bit1));
    }
    let c2 = pc.bloom_cnt[b2];
    pc.bloom_cnt[b2] = c2.saturating_add(1u16);
    if c2 == 0u16 {
        let w2 = b2 >> 6usize;
        let bit2 = (b2 & 63usize) as u64;
        proof {
            assert((b2 >> 6usize) < 512usize) by (bit_vector) requires b2 < 32768usize;
            assert(((b2 & 63usize) as u64) < 64u64) by (bit_vector);
        }
        let cur = PC_INODE_BLOOM_BITS[w2].load_relaxed();
        PC_INODE_BLOOM_BITS[w2].store_relaxed(cur | (1u64 << bit2));
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pc_inode_bloom_dec(pc: &mut PageCacheState, fp: usize, ino: Ino) {
    if pc.bloom_cnt.len() < 32768usize {
        return;
    }
    let b1 = pc_bloom_bit1(fp, ino);
    let b2 = pc_bloom_bit2(fp, ino);
    let n1 = pc.bloom_cnt[b1].saturating_sub(1u16);
    pc.bloom_cnt[b1] = n1;
    if n1 == 0u16 {
        let w1 = b1 >> 6usize;
        let bit1 = (b1 & 63usize) as u64;
        proof {
            assert((b1 >> 6usize) < 512usize) by (bit_vector) requires b1 < 32768usize;
            assert(((b1 & 63usize) as u64) < 64u64) by (bit_vector);
        }
        let cur = PC_INODE_BLOOM_BITS[w1].load_relaxed();
        PC_INODE_BLOOM_BITS[w1].store_relaxed(cur & !(1u64 << bit1));
    }
    let n2 = pc.bloom_cnt[b2].saturating_sub(1u16);
    pc.bloom_cnt[b2] = n2;
    if n2 == 0u16 {
        let w2 = b2 >> 6usize;
        let bit2 = (b2 & 63usize) as u64;
        proof {
            assert((b2 >> 6usize) < 512usize) by (bit_vector) requires b2 < 32768usize;
            assert(((b2 & 63usize) as u64) < 64u64) by (bit_vector);
        }
        let cur = PC_INODE_BLOOM_BITS[w2].load_relaxed();
        PC_INODE_BLOOM_BITS[w2].store_relaxed(cur & !(1u64 << bit2));
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pc_sync_dirty_atomic(pc: &PageCacheState) {
    PAGE_CACHE_DIRTY_PAGES.store_relaxed(pc.dirty_pages);
}

fn pc_fs_tag(nm: &str) -> (r: u8)
    ensures
        r <= 2,
{
    if vops::str_eq(nm, "tmpfs") || vops::str_eq(nm, "ramfs") || vops::str_eq(nm, "memfd") {
        1u8
    } else if vops::str_eq(nm, "ext4") {
        2u8
    } else {
        0u8
    }
}

fn pc_remove_space(pc: &mut PageCacheState, key: &(usize, Ino)) -> Option<AddressSpace> {
    match pc.spaces.remove(key) {
        Some(sp) => {
            pc_inode_bloom_dec(pc, key.0, key.1);
            PAGE_CACHE_TOTAL_SPACES.store_relaxed(PAGE_CACHE_TOTAL_SPACES.load_relaxed().saturating_sub(1));
            if sp.fs_tag == 1u8 {
                PAGE_CACHE_MEMFS_SPACES.store_relaxed(PAGE_CACHE_MEMFS_SPACES.load_relaxed().saturating_sub(1));
            } else if sp.fs_tag == 2u8 {
                PAGE_CACHE_EXT4_SPACES.store_relaxed(PAGE_CACHE_EXT4_SPACES.load_relaxed().saturating_sub(1));
            }
            Some(sp)
        }
        None => None,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn is_memfs_inode_cached(sb_id: usize, ino: Ino) -> bool {
    if PAGE_CACHE_MEMFS_SPACES.load_relaxed() == 0 || !pc_inode_maybe_cached(sb_id, ino) {
        return false;
    }
    PAGE_CACHE.lock_irqsave().spaces.contains_key(&(sb_id, ino))
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn is_ext4_inode_cached(sb_id: usize, ino: Ino) -> bool {
    if PAGE_CACHE_EXT4_SPACES.load_relaxed() == 0 || !pc_inode_maybe_cached(sb_id, ino) {
        return false;
    }
    PAGE_CACHE.lock_irqsave().spaces.contains_key(&(sb_id, ino))
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn is_memfs_rorun_fs(nm: &str) -> bool {
    vops::str_eq(nm, "tmpfs") || vops::str_eq(nm, "ramfs")
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn file_vma_inode_maybe_mapped(sb: usize, ino: Ino) -> bool {
    FILE_VMA_TOTAL.load_relaxed() != 0
        && FILE_VMA_HASH_CNT[pc_inode_bucket(sb, ino)].load_relaxed() != 0
        && FILE_VMA_HASH_CNT[pc_inode_bucket2(sb, ino)].load_relaxed() != 0
}

fn file_vma_track_inc(sb: usize, ino: Ino) {
    let _ = FILE_VMA_HASH_CNT[pc_inode_bucket(sb, ino)].fetch_add(1);
    let _ = FILE_VMA_HASH_CNT[pc_inode_bucket2(sb, ino)].fetch_add(1);
    {
        let mut g = FILE_VMA_INODES.lock_irqsave();
        let key = (sb, ino);
        let cur = match g.get(&key) {
            Some(&c) => c,
            None => 0u32,
        };
        g.insert(key, cur.saturating_add(1));
    }
    let _ = FILE_VMA_TOTAL.fetch_add(1);
}

fn file_vma_track_dec(sb: usize, ino: Ino) {
    {
        let mut g = FILE_VMA_INODES.lock_irqsave();
        let key = (sb, ino);
        match g.get(&key) {
            Some(&c) => {
                if c <= 1u32 {
                    let _ = g.remove(&key);
                } else {
                    g.insert(key, c - 1u32);
                }
            }
            None => {}
        }
    }
    let _ = FILE_VMA_HASH_CNT[pc_inode_bucket(sb, ino)].fetch_sub(1);
    let _ = FILE_VMA_HASH_CNT[pc_inode_bucket2(sb, ino)].fetch_sub(1);
    let _ = FILE_VMA_TOTAL.fetch_sub(1);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ro_run_inode_maybe_mapped(sb: usize, ino: Ino) -> bool {
    MEMFS_RO_RUN_TOTAL.load_relaxed() != 0
        && MEMFS_RO_RUN_CNT[pc_inode_bucket(sb, ino)].load_relaxed() != 0
        && MEMFS_RO_RUN_CNT[pc_inode_bucket2(sb, ino)].load_relaxed() != 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn has_any_ro_runs() -> bool {
    MEMFS_RO_RUN_TOTAL.load_relaxed() != 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn wr_map_inode_maybe_active(sb: usize, ino: Ino) -> bool {
    let b = pc_inode_bucket(sb, ino);
    let idx = b & 255usize;
    proof {
        assert((b & 255usize) < 256usize) by (bit_vector);
    }
    MEMFS_WR_MAP_CNT[idx].load_relaxed() != 0
}

pub fn invalidate_ro_runs(sb: usize, ino: Ino) {
    if !ro_run_inode_maybe_mapped(sb, ino) {
        return;
    }
    {
        let g = RO_RUN_INODES.lock_irqsave();
        if !g.contains_key(&(sb, ino)) {
            return;
        }
    }
    let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
    {
        let reg = MM_REGISTRY.lock_irqsave();
        let rkeys = vops::btree_keys(&*reg);
        let mut rki: usize = 0;
        while rki < rkeys.len()
            invariant 0 <= rki <= rkeys@.len(),
            decreases rkeys@.len() - rki,
        {
            if let Some(w) = reg.get(&rkeys[rki]) {
                mms.push(w.clone());
            }
            rki += 1;
        }
    }
    let mut dropped_inline: Option<RoRun> = None;
    let mut dropped_extra: Vec<RoRun> = Vec::new();
    let mut mi: usize = 0;
    while mi < mms.len()
        invariant 0 <= mi <= mms@.len(),
        decreases mms@.len() - mi,
    {
        if MEMFS_RO_RUN_TOTAL.load_relaxed() == 0 {
            break;
        }
        if let Some(m) = mms[mi].upgrade() {
            let mut g = m.lock();
            if !g.ro_runs.is_empty() {
                g.unmap_ro_runs_for_inode(sb, ino, &mut dropped_inline, &mut dropped_extra);
            }
        }
        mi += 1;
    }
    vfs::vops::drop_val(dropped_inline);
    vfs::vops::drop_val(dropped_extra);
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn fs_may_have_page_cache(fs_name: &str) -> bool {
    if PAGE_CACHE_TOTAL_SPACES.load_relaxed() == 0 {
        return false;
    }
    let tag = pc_fs_tag(fs_name);
    if tag == 1u8 {
        PAGE_CACHE_MEMFS_SPACES.load_relaxed() != 0
    } else if tag == 2u8 {
        PAGE_CACHE_EXT4_SPACES.load_relaxed() != 0
    } else {
        true
    }
}

fn pc_ensure_space(
    pc: &mut PageCacheState,
    fp: usize,
    ino: Ino,
    fs: &vfs::FsHandle,
) {
    if !pc.spaces.contains_key(&(fp, ino)) {
        let slots = pc_shadow_slots(crate::memory::total_kb() / 4);
        if pc.shadow.len() == 0 {
            pc.shadow.reserve(slots);
            while pc.shadow.len() < slots
                decreases slots - pc.shadow.len(),
            {
                pc.shadow.push(0);
            }
        }
        let tag = pc_fs_tag(fs.name());
        pc_inode_bloom_inc(pc, fp, ino);
        PAGE_CACHE_TOTAL_SPACES.store_relaxed(PAGE_CACHE_TOTAL_SPACES.load_relaxed().saturating_add(1));
        if tag == 1u8 {
            PAGE_CACHE_MEMFS_SPACES.store_relaxed(PAGE_CACHE_MEMFS_SPACES.load_relaxed().saturating_add(1));
        } else if tag == 2u8 {
            PAGE_CACHE_EXT4_SPACES.store_relaxed(PAGE_CACHE_EXT4_SPACES.load_relaxed().saturating_add(1));
        }
        pc.spaces.insert((fp, ino), AddressSpace {
            fs: fs.downgrade(),
            ino,
            fs_tag: tag,
            entries: PageCacheEntries::new(),
            dirty_count: 0,
            cached_size: None,
        });
    }
}

pub fn file_page_resident(f: &FileRef, foff: u64) -> bool {
    let key = pc_key_parts(f.fs.sb_id(), f.ino, foff);
    let in_pc = match PAGE_CACHE.lock_irqsave().spaces.get(&(key.0, key.1)) {
        Some(sp) => sp.entries.contains_key(&key.2),
        None => false,
    };
    if in_pc {
        return true;
    }
    FILE_CACHE_RESIDENT.lock_irqsave().contains(key.0, key.1, key.2)
}

pub fn evict_file_cache(fs: &vfs::FsHandle, ino: Ino, from_off: u64, end_off: u64) {
    if from_off >= end_off {
        return;
    }
    invalidate_ro_runs(fs.sb_id(), ino);
    if !fs_may_have_page_cache(fs.name()) {
        return;
    }
    let fp = fs.sb_id();
    let maybe_pc = PAGE_CACHE_TOTAL_SPACES.load_relaxed() != 0 && pc_inode_maybe_cached(fp, ino);
    let maybe_vma = file_vma_inode_maybe_mapped(fp, ino);
    if !maybe_pc && !maybe_vma {
        return;
    }
    let mut dropped: Vec<Shared<Frame>> = Vec::new();
    let mut had_space = false;
    let p_from = page_down(from_off);
    if maybe_pc {
        let mut pc = PAGE_CACHE.lock_irqsave();
        let mut keys: Vec<u64> = Vec::new();
        if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
            had_space = true;
            sp.cached_size = None;
            let ekeys = sp.entries.all_keys();
            let mut eki: usize = 0;
            while eki < ekeys.len()
                decreases ekeys@.len() - eki,
            {
                let k = ekeys[eki];
                if k >= p_from && k < end_off {
                    keys.push(k);
                }
                eki += 1;
            }
        }
        let mut ki: usize = 0;
        while ki < keys.len()
            decreases keys@.len() - ki,
        {
            let po = keys[ki];
            ki += 1;
            if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                if let Some(ent) = sp.entries.remove(&po) {
                    if ent.dirty {
                        sp.dirty_count = sp.dirty_count.saturating_sub(1);
                        pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                    }
                    if ent.active {
                        pc.active_pages = pc.active_pages.saturating_sub(1);
                    } else {
                        pc.inactive_pages = pc.inactive_pages.saturating_sub(1);
                    }
                    pc.total_pages = pc.total_pages.saturating_sub(1);
                    dropped.push(ent.frame);
                }
            }
        }
        if had_space {
            pc_sync_dirty_atomic(&*pc);
            let empty = match pc.spaces.get(&(fp, ino)) {
                Some(sp) => sp.entries.is_empty(),
                None => false,
            };
            if empty {
                let _ = pc_remove_space(&mut *pc, &(fp, ino));
            }
        }
    }
    if had_space || maybe_vma {
        let fcr_end = if p_from == 0 && end_off == u64::MAX {
            u64::MAX
        } else {
            end_off.saturating_sub(1)
        };
        FILE_CACHE_RESIDENT.lock_irqsave().evict_range(fp, ino, p_from, fcr_end);
    }
    vfs::vops::drop_val(dropped);
}

pub fn page_cache_clear_cached_size(fs: &vfs::FsHandle, ino: Ino) {
    if !fs_may_have_page_cache(fs.name()) {
        return;
    }
    let fp = fs.sb_id();
    if PAGE_CACHE_TOTAL_SPACES.load_relaxed() == 0 || !pc_inode_maybe_cached(fp, ino) {
        return;
    }
    let mut pc = PAGE_CACHE.lock_irqsave();
    if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
        sp.cached_size = None;
    }
}

pub fn punch_file_cache_and_unmap(fs: &vfs::FsHandle, ino: Ino, from_off: u64, end_off: u64) {
    if from_off >= end_off {
        return;
    }
    evict_file_cache(fs, ino, from_off, end_off);
    let fp = fs.sb_id();
    if !file_vma_inode_maybe_mapped(fp, ino) {
        return;
    }
    let has_vma = FILE_VMA_INODES.lock_irqsave().contains_key(&(fp, ino));
    if !has_vma {
        return;
    }
    let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
    let reg_opt = if crate::sched::locks_held() == 0 {
        Some(MM_REGISTRY.lock_irqsave())
    } else {
        MM_REGISTRY.try_lock_irqsave()
    };
    if let Some(reg) = reg_opt {
        let rkeys = vops::btree_keys(&*reg);
        let mut rki: usize = 0;
        while rki < rkeys.len()
            invariant 0 <= rki <= rkeys@.len(),
            decreases rkeys@.len() - rki,
        {
            if let Some(w) = reg.get(&rkeys[rki]) {
                mms.push(w.clone());
            }
            rki += 1;
        }
    }
    let p_from = page_down(from_off);
    let mut mi: usize = 0;
    while mi < mms.len()
        invariant 0 <= mi <= mms@.len(),
        decreases mms@.len() - mi,
    {
        let Some(m) = mms[mi].upgrade() else { mi += 1; continue };
        mi += 1;
        let g_opt = if crate::sched::locks_held() == 0 {
            Some(m.lock())
        } else {
            m.try_lock()
        };
        let Some(mut g) = g_opt else { continue };
        let mut doomed: PagedVec<u64> = PagedVec::new();
        {
            let vkeys = vops::btree_keys(&g.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                invariant 0 <= vki <= vkeys@.len(),
                decreases vkeys@.len() - vki,
            {
                let vk = vkeys[vki];
                vki += 1;
                let info = match g.vmas.get(&vk) {
                    Some(v) => match &v.file {
                        Some((f, off)) if f.fs.sb_id() == fp && f.ino == ino => Some((v.start, v.end, *off, v.shared)),
                        _ => None,
                    },
                    None => None,
                };
                if let Some((vs, ve, v_fstart, v_shared)) = info {
                    if vs < ve {
                        let v_fend = v_fstart.saturating_add(ve - vs);
                        let io_lo = if v_fstart > p_from { v_fstart } else { p_from };
                        let io_hi = if v_fend < end_off { v_fend } else { end_off };
                        if io_hi > io_lo {
                            let va_lo = page_down(vs.saturating_add(io_lo.saturating_sub(v_fstart)));
                            let raw_hi = vs.saturating_add(io_hi.saturating_sub(v_fstart));
                            let mut va_hi = page_down(raw_hi.saturating_add(PAGE - 1));
                            if va_hi < raw_hi || va_hi > ve {
                                va_hi = ve;
                            }
                            if va_hi > va_lo {
                                let mut cand: PagedVec<u64> = PagedVec::new();
                                g.pages.collect_keys_in_range(va_lo, va_hi, &mut cand);
                                let mut ci: usize = 0;
                                while ci < cand.len()
                                    invariant 0 <= ci <= cand.count(),
                                    decreases cand.count() - ci,
                                {
                                    let Some(&va) = cand.get(ci) else { break };
                                    ci += 1;
                                    let drop_it = if v_shared {
                                        true
                                    } else {
                                        match g.pages.get(&va) {
                                            Some(fr) => fr.3 || fr.1.is_some(),
                                            None => false,
                                        }
                                    };
                                    if drop_it {
                                        doomed.push(va);
                                    }
                                }
                                if !g.zero_pages.is_empty() {
                                    vops::btree_keys_in_range_u64(&g.zero_pages, va_lo, va_hi, &mut doomed);
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut di: usize = 0;
        while di < doomed.len()
            invariant 0 <= di <= doomed.count(),
            decreases doomed.count() - di,
        {
            let Some(&va) = doomed.get(di) else { break };
            g.unmap_frame(va);
            di += 1;
        }
    }
}

/// Update live `AddressSpace` page-cache entries after a VFS write so cached readers
/// and existing/future mappers see coherent contents.
#[verifier::exec_allows_no_decreases_clause]
pub fn sync_write_to_page_cache(fs: &vfs::FsHandle, ino: Ino, off: u64, data: &[u8]) {
    if data.is_empty() { return; }
    invalidate_ro_runs(fs.sb_id(), ino);
    if PAGE_CACHE_TOTAL_SPACES.load_relaxed() == 0 { return; }
    let fp = fs.sb_id();
    if !pc_inode_maybe_cached(fp, ino) {
        return;
    }
    let tag = pc_fs_tag(fs.name());
    if (tag == 1u8 && PAGE_CACHE_MEMFS_SPACES.load_relaxed() == 0)
        || (tag == 2u8 && PAGE_CACHE_EXT4_SPACES.load_relaxed() == 0)
    {
        return;
    }
    let first_pg = page_down(off);
    let last_pg = page_down(off.saturating_add(data.len() as u64 - 1));
    let end = off.saturating_add(data.len() as u64);
    let mut hits: Vec<(u64, Shared<Frame>)> = Vec::new();
    {
        let mut pc = PAGE_CACHE.lock_irqsave();
        let Some(sp) = pc.spaces.get_mut(&(fp, ino)) else { return };
        if let Some(csz) = sp.cached_size {
            if end > csz {
                sp.cached_size = Some(end);
            }
        }
        let keys = sp.entries.keys_in_range(first_pg, last_pg);
        let mut ki: usize = 0;
        while ki < keys.len() {
            let po = keys[ki];
            ki += 1;
            if let Some(ent) = sp.entries.get_mut(&po) {
                ent.referenced = true;
                hits.push((po, ent.frame.clone()));
            }
        }
    }
    let mut hi_idx: usize = 0;
    while hi_idx < hits.len() {
        let pg_off = hits[hi_idx].0;
        let fr = hits[hi_idx].1.clone();
        hi_idx += 1;
        let lo = if off > pg_off { off } else { pg_off };
        let pg_end = pg_off.saturating_add(PAGE);
        let hi = if end < pg_end { end } else { pg_end };
        if hi <= lo || lo < off { continue; }
        let src_start = (lo - off) as usize;
        let dst_start = (lo - pg_off) as usize;
        let len = (hi - lo) as usize;
        if src_start <= data.len() && len <= data.len() - src_start {
            fr.write_bytes(dst_start, &data[src_start..src_start + len]);
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn page_cache_read_sized(fs: &vfs::FsHandle, ino: Ino, file_size: u64, off: u64, out: &mut [u8]) -> Result<usize, i32> {
    ensure_mm_hooks();
    if out.is_empty() || off >= file_size { return Ok(0); }
    let rem_file = (file_size - off) as usize;
    let out_len = out.len();
    let to_read = if out_len < rem_file { out_len } else { rem_file };
    let fp = fs.sb_id();
    let mut done = 0usize;
    while done < to_read
        invariant
            done <= to_read,
            to_read <= out_len,
            out_len == out@.len(),
    {
        let cur_off = off.saturating_add(done as u64);
        let rem_todo_outer = to_read - done;
        let (pg_off, in_pg, take) = page_chunk(cur_off, rem_todo_outer);
        let mut miss_pages = 1usize;
        let mut hit_frames: [Option<Shared<Frame>>; 16] = [
            None, None, None, None, None, None, None, None,
            None, None, None, None, None, None, None, None,
        ];
        let mut hit_cnt: usize = 0;
        let cached: Option<Shared<Frame>> = {
            let mut pc_g = PAGE_CACHE.lock_irqsave();
            let pc = &mut *pc_g;
            if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                if let Some(ent) = sp.entries.get_mut(&pg_off) {
                    if !ent.active && ent.referenced {
                        ent.active = true;
                        pc.inactive_pages = pc.inactive_pages.saturating_sub(1);
                        pc.active_pages = pc.active_pages.saturating_add(1);
                    }
                    ent.referenced = true;
                    let fr0 = ent.frame.clone();
                    if rem_todo_outer > take {
                        hit_frames[0] = Some(fr0.clone());
                        hit_cnt = 1;
                        let span_end = cur_off.saturating_add(rem_todo_outer as u64);
                        let max_pages = ((span_end.saturating_sub(pg_off).saturating_add(PAGE - 1)) / PAGE) as usize;
                        let max_batch = if max_pages < 1 { 1usize } else if max_pages < 16 { max_pages } else { 16 };
                        while hit_cnt < max_batch
                            invariant
                                1 <= hit_cnt <= max_batch <= 16,
                            decreases max_batch - hit_cnt,
                        {
                            let npg = pg_off.saturating_add((hit_cnt as u64).saturating_mul(PAGE));
                            if npg >= file_size {
                                break;
                            }
                            if let Some(ne) = sp.entries.get_mut(&npg) {
                                if !ne.active && ne.referenced {
                                    ne.active = true;
                                    pc.inactive_pages = pc.inactive_pages.saturating_sub(1);
                                    pc.active_pages = pc.active_pages.saturating_add(1);
                                }
                                ne.referenced = true;
                                hit_frames[hit_cnt] = Some(ne.frame.clone());
                                hit_cnt += 1;
                            } else {
                                break;
                            }
                        }
                    }
                    Some(fr0)
                } else {
                    let is_disk_fs = vops::str_eq(fs.name(), "ext4") || vops::str_eq(fs.name(), "erofs");
                    let seq_ra = is_disk_fs && pg_off >= PAGE && sp.entries.contains_key(&(pg_off - PAGE));
                    if rem_todo_outer > take || seq_ra {
                        let span_end = if seq_ra {
                            file_size
                        } else {
                            cur_off.saturating_add(rem_todo_outer as u64)
                        };
                        let max_pages = ((span_end.saturating_sub(pg_off).saturating_add(PAGE - 1)) / PAGE) as usize;
                        let max_batch = if max_pages < 16 { max_pages } else { 16 };
                        while miss_pages < max_batch {
                            let npg = pg_off.saturating_add((miss_pages as u64).saturating_mul(PAGE));
                            if npg >= file_size || sp.entries.contains_key(&npg) {
                                break;
                            }
                            miss_pages += 1;
                        }
                    }
                    None
                }
            } else {
                if rem_todo_outer > take {
                    let span_end = cur_off.saturating_add(rem_todo_outer as u64);
                    let max_pages = ((span_end.saturating_sub(pg_off).saturating_add(PAGE - 1)) / PAGE) as usize;
                    let max_batch = if max_pages < 16 { max_pages } else { 16 };
                    while miss_pages < max_batch {
                        let npg = pg_off.saturating_add((miss_pages as u64).saturating_mul(PAGE));
                        if npg >= file_size {
                            break;
                        }
                        miss_pages += 1;
                    }
                }
                None
            }
        };
        if hit_cnt > 1 {
            let mut hi: usize = 0;
            while hi < hit_cnt
                invariant
                    0 <= hi <= hit_cnt <= 16,
                    done <= to_read,
                    to_read <= out_len,
                    out_len == out@.len(),
                    in_pg < PAGE as usize,
                decreases hit_cnt - hi,
            {
                if done >= to_read { break; }
                if let Some(ref hfr) = hit_frames[hi] {
                    let h_in = if hi == 0 { in_pg } else { 0usize };
                    let h_avail = PAGE as usize - h_in;
                    let h_rem = to_read - done;
                    let h_take = if h_rem < h_avail { h_rem } else { h_avail };
                    hfr.read_bytes(h_in, &mut out[done..done + h_take]);
                    done += h_take;
                } else {
                    break;
                }
                hi += 1;
            }
            continue;
        }
        if cached.is_none() && miss_pages > 1 {
            let rem_pg = if file_size > pg_off { (file_size - pg_off) as usize } else { 0 };
            let req_bytes = miss_pages.saturating_mul(PAGE as usize);
            let batch_bytes = if rem_pg < req_bytes { rem_pg } else { req_bytes };
            let direct_out = in_pg == 0 && batch_bytes <= to_read - done;
            if !direct_out && crate::memory::ZONE_FREE_PAGES.load_relaxed() <= 16384 {
                miss_pages = 1;
            }
        }
        if cached.is_none() && miss_pages > 1 {
            let rem_pg = if file_size > pg_off { (file_size - pg_off) as usize } else { 0 };
            let req_bytes = miss_pages.saturating_mul(PAGE as usize);
            let batch_bytes = if rem_pg < req_bytes { rem_pg } else { req_bytes };
            let direct_out = in_pg == 0 && batch_bytes <= to_read - done;
            let mut batch: Vec<u8> = if direct_out {
                Vec::new()
            } else {
                vops::vec_zeroed(batch_bytes)
            };
            let mut got = 0usize;
            let mut read_err: Option<i32> = None;
            let stalled = refault_begin(fs, fp, ino, pg_off, miss_pages);
            if direct_out {
                while got < batch_bytes
                    invariant
                        0 <= got <= batch_bytes,
                        done <= to_read <= out_len,
                        batch_bytes <= to_read - done,
                        out_len == out@.len(),
                {
                    let rem_b = batch_bytes - got;
                    match fs.read(ino, pg_off.saturating_add(got as u64), &mut out[done + got..done + batch_bytes]) {
                        Ok(0) => break,
                        Ok(n) => {
                            let step = if n < rem_b { n } else { rem_b };
                            got += step;
                        }
                        Err(e) => {
                            read_err = Some(e);
                            break;
                        }
                    }
                }
            } else {
                let bs = batch.as_mut_slice();
                while got < batch_bytes
                    invariant
                        0 <= got <= batch_bytes,
                        batch_bytes == bs@.len(),
                {
                    let rem_b = batch_bytes - got;
                    match fs.read(ino, pg_off.saturating_add(got as u64), &mut bs[got..batch_bytes]) {
                        Ok(0) => break,
                        Ok(n) => {
                            let step = if n < rem_b { n } else { rem_b };
                            got += step;
                        }
                        Err(e) => {
                            read_err = Some(e);
                            break;
                        }
                    }
                }
            }
            if stalled {
                crate::psi::memstall_leave();
            }
            if got == 0 {
                if done == 0 {
                    if let Some(e) = read_err {
                        return Err(e);
                    }
                }
                break;
            }
            let cache_limit = if read_err.is_some() {
                got - (got % (PAGE as usize))
            } else {
                got
            };
            if read_err.is_some() && cache_limit == 0 {
                if done == 0 {
                    if let Some(e) = read_err {
                        return Err(e);
                    }
                }
                break;
            }
            let cache_pages = (cache_limit.saturating_add(PAGE as usize - 1)) / PAGE as usize;
            let mut frames: Vec<(u64, Shared<Frame>)> = Vec::with_capacity(cache_pages);
            let mut pi: usize = 0;
            while pi < cache_pages
                invariant
                    0 <= pi <= cache_pages,
                    direct_out ==> done + cache_limit <= to_read && to_read <= out_len && out_len == out@.len(),
                    !direct_out ==> cache_limit <= batch@.len(),
            {
                let Some(fr_raw) = Frame::new_uninit_file() else { break };
                let p_off = pg_off.saturating_add((pi as u64).saturating_mul(PAGE));
                let Some(start) = pi.checked_mul(PAGE as usize) else { break };
                if start >= cache_limit { break; }
                let rem_lim = cache_limit - start;
                let plen = if rem_lim < PAGE as usize { rem_lim } else { PAGE as usize };
                if direct_out {
                    fr_raw.write_bytes(0, &out[done + start..done + start + plen]);
                } else {
                    fr_raw.write_bytes(0, &batch[start..start + plen]);
                }
                if plen < PAGE as usize {
                    fr_raw.zero_tail(plen);
                }
                frames.push((p_off, Shared::new(fr_raw)));
                pi += 1;
            }
            let mut evicted_frames: Vec<Shared<Frame>> = Vec::new();
            let mut evicted_keys: Vec<(usize, Ino, u64)> = Vec::new();
            let mut inserted_keys: Vec<u64> = Vec::with_capacity(frames.len());
            let mut overrides: Vec<(usize, Shared<Frame>)> = Vec::new();
            if !frames.is_empty() {
                let mut pc = PAGE_CACHE.lock_irqsave();
                pc_ensure_space(&mut *pc, fp, ino, fs);
                let mut fi: usize = 0;
                while fi < frames.len() {
                    let p_off = frames[fi].0;
                    let arc = frames[fi].1.clone();
                    let existing_fr = if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                        if let Some(ex) = sp.entries.get(&p_off) {
                            Some(ex.frame.clone())
                        } else {
                            sp.entries.insert(p_off, PageCacheEntry {
                                frame: arc, dirty: false, referenced: false, active: false,
                            });
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(ex_fr) = existing_fr {
                        overrides.push((fi, ex_fr));
                    } else {
                        pc.total_pages = pc.total_pages.saturating_add(1);
                        pc.inactive_pages = pc.inactive_pages.saturating_add(1);
                        inserted_keys.push(p_off);
                        pc_lru_push(&mut *pc, fp, ino, p_off, &mut evicted_frames, &mut evicted_keys);
                    }
                    fi += 1;
                }
            }
            vfs::vops::drop_val(evicted_frames);
            if !evicted_keys.is_empty() || !inserted_keys.is_empty() {
                let mut fcr = FILE_CACHE_RESIDENT.lock_irqsave();
                fcr.remove_keys(&evicted_keys);
                let mut ii: usize = 0;
                while ii < inserted_keys.len() {
                    fcr.insert(fp, ino, inserted_keys[ii]);
                    ii += 1;
                }
            }
            if direct_out {
                let mut oi: usize = 0;
                while oi < overrides.len()
                    invariant
                        0 <= oi <= overrides@.len(),
                        done <= to_read <= out_len,
                        got <= to_read - done,
                        out_len == out@.len(),
                    decreases overrides@.len() - oi,
                {
                    let pj = overrides[oi].0;
                    if let Some(start) = pj.checked_mul(PAGE as usize) {
                        if start < got {
                            let rem_g = got - start;
                            let p_take = if (PAGE as usize) < rem_g { PAGE as usize } else { rem_g };
                            let dst_off = done + start;
                            overrides[oi].1.read_bytes(0, &mut out[dst_off..dst_off + p_take]);
                        }
                    }
                    oi += 1;
                }
                done += got;
                if got < batch_bytes {
                    break;
                }
                continue;
            }
            let mut pj: usize = 0;
            while pj < cache_pages
                invariant
                    0 <= pj <= cache_pages,
                    done <= to_read,
                    to_read <= out_len,
                    out_len == out@.len(),
                    got <= batch@.len(),
                    in_pg < PAGE as usize,
            {
                if done >= to_read { break; }
                let p_start_in_pg = if pj == 0 { in_pg } else { 0 };
                let Some(pj_off) = pj.checked_mul(PAGE as usize) else { break };
                let Some(src_start) = pj_off.checked_add(p_start_in_pg) else { break };
                if src_start >= got { break; }
                let rem_pg_take = PAGE as usize - p_start_in_pg;
                let rem_todo = to_read - done;
                let rem_got = got - src_start;
                let p_take1 = if rem_pg_take < rem_todo { rem_pg_take } else { rem_todo };
                let p_take = if p_take1 < rem_got { p_take1 } else { rem_got };
                if p_take == 0 { break; }
                let mut ov_fr: Option<Shared<Frame>> = None;
                let mut oi: usize = 0;
                while oi < overrides.len() {
                    if overrides[oi].0 == pj {
                        ov_fr = Some(overrides[oi].1.clone());
                        break;
                    }
                    oi += 1;
                }
                if let Some(ex_fr) = ov_fr {
                    ex_fr.read_bytes(p_start_in_pg, &mut out[done..done + p_take]);
                } else {
                    vops::slice_copy(&mut out[done..done + p_take], &batch[src_start..src_start + p_take]);
                }
                done += p_take;
                pj += 1;
            }
            if got < batch_bytes {
                if done == 0 {
                    if let Some(e) = read_err {
                        return Err(e);
                    }
                }
                break;
            }
            continue;
        }
        let frame = if let Some(fr) = cached {
            fr
        } else if let Some(fr_raw) = Frame::new_uninit_file() {
            let mut buf = [0u8; PAGE as usize];
            let rem_file_pg = if file_size > pg_off { (file_size - pg_off) as usize } else { 0 };
            let limit = if rem_file_pg < PAGE as usize { rem_file_pg } else { PAGE as usize };
            let mut got = 0usize;
            let mut read_err: Option<i32> = None;
            let stalled = refault_begin(fs, fp, ino, pg_off, 1);
            while got < limit
                invariant
                    0 <= got <= limit,
                    limit <= PAGE as usize,
                    buf@.len() == PAGE as usize,
            {
                let rem_l = limit - got;
                match fs.read(ino, pg_off.saturating_add(got as u64), &mut buf[got..limit]) {
                    Ok(0) => break,
                    Err(e) => {
                        read_err = Some(e);
                        break;
                    }
                    Ok(n) => {
                        let step = if n < rem_l { n } else { rem_l };
                        got += step;
                    }
                }
            }
            if stalled {
                crate::psi::memstall_leave();
            }
            if let Some(e) = read_err {
                vfs::vops::drop_val(fr_raw);
                if done == 0 {
                    return Err(e);
                }
                break;
            }
            if got > 0 {
                fr_raw.write_bytes(0, &buf[..got]);
            }
            if got < PAGE as usize {
                fr_raw.zero_tail(got);
            }
            let arc = Shared::new(fr_raw);
            let mut evicted_frames: Vec<Shared<Frame>> = Vec::new();
            let mut evicted_keys: Vec<(usize, Ino, u64)> = Vec::new();
            let inserted = {
                let mut pc = PAGE_CACHE.lock_irqsave();
                pc_ensure_space(&mut *pc, fp, ino, fs);
                let hit_fr = match pc.spaces.get(&(fp, ino)) {
                    Some(sp) => match sp.entries.get(&pg_off) {
                        Some(existing) => Some(existing.frame.clone()),
                        None => None,
                    },
                    None => None,
                };
                if let Some(existing) = hit_fr {
                    existing
                } else {
                    if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                        sp.entries.insert(pg_off, PageCacheEntry {
                            frame: arc.clone(), dirty: false, referenced: false, active: false,
                        });
                    }
                    pc.total_pages = pc.total_pages.saturating_add(1);
                    pc.inactive_pages = pc.inactive_pages.saturating_add(1);
                    pc_lru_push(&mut *pc, fp, ino, pg_off, &mut evicted_frames, &mut evicted_keys);
                    arc
                }
            };
            vfs::vops::drop_val(evicted_frames);
            {
                let mut fcr = FILE_CACHE_RESIDENT.lock_irqsave();
                fcr.remove_keys(&evicted_keys);
                fcr.insert(fp, ino, pg_off);
            }
            inserted
        } else {
            let mut got = 0usize;
            let mut read_err: Option<i32> = None;
            while got < take
                invariant
                    0 <= got <= take,
                    done + take <= to_read,
                    to_read <= out_len,
                    out_len == out@.len(),
            {
                let rem_t = take - got;
                match fs.read(ino, cur_off.saturating_add(got as u64), &mut out[done + got..done + take]) {
                    Ok(0) => break,
                    Ok(n) => {
                        let step = if n < rem_t { n } else { rem_t };
                        got += step;
                    }
                    Err(e) => { read_err = Some(e); break; }
                }
            }
            done += got;
            if done == 0 {
                if let Some(e) = read_err {
                    return Err(e);
                }
            }
            if got < take {
                break;
            }
            continue;
        };
        frame.read_bytes(in_pg, &mut out[done..done + take]);
        done += take;
    }
    if done > 0 {
        crate::syscall_fs::verify_fsverity_read(fs, ino, off, done)?;
    }
    Ok(done)
}

pub fn page_cache_fsync(fs: &vfs::FsHandle, ino: Ino) -> Result<(), i32> {
    if PAGE_CACHE_DIRTY_PAGES.load_relaxed() == 0 {
        return Ok(());
    }
    let fp = fs.sb_id();
    let mut dirty_list: Vec<(u64, Shared<Frame>)> = Vec::new();
    {
        let pc = PAGE_CACHE.lock_irqsave();
        let Some(sp) = pc.spaces.get(&(fp, ino)) else { return Ok(()) };
        if sp.dirty_count == 0 { return Ok(()); }
        let ekeys = sp.entries.all_keys();
        let mut eki: usize = 0;
        while eki < ekeys.len()
            decreases ekeys@.len() - eki,
        {
            let po = ekeys[eki];
            if let Some(e) = sp.entries.get(&po) {
                if e.dirty {
                    dirty_list.push((po, e.frame.clone()));
                }
            }
            eki += 1;
        }
    }
    if dirty_list.is_empty() { return Ok(()); }
    let file_size = fs.getattr(ino)?.size;
    let mut buf = [0u8; PAGE as usize];
    let mut di: usize = 0;
    while di < dirty_list.len()
        decreases dirty_list@.len() - di,
    {
        let po = dirty_list[di].0;
        if po < file_size {
            let rem = (file_size - po) as usize;
            let n = if rem < PAGE as usize { rem } else { PAGE as usize };
            dirty_list[di].1.read_bytes(0, &mut buf[..n]);
            fs.write(ino, po, &buf[..n])?;
        }
        di += 1;
    }
    let mut pc_g = PAGE_CACHE.lock_irqsave();
    let pc = &mut *pc_g;
    if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
        let mut dj: usize = 0;
        while dj < dirty_list.len()
            decreases dirty_list@.len() - dj,
        {
            let po = dirty_list[dj].0;
            if let Some(ent) = sp.entries.get_mut(&po) {
                if ent.dirty && Shared::strong_count(&ent.frame) <= 2 {
                    ent.dirty = false;
                    sp.dirty_count = sp.dirty_count.saturating_sub(1);
                    pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                }
            }
            dj += 1;
        }
    }
    pc_sync_dirty_atomic(pc);
    Ok(())
}

pub fn page_cache_sync_all() -> usize {
    let mut dropped_dead: Vec<Shared<Frame>> = Vec::new();
    let work: Vec<(usize, Ino, u64, vfs::FsHandle, Shared<Frame>)> = {
        let mut pc_g = PAGE_CACHE.lock_irqsave();
        let pc = &mut *pc_g;
        let mut dead_keys: Vec<(usize, Ino)> = Vec::new();
        let mut out: Vec<(usize, Ino, u64, vfs::FsHandle, Shared<Frame>)> = Vec::new();
        {
            let skeys = vops::btree_keys(&pc.spaces);
            let mut ski: usize = 0;
            while ski < skeys.len()
                decreases skeys@.len() - ski,
            {
                let (fp, ino) = skeys[ski];
                if let Some(sp) = pc.spaces.get(&(fp, ino)) {
                    if let Some(fs) = sp.fs.upgrade() {
                        let ekeys = sp.entries.all_keys();
                        let mut eki: usize = 0;
                        while eki < ekeys.len()
                            decreases ekeys@.len() - eki,
                        {
                            let po = ekeys[eki];
                            if let Some(ent) = sp.entries.get(&po) {
                                if ent.dirty {
                                    out.push((fp, ino, po, fs.clone(), ent.frame.clone()));
                                }
                            }
                            eki += 1;
                        }
                    } else {
                        dead_keys.push((fp, ino));
                    }
                }
                ski += 1;
            }
        }
        if !dead_keys.is_empty() {
            let mut dead_set: BTreeMap<(usize, Ino), ()> = BTreeMap::new();
            let mut di: usize = 0;
            while di < dead_keys.len()
                decreases dead_keys@.len() - di,
            {
                let k = dead_keys[di];
                dead_set.insert(k, ());
                if let Some(mut sp) = pc_remove_space(&mut *pc, &k) {
                    pc.dirty_pages = pc.dirty_pages.saturating_sub(sp.dirty_count);
                    let ekeys = sp.entries.all_keys();
                    let mut ei: usize = 0;
                    while ei < ekeys.len()
                        decreases ekeys.len() - ei,
                    {
                        if let Some(ent) = sp.entries.remove(&ekeys[ei]) {
                            if ent.active {
                                pc.active_pages = pc.active_pages.saturating_sub(1);
                            } else {
                                pc.inactive_pages = pc.inactive_pages.saturating_sub(1);
                            }
                            pc.total_pages = pc.total_pages.saturating_sub(1);
                            dropped_dead.push(ent.frame);
                        }
                        ei = ei + 1;
                    }
                }
                di += 1;
            }
            let mut keep = PageCacheLru::new();
            while let Some((f, i, po)) = pc.lru.pop_front()
                decreases pc.lru.count,
            {
                if !dead_set.contains_key(&(f, i)) {
                    keep.push_back((f, i, po));
                }
            }
            pc.lru = keep;
            let mut keep_m = PageCacheLru::new();
            while let Some((f, i, po)) = pc.mapped_lru.pop_front()
                decreases pc.mapped_lru.count,
            {
                if !dead_set.contains_key(&(f, i)) {
                    keep_m.push_back((f, i, po));
                }
            }
            pc.mapped_lru = keep_m;
            pc_sync_dirty_atomic(pc);
        }
        out
    };
    vfs::vops::drop_val(dropped_dead);
    let mut synced = 0usize;
    let mut buf = [0u8; PAGE as usize];
    let mut wi: usize = 0;
    while wi < work.len()
        decreases work@.len() - wi,
    {
        let fp = work[wi].0;
        let ino = work[wi].1;
        let po = work[wi].2;
        let attr = match work[wi].3.getattr(ino) {
            Ok(a) => a,
            Err(_) => { wi += 1; continue; }
        };
        if po >= attr.size { wi += 1; continue; }
        let rem = (attr.size - po) as usize;
        let n = if rem < PAGE as usize { rem } else { PAGE as usize };
        work[wi].4.read_bytes(0, &mut buf[..n]);
        if work[wi].3.write(ino, po, &buf[..n]).is_ok() {
            synced = synced.saturating_add(1);
            let mut pc = PAGE_CACHE.lock_irqsave();
            if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                if let Some(ent) = sp.entries.get_mut(&po) {
                    if ent.dirty && Shared::strong_count(&ent.frame) <= 2 {
                        ent.dirty = false;
                        sp.dirty_count = sp.dirty_count.saturating_sub(1);
                        pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                        pc_sync_dirty_atomic(&*pc);
                    }
                }
            }
        }
        wi += 1;
    }
    synced
}

pub fn page_cache_flush_evict_fs(fp: usize, flush_fs: Option<&vfs::FsHandle>, evict: bool) {
    if let Some(fs) = flush_fs {
        let dirty_work: Vec<(Ino, u64, Shared<Frame>)> = {
            let pc = PAGE_CACHE.lock_irqsave();
            let mut out: Vec<(Ino, u64, Shared<Frame>)> = Vec::new();
            let skeys = vops::btree_keys(&pc.spaces);
            let mut ski: usize = 0;
            while ski < skeys.len()
                decreases skeys@.len() - ski,
            {
                let (kfp, ino) = skeys[ski];
                if kfp == fp {
                    if let Some(sp) = pc.spaces.get(&(kfp, ino)) {
                        let ekeys = sp.entries.all_keys();
                        let mut eki: usize = 0;
                        while eki < ekeys.len()
                            decreases ekeys@.len() - eki,
                        {
                            let po = ekeys[eki];
                            if let Some(ent) = sp.entries.get(&po) {
                                if ent.dirty {
                                    out.push((ino, po, ent.frame.clone()));
                                }
                            }
                            eki += 1;
                        }
                    }
                }
                ski += 1;
            }
            out
        };
        if !dirty_work.is_empty() {
            let mut buf = [0u8; PAGE as usize];
            let mut flushed: Vec<(Ino, u64)> = Vec::new();
            let mut wi: usize = 0;
            while wi < dirty_work.len()
                decreases dirty_work@.len() - wi,
            {
                let ino = dirty_work[wi].0;
                let po = dirty_work[wi].1;
                let attr = match fs.getattr(ino) {
                    Ok(a) => a,
                    Err(_) => { wi += 1; continue; }
                };
                if po >= attr.size {
                    if !evict { flushed.push((ino, po)); }
                    wi += 1;
                    continue;
                }
                let rem = (attr.size - po) as usize;
                let n = if rem < PAGE as usize { rem } else { PAGE as usize };
                dirty_work[wi].2.read_bytes(0, &mut buf[..n]);
                if fs.write(ino, po, &buf[..n]).is_ok() && !evict {
                    flushed.push((ino, po));
                }
                wi += 1;
            }
            if !evict && !flushed.is_empty() {
                let mut pc_g = PAGE_CACHE.lock_irqsave();
                let pc = &mut *pc_g;
                let mut fi: usize = 0;
                while fi < flushed.len()
                    decreases flushed@.len() - fi,
                {
                    let (ino, po) = flushed[fi];
                    if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                        if let Some(ent) = sp.entries.get_mut(&po) {
                            if ent.dirty && Shared::strong_count(&ent.frame) <= 2 {
                                ent.dirty = false;
                                sp.dirty_count = sp.dirty_count.saturating_sub(1);
                                pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                            }
                        }
                    }
                    fi += 1;
                }
                pc_sync_dirty_atomic(pc);
            }
        }
    }
    if evict {
        FILE_CACHE_RESIDENT.lock_irqsave().evict_sb(fp);
        let mut dropped: Vec<Shared<Frame>> = Vec::new();
        {
            let mut pc_g = PAGE_CACHE.lock_irqsave();
            let pc = &mut *pc_g;
            let mut keys: Vec<(usize, Ino)> = Vec::new();
            {
                let skeys = vops::btree_keys(&pc.spaces);
                let mut ski: usize = 0;
                while ski < skeys.len()
                    decreases skeys@.len() - ski,
                {
                    let k = skeys[ski];
                    if k.0 == fp { keys.push(k); }
                    ski += 1;
                }
            }
            if !keys.is_empty() {
                let mut ki: usize = 0;
                while ki < keys.len()
                    decreases keys@.len() - ki,
                {
                    if let Some(mut sp) = pc_remove_space(&mut *pc, &keys[ki]) {
                        pc.dirty_pages = pc.dirty_pages.saturating_sub(sp.dirty_count);
                        let ekeys = sp.entries.all_keys();
                        let mut ei: usize = 0;
                        while ei < ekeys.len()
                            decreases ekeys.len() - ei,
                        {
                            if let Some(ent) = sp.entries.remove(&ekeys[ei]) {
                                if ent.active {
                                    pc.active_pages = pc.active_pages.saturating_sub(1);
                                } else {
                                    pc.inactive_pages = pc.inactive_pages.saturating_sub(1);
                                }
                                pc.total_pages = pc.total_pages.saturating_sub(1);
                                dropped.push(ent.frame);
                            }
                            ei = ei + 1;
                        }
                    }
                    ki += 1;
                }
                let mut keep = PageCacheLru::new();
                while let Some((f, i, po)) = pc.lru.pop_front()
                    decreases pc.lru.count,
                {
                    if f != fp {
                        keep.push_back((f, i, po));
                    }
                }
                pc.lru = keep;
                let mut keep_m = PageCacheLru::new();
                while let Some((f, i, po)) = pc.mapped_lru.pop_front()
                    decreases pc.mapped_lru.count,
                {
                    if f != fp {
                        keep_m.push_back((f, i, po));
                    }
                }
                pc.mapped_lru = keep_m;
                pc_sync_dirty_atomic(pc);
            }
        }
        vfs::vops::drop_val(dropped);
    }
}

pub fn page_cache_truncate(fs: &vfs::FsHandle, ino: Ino, new_size: u64) {
    invalidate_ro_runs(fs.sb_id(), ino);
    if !fs_may_have_page_cache(fs.name()) {
        return;
    }
    let fp = fs.sb_id();
    let maybe_pc = PAGE_CACHE_TOTAL_SPACES.load_relaxed() != 0 && pc_inode_maybe_cached(fp, ino);
    let maybe_vma = file_vma_inode_maybe_mapped(fp, ino);
    if !maybe_pc && !maybe_vma {
        return;
    }
    let aligned = page_down(new_size.saturating_add(PAGE - 1));
    let mut dropped: Vec<Shared<Frame>> = Vec::new();
    let mut had_space = false;
    let tail_zero: Option<(Shared<Frame>, usize)> = if maybe_pc {
        let mut pc = PAGE_CACHE.lock_irqsave();
        let tz = if (new_size & (PAGE - 1)) != 0 {
            let last_po = page_down(new_size);
            match pc.spaces.get(&(fp, ino)) {
                Some(sp) => match sp.entries.get(&last_po) {
                    Some(ent) => Some((ent.frame.clone(), (new_size & (PAGE - 1)) as usize)),
                    None => None,
                },
                None => None,
            }
        } else { None };
        let mut rm_keys: Vec<u64> = Vec::new();
        if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
            had_space = true;
            sp.cached_size = Some(new_size);
            let ekeys = sp.entries.all_keys();
            let mut eki: usize = 0;
            while eki < ekeys.len()
                decreases ekeys@.len() - eki,
            {
                let k = ekeys[eki];
                if k >= aligned { rm_keys.push(k); }
                eki += 1;
            }
        }
        let mut ri: usize = 0;
        while ri < rm_keys.len()
            decreases rm_keys@.len() - ri,
        {
            let po = rm_keys[ri];
            if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                if let Some(ent) = sp.entries.remove(&po) {
                    if ent.dirty {
                        sp.dirty_count = sp.dirty_count.saturating_sub(1);
                        pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                    }
                    if ent.active {
                        pc.active_pages = pc.active_pages.saturating_sub(1);
                    } else {
                        pc.inactive_pages = pc.inactive_pages.saturating_sub(1);
                    }
                    pc.total_pages = pc.total_pages.saturating_sub(1);
                    dropped.push(ent.frame);
                }
            }
            ri += 1;
        }
        if had_space {
            pc_sync_dirty_atomic(&*pc);
            let empty = match pc.spaces.get(&(fp, ino)) {
                Some(sp) => sp.entries.is_empty(),
                None => false,
            };
            if empty {
                let _ = pc_remove_space(&mut *pc, &(fp, ino));
            }
        }
        tz
    } else {
        None
    };
    if had_space || maybe_vma {
        FILE_CACHE_RESIDENT.lock_irqsave().evict_range(fp, ino, aligned, u64::MAX);
    }
    if let Some((fr, tail_off)) = tail_zero {
        if tail_off <= PAGE as usize {
            fr.write_bytes(tail_off, &ZERO_PAGE_BUF[..(PAGE as usize - tail_off)]);
        }
    }
    vfs::vops::drop_val(dropped);
    let has_vma = maybe_vma && {
        let g = FILE_VMA_INODES.lock_irqsave();
        g.contains_key(&(fp, ino))
    };
    if !has_vma {
        return;
    }
    let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
    if let Some(reg) = MM_REGISTRY.try_lock_irqsave() {
        let rkeys = vops::btree_keys(&*reg);
        let mut rki: usize = 0;
        while rki < rkeys.len()
            decreases rkeys@.len() - rki,
        {
            if let Some(w) = reg.get(&rkeys[rki]) {
                mms.push(w.clone());
            }
            rki += 1;
        }
    }
    let mut mi: usize = 0;
    while mi < mms.len()
        decreases mms@.len() - mi,
    {
        let Some(m) = mms[mi].upgrade() else { mi += 1; continue };
        mi += 1;
        let Some(mut g) = m.try_lock() else { continue };
        let mut doomed: Vec<u64> = Vec::new();
        {
            let vkeys = vops::btree_keys(&g.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                decreases vkeys@.len() - vki,
            {
                let vk = vkeys[vki];
                vki += 1;
                let info = match g.vmas.get(&vk) {
                    Some(v) => match &v.file {
                        Some((f, off)) if f.fs.sb_id() == fp && f.ino == ino => Some((v.start, v.end, *off)),
                        _ => None,
                    },
                    None => None,
                };
                if let Some((vs, ve, off)) = info {
                    if vs < ve {
                        let mut va = vs;
                        while va < ve
                            invariant
                                vs <= va <= ve,
                            decreases ve - va,
                        {
                            if off.saturating_add(va - vs) >= aligned && g.pages.contains_key(&va) {
                                doomed.push(va);
                            }
                            match va.checked_add(PAGE) {
                                Some(nxt) if nxt < ve => { va = nxt; }
                                _ => break,
                            }
                        }
                    }
                }
            }
        }
        let mut di: usize = 0;
        while di < doomed.len()
            decreases doomed@.len() - di,
        {
            g.unmap_frame(doomed[di]);
            di += 1;
        }
    }
}

enum ReclaimAct {
    RemoveClean,
    Demote,
    MoveMapped,
    FlushDirty(vfs::FsHandle, Shared<Frame>),
    Gone,
}

/// Pages reclaimed in one go: the lists of what was evicted then fit in one
/// page each. Memory is short here, so they must not grow.
const RECLAIM_BATCH: usize = 128;
const RECLAIM_EVICT_MAX: usize = 160;
/// Progress enough to end a reclaim that would have to take pages in use.
const RECLAIM_ENOUGH: usize = 256;
/// Most pages an allocation asks for: its thread waits for them (8 MB).
const RECLAIM_ALLOC_MAX: usize = 2048;

pub fn page_cache_reclaim(target: usize) -> (reclaimed: usize)
    ensures
        target == 0 ==> reclaimed == 0,
{
    let mut reclaimed: usize = 0;
    let mut rounds: usize = 0;
    while reclaimed < target && rounds < 65536
        invariant
            target == 0 ==> reclaimed == 0,
        decreases 65536 - rounds,
    {
        rounds += 1;
        let rem = target - reclaimed;
        let want = if rem < RECLAIM_BATCH { rem } else { RECLAIM_BATCH };
        let (got, evicted) = page_cache_reclaim_batch(want);
        reclaimed = reclaimed.saturating_add(got);
        // A batch that evicts nothing found nothing left to evict.
        if evicted == 0 && got == 0 {
            break;
        }
    }
    reclaimed
}

/// Returns pages given back to the allocator, and page-cache entries evicted.
fn page_cache_reclaim_batch(target: usize) -> (r: (usize, usize))
    ensures
        target == 0 ==> r == (0usize, 0usize),
{
    if target == 0 { return (0, 0); }
    let lru_cap = pc_lru_cap(pc_max_pages());
    let mut reclaimed = 0usize;
    let mut scanned: u64 = 0;
    let mut freed: Vec<Shared<Frame>> = Vec::with_capacity(RECLAIM_EVICT_MAX);
    let mut evicted_keys: Vec<(usize, Ino, u64)> = Vec::with_capacity(RECLAIM_EVICT_MAX);
    let mut flush_list: Vec<(usize, Ino, u64, vfs::FsHandle, Shared<Frame>)> = Vec::new();
    let pc_guard = if crate::sched::locks_held() == 0 {
        Some(PAGE_CACHE.lock_irqsave())
    } else {
        PAGE_CACHE.try_lock_irqsave()
    };
    if let Some(mut pc) = pc_guard {
        let max_total = pc.lru.len();
        let max_scan1 = if max_total < 16384 { max_total } else { 16384 };
        let t4 = target.saturating_mul(4);
        let live_budget = if t4 > 32 { t4 } else { 32 };
        let mut live_seen = 0usize;
        let mut li: usize = 0;
        while li < max_scan1
            invariant
                0 <= li <= max_scan1,
            decreases max_scan1 - li,
        {
            li += 1;
            if reclaimed >= target || live_seen >= live_budget || evicted_keys.len() >= RECLAIM_EVICT_MAX { break; }
            let Some((fp, ino, po)) = pc.lru.pop_front() else { break };
            let act = match pc.spaces.get_mut(&(fp, ino)) {
                None => ReclaimAct::Gone,
                Some(sp) => match sp.entries.get_mut(&po) {
                    None => ReclaimAct::Gone,
                    Some(ent) => {
                        if Shared::strong_count(&ent.frame) > 1 {
                            ReclaimAct::MoveMapped
                        } else if sp.fs.strong_count() == 0 {
                            ReclaimAct::RemoveClean
                        } else if ent.referenced {
                            ent.referenced = false;
                            if ent.active { ent.active = false; pc.active_pages = pc.active_pages.saturating_sub(1); pc.inactive_pages = pc.inactive_pages.saturating_add(1); }
                            ReclaimAct::Demote
                        } else if !ent.dirty {
                            ReclaimAct::RemoveClean
                        } else if flush_list.len() < 16 {
                            if let Some(fs) = sp.fs.upgrade() {
                                ReclaimAct::FlushDirty(fs, ent.frame.clone())
                            } else {
                                ReclaimAct::RemoveClean
                            }
                        } else {
                            ReclaimAct::Demote
                        }
                    }
                }
            };
            if !matches!(act, ReclaimAct::Gone | ReclaimAct::MoveMapped) {
                live_seen += 1;
            }
            scanned = scanned.saturating_add(1);
            match act {
                ReclaimAct::Gone => {}
                ReclaimAct::MoveMapped => {
                    if pc.mapped_lru.len() < lru_cap {
                        pc.mapped_lru.push_back((fp, ino, po));
                    }
                }
                ReclaimAct::Demote => pc.lru.push_back((fp, ino, po)),
                ReclaimAct::FlushDirty(fs, fr) => {
                    flush_list.push((fp, ino, po, fs, fr));
                    pc.lru.push_back((fp, ino, po));
                }
                ReclaimAct::RemoveClean => {
                    let remove_sp = {
                        let pc = &mut *pc;
                        if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                            if let Some(ent) = sp.entries.remove(&po) {
                                if ent.dirty {
                                    sp.dirty_count = sp.dirty_count.saturating_sub(1);
                                    pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                                    PAGE_CACHE_DIRTY_PAGES.store_relaxed(pc.dirty_pages);
                                }
                                if ent.active { pc.active_pages = pc.active_pages.saturating_sub(1); } else { pc.inactive_pages = pc.inactive_pages.saturating_sub(1); }
                                pc.total_pages = pc.total_pages.saturating_sub(1);
                                let is_buddy = ent.frame.2.is_none();
                                freed.push(ent.frame);
                                evicted_keys.push((fp, ino, po));
                                if is_buddy { reclaimed += 1; }
                            }
                            sp.entries.is_empty()
                        } else { false }
                    };
                    if remove_sp { let _ = pc_remove_space(&mut *pc, &(fp, ino)); }
                    pc_shadow_note(&mut *pc, fp, ino, po);
                }
            }
        }
    }
    vfs::vops::drop_val(freed);
    if reclaimed < target {
        let mut chunk: usize = 0;
        let mut lru_empty = false;
        while chunk < 32 && reclaimed < target && !lru_empty && evicted_keys.len() < RECLAIM_EVICT_MAX
            invariant
                0usize <= chunk <= 32usize,
            decreases 32usize - chunk,
        {
            chunk += 1;
            let mut freed2: Vec<Shared<Frame>> = Vec::new();
            let pc_guard2 = if crate::sched::locks_held() == 0 {
                Some(PAGE_CACHE.lock_irqsave())
            } else {
                PAGE_CACHE.try_lock_irqsave()
            };
            if let Some(mut pc) = pc_guard2 {
                let max_total2 = pc.lru.len();
                if max_total2 == 0 {
                    lru_empty = true;
                } else {
                    let max_scan2 = if max_total2 < 16384 { max_total2 } else { 16384 };
                    let mut li2: usize = 0;
                    while li2 < max_scan2 && reclaimed < target && evicted_keys.len() < RECLAIM_EVICT_MAX
                        invariant
                            0 <= li2 <= max_scan2,
                        decreases max_scan2 - li2,
                    {
                        li2 += 1;
                        scanned = scanned.saturating_add(1);
                        let Some((fp, ino, po)) = pc.lru.pop_front() else {
                            lru_empty = true;
                            break;
                        };
                        let act = match pc.spaces.get(&(fp, ino)) {
                            None => ReclaimAct::Gone,
                            Some(sp) => match sp.entries.get(&po) {
                                None => ReclaimAct::Gone,
                                Some(ent) => {
                                    if Shared::strong_count(&ent.frame) > 1 {
                                        ReclaimAct::MoveMapped
                                    } else if !ent.dirty {
                                        ReclaimAct::RemoveClean
                                    } else if flush_list.len() < 16 {
                                        if let Some(fs) = sp.fs.upgrade() {
                                            ReclaimAct::FlushDirty(fs, ent.frame.clone())
                                        } else {
                                            ReclaimAct::RemoveClean
                                        }
                                    } else {
                                        ReclaimAct::Demote
                                    }
                                }
                            }
                        };
                        match act {
                            ReclaimAct::Gone => {}
                            ReclaimAct::MoveMapped => {
                                if pc.mapped_lru.len() < lru_cap {
                                    pc.mapped_lru.push_back((fp, ino, po));
                                }
                            }
                            ReclaimAct::Demote => pc.lru.push_back((fp, ino, po)),
                            ReclaimAct::FlushDirty(fs, fr) => {
                                flush_list.push((fp, ino, po, fs, fr));
                                pc.lru.push_back((fp, ino, po));
                            }
                            ReclaimAct::RemoveClean => {
                                let remove_sp = {
                                    let pc = &mut *pc;
                                    if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                                        if let Some(ent) = sp.entries.remove(&po) {
                                            if ent.dirty {
                                                sp.dirty_count = sp.dirty_count.saturating_sub(1);
                                                pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                                                PAGE_CACHE_DIRTY_PAGES.store_relaxed(pc.dirty_pages);
                                            }
                                            if ent.active { pc.active_pages = pc.active_pages.saturating_sub(1); } else { pc.inactive_pages = pc.inactive_pages.saturating_sub(1); }
                                            pc.total_pages = pc.total_pages.saturating_sub(1);
                                            let is_buddy = ent.frame.2.is_none();
                                            freed2.push(ent.frame);
                                            evicted_keys.push((fp, ino, po));
                                            if is_buddy { reclaimed += 1; }
                                        }
                                        sp.entries.is_empty()
                                    } else { false }
                                };
                                if remove_sp { let _ = pc_remove_space(&mut *pc, &(fp, ino)); }
                                pc_shadow_note(&mut *pc, fp, ino, po);
                            }
                        }
                    }
                    if pc.lru.len() == 0 {
                        lru_empty = true;
                    }
                }
            } else {
                lru_empty = true;
            }
            vfs::vops::drop_val(freed2);
        }
    }
    if reclaimed < target {
        let mut freed3: Vec<Shared<Frame>> = Vec::new();
        let pc_guard3 = if crate::sched::locks_held() == 0 {
            Some(PAGE_CACHE.lock_irqsave())
        } else {
            PAGE_CACHE.try_lock_irqsave()
        };
        if let Some(mut pc) = pc_guard3 {
            let max_m = pc.mapped_lru.len();
            // the list goes round, so the next batch goes on from here
            let max_scan3 = if max_m < 4096 { max_m } else { 4096 };
            let mut li3: usize = 0;
            while li3 < max_scan3 && reclaimed < target && evicted_keys.len() < RECLAIM_EVICT_MAX
                invariant
                    0 <= li3 <= max_scan3,
                decreases max_scan3 - li3,
            {
                li3 += 1;
                scanned = scanned.saturating_add(1);
                let Some((fp, ino, po)) = pc.mapped_lru.pop_front() else { break };
                let act = match pc.spaces.get(&(fp, ino)) {
                    None => ReclaimAct::Gone,
                    Some(sp) => match sp.entries.get(&po) {
                        None => ReclaimAct::Gone,
                        Some(ent) => {
                            if Shared::strong_count(&ent.frame) > 1 {
                                ReclaimAct::MoveMapped
                            } else if !ent.dirty {
                                ReclaimAct::RemoveClean
                            } else if flush_list.len() < 16 {
                                if let Some(fs) = sp.fs.upgrade() {
                                    ReclaimAct::FlushDirty(fs, ent.frame.clone())
                                } else {
                                    ReclaimAct::RemoveClean
                                }
                            } else {
                                ReclaimAct::Demote
                            }
                        }
                    }
                };
                match act {
                    ReclaimAct::Gone => {}
                    ReclaimAct::MoveMapped => pc.mapped_lru.push_back((fp, ino, po)),
                    ReclaimAct::Demote => pc.lru.push_back((fp, ino, po)),
                    ReclaimAct::FlushDirty(fs, fr) => {
                        flush_list.push((fp, ino, po, fs, fr));
                        pc.lru.push_back((fp, ino, po));
                    }
                    ReclaimAct::RemoveClean => {
                        let remove_sp = {
                            let pc = &mut *pc;
                            if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                                if let Some(ent) = sp.entries.remove(&po) {
                                    if ent.dirty {
                                        sp.dirty_count = sp.dirty_count.saturating_sub(1);
                                        pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                                        PAGE_CACHE_DIRTY_PAGES.store_relaxed(pc.dirty_pages);
                                    }
                                    if ent.active { pc.active_pages = pc.active_pages.saturating_sub(1); } else { pc.inactive_pages = pc.inactive_pages.saturating_sub(1); }
                                    pc.total_pages = pc.total_pages.saturating_sub(1);
                                    let is_buddy = ent.frame.2.is_none();
                                    freed3.push(ent.frame);
                                    evicted_keys.push((fp, ino, po));
                                    if is_buddy { reclaimed += 1; }
                                }
                                sp.entries.is_empty()
                            } else { false }
                        };
                        if remove_sp { let _ = pc_remove_space(&mut *pc, &(fp, ino)); }
                        pc_shadow_note(&mut *pc, fp, ino, po);
                    }
                }
            }
        }
        vfs::vops::drop_val(freed3);
    }
    if !evicted_keys.is_empty() {
        if let Some(mut fcr) = FILE_CACHE_RESIDENT.try_lock_irqsave() {
            fcr.remove_keys(&evicted_keys);
        }
    }
    if !flush_list.is_empty() && reclaimed < target {
        let mut buf = [0u8; PAGE as usize];
        let mut fi: usize = 0;
        while fi < flush_list.len()
            decreases flush_list@.len() - fi,
        {
            let fp = flush_list[fi].0;
            let ino = flush_list[fi].1;
            let po = flush_list[fi].2;
            if let Ok(a) = flush_list[fi].3.getattr(ino) {
                if po < a.size {
                    let rem = (a.size - po) as usize;
                    let n = if rem < PAGE as usize { rem } else { PAGE as usize };
                    flush_list[fi].4.read_bytes(0, &mut buf[..n]);
                    if flush_list[fi].3.write(ino, po, &buf[..n]).is_ok() {
                        let mut drop_fr: Option<Shared<Frame>> = None;
                        if let Some(mut pc_g) = PAGE_CACHE.try_lock_irqsave() {
                            let pc = &mut *pc_g;
                            let remove_sp = if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                                let unshared_entry = match sp.entries.get(&po) {
                                    Some(e) => Shared::strong_count(&e.frame) == 1,
                                    None => false,
                                };
                                if unshared_entry {
                                    if let Some(ent) = sp.entries.remove(&po) {
                                        if ent.dirty { sp.dirty_count = sp.dirty_count.saturating_sub(1); pc.dirty_pages = pc.dirty_pages.saturating_sub(1); }
                                        if ent.active { pc.active_pages = pc.active_pages.saturating_sub(1); } else { pc.inactive_pages = pc.inactive_pages.saturating_sub(1); }
                                        pc.total_pages = pc.total_pages.saturating_sub(1);
                                        let is_buddy = ent.frame.2.is_none();
                                        drop_fr = Some(ent.frame);
                                        if is_buddy { reclaimed = reclaimed.saturating_add(1); }
                                    }
                                } else if let Some(ent) = sp.entries.get_mut(&po) {
                                    if ent.dirty && Shared::strong_count(&ent.frame) <= 2 { ent.dirty = false; sp.dirty_count = sp.dirty_count.saturating_sub(1); pc.dirty_pages = pc.dirty_pages.saturating_sub(1); }
                                }
                                sp.entries.is_empty()
                            } else { false };
                            pc_sync_dirty_atomic(pc);
                            if remove_sp { let _ = pc_remove_space(&mut *pc, &(fp, ino)); }
                        }
                        vfs::vops::drop_val(drop_fr);
                    }
                }
            }
            fi += 1;
        }
    }
    let _ = VM_EVENTS.pgscan.fetch_add(scanned);
    let _ = VM_EVENTS.pgsteal.fetch_add(evicted_keys.len() as u64);
    (reclaimed, evicted_keys.len())
}

fn reclaim_mm_anon_pages(g: &mut Mm, target: usize, reclaimed: &mut usize, buf: &mut [u8; PAGE as usize]) {
    if g.mlockall_flags != 0 || g.uffd.is_some() || *reclaimed >= target {
        return;
    }
    let limit = target - *reclaimed;
    let mut cand: Vec<u64> = Vec::new();
    let mut pkeys: PagedVec<u64> = PagedVec::new();
    g.pages.collect_all_keys(&mut pkeys);
    let mut pki: usize = 0;
    while pki < pkeys.len()
        invariant
            0 <= pki <= pkeys.count(),
        decreases pkeys.count() - pki,
    {
        if cand.len() >= limit { break; }
        let Some(&va) = pkeys.get(pki) else { break };
        pki += 1;
        let eligible_sc = match g.pages.get_with_rc(&va) {
            Some((_, sc)) => sc == 1,
            None => false,
        };
        if eligible_sc {
            let elig = match g.find(va) {
                Some(v) => !v.shared && !v.locked && !v.hugetlb && v.special.is_none() && v.file.is_none(),
                None => false,
            };
            if elig {
                cand.push(va);
            }
        }
    }
    let mut ci: usize = 0;
    while ci < cand.len()
        invariant
            0 <= ci <= cand@.len(),
        decreases cand@.len() - ci,
    {
        let va = cand[ci];
        ci += 1;
        let _ = VM_EVENTS.pgscan.fetch_add(1);
        let Some(fr) = g.pages.get(&va).cloned() else { continue };
        let Some(v) = g.find(va) else { continue };
        let v_prot = v.prot;
        let root_pa = g.pt.root_pa();
        // Quiesce concurrent CPU writers before reading frame contents for swap-out.
        let _ = crate::memory::with_zone!(|z| g.pt.unmap_page(z, va));
        tlb_flush_page(va, root_pa);
        fr.read_bytes(0, buf);
        let Some(swap_pte) = crate::zram::swap_alloc_out(buf) else {
            let _ = crate::memory::with_zone!(|z| {
                g.pt.map(z, va, fr.pa(), PAGE, user_attrs(v_prot))
            });
            tlb_flush_page(va, root_pa);
            break;
        };
        let ok = crate::memory::with_zone!(|z| g.pt.write_l3_raw(z, va, swap_pte));
        if ok {
            tlb_flush_page(va, root_pa);
            if let Some(old_fr) = g.pages_remove(va) {
                rmap_remove_entry(old_fr.0, g.id, va);
                vfs::vops::drop_val(old_fr);
                *reclaimed = reclaimed.saturating_add(1);
                let _ = VM_EVENTS.pgsteal.fetch_add(1);
                if g.cg_owner_pid != 0 && g.cg_charged_bytes >= PAGE {
                    g.cg_charged_bytes -= PAGE;
                    crate::cgroup::uncharge_anon(g.cg_owner_pid, PAGE);
                }
            }
            swap_ref_inc(swap_pte);
            g.swap_pages.insert(va, swap_pte);
        } else {
            crate::zram::swap_slot_io(swap_pte, None, true);
            let _ = crate::memory::with_zone!(|z| {
                g.pt.map(z, va, fr.pa(), PAGE, user_attrs(v_prot))
            });
            tlb_flush_page(va, root_pa);
        }
    }
}

pub fn reclaim_pages(target: usize) -> usize {
    if crate::sched::locks_held() > 0 { return 0; }
    if RECLAIM_IN_PROGRESS.swap(true) { return 0; }
    crate::trace::on_direct_reclaim(true, target as u64);
    crate::psi::memstall_enter();
    let reclaimed = reclaim_pages_inner(target);
    crate::psi::memstall_leave();
    if reclaimed > 0 {
        crate::memory::drain_all_pcp();
    }
    crate::trace::on_direct_reclaim(false, reclaimed as u64);
    if reclaimed == 0 {
        RECLAIM_BACKOFF_UNTIL_NS.store_relaxed(crate::time::now_ns().saturating_add(50_000_000));
    } else {
        RECLAIM_BACKOFF_UNTIL_NS.store_relaxed(0);
    }
    RECLAIM_IN_PROGRESS.store(false);
    reclaimed
}

pub fn handle_cgroup_mem_high() {
    let Some(p) = crate::process::current_process() else { return; };
    let over = p.cg_mem_high_over.swap(0);
    if over == 0 {
        return;
    }
    let lim = p.cg_mem_high_limit.load_relaxed();
    if crate::sched::locks_held() == 0 && crate::sched::preempt_count() == 0 {
        let pages = over / PAGE;
        let goal = if pages < 4 { 4 } else if pages > 32 { 32 } else { pages as usize };
        let _ = reclaim_pages(goal);
        if !crate::signal::fatal_pending_for_current() {
            let delay = crate::cgroup::mem_high_delay_ns(over, lim);
            crate::cgroup::sleep_mem_high(delay);
        }
    }
}

fn page_cache_evict_keys(keys: &Vec<(usize, Ino, u64)>, target: usize) -> usize {
    if keys.is_empty() || target == 0 {
        return 0;
    }
    let mut reclaimed = 0usize;
    let mut freed: Vec<Shared<Frame>> = Vec::new();
    let mut evicted_keys: Vec<(usize, Ino, u64)> = Vec::new();
    let pc_guard = if crate::sched::locks_held() == 0 {
        Some(PAGE_CACHE.lock_irqsave())
    } else {
        PAGE_CACHE.try_lock_irqsave()
    };
    if let Some(mut pc) = pc_guard {
        let mut ki: usize = 0;
        while ki < keys.len() && reclaimed < target
            invariant
                0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            let (fp, ino, po) = keys[ki];
            ki += 1;
            let can_evict = match pc.spaces.get(&(fp, ino)) {
                Some(sp) => match sp.entries.get(&po) {
                    Some(ent) => !ent.dirty && Shared::strong_count(&ent.frame) == 1,
                    None => false,
                },
                None => false,
            };
            if can_evict {
                let remove_sp = {
                    let pc_m = &mut *pc;
                    if let Some(sp) = pc_m.spaces.get_mut(&(fp, ino)) {
                        if let Some(ent) = sp.entries.remove(&po) {
                            if ent.active {
                                pc_m.active_pages = pc_m.active_pages.saturating_sub(1);
                            } else {
                                pc_m.inactive_pages = pc_m.inactive_pages.saturating_sub(1);
                            }
                            pc_m.total_pages = pc_m.total_pages.saturating_sub(1);
                            freed.push(ent.frame);
                            evicted_keys.push((fp, ino, po));
                            reclaimed = reclaimed.saturating_add(1);
                        }
                        sp.entries.is_empty()
                    } else {
                        false
                    }
                };
                if remove_sp {
                    let _ = pc_remove_space(&mut *pc, &(fp, ino));
                }
                pc_shadow_note(&mut *pc, fp, ino, po);
            }
        }
    }
    if !evicted_keys.is_empty() {
        let _ = VM_EVENTS.pgsteal.fetch_add(evicted_keys.len() as u64);
        if let Some(mut fcr) = FILE_CACHE_RESIDENT.try_lock_irqsave() {
            fcr.remove_keys(&evicted_keys);
        }
    }
    vfs::vops::drop_val(freed);
    reclaimed
}

/// `ptep_test_and_clear_young()`: was the page at `va` used since the last look?
/// If so, the entry now there. The caller holds the mm lock, and flushes the
/// TLB when it is done.
fn leaf_clear_young(pt: &PageTables, va: u64) -> (r: Option<u64>)
    ensures
        r matches Some(d) ==> !mm::pgtable::spec_desc_af(d),
{
    let (zb, znp, zva) = crate::memory::zone_geom();
    if let Some(l3) = pt.find_l3_table_geom(zb, znp, zva, va) {
        if let Some(d) = mm::pgtable::desc_make_old(pt.read_l3_entry_geom(zb, znp, zva, l3, va)) {
            pt.write_l3_entry_geom(zb, znp, zva, l3, va, d);
            return Some(d);
        }
    }
    None
}

/// An access flag fault: marks the page at `va` used, and returns the entry
/// now there. None if the fault was not one.
fn leaf_set_young(pt: &PageTables, va: u64) -> (r: Option<u64>)
    ensures
        r matches Some(d) ==> mm::pgtable::spec_desc_af(d),
{
    let (zb, znp, zva) = crate::memory::zone_geom();
    if let Some(l3) = pt.find_l3_table_geom(zb, znp, zva, va) {
        if let Some(d) = mm::pgtable::desc_make_young(pt.read_l3_entry_geom(zb, znp, zva, l3, va)) {
            pt.write_l3_entry_geom(zb, znp, zva, l3, va, d);
            crate::sysreg::barrier_dsb_ishst_isb();
            return Some(d);
        }
    }
    None
}

/// Pages found in use that one pass over a process passes by before it stops.
const RECLAIM_YOUNG_MAX: usize = 4096;

/// Unmaps clean file pages. With `second_chance`, one that was used since the
/// last look stays, and is only marked: a page in constant use is never taken.
fn reclaim_mm_clean_file_pass(
    g: &mut Mm,
    max_unmap: usize,
    only_single: bool,
    second_chance: bool,
    evict_keys: &mut Vec<(usize, Ino, u64)>,
) -> usize {
    if g.mlockall_flags != 0 || g.file_mapped_pages == 0 || max_unmap == 0 {
        return 0;
    }
    let mut unmapped: usize = 0;
    // go on from where the last pass stopped, then once round
    let first = g.reclaim_cursor;
    let mut cursor: u64 = first;
    let mut wrapped = first == 0;
    let mut last_fp: usize = 0;
    let mut last_ino: Ino = 0;
    let mut last_valid = false;
    let mut last_ok = false;
    let mut batch_va = [0u64; 64];
    let mut batch_fp = [0usize; 64];
    let mut batch_ino = [0u64; 64];
    let mut batch_po = [0u64; 64];
    let mut dropped_frames: Vec<Shared<Frame>> = Vec::new();
    let mut cg_uncharge_total: u64 = 0;
    let mut young: usize = 0;
    let mut step: usize = 0;
    while step < 4096 && unmapped < max_unmap && young < RECLAIM_YOUNG_MAX
        invariant
            0 <= step <= 4096,
            batch_va@.len() == 64,
            batch_fp@.len() == 64,
            batch_ino@.len() == 64,
            batch_po@.len() == 64,
        decreases 4096usize - step,
    {
        step += 1;
        let (scan, sc_n) = g.pages.collect_keys_from(cursor);
        if sc_n == 0 || (wrapped && first > 0 && cursor >= first) {
            if wrapped {
                cursor = 0;
                break;
            }
            wrapped = true;
            cursor = 0;
            continue;
        }
        let mut bn: usize = 0;
        let mut pki: usize = 0;
        while pki < sc_n && unmapped.saturating_add(bn) < max_unmap
            invariant
                0 <= pki <= sc_n <= 64,
                bn <= 64,
                scan@.len() == 64,
                batch_va@.len() == 64,
                batch_fp@.len() == 64,
                batch_ino@.len() == 64,
                batch_po@.len() == 64,
            decreases sc_n - pki,
        {
            let va = scan[pki];
            pki += 1;
            let frame_ok = match g.pages.get_with_rc(&va) {
                Some((fr, sc)) => fr.3 && fr.1.is_none() && fr.2.is_none() && (!only_single || sc <= 2),
                None => false,
            };
            if !frame_ok {
                continue;
            }
            let cand_info = match g.find(va) {
                Some(v) => {
                    if !v.locked && !v.hugetlb && v.special.is_none()
                        && (!v.shared || (v.prot & PROT_WRITE) == 0)
                    {
                        match &v.file {
                            Some((fref, voff)) => {
                                let fp = fref.fs.sb_id();
                                let ino = fref.ino;
                                let po = voff.saturating_add(va.saturating_sub(v.start));
                                let fnm = fref.fs.name();
                                let ok = if last_valid && last_fp == fp && last_ino == ino {
                                    last_ok
                                } else {
                                    let res = if vops::str_eq(fnm, "erofs") {
                                        true
                                    } else if vops::str_eq(fnm, "ext4") {
                                        match fref.fs.getattr(ino) {
                                            Ok(a) => a.nlink > 0,
                                            Err(_) => false,
                                        }
                                    } else {
                                        false
                                    };
                                    last_fp = fp;
                                    last_ino = ino;
                                    last_valid = true;
                                    last_ok = res;
                                    res
                                };
                                if ok { Some((fp, ino, po)) } else { None }
                            }
                            None => None,
                        }
                    } else {
                        None
                    }
                }
                None => None,
            };
            if let Some((fp, ino, po)) = cand_info {
                if second_chance && leaf_clear_young(&g.pt, va).is_some() {
                    young = young.saturating_add(1);
                } else if bn < 64 {
                    batch_va[bn] = va;
                    batch_fp[bn] = fp;
                    batch_ino[bn] = ino;
                    batch_po[bn] = po;
                    bn += 1;
                }
            }
        }
        let mut unmap_vas = [0u64; 64];
        let mut unmap_n: usize = 0;
        let mut bi: usize = 0;
        while bi < bn
            invariant
                0 <= bi <= bn <= 64,
                0 <= unmap_n <= 64,
                batch_va@.len() == 64,
                batch_fp@.len() == 64,
                batch_ino@.len() == 64,
                batch_po@.len() == 64,
                unmap_vas@.len() == 64,
            decreases bn - bi,
        {
            let bva = batch_va[bi];
            if !g.thp_blocks.is_empty() && !g.thp_split_if_needed(bva) {
                bi += 1;
                continue;
            }
            if let Some(f) = g.pages_remove(bva) {
                let sc_raw = Shared::strong_count(&f);
                let sc = if sc_raw > 1 { sc_raw } else { 1 };
                let _ = cow_unmap_refcount_step(sc);
                rmap_remove_entry(f.0, g.id, bva);
                if unmap_n < 64 {
                    unmap_vas[unmap_n] = bva;
                    unmap_n += 1;
                }
                dropped_frames.push(f);
                if g.cg_charged_bytes >= PAGE && g.cg_owner_pid != 0 {
                    g.cg_charged_bytes -= PAGE;
                    cg_uncharge_total = cg_uncharge_total.saturating_add(PAGE);
                }
            }
            if evict_keys.len() < 16384 {
                evict_keys.push((batch_fp[bi], batch_ino[bi], batch_po[bi]));
            }
            unmapped = unmapped.saturating_add(1);
            bi += 1;
        }
        if unmap_n > 0 {
            let (_, znp_chk, _) = crate::memory::zone_geom();
            if znp_chk > 0 {
                pt_unmap_slice_lockless(&mut g.pt, &unmap_vas[..unmap_n]);
            } else {
                let mut ui: usize = 0;
                while ui < unmap_n
                    invariant
                        0 <= ui <= unmap_n <= 64,
                        unmap_vas@.len() == 64,
                    decreases unmap_n - ui,
                {
                    let uva = unmap_vas[ui];
                    crate::memory::with_zone!(|z| g.pt.unmap_page(z, uva));
                    ui += 1;
                }
            }
        }
        // pki stops early when the budget is spent; the rest is for the next pass
        let last_va = if pki > 0 { scan[pki - 1] } else { scan[sc_n - 1] };
        if last_va >= u64::MAX - PAGE {
            break;
        }
        let next_c = last_va.saturating_add(PAGE);
        if next_c <= cursor {
            break;
        }
        cursor = next_c;
    }
    g.reclaim_cursor = cursor;
    if young > 0 {
        g.aged = true;
    }
    // Also after clearing flags alone: a page the TLB still knows gets none.
    if unmapped > 0 || young > 0 {
        tlb_flush_asid(g.pt.root_pa());
    }
    vfs::vops::drop_val(dropped_frames);
    if cg_uncharge_total > 0 && g.cg_owner_pid != 0 {
        crate::cgroup::uncharge_anon(g.cg_owner_pid, cg_uncharge_total);
    }
    unmapped
}

fn reclaim_clean_mapped_file_pages(target: usize) -> usize {
    if target == 0 || NR_FILE_MAPPED.load_relaxed() == 0 {
        return 0;
    }
    let cur_pid = match crate::process::current_process() {
        Some(p) => p.pid,
        None => 0,
    };
    let mut procs: Vec<Arc<crate::process::Process>> = Vec::new();
    if let Some(pg) = crate::process::PROCS.try_lock_irqsave() {
        let pkeys = vops::btree_keys(&*pg);
        let mut pki: usize = 0;
        while pki < pkeys.len()
            invariant
                0 <= pki <= pkeys@.len(),
            decreases pkeys@.len() - pki,
        {
            if let Some(p) = pg.get(&pkeys[pki]) {
                procs.push(p.clone());
            }
            pki += 1;
        }
    }
    let mut bg_mms: Vec<MmRef> = Vec::new();
    let mut other_mms: Vec<MmRef> = Vec::new();
    let mut own_mm: Option<MmRef> = None;
    let mut pi: usize = 0;
    while pi < procs.len()
        invariant
            0 <= pi <= procs@.len(),
        decreases procs@.len() - pi,
    {
        let p = &procs[pi];
        pi += 1;
        if p.exiting.load() || p.zombie.load() {
            continue;
        }
        let adj = p.oom_score_adj.load();
        let pm = p.mm.lock_irqsave().clone();
        if p.pid == cur_pid {
            own_mm = Some(pm);
        } else if adj > 0 {
            bg_mms.push(pm);
        } else {
            other_mms.push(pm);
        }
    }
    // The caller's own pages last: it may be the only one with any.
    if let Some(pm) = own_mm {
        other_mms.push(pm);
    }
    let start = RECLAIM_MM_START.fetch_add(1) as usize;
    let mut reclaimed: usize = 0;
    let mut evict_keys: Vec<(usize, Ino, u64)> = Vec::new();
    let mut pass: usize = 0;
    // Three rounds of four passes: two take what was not used since the last
    // look, and only if they found next to nothing, the third takes any page.
    while pass < 12 && reclaimed < target
        invariant
            0 <= pass <= 12,
        decreases 12usize - pass,
    {
        if pass >= 4 && pass % 4 == 0 && reclaimed >= RECLAIM_ENOUGH {
            break;
        }
        let second_chance = pass < 8;
        let only_single = pass % 4 < 2;
        let use_bg = (pass % 2) == 0;
        let list = if use_bg { &bg_mms } else { &other_mms };
        let per_pass_budget = if only_single {
            (target - reclaimed).saturating_mul(2)
        } else {
            let b = (target - reclaimed).saturating_mul(4);
            if b > 16384 { 16384 } else { b }
        };
        let mut unmapped_this: usize = 0;
        let mut mi: usize = 0;
        while mi < list.len() && unmapped_this < per_pass_budget
            invariant
                0 <= mi <= list@.len(),
            decreases list@.len() - mi,
        {
            // a different process first each time
            let m = &list[start.wrapping_add(mi) % list.len()];
            mi += 1;
            if let Some(mut g) = m.try_lock() {
                let rem = per_pass_budget - unmapped_this;
                let cap_mm = if only_single { rem } else if rem > 2048 { 2048 } else { rem };
                let u = reclaim_mm_clean_file_pass(&mut g, cap_mm, only_single, second_chance, &mut evict_keys);
                unmapped_this = unmapped_this.saturating_add(u);
                let _ = VM_EVENTS.pgscan.fetch_add(u as u64);
            }
        }
        if !evict_keys.is_empty() {
            let got = page_cache_evict_keys(&evict_keys, target - reclaimed);
            reclaimed = reclaimed.saturating_add(got);
            if reclaimed >= target || only_single {
                evict_keys.clear();
            }
        }
        pass += 1;
    }
    if reclaimed < target && !evict_keys.is_empty() {
        reclaimed = reclaimed.saturating_add(page_cache_evict_keys(&evict_keys, target - reclaimed));
    }
    reclaimed
}

fn reclaim_pages_inner(target: usize) -> usize {
    let mut reclaimed: usize = 0;
    let total_kb = crate::memory::total_kb();
    let (_, _, buf_kb) = crate::memory::meminfo_split();
    if total_kb > 0 && buf_kb > total_kb / 8 {
        let fs_share = target / 2;
        if fs_share > 0 {
            let free_pre = crate::memory::ZONE_FREE_PAGES.load();
            let fs_ev = crate::storage::shrink_mounted_fs_caches(fs_share);
            let dm_ev = if fs_ev < fs_share {
                crate::dm::shrink_caches(fs_share.saturating_sub(fs_ev))
            } else {
                0
            };
            if fs_ev > 0 || dm_ev > 0 {
                crate::memory::drain_all_pcp();
                let gained = crate::memory::ZONE_FREE_PAGES.load().saturating_sub(free_pre);
                reclaimed = reclaimed.saturating_add(gained);
            }
        }
    }
    if reclaimed < target {
        reclaimed = reclaimed.saturating_add(page_cache_reclaim(target.saturating_sub(reclaimed)));
    }
    if reclaimed >= target {
        return reclaimed;
    }
    {
        let rem = target.saturating_sub(reclaimed);
        let free_pre = crate::memory::ZONE_FREE_PAGES.load();
        let fs_ev = crate::storage::shrink_mounted_fs_caches(rem);
        let dm_ev = if fs_ev < rem {
            crate::dm::shrink_caches(rem.saturating_sub(fs_ev))
        } else {
            0
        };
        if fs_ev > 0 || dm_ev > 0 {
            crate::memory::drain_all_pcp();
            let gained = crate::memory::ZONE_FREE_PAGES.load().saturating_sub(free_pre);
            reclaimed = reclaimed.saturating_add(gained);
        }
    }
    // Pages nobody maps go first. While there are any, those that programs
    // run from stay: taking them too made every app wait for the disk.
    if reclaimed >= target || reclaimed >= RECLAIM_ENOUGH {
        return reclaimed;
    }
    reclaimed = reclaimed.saturating_add(reclaim_clean_mapped_file_pages(target.saturating_sub(reclaimed)));
    if reclaimed >= target {
        return reclaimed;
    }
    if crate::zram::swap_totals_kb().1 < 4 {
        return reclaimed;
    }
    let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
    if let Some(reg) = MM_REGISTRY.try_lock_irqsave() {
        let rkeys = vfs::vops::btree_keys(&*reg);
        let mut rki: usize = 0;
        while rki < rkeys.len()
            invariant
                0 <= rki <= rkeys@.len(),
            decreases rkeys@.len() - rki,
        {
            let rk = rkeys[rki];
            rki += 1;
            if let Some(w) = reg.get(&rk) {
                mms.push(w.clone());
            }
        }
    }
    let mut buf = [0u8; PAGE as usize];
    let mut mi: usize = 0;
    while mi < mms.len()
        invariant
            0 <= mi <= mms@.len(),
        decreases mms@.len() - mi,
    {
        if reclaimed >= target { break; }
        let Some(m) = mms[mi].upgrade() else { mi += 1; continue };
        mi += 1;
        let Some(mut g) = m.try_lock() else { continue };
        reclaim_mm_anon_pages(&mut g, target, &mut reclaimed, &mut buf);
    }
    reclaimed
}

pub fn check_overcommit(add_kb: u64, noreserve: bool) -> bool {
    if add_kb == 0 {
        return true;
    }
    let fast_mode = OVERCOMMIT_MODE_FAST.load_relaxed();
    if fast_mode == OVERCOMMIT_ALWAYS {
        return true;
    }
    let total_kb = crate::memory::total_kb() as u64;
    if total_kb == 0 {
        return true;
    }
    if fast_mode == OVERCOMMIT_GUESS && (noreserve || add_kb <= total_kb) {
        return true;
    }
    let oc = *OVERCOMMIT_SYSCTL.lock_irqsave();
    if noreserve && oc.mode != OVERCOMMIT_NEVER {
        return true;
    }
    let swap_kb = crate::zram::swap_totals_kb().0;
    let committed_kb = TOTAL_COMMITTED_PAGES.load().saturating_mul(4);
    overcommit_allowed(oc.mode, add_kb, committed_kb, total_kb, swap_kb, oc.ratio, oc.kbytes)
}

pub fn sysctl_overcommit(which: u32, write: Option<&[u8]>) -> vfs::Result<String> {
    if let Some(raw) = write {
        if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
        let val = parse_u64_ascii(raw).ok_or(vfs::errno::EINVAL)?;
        let mut g = OVERCOMMIT_SYSCTL.lock_irqsave();
        if !g.set(which, val) {
            return Err(vfs::errno::EINVAL);
        }
        if which == 0 {
            OVERCOMMIT_MODE_FAST.store(g.mode);
        } else if which == 1 {
            OVERCOMMIT_RATIO_FAST.store(g.ratio);
        } else {
            OVERCOMMIT_KBYTES_FAST.store(g.kbytes);
        }
        return Ok(String::new());
    }
    let mut s = String::new();
    vops::push_dec_u64(&mut s, OVERCOMMIT_SYSCTL.lock_irqsave().get(which));
    s.push('\n');
    Ok(s)
}

pub fn thp_sysctl(which: u32, write: Option<&[u8]>) -> vfs::Result<String> {
    if let Some(raw) = write {
        if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
        if !vops::is_valid_utf8(raw) { return Err(vfs::errno::EINVAL); }
        let tb = vops::bytes_trim(raw);
        let mut st = THP_SYSCTL.lock_irqsave();
        match which {
            0 => {
                let nv = if vops::bytes_eq(tb, b"always") {
                    THP_ALWAYS
                } else if vops::bytes_eq(tb, b"madvise") {
                    THP_MADVISE
                } else if vops::bytes_eq(tb, b"never") {
                    THP_NEVER
                } else {
                    return Err(vfs::errno::EINVAL);
                };
                st.enabled = nv;
                THP_ENABLED_FAST.store_relaxed(nv);
            }
            1 => st.defrag = if vops::bytes_eq(tb, b"always") {
                THP_DEFRAG_ALWAYS
            } else if vops::bytes_eq(tb, b"defer") {
                THP_DEFRAG_DEFER
            } else if vops::bytes_eq(tb, b"defer+madvise") {
                THP_DEFRAG_DEFER_MADVISE
            } else if vops::bytes_eq(tb, b"madvise") {
                THP_DEFRAG_MADVISE
            } else if vops::bytes_eq(tb, b"never") {
                THP_DEFRAG_NEVER
            } else {
                return Err(vfs::errno::EINVAL);
            },
            _ => return Err(vfs::errno::EINVAL),
        }
        return Ok(String::new());
    }
    let st = THP_SYSCTL.lock_irqsave();
    Ok(match which {
        0 => String::from(match st.enabled {
            0 => "[always] madvise never\n",
            1 => "always [madvise] never\n",
            _ => "always madvise [never]\n",
        }),
        1 => String::from(match st.defrag {
            0 => "[always] defer defer+madvise madvise never\n",
            1 => "always [defer] defer+madvise madvise never\n",
            2 => "always defer [defer+madvise] madvise never\n",
            3 => "always defer defer+madvise [madvise] never\n",
            _ => "always defer defer+madvise madvise [never]\n",
        }),
        2 => {
            let mut s = String::new();
            vops::push_dec_u64(&mut s, st.pmd_size);
            s.push('\n');
            s
        }
        _ => {
            let mut s = String::from("anon_alloc ");
            vops::push_dec_u64(&mut s, st.anon_alloc);
            s.push_str("\nanon_fallback ");
            vops::push_dec_u64(&mut s, st.anon_fallback);
            s.push_str("\nanon_split ");
            vops::push_dec_u64(&mut s, st.anon_split);
            s.push_str("\nanon_collapse ");
            vops::push_dec_u64(&mut s, st.anon_collapse);
            s.push('\n');
            s
        }
    })
}

fn ksm_vma_is_mergeable(v: &Vma, adv: u32) -> bool {
    v.file.is_none() && !v.shared && v.special.is_none() && (adv & ADV_MERGEABLE) != 0
}

fn ksm_unmerge_all() {
    let _scan_guard = KSM_SCAN_LOCK.lock();
    let mut buf = vops::vec_zeroed(PAGE as usize);
    let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
    if let Some(reg) = MM_REGISTRY.try_lock_irqsave() {
        let rkeys = vops::btree_keys(&*reg);
        let mut rki: usize = 0;
        while rki < rkeys.len()
            decreases rkeys@.len() - rki,
        {
            if let Some(w) = reg.get(&rkeys[rki]) {
                mms.push(w.clone());
            }
            rki += 1;
        }
    }
    let mut batch: Vec<(u64, u32, Shared<Frame>)> = Vec::with_capacity(256);
    let mut mi: usize = 0;
    while mi < mms.len()
        decreases mms@.len() - mi,
    {
        let Some(m) = mms[mi].upgrade() else { mi += 1; continue };
        mi += 1;
        let mut vmas: Vec<(u64, u64, u32)> = Vec::new();
        if let Some(g) = m.try_lock() {
            let vkeys = vops::btree_keys(&g.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                decreases vkeys@.len() - vki,
            {
                let k = vkeys[vki];
                if let Some(v) = g.vmas.get(&k) {
                    let adv = match g.vma_advice.get(&k) { Some(&a) => a, None => 0 };
                    if ksm_vma_is_mergeable(v, adv) {
                        vmas.push((v.start, v.end, v.prot));
                    }
                }
                vki += 1;
            }
        } else {
            continue;
        }
        let mut vi: usize = 0;
        while vi < vmas.len()
            decreases vmas@.len() - vi,
        {
            let (s, e, prot) = vmas[vi];
            vi += 1;
            if s >= e { continue; }
            let mut cursor = s;
            while cursor < e
                invariant
                    s <= cursor <= e,
                decreases e - cursor,
            {
                batch.clear();
                let mut oom = false;
                {
                    let Some(mut g) = m.try_lock() else { break };
                    let mut last_va: Option<u64> = None;
                    {
                        let mut pkeys: PagedVec<u64> = PagedVec::new();
                        g.pages.collect_all_keys(&mut pkeys);
                        let mut pki: usize = 0;
                        while pki < pkeys.len()
                            decreases pkeys.count() - pki,
                        {
                            let Some(&va) = pkeys.get(pki) else { break };
                            pki += 1;
                            if va < cursor || va >= e { continue; }
                            last_va = Some(va);
                            if let Some((fr, sc)) = g.pages.get_with_rc(&va) {
                                if fr.1.is_none() && sc > 1 {
                                    batch.push((va, prot, fr.clone()));
                                    if batch.len() >= 256 {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    cursor = match last_va {
                        Some(v) => match v.checked_add(PAGE) {
                            Some(nxt) if nxt > cursor && nxt < e => nxt,
                            _ => e,
                        },
                        None => e,
                    };
                    let mut bi: usize = 0;
                    while bi < batch.len()
                        decreases batch@.len() - bi,
                    {
                        let va = batch[bi].0;
                        let vp = batch[bi].1;
                        let Some(nf) = Frame::new_zeroed() else {
                            oom = true;
                            break;
                        };
                        batch[bi].2.read_bytes(0, buf.as_mut_slice());
                        nf.write_bytes(0, buf.as_slice());
                        let _ = g.map_frame_ex(va, Shared::new(nf), vp, (vp & PROT_EXEC) != 0);
                        bi += 1;
                    }
                    batch.clear();
                }
                if oom {
                    break;
                }
                crate::sched::cond_resched();
            }
        }
    }
    let mut k = KSM_SYSCTL.lock_irqsave();
    k.pages_shared = 0;
    k.pages_sharing = 0;
    k.pages_unshared = 0;
    k.pages_volatile = 0;
}

struct KsmGroup {
    count: u64,
    canon: Option<Shared<Frame>>,
    needs_merge: bool,
    first_mm_va: (u64, u64),
}

fn ksm_count_total_cands(mms: &Vec<WeakShared<Mutex<Mm>>>) -> usize {
    let mut total_cands = 0usize;
    let mut mi: usize = 0;
    while mi < mms.len()
        invariant 0 <= mi <= mms@.len(),
        decreases mms@.len() - mi,
    {
        let Some(m) = mms[mi].upgrade() else { mi += 1; continue };
        mi += 1;
        let Some(g) = m.try_lock() else { continue };
        let vkeys = vfs::vops::btree_keys(&g.vmas);
        let mut pkeys: PagedVec<u64> = PagedVec::new();
        g.pages.collect_all_keys(&mut pkeys);
        let mut vki: usize = 0;
        while vki < vkeys.len()
            invariant 0 <= vki <= vkeys@.len(),
            decreases vkeys@.len() - vki,
        {
            let k = vkeys[vki];
            vki += 1;
            let Some(v) = g.vmas.get(&k) else { continue };
            let adv = match g.vma_advice.get(&k) { Some(&a) => a, None => 0 };
            if ksm_vma_is_mergeable(v, adv) {
                let mut pki: usize = 0;
                while pki < pkeys.len()
                    invariant 0 <= pki <= pkeys.count(),
                    decreases pkeys.count() - pki,
                {
                    let Some(&pva) = pkeys.get(pki) else { break };
                    pki += 1;
                    if pva >= v.start && pva < v.end {
                        total_cands = total_cands.saturating_add(1);
                    }
                }
            }
        }
    }
    total_cands
}

fn ksm_scan_pass1(
    mms: &Vec<WeakShared<Mutex<Mm>>>,
    smart_scan: u32,
    smart_skip: &mut BTreeMap<(u64, u64), (u32, u32)>,
    ksm_canons: &mut BTreeMap<usize, ()>,
    pfn_hash: &mut BTreeMap<usize, u64>,
    groups: &mut BTreeMap<u64, KsmGroup>,
    b1: &mut [u8; PAGE as usize],
    skipped_cnt: &mut u64,
    skipped_unshared: &mut u64,
) {
    let mut mi1: usize = 0;
    while mi1 < mms.len()
        invariant 0 <= mi1 <= mms@.len(),
        decreases mms@.len() - mi1,
    {
        let Some(m) = mms[mi1].upgrade() else { mi1 += 1; continue };
        mi1 += 1;
        if mi1 > 1 {
            crate::sched::yield_current();
        }
        let Some(g) = m.try_lock() else { continue };
        let mm_id = g.id;
        let vkeys = vfs::vops::btree_keys(&g.vmas);
        let mut pkeys: PagedVec<u64> = PagedVec::new();
        g.pages.collect_all_keys(&mut pkeys);
        let mut vki: usize = 0;
        while vki < vkeys.len()
            invariant 0 <= vki <= vkeys@.len(),
            decreases vkeys@.len() - vki,
        {
            let k = vkeys[vki];
            vki += 1;
            let Some(v) = g.vmas.get(&k) else { continue };
            let adv = match g.vma_advice.get(&k) { Some(&a) => a, None => 0 };
            if !ksm_vma_is_mergeable(v, adv) {
                continue;
            }
            let mut pki: usize = 0;
            while pki < pkeys.len()
                invariant 0 <= pki <= pkeys.count(),
                decreases pkeys.count() - pki,
            {
                let Some(&va) = pkeys.get(pki) else { break };
                pki += 1;
                if va < v.start || va >= v.end { continue; }
                let Some((fr, sc)) = g.pages.get_with_rc(&va) else { continue };
                if fr.is_file_backed() { continue; }
                if smart_scan != 0 && sc == 1 {
                    if let Some(st) = smart_skip.get_mut(&(mm_id, va)) {
                        if st.1 > 0 {
                            st.1 -= 1;
                            *skipped_cnt = skipped_cnt.saturating_add(1);
                            *skipped_unshared = skipped_unshared.saturating_add(1);
                            continue;
                        }
                    }
                }
                let h = if sc > 1 {
                    if let Some(&cached) = pfn_hash.get(&fr.0) {
                        cached
                    } else {
                        fr.read_bytes(0, b1);
                        let computed = hash_page_4k(b1).0;
                        pfn_hash.insert(fr.0, computed);
                        computed
                    }
                } else {
                    fr.read_bytes(0, b1);
                    hash_page_4k(b1).0
                };
                match groups.get_mut(&h) {
                    Some(gr) => {
                        gr.count = gr.count.saturating_add(1);
                        if gr.canon.is_none() {
                            if sc > 1 && ksm_canons.contains_key(&fr.0) {
                                gr.canon = Some(fr.clone());
                            } else if let Some(nf) = Frame::new_zeroed() {
                                fr.read_bytes(0, b1);
                                nf.write_bytes(0, b1);
                                let arc = Shared::new(nf);
                                ksm_canons.insert(arc.0, ());
                                gr.canon = Some(arc);
                                gr.needs_merge = true;
                            }
                        } else if let Some(ref c) = gr.canon {
                            if c.0 != fr.0 {
                                gr.needs_merge = true;
                            }
                        }
                    }
                    None => {
                        let canon = if sc > 1 && ksm_canons.contains_key(&fr.0) {
                            Some(fr.clone())
                        } else {
                            None
                        };
                        groups.insert(h, KsmGroup {
                            count: 1,
                            canon,
                            needs_merge: false,
                            first_mm_va: (mm_id, va),
                        });
                    }
                }
            }
        }
        vfs::vops::drop_val(g);
        crate::sched::cond_resched();
    }
}

fn ksm_scan_pass2(
    mms: &Vec<WeakShared<Mutex<Mm>>>,
    pfn_hash: &mut BTreeMap<usize, u64>,
    groups: &BTreeMap<u64, KsmGroup>,
    b1: &mut [u8; PAGE as usize],
    b2: &mut [u8; PAGE as usize],
) {
    let mut batch: Vec<(u64, u32, Shared<Frame>)> = Vec::with_capacity(256);
    let mut mi2: usize = 0;
    while mi2 < mms.len()
        invariant 0 <= mi2 <= mms@.len(),
        decreases mms@.len() - mi2,
    {
        let Some(m) = mms[mi2].upgrade() else { mi2 += 1; continue };
        mi2 += 1;
        let mut vmas: Vec<(u64, u64, u32)> = Vec::new();
        if let Some(g) = m.try_lock() {
            let vkeys = vfs::vops::btree_keys(&g.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                invariant 0 <= vki <= vkeys@.len(),
                decreases vkeys@.len() - vki,
            {
                let k = vkeys[vki];
                vki += 1;
                if let Some(v) = g.vmas.get(&k) {
                    let adv = match g.vma_advice.get(&k) { Some(&a) => a, None => 0 };
                    if ksm_vma_is_mergeable(v, adv) {
                        vmas.push((v.start, v.end, v.prot));
                    }
                }
            }
        } else {
            continue;
        }
        let mut vi: usize = 0;
        while vi < vmas.len()
            invariant 0 <= vi <= vmas@.len(),
            decreases vmas@.len() - vi,
        {
            let (s, e, prot) = vmas[vi];
            vi += 1;
            if s >= e { continue; }
            let mut cursor = s;
            while cursor < e
                invariant s <= cursor <= e,
                decreases e - cursor,
            {
                batch.clear();
                let Some(mut g) = m.try_lock() else { break };
                let mut last_va: Option<u64> = None;
                {
                    let mut pkeys: PagedVec<u64> = PagedVec::new();
                    g.pages.collect_all_keys(&mut pkeys);
                    let mut pki: usize = 0;
                    while pki < pkeys.len()
                        invariant 0 <= pki <= pkeys.count(),
                        decreases pkeys.count() - pki,
                    {
                        let Some(&va) = pkeys.get(pki) else { break };
                        pki += 1;
                        if va < cursor || va >= e { continue; }
                        let Some((fr, sc)) = g.pages.get_with_rc(&va) else { continue };
                        last_va = Some(va);
                        if fr.is_file_backed() { continue; }
                        let h = if sc > 1 {
                            if let Some(&cached) = pfn_hash.get(&fr.0) {
                                cached
                            } else {
                                fr.read_bytes(0, b1);
                                let computed = hash_page_4k(b1).0;
                                pfn_hash.insert(fr.0, computed);
                                computed
                            }
                        } else {
                            fr.read_bytes(0, b1);
                            hash_page_4k(b1).0
                        };
                        let canon_opt = match groups.get(&h) {
                            Some(gr) => gr.canon.as_ref(),
                            None => None,
                        };
                        if let Some(canon) = canon_opt {
                            if canon.0 != fr.0 {
                                if sc > 1 {
                                    fr.read_bytes(0, b1);
                                }
                                canon.read_bytes(0, b2);
                                if vops::bytes_eq(b1, b2) {
                                    batch.push((va, prot & !PROT_WRITE, canon.clone()));
                                }
                            }
                        }
                        if batch.len() >= 256 { break; }
                    }
                }
                cursor = match last_va {
                    Some(v) => {
                        let nxt = v.saturating_add(PAGE);
                        if nxt > cursor && nxt < e { nxt } else { e }
                    }
                    None => e,
                };
                let root_pa = g.pt.root_pa();
                let mut bi: usize = 0;
                while bi < batch.len()
                    invariant 0 <= bi <= batch@.len(),
                    decreases batch@.len() - bi,
                {
                    let va = batch[bi].0;
                    let _ro_prot_snap = batch[bi].1;
                    let canon = batch[bi].2.clone();
                    bi += 1;
                    let Some((live_prot, live_mergeable)) = g.find(va).map(|v| {
                        let adv = if g.vma_advice.is_empty() { 0 } else { match g.vma_advice.get(&v.start) { Some(&a) => a, None => 0 } };
                        (v.prot, ksm_vma_is_mergeable(v, adv))
                    }) else { continue };
                    if !live_mergeable { continue; }
                    let eff_p = g.eff_prot_for(va, live_prot);
                    let ro_prot = cow_ro_prot(eff_p);
                    let Some((cur_fr_ref, cur_rc)) = g.pages.get_with_rc(&va) else { continue };
                    let cur_fr = cur_fr_ref.clone();
                    if cur_fr.is_file_backed() || cur_fr.0 == canon.0 { continue; }
                    let _ = crate::memory::with_zone!(|z| {
                        g.pt.map(z, va, cur_fr.pa(), PAGE, user_attrs(ro_prot))
                    });
                    tlb_flush_page(va, root_pa);
                    cur_fr.read_bytes(0, b1);
                    canon.read_bytes(0, b2);
                    if vops::bytes_eq(b1, b2) {
                        let _ = g.map_frame_ex(va, canon, ro_prot, (eff_p & PROT_EXEC) != 0);
                    } else if cur_rc <= 1 && !g.uffd_wp_pages.contains(&va) && !g.uffd_rwp_pages.contains(&va) {
                        let _ = crate::memory::with_zone!(|z| {
                            g.pt.map(z, va, cur_fr.pa(), PAGE, user_attrs(eff_p))
                        });
                        tlb_flush_page(va, root_pa);
                    }
                }
                batch.clear();
                vfs::vops::drop_val(g);
                crate::sched::cond_resched();
            }
        }
    }
}

fn ksm_scan_step(
    smart_skip: &mut BTreeMap<(u64, u64), (u32, u32)>,
    ksm_canons: &mut BTreeMap<usize, ()>,
    scan_progress: &mut usize,
) {
    let _scan_guard = KSM_SCAN_LOCK.lock();
    let (run, pages_to_scan, smart_scan) = {
        let k = KSM_SYSCTL.lock_irqsave();
        (k.run, k.pages_to_scan as usize, k.smart_scan)
    };
    if run != 1 {
        return;
    }
    let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
    if let Some(reg) = MM_REGISTRY.try_lock_irqsave() {
        let rkeys = vfs::vops::btree_keys(&*reg);
        let mut rki: usize = 0;
        while rki < rkeys.len()
            invariant 0 <= rki <= rkeys@.len(),
            decreases rkeys@.len() - rki,
        {
            let rk = rkeys[rki];
            rki += 1;
            if let Some(w) = reg.get(&rk) { mms.push(w.clone()); }
        }
    }
    let total_cands = ksm_count_total_cands(&mms);
    if total_cands == 0 {
        smart_skip.clear();
        ksm_canons.clear();
        *scan_progress = 0;
        let mut k = KSM_SYSCTL.lock_irqsave();
        if k.run == 1 {
            k.pages_shared = 0;
            k.pages_sharing = 0;
            k.pages_unshared = 0;
            k.pages_volatile = 0;
            k.full_scans = k.full_scans.saturating_add(1);
        }
        return;
    }
    if pages_to_scan < total_cands {
        *scan_progress = scan_progress.saturating_add(pages_to_scan);
        if *scan_progress >= total_cands {
            *scan_progress = 0;
            let mut k = KSM_SYSCTL.lock_irqsave();
            if k.run == 1 {
                k.full_scans = k.full_scans.saturating_add(1);
            }
        }
        return;
    }
    *scan_progress = 0;
    if smart_scan == 0 {
        smart_skip.clear();
    }
    struct KsmPageBuf {
        data: [u8; PAGE as usize],
    }
    let mut b1 = alloc::boxed::Box::new(KsmPageBuf { data: [0u8; PAGE as usize] });
    let mut b2 = alloc::boxed::Box::new(KsmPageBuf { data: [0u8; PAGE as usize] });
    let mut pfn_hash: BTreeMap<usize, u64> = BTreeMap::new();
    let mut groups: BTreeMap<u64, KsmGroup> = BTreeMap::new();
    let mut skipped_cnt = 0u64;
    let mut skipped_unshared = 0u64;

    ksm_scan_pass1(&mms, smart_scan, smart_skip, ksm_canons, &mut pfn_hash, &mut groups, &mut b1.data, &mut skipped_cnt, &mut skipped_unshared);

    // Pass 2: remap any page whose hash matches a canonical RO KSM frame in 256-entry batches.
    let mut any_merge = false;
    let gkeys = vfs::vops::btree_keys(&groups);
    let mut gki: usize = 0;
    while gki < gkeys.len()
        invariant 0 <= gki <= gkeys@.len(),
        decreases gkeys@.len() - gki,
    {
        let gk = gkeys[gki];
        gki += 1;
        if let Some(gr) = groups.get(&gk) {
            if gr.needs_merge && gr.canon.is_some() {
                any_merge = true;
                break;
            }
        }
    }
    if any_merge {
        ksm_scan_pass2(&mms, &mut pfn_hash, &groups, &mut b1.data, &mut b2.data);
    }

    let mut active_canons: BTreeMap<usize, ()> = BTreeMap::new();
    let mut shared = 0u64;
    let mut sharing = 0u64;
    let mut unshared = skipped_unshared;
    {
        let mut gki2: usize = 0;
        while gki2 < gkeys.len()
            invariant 0 <= gki2 <= gkeys@.len(),
            decreases gkeys@.len() - gki2,
        {
            let gk = gkeys[gki2];
            gki2 += 1;
            if let Some(gr) = groups.get(&gk) {
                if let Some(ref c) = gr.canon {
                    active_canons.insert(c.0, ());
                }
                if gr.count >= 2 && gr.canon.is_some() {
                    shared = shared.saturating_add(1);
                    sharing = sharing.saturating_add(gr.count - 1);
                    if smart_scan != 0 {
                        smart_skip.remove(&gr.first_mm_va);
                    }
                } else {
                    unshared = unshared.saturating_add(gr.count);
                    if smart_scan != 0 && gr.count == 1 {
                        if smart_skip.len() >= 4096 && !smart_skip.contains_key(&gr.first_mm_va) {
                            smart_skip.clear();
                        }
                        let prev = match smart_skip.get(&gr.first_mm_va) { Some(st) => st.0, None => 0 };
                        let p2 = prev.saturating_mul(2);
                        let factor = if prev == 0 { 2 } else if p2 < 16 { p2 } else { 16 };
                        smart_skip.insert(gr.first_mm_va, (factor, factor));
                    }
                }
            }
        }
    }
    let mut drop_canons: Vec<usize> = Vec::new();
    {
        let ckeys = vfs::vops::btree_keys(&*ksm_canons);
        let mut cki: usize = 0;
        while cki < ckeys.len()
            invariant 0 <= cki <= ckeys@.len(),
            decreases ckeys@.len() - cki,
        {
            let pfn = ckeys[cki];
            cki += 1;
            if !active_canons.contains_key(&pfn) {
                drop_canons.push(pfn);
            }
        }
    }
    let mut ci: usize = 0;
    while ci < drop_canons.len()
        invariant 0 <= ci <= drop_canons@.len(),
        decreases drop_canons@.len() - ci,
    {
        ksm_canons.remove(&drop_canons[ci]);
        ci += 1;
    }

    let mut k = KSM_SYSCTL.lock_irqsave();
    if k.run == 1 {
        k.pages_shared = shared;
        k.pages_sharing = sharing;
        k.pages_unshared = unshared;
        k.pages_volatile = 0;
        k.pages_skipped = k.pages_skipped.saturating_add(skipped_cnt);
        k.full_scans = k.full_scans.saturating_add(1);
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn ksmd_thread() {
    let mut smart_skip: BTreeMap<(u64, u64), (u32, u32)> = BTreeMap::new();
    let mut ksm_canons: BTreeMap<usize, ()> = BTreeMap::new();
    let mut scan_progress: usize = 0;
    loop {
        KSM_WQ.wait_until(|| KSM_SYSCTL.lock_irqsave().run == 1);
        ksm_scan_step(&mut smart_skip, &mut ksm_canons, &mut scan_progress);
        let raw_ms = KSM_SYSCTL.lock_irqsave().sleep_millisecs;
        let ms = (if raw_ms > 10 { raw_ms } else { 10 }) as u64;
        let dl = crate::time::now_ns().saturating_add(ms.saturating_mul(1_000_000));
        KSM_WQ.wait_until_deadline(|| KSM_SYSCTL.lock_irqsave().run != 1, Some(dl), false);
    }
}

pub fn ksm_sysctl(which: u32, write: Option<&[u8]>) -> vfs::Result<String> {
    if let Some(raw) = write {
        if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
        let val = parse_u64_ascii(raw).ok_or(vfs::errno::EINVAL)?;
        {
            let mut k = KSM_SYSCTL.lock_irqsave();
            match which {
                0 => {
                    if val > 2 { return Err(vfs::errno::EINVAL); }
                    k.run = val as u32;
                }
                1 => {
                    let v1 = if val > 1 { val } else { 1 };
                    k.pages_to_scan = (if v1 < u32::MAX as u64 { v1 } else { u32::MAX as u64 }) as u32;
                }
                2 => k.sleep_millisecs = (if val < u32::MAX as u64 { val } else { u32::MAX as u64 }) as u32,
                8 => {
                    if val > 1 { return Err(vfs::errno::EINVAL); }
                    k.smart_scan = val as u32;
                }
                9 => {
                    if val < 2 { return Err(vfs::errno::EINVAL); }
                    k.max_page_sharing = (if val < u32::MAX as u64 { val } else { u32::MAX as u64 }) as u32;
                }
                10 => {
                    if val > 1 { return Err(vfs::errno::EINVAL); }
                    k.merge_across_nodes = val as u32;
                }
                _ => return Err(vfs::errno::EINVAL),
            }
        }
        if which == 0 {
            if val == 0 {
                // Quiesce any active scan before returning to user (matches Linux run=0 semantics).
                let _ = KSM_SCAN_LOCK.lock();
            } else if val == 1 {
                if !KSM_STARTED.swap(true) {
                    if crate::sched::spawn("ksmd", 0, || ksmd_thread()).is_err() {
                        KSM_STARTED.store(false);
                        return Err(vfs::errno::ENOMEM);
                    }
                }
                KSM_WQ.wake_all();
            } else if val == 2 {
                KSM_WQ.wake_all();
                ksm_unmerge_all();
            }
        } else if which == 2 {
            KSM_WQ.wake_all();
        }
        return Ok(String::new());
    }
    let k = KSM_SYSCTL.lock_irqsave();
    let v = match which {
        0 => k.run as u64,
        1 => k.pages_to_scan as u64,
        2 => k.sleep_millisecs as u64,
        3 => k.pages_shared,
        4 => k.pages_sharing,
        5 => k.pages_unshared,
        6 => k.full_scans,
        8 => k.smart_scan as u64,
        9 => k.max_page_sharing as u64,
        10 => k.merge_across_nodes as u64,
        11 => k.pages_volatile,
        _ => k.pages_skipped,
    };
    let mut s = String::new();
    vops::push_dec_u64(&mut s, v);
    s.push('\n');
    Ok(s)
}

fn free_pcp_batch_with_zone(z: &mut mm::buddy::Zone, page_buf: &[u64], lim: usize) -> usize
    requires
        old(z).spec_wf(),
        lim <= page_buf@.len(),
    ensures
        final(z).spec_wf(),
{
    let mut m_cnt = 0usize;
    let mut pi: usize = 0;
    while pi < lim
        invariant
            0 <= pi <= lim,
            lim <= page_buf@.len(),
            z.spec_wf(),
        decreases lim - pi,
    {
        if let Some(pfn) = z.pfn_of_va(page_buf[pi] as usize) {
            z.free_pages(pfn, 0);
            m_cnt = m_cnt.saturating_add(1);
        }
        pi += 1;
    }
    m_cnt
}

fn thp_unmap_l3_with_zone(pt: &mut PageTables, z: &mut mm::buddy::Zone, base_2m: u64) -> (res: Option<mm::Pfn>)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let mut j: u64 = 0;
    while j < 512u64
        invariant
            0 <= j <= 512u64,
            z.spec_wf(),
        decreases 512u64 - j,
    {
        let _ = pt.unmap_page(z, base_2m.saturating_add(j * PAGE));
        j += 1;
    }
    pt.detach_empty_l3_at(z, base_2m)
}

fn thp_remap_4k_with_zone(pt: &mut PageTables, pages: &PageMap, z: &mut mm::buddy::Zone, base_2m: u64, prot: u32)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let mut m_idx: u64 = 0;
    while m_idx < 512u64
        invariant
            0 <= m_idx <= 512u64,
            z.spec_wf(),
        decreases 512u64 - m_idx,
    {
        let pva = base_2m.saturating_add(m_idx * PAGE);
        let pa_opt = match pages.get(&pva) { Some(fr) => Some(fr.pa()), None => None };
        if let Some(pa) = pa_opt {
            let _ = pt.map(z, pva, pa, PAGE, user_attrs(prot));
        }
        m_idx += 1;
    }
}

fn compact_drain_pcp() -> usize {
    let mut moved = 0usize;
    let mut page_buf = [0u64; mm::slab::PCP_MAG_CAP];
    let mut c: usize = 0;
    while c < crate::percpu::MAX_CPUS
        invariant
            0 <= c <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - c,
    {
        let n = if let Some(mut mag) = crate::memory::PCP_PAGES.on(c).try_lock_irqsave_inv() {
            let n = mag.borrow_mut().pop_batch(&mut page_buf, mm::slab::PCP_MAG_CAP);
            mag.unlock();
            n
        } else { 0 };
        if n > 0 {
            let lim = if n < page_buf.len() { n } else { page_buf.len() };
            let add = crate::memory::with_zone!(|z| free_pcp_batch_with_zone(z, &page_buf, lim));
            moved = moved.saturating_add(add);
        }
        c += 1;
    }
    moved
}

fn compact_thp_blocked_in_range(g: &Mm, base_2m: u64, end_2m: u64) -> bool {
    let gkeys = vops::btree_keys(&g.guard_pages);
    let mut gi: usize = 0;
    while gi < gkeys.len()
        invariant
            0 <= gi <= gkeys@.len(),
        decreases gkeys@.len() - gi,
    {
        let p = gkeys[gi];
        if p >= base_2m && p < end_2m {
            return true;
        }
        gi += 1;
    }
    let ukeys = vops::btree_keys(&g.uffd_wp_map);
    let mut ui: usize = 0;
    while ui < ukeys.len()
        invariant
            0 <= ui <= ukeys@.len(),
        decreases ukeys@.len() - ui,
    {
        let p = ukeys[ui];
        if p >= base_2m && p < end_2m {
            return true;
        }
        ui += 1;
    }
    false
}

fn compact_mm_thp(thp_en: u32) -> usize {
    let mut moved = 0usize;
    let mut mms: Vec<WeakShared<Mutex<Mm>>> = Vec::new();
    if let Some(reg) = MM_REGISTRY.try_lock_irqsave() {
        let rkeys = vops::btree_keys(&*reg);
        let mut rki: usize = 0;
        while rki < rkeys.len()
            invariant
                0 <= rki <= rkeys@.len(),
            decreases rkeys@.len() - rki,
        {
            if let Some(w) = reg.get(&rkeys[rki]) {
                mms.push(w.clone());
            }
            rki += 1;
        }
    }
    let mut mi: usize = 0;
    while mi < mms.len()
        invariant
            0 <= mi <= mms@.len(),
        decreases mms@.len() - mi,
    {
        let Some(m) = mms[mi].upgrade() else { mi += 1; continue };
        mi += 1;
        let Some(mut g) = m.try_lock() else { continue };
        let mut cands: Vec<(u64, u32)> = Vec::new();
        {
            let gr = g.borrow();
            let vkeys = vops::btree_keys(&gr.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                invariant
                    0 <= vki <= vkeys@.len(),
                decreases vkeys@.len() - vki,
            {
                if cands.len() >= 2 { break; }
                let k = vkeys[vki];
                vki += 1;
                if let Some(v) = gr.vmas.get(&k) {
                    let adv = match gr.vma_advice.get(&k) { Some(&a) => a, None => 0 };
                    let b2m = (v.start.saturating_add(HUGE_PAGE_SIZE - 1)) & !(HUGE_PAGE_SIZE - 1);
                    if v.end.saturating_sub(v.start) >= HUGE_PAGE_SIZE
                        && !v.shared && !v.grows_down && v.special.is_none() && (adv & ADV_MERGEABLE) == 0
                        && thp_eligible_vma(thp_en, v.start, v.end, b2m, v.file.is_some(), (adv & ADV_HUGEPAGE) != 0, (adv & ADV_NOHUGEPAGE) != 0, v.hugetlb)
                    {
                        cands.push((b2m, v.prot));
                    }
                }
            }
        }
        let mut ci: usize = 0;
        while ci < cands.len()
            invariant
                0 <= ci <= cands@.len(),
            decreases cands@.len() - ci,
        {
            let (base_2m, prot) = cands[ci];
            ci += 1;
            if g.thp_blocks.contains_key(&base_2m) || !g.pages.contains_key(&base_2m) { continue; }
            let end_2m = base_2m.saturating_add(HUGE_PAGE_SIZE);
            if compact_thp_blocked_in_range(g.borrow(), base_2m, end_2m) { continue; }
            let already_block = match crate::memory::with_zone!(|z| g.pt.read_l2_or_l3_desc(z, base_2m)) {
                Some((lvl, _)) => lvl == 2,
                None => false,
            };
            if already_block { continue; }
            let mut all_present = true;
            let mut i: u64 = 0;
            while i < 512u64
                invariant
                    0 <= i <= 512u64,
                decreases 512u64 - i,
            {
                let pres = match g.pages.get_with_rc(&base_2m.saturating_add(i * PAGE)) {
                    Some((f, sc)) => sc == 1 && !f.is_file_backed(),
                    None => false,
                };
                if !pres {
                    all_present = false;
                    break;
                }
                i += 1;
            }
            if !all_present { continue; }
            let rsv_raw = (crate::memory::total_kb() / 4) / 16;
            let thp_rsv = (if rsv_raw < 2048 { rsv_raw } else { 2048 }) + 512;
            if crate::memory::ZONE_FREE_PAGES.load() <= thp_rsv { break; }
            let Some(va_2m) = crate::memory::alloc_pages(9) else { break };
            let pa_2m = v2p(va_2m);
            let blk = Shared::new(ThpBlock { base_pfn: (pa_2m / PAGE) as usize });
            let root_pa = g.pt.root_pa();
            // Break-before-make: unmap all 512 4 KiB PTEs, detach the L3 table, flush
            // every CPU's TLB BEFORE freeing the L3 frame or copying so no concurrent CPU
            // can walk or write to old tables/frames (any access faults and blocks on `m.lock()`).
            let detached_l3 = crate::memory::with_zone!(|z| thp_unmap_l3_with_zone(&mut g.pt, z, base_2m));
            tlb_flush_page(0, 0);
            if let Some(l3_pfn) = detached_l3 {
                crate::memory::free_pages(p2v((l3_pfn as u64).saturating_mul(PAGE)), 0);
            }
            let mut tmp = [0u8; PAGE as usize];
            let mut k: u64 = 0;
            while k < 512u64
                invariant
                    0 <= k <= 512u64,
                decreases 512u64 - k,
            {
                if let Some(fr) = g.pages.get(&base_2m.saturating_add(k * PAGE)) {
                    fr.read_bytes(0, &mut tmp);
                    let _ = frame_write_bytes_checked(mm::addr_to_ptr(va_2m.saturating_add(k * PAGE) as usize), 0, &tmp);
                }
                k += 1;
            }
            let ok = crate::memory::with_zone!(|z| {
                g.pt.map_huge_2m(z, base_2m, pa_2m, user_attrs(prot))
            });
            if ok {
                tlb_flush_asid(root_pa);
                let mut m_idx: u64 = 0;
                while m_idx < 512u64
                    invariant
                        0 <= m_idx <= 512u64,
                    decreases 512u64 - m_idx,
                {
                    let pva = base_2m.saturating_add(m_idx * PAGE);
                    if let Some(old) = g.pages_remove(pva) {
                        rmap_remove_entry(old.0, g.id, pva);
                    }
                    m_idx += 1;
                }
                if g.last_l3_2m == base_2m {
                    g.last_l3_2m = u64::MAX;
                    g.last_l3_pfn = 0;
                }
                g.thp_blocks.insert(base_2m, blk);
                {
                    let mut ts = THP_SYSCTL.lock_irqsave();
                    ts.anon_collapse = ts.anon_collapse.saturating_add(1);
                }
                moved = moved.saturating_add(512);
            } else {
                let gm = g.borrow_mut();
                crate::memory::with_zone!(|z| thp_remap_4k_with_zone(&mut gm.pt, &gm.pages, z, base_2m, prot));
                tlb_flush_page(0, 0);
            }
        }
    }
    moved
}

pub fn compact_zone() -> usize {
    if crate::sched::locks_held() > 0 { return 0; }
    let mut moved = compact_drain_pcp();
    moved = moved.saturating_add(page_cache_reclaim(64));
    let max_ord = crate::memory::with_zone!(|z| mm::buddy::zone_max_free_order(z));
    let thp_en = THP_SYSCTL.lock_irqsave().enabled;
    if thp_en != THP_NEVER && max_ord >= 9 {
        moved = moved.saturating_add(compact_mm_thp(thp_en));
    }
    moved
}

/// `si_mem_available()`: what programs can still get. The reserve reclaim keeps
/// free is not for them, and part of the caches is in use. (Without that Levia
/// promised some 200 MB that it then had to take from running programs.)
fn mem_available_kb(total: u64, free: u64, cache: u64, reclaimable: u64, low: u64, high: u64) -> (r: u64)
    ensures
        r <= total,
        r <= free + cache + reclaimable,
        free + cache + reclaimable <= high ==> r == 0,
        high <= free && free + cache + reclaimable <= u64::MAX ==> r <= free - high + cache + reclaimable,
{
    let c = cache - if cache / 2 < low { cache / 2 } else { low };
    let k = reclaimable - if reclaimable / 2 < low { reclaimable / 2 } else { low };
    let sum = free.saturating_add(c).saturating_add(k).saturating_sub(high);
    if sum > total { total } else { sum }
}

pub fn meminfo_stats() -> MeminfoStats {
    let mut s = MeminfoStats::zeroed();
    let total_kb = crate::memory::total_kb() as u64;
    let (free_kb, slab_kb, buffers_kb) = crate::memory::meminfo_split();
    let (swap_total, swap_free) = crate::zram::swap_totals_kb();
    let (cached_p, dirty_p, active_p) = if PAGE_CACHE_TOTAL_SPACES.load_relaxed() == 0 {
        (0u64, 0u64, 0u64)
    } else {
        // Wait for the lock: a busy page cache is not an empty one, and
        // userspace memory killers act on these numbers.
        let pc = PAGE_CACHE.lock_irqsave();
        (pc.total_pages as u64, pc.dirty_pages as u64, pc.active_pages as u64)
    };
    // tmpfs and memfd pages are kept by their file systems
    let shmem_p = vfs::ramfs::SHMEM_PAGES.load_relaxed() as u64;
    let mut thp_p = 0u64;
    let mut pt_p = 0u64;
    let mms = {
        let reg = MM_REGISTRY.lock_irqsave();
        vops::btree_entries(&*reg)
    };
    let mut mi: usize = 0;
    while mi < mms.len()
        decreases mms@.len() - mi,
    {
        if let Some(m) = mms[mi].1.upgrade() {
            // An mm that is busy (in a fault, say) is left out of these two.
            if let Some(g) = m.try_lock() {
                pt_p = pt_p.saturating_add(g.pt.tables as u64);
                thp_p = thp_p.saturating_add((g.thp_blocks.len() as u64).saturating_mul(512).saturating_add(g.thp_subpages.len() as u64));
            }
        }
        mi += 1;
    }
    let fm = NR_FILE_MAPPED.load_relaxed();
    let file_p = cached_p.saturating_add(shmem_p);
    let mapped_p = if fm > file_p { file_p } else { fm };
    let anon_p = NR_ANON_MAPPED.load_relaxed();
    let oc_ratio = OVERCOMMIT_RATIO_FAST.load_relaxed();
    let oc_kbytes = OVERCOMMIT_KBYTES_FAST.load_relaxed();
    s.total_kb = total_kb;
    s.free_kb = free_kb as u64;
    s.cached_kb = cached_p.saturating_add(shmem_p).saturating_mul(4);
    s.shmem_kb = shmem_p.saturating_mul(4);
    s.active_file_kb = active_p.saturating_mul(4);
    s.inactive_file_kb = cached_p.saturating_sub(active_p).saturating_mul(4);
    s.dirty_kb = dirty_p.saturating_mul(4);
    let (_, low_wmark, high_wmark) = zone_watermarks();
    s.available_kb = mem_available_kb(total_kb, free_kb as u64, cached_p.saturating_mul(4),
        (buffers_kb as u64).saturating_add((slab_kb as u64) / 2),
        (low_wmark as u64).saturating_mul(4), (high_wmark as u64).saturating_mul(4));
    s.anon_pages_kb = anon_p.saturating_add(thp_p).saturating_mul(4);
    s.mapped_kb = mapped_p.saturating_mul(4);
    s.slab_kb = slab_kb as u64;
    s.buffers_kb = buffers_kb as u64;
    s.page_tables_kb = pt_p.saturating_mul(4);
    s.swap_total_kb = swap_total;
    s.swap_free_kb = swap_free;
    s.anon_hugepages_kb = thp_p.saturating_mul(4);
    s.committed_as_kb = TOTAL_COMMITTED_PAGES.load().saturating_mul(4);
    s.commit_limit_kb = commit_limit_kb(total_kb, swap_total, oc_ratio, oc_kbytes);
    s
}

pub fn smaps_vma_stats(mm: &Mm, v: &Vma) -> SmapsVmaStats {
    let mut s = SmapsVmaStats::zeroed();
    s.size_kb = v.end.saturating_sub(v.start) / 1024;
    #[cfg(verus_keep_ghost)]
    {
        if !mm.pages.is_empty() {
            let mut pkeys: PagedVec<u64> = PagedVec::new();
            mm.pages.collect_keys_in_range(v.start, v.end, &mut pkeys);
            let mut pki: usize = 0;
            while pki < pkeys.len()
                decreases pkeys.count() - pki,
            {
                let Some(&va) = pkeys.get(pki) else { break };
                pki += 1;
                if let Some((fr, sc_raw_u)) = mm.pages.get_with_rc(&va) {
                    s.rss_kb = s.rss_kb.saturating_add(4);
                    let sc_raw = sc_raw_u as u64;
                    let sc = if sc_raw > 1 { sc_raw } else { 1 };
                    s.pss_kb = s.pss_kb.saturating_add(4 / sc);
                    let (is_anon, is_sh, is_dirty) = smaps_page_classify(
                        v.shared,
                        v.file.is_some(),
                        v.special.is_some(),
                        (v.prot & PROT_WRITE) != 0,
                        fr.is_file_backed(),
                        sc,
                    );
                    if is_sh {
                        if is_dirty {
                            s.shared_dirty_kb = s.shared_dirty_kb.saturating_add(4);
                        } else {
                            s.shared_clean_kb = s.shared_clean_kb.saturating_add(4);
                        }
                    } else if is_dirty {
                        s.private_dirty_kb = s.private_dirty_kb.saturating_add(4);
                    } else {
                        s.private_clean_kb = s.private_clean_kb.saturating_add(4);
                    }
                    if is_anon {
                        s.anonymous_kb = s.anonymous_kb.saturating_add(4);
                    }
                }
            }
        }
        if !mm.thp_blocks.is_empty() {
            let mut bkeys: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&mm.thp_blocks, v.start, v.end, &mut bkeys);
            let mut bki: usize = 0;
            while bki < bkeys.len()
                decreases bkeys@.len() - bki,
            {
                let base_2m = bkeys[bki];
                bki += 1;
                if base_2m >= v.start && base_2m.saturating_add(HUGE_PAGE_SIZE) <= v.end {
                    if let Some(blk) = mm.thp_blocks.get(&base_2m) {
                        let sc_raw = Shared::strong_count(blk) as u64;
                        let sc = if sc_raw > 1 { sc_raw } else { 1 };
                        s.rss_kb = s.rss_kb.saturating_add(2048);
                        s.pss_kb = s.pss_kb.saturating_add(2048 / sc);
                        s.anon_hugepages_kb = s.anon_hugepages_kb.saturating_add(2048);
                        s.anonymous_kb = s.anonymous_kb.saturating_add(2048);
                        if sc > 1 { s.shared_clean_kb = s.shared_clean_kb.saturating_add(2048); } else { s.private_dirty_kb = s.private_dirty_kb.saturating_add(2048); }
                    }
                }
            }
        }
        if !mm.thp_subpages.is_empty() {
            let mut skeys: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&mm.thp_subpages, v.start, v.end, &mut skeys);
            let mut ski: usize = 0;
            while ski < skeys.len()
                decreases skeys@.len() - ski,
            {
                let va = skeys[ski];
                ski += 1;
                if let Some((_, blk)) = mm.thp_subpages.get(&va) {
                    let sc_raw = Shared::strong_count(blk) as u64;
                    let sc = if sc_raw > 1 { sc_raw } else { 1 };
                    let denom = if sc < 4 { sc } else { 4 };
                    s.rss_kb = s.rss_kb.saturating_add(4);
                    s.pss_kb = s.pss_kb.saturating_add(4 / denom);
                    s.anon_hugepages_kb = s.anon_hugepages_kb.saturating_add(4);
                    s.anonymous_kb = s.anonymous_kb.saturating_add(4);
                }
            }
        }
        let mut swp_cnt = 0u64;
        if !mm.swap_pages.is_empty() {
            let mut swkeys: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&mm.swap_pages, v.start, v.end, &mut swkeys);
            swp_cnt = swkeys.len() as u64;
        }
        s.swap_kb = swp_cnt.saturating_mul(4);
    }
    #[cfg(not(verus_keep_ghost))]
    {
        if !mm.pages.is_empty() && v.start < v.end {
            let v_shared = v.shared;
            let v_has_file = v.file.is_some();
            let v_has_special = v.special.is_some();
            let v_write = (v.prot & PROT_WRITE) != 0;
            let ck_lo = v.start >> 18u64;
            let ck_hi = v.end.saturating_sub(1) >> 18u64;
            let hot_iter = mm.pages.hot.iter()
                .filter(|(hck, _)| *hck >= ck_lo && *hck <= ck_hi)
                .map(|(hck, hch)| (hck, hch));
            for (&ck, ch) in hot_iter.chain(mm.pages.chunks.range(ck_lo..=ck_hi)) {
                let base = ck << 18u64;
                let arc_rc = Arc::strong_count(ch);
                for sl in 0..64usize {
                    let Some(ref mf) = ch.slots[sl] else { continue };
                    let fr = &mf.0;
                    let va = base | ((sl as u64) << 12u64);
                    if va < v.start || va >= v.end { continue; }
                    s.rss_kb = s.rss_kb.saturating_add(4);
                    let sc_raw = arc_rc.saturating_mul(Shared::strong_count(fr)) as u64;
                    let sc = if sc_raw > 1 { sc_raw } else { 1 };
                    s.pss_kb = s.pss_kb.saturating_add(4 / sc);
                    let (is_anon, is_sh, is_dirty) = smaps_page_classify(
                        v_shared,
                        v_has_file,
                        v_has_special,
                        v_write,
                        fr.is_file_backed(),
                        sc,
                    );
                    if is_sh {
                        if is_dirty {
                            s.shared_dirty_kb = s.shared_dirty_kb.saturating_add(4);
                        } else {
                            s.shared_clean_kb = s.shared_clean_kb.saturating_add(4);
                        }
                    } else if is_dirty {
                        s.private_dirty_kb = s.private_dirty_kb.saturating_add(4);
                    } else {
                        s.private_clean_kb = s.private_clean_kb.saturating_add(4);
                    }
                    if is_anon {
                        s.anonymous_kb = s.anonymous_kb.saturating_add(4);
                    }
                }
            }
        }
        if !mm.thp_blocks.is_empty() && v.start < v.end {
            for (&base_2m, blk) in mm.thp_blocks.range(v.start..v.end) {
                if base_2m >= v.start && base_2m.saturating_add(HUGE_PAGE_SIZE) <= v.end {
                    let sc_raw = Shared::strong_count(blk) as u64;
                    let sc = if sc_raw > 1 { sc_raw } else { 1 };
                    s.rss_kb = s.rss_kb.saturating_add(2048);
                    s.pss_kb = s.pss_kb.saturating_add(2048 / sc);
                    s.anon_hugepages_kb = s.anon_hugepages_kb.saturating_add(2048);
                    s.anonymous_kb = s.anonymous_kb.saturating_add(2048);
                    if sc > 1 { s.shared_clean_kb = s.shared_clean_kb.saturating_add(2048); } else { s.private_dirty_kb = s.private_dirty_kb.saturating_add(2048); }
                }
            }
        }
        if !mm.thp_subpages.is_empty() && v.start < v.end {
            for (&_va, (_, blk)) in mm.thp_subpages.range(v.start..v.end) {
                let sc_raw = Shared::strong_count(blk) as u64;
                let sc = if sc_raw > 1 { sc_raw } else { 1 };
                let denom = if sc < 4 { sc } else { 4 };
                s.rss_kb = s.rss_kb.saturating_add(4);
                s.pss_kb = s.pss_kb.saturating_add(4 / denom);
                s.anon_hugepages_kb = s.anon_hugepages_kb.saturating_add(4);
                s.anonymous_kb = s.anonymous_kb.saturating_add(4);
            }
        }
        let swp_cnt = if !mm.swap_pages.is_empty() && v.start < v.end {
            mm.swap_pages.range(v.start..v.end).count() as u64
        } else {
            0u64
        };
        s.swap_kb = swp_cnt.saturating_mul(4);
    }
    s.referenced_kb = s.rss_kb;
    s
}

pub fn process_oom_score(pid: u32) -> u64 {
    let totalpages = (crate::memory::total_kb() as u64) / 4;
    let Some(p) = crate::process::PROCS.lock_irqsave().get(&pid).cloned() else { return 0 };
    let adj = p.oom_score_adj.load();
    let mm = p.mm.lock_irqsave().clone();
    let (rss, swp, pt) = if let Some(g) = mm.try_lock() {
        (g.resident_pages() as u64, g.swap_pages.len() as u64, g.pt.tables as u64)
    } else {
        (p.maxrss_kb.load() / 4, 0, 1)
    };
    match calc_oom_badness(pid, rss, swp, pt, adj, totalpages) { Some(v) => v, None => 0 }
}

/// msync() / munmap(): write back dirty shared file pages of `[start, end)`.
/// When `!unmapping` (`msync`), write-protects each flushed PTE (`page_mkclean`)
/// before clearing `ent.dirty` so subsequent writes re-trap and re-dirty.
pub fn sync_range(mm: &mut Mm, start: u64, end: u64, unmapping: bool) {
    if start >= end || mm.pages.is_empty() || PAGE_CACHE_DIRTY_PAGES.load_relaxed() == 0 {
        return;
    }
    // Only the shared file mappings can hold pages to write back.
    let mut spans: Vec<(u64, u64)> = Vec::new();
    {
        let mut vkeys: Vec<u64> = Vec::new();
        mm.collect_overlapping_vma_keys(start, end, &mut vkeys);
        let mut vi: usize = 0;
        while vi < vkeys.len()
            invariant 0 <= vi <= vkeys@.len(),
            decreases vkeys@.len() - vi,
        {
            if let Some(v) = mm.vmas.get(&vkeys[vi]) {
                if v.end > start && v.start < end && v.shared && v.may_write && !v.hugetlb && v.special.is_none() && v.file.is_some() {
                    let s = if v.start > start { v.start } else { start };
                    let e = if v.end < end { v.end } else { end };
                    spans.push((s, e));
                }
            }
            vi += 1;
        }
    }
    if spans.is_empty() {
        return;
    }
    let mut buf = [0u8; PAGE as usize];
    // 4 MiB of address space at a time, so the key list stays within a few
    // pages: this also runs when a process exits because memory is short.
    const WINDOW: u64 = 4_194_304;
    let mut pkeys: PagedVec<u64> = PagedVec::new();
    let mut si: usize = 0;
    while si < spans.len()
        decreases spans@.len() - si,
    {
        let (mut win, span_end) = spans[si];
        si += 1;
        while win < span_end
            decreases span_end - win,
        {
            let win_end = if span_end - win > WINDOW { win + WINDOW } else { span_end };
            pkeys.clear();
            mm.pages.collect_keys_in_range(win, win_end, &mut pkeys);
            win = win_end;
            let mut pki: usize = 0;
            while pki < pkeys.len()
                decreases pkeys.count() - pki,
            {
                let Some(&va) = pkeys.get(pki) else { break };
                pki += 1;
                let Some((f_ref, sc_map)) = mm.pages.get_with_rc(&va) else { continue };
                if unmapping && sc_map > 2 { continue; }
                let f = f_ref.clone();
                let Some((file_ref, foff, v_prot)) = (match mm.find(va) {
                    Some(v) if v.shared && v.may_write && !v.hugetlb && v.special.is_none() => match &v.file {
                        Some((fr, off)) => Some((fr.clone(), off.saturating_add(va.saturating_sub(v.start)), v.prot)),
                        None => None,
                    },
                    _ => None,
                }) else { continue };
                let fp = file_ref.fs.sb_id();
                let is_dirty = {
                    let pc = PAGE_CACHE.lock_irqsave();
                    match pc.spaces.get(&(fp, file_ref.ino)) {
                        Some(sp) => match sp.entries.get(&foff) {
                            Some(ent) => ent.dirty,
                            None => true,
                        },
                        None => true,
                    }
                };
                if !is_dirty { continue; }
                let Ok(a) = file_ref.fs.getattr(file_ref.ino) else { continue };
                if foff >= a.size { continue; }
                if !unmapping && (v_prot & PROT_WRITE) != 0 {
                    let ro_attrs = user_attrs(cow_ro_prot(v_prot));
                    if crate::memory::with_zone!(|z| mm.pt.protect(z, va, PAGE, ro_attrs)) {
                        mm.tlb_flush_page_fast(va);
                    }
                }
                let rem = (a.size - foff) as usize;
                let n = if rem < PAGE as usize { rem } else { PAGE as usize };
                f.read_bytes(0, &mut buf[..n]);
                if file_ref.fs.write(file_ref.ino, foff, &buf[..n]).is_ok() {
                    // sc_map == PAGE_CACHE (+1) + mm.pages (+1) -> <= 2 means no other mm maps it.
                    let exclusive_to_mm = sc_map <= 2;
                    if exclusive_to_mm {
                        let mut pc_g = PAGE_CACHE.lock_irqsave();
                        let pc = &mut *pc_g;
                        if let Some(sp) = pc.spaces.get_mut(&(fp, file_ref.ino)) {
                            if let Some(ent) = sp.entries.get_mut(&foff) {
                                if ent.dirty {
                                    ent.dirty = false;
                                    sp.dirty_count = sp.dirty_count.saturating_sub(1);
                                    pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                                    pc_sync_dirty_atomic(pc);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// ---- anonymous shared memory ------------------------------------------------------------

exec static SHM_CLASS: LockClass = LockClass::new("shmem_fs");
exec static SHM_FS: SpinLock<Option<Arc<vfs::ramfs::RamFs>>> = SpinLock::new(&SHM_CLASS, None);
exec static SHM_FS_SB_ID: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static SHM_SEQ: AtomicU64Cell = AtomicU64Cell::new(0);

/// A new, unlinked shmem file of `size` bytes; `name` for /proc/pid/maps.
pub fn shm_file(size: u64, name: &str) -> Option<(vfs::FsHandle, Ino)> {
    let fs = {
        let mut g = SHM_FS.lock_irqsave();
        if g.is_none() {
            let r = Arc::new(vfs::ramfs::RamFs::new("shmem"));
            SHM_FS_SB_ID.store(r.sb_id());
            *g = Some(r);
        }
        match &*g {
            Some(r) => r.clone(),
            None => return None,
        }
    };
    let mut n = String::from("shm");
    vops::push_dec_u64(&mut n, SHM_SEQ.fetch_add(1));
    let root = fs.root();
    let ino = match fs.create(root, &n, vfs::S_IFREG | 0o600, 0) {
        Ok(i) => i,
        Err(_) => return None,
    };
    let sa = vfs::SetAttr { mode: None, uid: None, gid: None, size: Some(size), atime: None, mtime: None };
    if fs.setattr(ino, &sa).is_err() {
        return None;
    }
    let dynfs = vfs::FsHandle::new(fs.clone());
    dynfs.open_ref(ino); // held until the caller's own reference exists
    let _ = fs.unlink(root, &n);
    let _ = name;
    Some((dynfs, ino))
}

pub fn shm_mapping(size: u64) -> Option<Arc<FileRef>> {
    let (fs, ino) = shm_file(size, "/dev/zero (deleted)")?;
    let r = FileRef::new(fs.clone(), ino, 0, alloc::string::String::from("/dev/zero (deleted)"), true);
    fs.release(ino); // FileRef::new took its own
    Some(r)
}

pub struct WrMapGuard {
    sb: usize,
    ino: Ino,
}

impl WrMapGuard {
    pub fn new(sb: usize, ino: Ino) -> Arc<WrMapGuard> {
        let b = pc_inode_bucket(sb, ino);
        let idx = b & 255usize;
        proof {
            assert((b & 255usize) < 256usize) by (bit_vector);
        }
        let _ = MEMFS_WR_MAP_CNT[idx].fetch_add(1);
        vfs::bump_ramfs_mut_gen();
        vfs::bump_ext4_stat_gen();
        Arc::new(WrMapGuard { sb, ino })
    }

    fn drop_inner(&mut self) {
        let b = pc_inode_bucket(self.sb, self.ino);
        let idx = b & 255usize;
        proof {
            assert((b & 255usize) < 256usize) by (bit_vector);
        }
        let _ = MEMFS_WR_MAP_CNT[idx].fetch_sub(1);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for WrMapGuard {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

pub struct RoRun {
    pub start: u64,
    pub end: u64,
    pub sb: usize,
    pub ino: Ino,
    pub len: usize,
    pub pfns: [usize; 16],
    pub pages: [Option<Arc<Vec<u8>>>; 16],
}

impl RoRun {
    pub fn new(
        start: u64,
        sb: usize,
        ino: Ino,
        len: usize,
        pfns: [usize; 16],
        pages: [Option<Arc<Vec<u8>>>; 16],
    ) -> RoRun {
        let _ = MEMFS_RO_RUN_CNT[pc_inode_bucket(sb, ino)].fetch_add(1);
        let _ = MEMFS_RO_RUN_CNT[pc_inode_bucket2(sb, ino)].fetch_add(1);
        {
            let mut g = RO_RUN_INODES.lock_irqsave();
            let key = (sb, ino);
            let cur = match g.get(&key) {
                Some(&c) => c,
                None => 0u32,
            };
            g.insert(key, cur.saturating_add(1));
        }
        let _ = MEMFS_RO_RUN_TOTAL.fetch_add(1);
        RoRun {
            start,
            end: start.saturating_add((len as u64).saturating_mul(PAGE)),
            sb,
            ino,
            len,
            pfns,
            pages,
        }
    }

    fn drop_inner(&mut self) {
        {
            let mut g = RO_RUN_INODES.lock_irqsave();
            let key = (self.sb, self.ino);
            match g.get(&key) {
                Some(&c) => {
                    if c <= 1u32 {
                        let _ = g.remove(&key);
                    } else {
                        g.insert(key, c - 1u32);
                    }
                }
                None => {}
            }
        }
        let _ = MEMFS_RO_RUN_CNT[pc_inode_bucket(self.sb, self.ino)].fetch_sub(1);
        let _ = MEMFS_RO_RUN_CNT[pc_inode_bucket2(self.sb, self.ino)].fetch_sub(1);
        let _ = MEMFS_RO_RUN_TOTAL.fetch_sub(1);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for RoRun {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

pub struct UnmapDeferred {
    pub inline_frames: [Option<Shared<Frame>>; 16],
    pub extra_frames: PagedVec<Shared<Frame>>,
    pub vma: Option<Vma>,
    pub inline_ro: Option<RoRun>,
    pub extra_ro: Vec<RoRun>,
    pub dirty_sync: Vec<(Arc<FileRef>, u64, Shared<Frame>)>,
    pub wake_uffd: Option<Shared<crate::uffd::UserfaultFd>>,
}

impl UnmapDeferred {
    pub fn empty() -> Self {
        UnmapDeferred {
            inline_frames: [
                None, None, None, None, None, None, None, None,
                None, None, None, None, None, None, None, None,
            ],
            extra_frames: PagedVec::new(),
            vma: None,
            inline_ro: None,
            extra_ro: Vec::new(),
            dirty_sync: Vec::new(),
            wake_uffd: None,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[inline(never)]
fn flush_dirty_sync_deferred(dirty_sync: &mut Vec<(Arc<FileRef>, u64, Shared<Frame>)>) {
    let mut buf = [0u8; PAGE as usize];
    for (file_ref, foff, sf) in dirty_sync.drain(..) {
        if Shared::strong_count(&sf) > 2 {
            continue;
        }
        let fp = file_ref.fs.sb_id();
        let is_dirty = {
            let pc = PAGE_CACHE.lock_irqsave();
            match pc.spaces.get(&(fp, file_ref.ino)) {
                Some(sp) => match sp.entries.get(&foff) {
                    Some(ent) => ent.dirty,
                    None => true,
                },
                None => true,
            }
        };
        if !is_dirty {
            continue;
        }
        let Ok(a) = file_ref.fs.getattr(file_ref.ino) else { continue };
        if foff >= a.size {
            continue;
        }
        let rem = (a.size - foff) as usize;
        let n = if rem < PAGE as usize { rem } else { PAGE as usize };
        sf.read_bytes(0, &mut buf[..n]);
        if file_ref.fs.write(file_ref.ino, foff, &buf[..n]).is_ok() && Shared::strong_count(&sf) <= 2 {
            let mut pc_g = PAGE_CACHE.lock_irqsave();
            let pc = &mut *pc_g;
            if let Some(sp) = pc.spaces.get_mut(&(fp, file_ref.ino)) {
                if let Some(ent) = sp.entries.get_mut(&foff) {
                    if ent.dirty {
                        ent.dirty = false;
                        sp.dirty_count = sp.dirty_count.saturating_sub(1);
                        pc.dirty_pages = pc.dirty_pages.saturating_sub(1);
                        pc_sync_dirty_atomic(pc);
                    }
                }
            }
        }
    }
}

/// Drop unmap frames outside `mm.lock()`, batch-freeing sole-owner anonymous frames
/// into the per-CPU page magazine with a single IRQ/lock window instead of 16+ separate frees.
pub fn drop_unmap_deferred(mut def: UnmapDeferred) {
    let wake_u = def.wake_uffd.take();
    #[cfg(not(verus_keep_ghost))]
    {
        let mut batch = [0u64; 64];
        let mut cnt: usize = 0;
        let mut si: usize = 0;
        while si < 16 {
            if let Some(sf) = def.inline_frames[si].take() {
                if Shared::strong_count(&sf) == 1 {
                    match Shared::try_into_inner(sf) {
                        Ok(mut f) => {
                            if f.1.is_none() && f.2.is_none() && f.0 != 0 {
                                batch[cnt] = p2v((f.0 as u64).wrapping_mul(PAGE));
                                cnt += 1;
                                f.0 = 0;
                            }
                        }
                        Err(shared_f) => drop(shared_f),
                    }
                } else {
                    drop(sf);
                }
            }
            si += 1;
        }
        if !def.extra_frames.is_empty() {
            while let Some(blk) = def.extra_frames.pop_block() {
                for sf in blk {
                    if Shared::strong_count(&sf) == 1 {
                        match Shared::try_into_inner(sf) {
                            Ok(mut f) => {
                                if f.1.is_none() && f.2.is_none() && f.0 != 0 {
                                    batch[cnt] = p2v((f.0 as u64).wrapping_mul(PAGE));
                                    cnt += 1;
                                    f.0 = 0;
                                    if cnt == 64 {
                                        let _ = VM_EVENTS.pgfree.fetch_add_relaxed(cnt as u64);
                                        crate::memory::free_pages_batch_order0(&batch[..cnt]);
                                        cnt = 0;
                                    }
                                }
                            }
                            Err(shared_f) => drop(shared_f),
                        }
                    } else {
                        drop(sf);
                    }
                }
            }
        }
        if cnt > 0 {
            let _ = VM_EVENTS.pgfree.fetch_add_relaxed(cnt as u64);
            crate::memory::free_pages_batch_order0(&batch[..cnt]);
        }
        if !def.dirty_sync.is_empty() {
            flush_dirty_sync_deferred(&mut def.dirty_sync);
        }
    }
    #[cfg(verus_keep_ghost)]
    {
        vfs::vops::drop_val(def);
    }
    if let Some(u) = wake_u {
        u.wake_faults();
    }
}

#[derive(Clone)]
pub struct Vma {
    pub start: u64,
    pub end: u64,
    pub prot: u32,
    pub shared: bool,
    pub file: Option<(Arc<FileRef>, u64)>, // (file, offset of `start`)
    pub grows_down: bool,
    pub is_brk: bool,
    pub file_end: u64,
    pub sysv: Option<crate::ipc::ShmAttach>,
    pub special: Option<(&'static str, Arc<Vec<Shared<Frame>>>, usize)>,
    pub locked: bool,
    pub may_write: bool,
    pub wipe_on_fork: bool,
    pub dontdump: bool,
    pub sealed: bool,
    pub hugetlb: bool,
    pub anon_name: Option<Arc<String>>,
    pub wr_guard: Option<Arc<WrMapGuard>>,
}

impl Vma {
    /// Clone VMA geometry/metadata for read-only inspection without duplicating
    /// `ShmAttach` live-attach handles (whose drop counts as a segment detach).
    pub fn clone_meta(&self) -> Vma {
        Vma {
            start: self.start,
            end: self.end,
            prot: self.prot,
            shared: self.shared,
            file: self.file.clone(),
            grows_down: self.grows_down,
            is_brk: self.is_brk,
            file_end: self.file_end,
            sysv: None,
            special: self.special.clone(),
            locked: self.locked,
            may_write: self.may_write,
            wipe_on_fork: self.wipe_on_fork,
            dontdump: self.dontdump,
            sealed: self.sealed,
            hugetlb: self.hugetlb,
            anon_name: self.anon_name.clone(),
            wr_guard: None,
        }
    }
}

pub const ANON_VMA_NAME_MAX_LEN: usize = 80;

pub open spec fn spec_valid_vma_anon_char(b: u8) -> bool {
    0x20u8 <= b && b <= 0x7eu8
        && b != b'\\' && b != b'`' && b != b'$' && b != b'[' && b != b']'
}

/// Validate a `PR_SET_VMA_ANON_NAME` string according to Linux `is_valid_name_char`.
pub fn validate_vma_anon_name(bytes: &[u8]) -> (res: Result<(), i32>)
    ensures
        bytes@.len() >= ANON_VMA_NAME_MAX_LEN ==> res == Err::<(), i32>(vfs::errno::EINVAL),
        res.is_ok() ==> (
            bytes@.len() < ANON_VMA_NAME_MAX_LEN
            && forall|i: int| 0 <= i < bytes@.len() ==> spec_valid_vma_anon_char(bytes@[i])
        ),
{
    if bytes.len() >= ANON_VMA_NAME_MAX_LEN {
        return Err(vfs::errno::EINVAL);
    }
    let mut i: usize = 0;
    while i < bytes.len()
        invariant
            0usize <= i <= bytes@.len(),
            bytes@.len() < ANON_VMA_NAME_MAX_LEN,
            forall|j: int| 0 <= j < i ==> spec_valid_vma_anon_char(bytes@[j]),
        decreases bytes@.len() - i,
    {
        let b = bytes[i];
        if b < 0x20u8 || b > 0x7eu8 || b == b'\\' || b == b'`' || b == b'$' || b == b'[' || b == b']' {
            return Err(vfs::errno::EINVAL);
        }
        i += 1;
    }
    Ok(())
}

pub fn is_anon_shmem_file(f: &FileRef) -> bool {
    vops::str_eq(f.path.as_str(), "/dev/zero (deleted)")
}

fn vma_adv_off(v: &mut Vma, d: u64) {
    if let Some((f, off)) = &v.file {
        v.file = Some((f.clone(), off.saturating_add(d)));
    }
    if let Some((name, pages, pgoff)) = &v.special {
        v.special = Some((*name, pages.clone(), pgoff.saturating_add((d / PAGE) as usize)));
    }
}

/// deny_write_access(): an executable being run cannot be opened for
/// writing (ETXTBSY).
pub struct TextRef { key: (usize, Ino) }
exec static TEXT_CLASS: LockClass = LockClass::new("text_busy");
exec static TEXT_BUSY: SpinLock<BTreeMap<(usize, Ino), u32>> = SpinLock::new(&TEXT_CLASS, BTreeMap::new());
impl TextRef {
    pub fn new(fs: &vfs::FsHandle, ino: Ino) -> Arc<TextRef> {
        let key = (fs.sb_id(), ino);
        {
            let mut t = TEXT_BUSY.lock_irqsave();
            let prev = match t.get(&key) { Some(&c) => c, None => 0 };
            t.insert(key, prev.saturating_add(1));
        }
        Arc::new(TextRef { key })
    }

    fn drop_inner(&mut self) {
        let mut t = TEXT_BUSY.lock_irqsave();
        if let Some(c) = t.get_mut(&self.key) {
            *c = c.saturating_sub(1);
            if *c == 0 { t.remove(&self.key); }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for TextRef {
    fn drop(&mut self) {
        self.drop_inner();
    }
}
pub fn text_busy(fs: &vfs::FsHandle, ino: Ino) -> bool {
    TEXT_BUSY.lock_irqsave().contains_key(&(fs.sb_id(), ino))
}

pub(crate) struct WfVmaTable {
    inner: VmaTable,
}

impl WfVmaTable {
    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        self.inner.spec_wf()
    }

    fn new() -> Self {
        WfVmaTable { inner: VmaTable::new() }
    }

    fn clear(&mut self) {
        *self = WfVmaTable::new();
    }

    fn rebuild_from_sorted(&mut self, spans: Vec<VmaSpan>) -> bool {
        let cur = vops::mem_replace(self, WfVmaTable::new());
        proof { use_type_invariant(&cur); }
        let mut inner = cur.inner;
        let ok = inner.rebuild_from_sorted(spans);
        *self = WfVmaTable { inner };
        ok
    }

    fn mlock_projected_bytes(&self, start: u64, end: u64) -> u64
        requires
            start < end,
            end <= TASK_SIZE,
    {
        proof { use_type_invariant(self); }
        self.inner.mlock_projected_bytes(start, end)
    }
}

#[cfg(not(verus_keep_ghost))]
struct MappedFrame(Shared<Frame>);

#[cfg(not(verus_keep_ghost))]
impl MappedFrame {
    #[inline]
    fn new(f: Shared<Frame>) -> Self {
        if f.5.fetch_add(1) == 0 {
            if f.3 && f.2.is_none() {
                let _ = NR_FILE_MAPPED.fetch_add_relaxed(1);
            } else if !f.3 && f.2.is_none() {
                let _ = NR_ANON_MAPPED.fetch_add_relaxed(1);
            }
        }
        MappedFrame(f)
    }

    #[inline]
    fn into_inner(self) -> Shared<Frame> {
        let f = self.0.clone();
        drop(self);
        f
    }
}

#[cfg(not(verus_keep_ghost))]
impl Clone for MappedFrame {
    #[inline]
    fn clone(&self) -> Self {
        Self::new(self.0.clone())
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for MappedFrame {
    #[inline]
    fn drop(&mut self) {
        if self.0.5.fetch_sub(1) == 1 {
            if self.0.3 && self.0.2.is_none() {
                let _ = NR_FILE_MAPPED.fetch_sub(1);
            } else if !self.0.3 && self.0.2.is_none() {
                let _ = NR_ANON_MAPPED.fetch_sub(1);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone)]
struct PageChunk {
    slots: [Option<MappedFrame>; 64],
    used: u8,
}

pub(crate) struct PageMap {
    #[cfg(not(verus_keep_ghost))]
    chunks: BTreeMap<u64, Arc<PageChunk>>,
    #[cfg(not(verus_keep_ghost))]
    hot: Option<(u64, Arc<PageChunk>)>,
    #[cfg(not(verus_keep_ghost))]
    recycled: Option<Arc<PageChunk>>,
    #[cfg(not(verus_keep_ghost))]
    count: usize,
    #[cfg(verus_keep_ghost)]
    inner: BTreeMap<u64, Shared<Frame>>,
}

impl PageMap {
    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn new() -> Self {
        #[cfg(not(verus_keep_ghost))]
        {
            PageMap { chunks: BTreeMap::new(), hot: None, recycled: None, count: 0 }
        }
        #[cfg(verus_keep_ghost)]
        {
            PageMap { inner: BTreeMap::new() }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn clone_map(&self) -> Self {
        #[cfg(not(verus_keep_ghost))]
        {
            PageMap {
                chunks: self.chunks.clone(),
                hot: self.hot.clone(),
                recycled: None,
                count: self.count,
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            PageMap { inner: self.inner.clone() }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn len(&self) -> usize {
        #[cfg(not(verus_keep_ghost))]
        { self.count }
        #[cfg(verus_keep_ghost)]
        { self.inner.len() }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn is_empty(&self) -> bool {
        #[cfg(not(verus_keep_ghost))]
        { self.count == 0 }
        #[cfg(verus_keep_ghost)]
        { self.inner.is_empty() }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn contains_key(&self, va: &u64) -> bool {
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 { return false; }
            let ck = *va >> 18u64;
            let sl = ((*va >> 12u64) & 63u64) as usize;
            if let Some((hck, hch)) = &self.hot {
                if *hck == ck {
                    return hch.slots[sl].is_some();
                }
            }
            match self.chunks.get(&ck) {
                Some(c) => c.slots[sl].is_some(),
                None => false,
            }
        }
        #[cfg(verus_keep_ghost)]
        { self.inner.contains_key(va) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn get(&self, va: &u64) -> Option<&Shared<Frame>> {
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 { return None; }
            let ck = *va >> 18u64;
            let sl = ((*va >> 12u64) & 63u64) as usize;
            if let Some((hck, hch)) = &self.hot {
                if *hck == ck {
                    return hch.slots[sl].as_ref().map(|m| &m.0);
                }
            }
            match self.chunks.get(&ck) {
                Some(c) => c.slots[sl].as_ref().map(|m| &m.0),
                None => None,
            }
        }
        #[cfg(verus_keep_ghost)]
        { self.inner.get(va) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn get_with_rc(&self, va: &u64) -> Option<(&Shared<Frame>, usize)> {
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 { return None; }
            let ck = *va >> 18u64;
            let sl = ((*va >> 12u64) & 63u64) as usize;
            let chunk = match &self.hot {
                Some((hck, hch)) if *hck == ck => hch,
                _ => self.chunks.get(&ck)?,
            };
            let mf = chunk.slots[sl].as_ref()?;
            // An mm that stops sharing the chunk first adds its own reference to
            // each frame, then gives up that to the chunk (`Arc::make_mut`). Read
            // them the other way round, in that order: else both could be 1 for
            // a page that is still shared.
            let chunks = Arc::strong_count(chunk);
            core::sync::atomic::fence(core::sync::atomic::Ordering::Acquire);
            Some((&mf.0, chunks.saturating_mul(Shared::strong_count(&mf.0))))
        }
        #[cfg(verus_keep_ghost)]
        {
            match self.inner.get(va) {
                Some(f) => Some((f, Shared::strong_count(f))),
                None => None,
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn insert(&mut self, va: u64, f: Shared<Frame>) -> Option<Shared<Frame>> {
        #[cfg(not(verus_keep_ghost))]
        {
            let ck = va >> 18u64;
            let sl = ((va >> 12u64) & 63u64) as usize;
            if let Some((hck, arc_c)) = &mut self.hot {
                if *hck == ck {
                    let ch = Arc::make_mut(arc_c);
                    let prev = ch.slots[sl].replace(MappedFrame::new(f)).map(MappedFrame::into_inner);
                    if prev.is_none() {
                        ch.used += 1;
                        self.count += 1;
                    }
                    return prev;
                }
            }
            if let Some((old_ck, old_arc)) = self.hot.take() {
                self.chunks.insert(old_ck, old_arc);
            }
            let arc_c = match self.chunks.remove(&ck) {
                Some(c) => c,
                None => match self.recycled.take() {
                    Some(rc) if Arc::strong_count(&rc) == 1 => rc,
                    _ => Arc::new(PageChunk { slots: core::array::from_fn(|_| None), used: 0 }),
                },
            };
            self.hot = Some((ck, arc_c));
            if let Some((_, ref mut arc_hot)) = self.hot {
                let ch = Arc::make_mut(arc_hot);
                let prev = ch.slots[sl].replace(MappedFrame::new(f)).map(MappedFrame::into_inner);
                if prev.is_none() {
                    ch.used += 1;
                    self.count += 1;
                }
                prev
            } else {
                None
            }
        }
        #[cfg(verus_keep_ghost)]
        { self.inner.insert(va, f) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn remove(&mut self, va: &u64) -> Option<Shared<Frame>> {
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 { return None; }
            let ck = *va >> 18u64;
            let sl = ((*va >> 12u64) & 63u64) as usize;
            let hot_hit = match &self.hot {
                Some((hck, _)) => *hck == ck,
                None => false,
            };
            if hot_hit {
                let mut hot_empty = false;
                let prev = if let Some((_, ref mut arc_c)) = self.hot {
                    if arc_c.slots[sl].is_none() {
                        return None;
                    }
                    let ch = Arc::make_mut(arc_c);
                    let prev = ch.slots[sl].take().map(MappedFrame::into_inner);
                    if prev.is_some() {
                        ch.used -= 1;
                        self.count -= 1;
                        if ch.used == 0 {
                            hot_empty = true;
                        }
                    }
                    prev
                } else {
                    None
                };
                if hot_empty {
                    if let Some((_, old_arc)) = self.hot.take() {
                        if self.recycled.is_none() && Arc::strong_count(&old_arc) == 1 {
                            self.recycled = Some(old_arc);
                        }
                    }
                }
                return prev;
            }
            match self.chunks.get(&ck) {
                Some(c) if c.slots[sl].is_some() => {}
                _ => return None,
            }
            let mut rem_empty = false;
            let prev = if let Some(arc_c) = self.chunks.get_mut(&ck) {
                let ch = Arc::make_mut(arc_c);
                let prev = ch.slots[sl].take().map(MappedFrame::into_inner);
                if prev.is_some() {
                    ch.used -= 1;
                    self.count -= 1;
                    if ch.used == 0 {
                        rem_empty = true;
                    }
                }
                prev
            } else {
                None
            };
            if rem_empty {
                if let Some(old_arc) = self.chunks.remove(&ck) {
                    if self.recycled.is_none() && Arc::strong_count(&old_arc) == 1 {
                        self.recycled = Some(old_arc);
                    }
                }
            }
            prev
        }
        #[cfg(verus_keep_ghost)]
        { self.inner.remove(va) }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn remove_range_16(&mut self, start: u64, end: u64) -> (res: ([u64; 16], [Option<Shared<Frame>>; 16], usize))
        ensures res.2 <= 16usize,
    {
        let mut out_vas = [0u64; 16];
        let mut out_frames: [Option<Shared<Frame>>; 16] = [
            None, None, None, None, None, None, None, None,
            None, None, None, None, None, None, None, None,
        ];
        let mut n: usize = 0;
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 || start >= end {
                return (out_vas, out_frames, 0);
            }
            let ck_lo = start >> 18u64;
            let ck_hi = end.saturating_sub(PAGE) >> 18u64;
            let mut ck = ck_lo;
            while ck <= ck_hi && n < 16usize {
                let cbase = ck << 18u64;
                let sl_lo = if start > cbase { ((start - cbase) >> 12u64) as usize } else { 0usize };
                let cend = cbase.saturating_add(64u64 * PAGE);
                let sl_hi = if end < cend { (((end - cbase) + PAGE - 1) >> 12u64).min(64) as usize } else { 64usize };
                let hot_hit = match &self.hot {
                    Some((hck, _)) => *hck == ck,
                    None => false,
                };
                if hot_hit {
                    let has_any = match &self.hot {
                        Some((_, c)) => {
                            let mut found = false;
                            for sl in sl_lo..sl_hi {
                                if c.slots[sl].is_some() {
                                    found = true;
                                    break;
                                }
                            }
                            found
                        }
                        None => false,
                    };
                    if has_any {
                        let mut hot_empty = false;
                        if let Some((_, ref mut arc_c)) = self.hot {
                            let ch = Arc::make_mut(arc_c);
                            for sl in sl_lo..sl_hi {
                                if n >= 16usize { break; }
                                if let Some(mf) = ch.slots[sl].take() {
                                    out_vas[n] = cbase | ((sl as u64) << 12u64);
                                    out_frames[n] = Some(mf.into_inner());
                                    n += 1;
                                    ch.used -= 1;
                                    self.count -= 1;
                                }
                            }
                            if ch.used == 0 {
                                hot_empty = true;
                            }
                        }
                        if hot_empty {
                            if let Some((_, old_arc)) = self.hot.take() {
                                if self.recycled.is_none() && Arc::strong_count(&old_arc) == 1 {
                                    self.recycled = Some(old_arc);
                                }
                            }
                        }
                    }
                } else {
                    let has_any = match self.chunks.get(&ck) {
                        Some(c) => {
                            let mut found = false;
                            for sl in sl_lo..sl_hi {
                                if c.slots[sl].is_some() {
                                    found = true;
                                    break;
                                }
                            }
                            found
                        }
                        None => false,
                    };
                    if has_any {
                        let mut rem_empty = false;
                        if let Some(arc_c) = self.chunks.get_mut(&ck) {
                            let ch = Arc::make_mut(arc_c);
                            for sl in sl_lo..sl_hi {
                                if n >= 16usize { break; }
                                if let Some(mf) = ch.slots[sl].take() {
                                    out_vas[n] = cbase | ((sl as u64) << 12u64);
                                    out_frames[n] = Some(mf.into_inner());
                                    n += 1;
                                    ch.used -= 1;
                                    self.count -= 1;
                                }
                            }
                            if ch.used == 0 {
                                rem_empty = true;
                            }
                        }
                        if rem_empty {
                            if let Some(old_arc) = self.chunks.remove(&ck) {
                                if self.recycled.is_none() && Arc::strong_count(&old_arc) == 1 {
                                    self.recycled = Some(old_arc);
                                }
                            }
                        }
                    }
                }
                if ck == u64::MAX { break; }
                ck += 1;
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            let mut tmp_v: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.inner, start, end, &mut tmp_v);
            let mut ti: usize = 0;
            while ti < tmp_v.len() && n < 16usize
                invariant
                    0 <= ti <= tmp_v@.len(),
                    0 <= n <= ti,
                    n <= 16usize,
                decreases tmp_v@.len() - ti,
            {
                let va = tmp_v[ti];
                if let Some(f) = self.inner.remove(&va) {
                    out_vas[n] = va;
                    out_frames[n] = Some(f);
                    n += 1;
                }
                ti += 1;
            }
        }
        (out_vas, out_frames, n)
    }

    pub(crate) fn first_key_in_range(&self, start: u64, end: u64) -> Option<u64> {
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 || start >= end { return None; }
            let ck_lo = start >> 18u64;
            let ck_hi = end.saturating_sub(1) >> 18u64;
            let mut best: Option<u64> = None;
            if let Some((hck, hch)) = &self.hot {
                let ck = *hck;
                if ck >= ck_lo && ck <= ck_hi {
                    let cbase = ck << 18u64;
                    let sl_lo = if start > cbase { ((start - cbase) >> 12u64) as usize } else { 0usize };
                    let cend = cbase.saturating_add(64u64 * PAGE);
                    let sl_hi = if end < cend { (((end - cbase) + PAGE - 1) >> 12u64).min(64) as usize } else { 64usize };
                    for sl in sl_lo..sl_hi {
                        if hch.slots[sl].is_some() {
                            let va = cbase | ((sl as u64) << 12u64);
                            if va >= start && va < end {
                                best = Some(va);
                                break;
                            }
                        }
                    }
                }
            }
            for (&ck, ch) in self.chunks.range(ck_lo..=ck_hi) {
                let cbase = ck << 18u64;
                let sl_lo = if start > cbase { ((start - cbase) >> 12u64) as usize } else { 0usize };
                let cend = cbase.saturating_add(64u64 * PAGE);
                let sl_hi = if end < cend { (((end - cbase) + PAGE - 1) >> 12u64).min(64) as usize } else { 64usize };
                for sl in sl_lo..sl_hi {
                    if ch.slots[sl].is_some() {
                        let va = cbase | ((sl as u64) << 12u64);
                        if va >= start && va < end {
                            return Some(match best { Some(b) if b < va => b, _ => va });
                        }
                    }
                }
            }
            best
        }
        #[cfg(verus_keep_ghost)]
        {
            let mut tmp_v: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.inner, start, end, &mut tmp_v);
            if !tmp_v.is_empty() { Some(tmp_v[0]) } else { None }
        }
    }

    pub(crate) fn collect_keys_in_range(&self, start: u64, end: u64, out: &mut PagedVec<u64>) {
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 || start >= end { return; }
            let ck_lo = start >> 18u64;
            let ck_hi = end.saturating_sub(1) >> 18u64;
            let mut hot_rem = match &self.hot {
                Some((hck, hch)) if *hck >= ck_lo && *hck <= ck_hi => Some((*hck, hch)),
                _ => None,
            };
            for (&ck, ch) in self.chunks.range(ck_lo..=ck_hi) {
                if let Some((hck, hch)) = hot_rem {
                    if hck < ck {
                        Self::push_chunk_keys_range(hck, hch, start, end, out);
                        hot_rem = None;
                    }
                }
                Self::push_chunk_keys_range(ck, ch, start, end, out);
            }
            if let Some((hck, hch)) = hot_rem {
                Self::push_chunk_keys_range(hck, hch, start, end, out);
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            vops::btree_keys_in_range_u64(&self.inner, start, end, out);
        }
    }

    pub(crate) fn collect_keys_from(&self, min_va: u64) -> (res: ([u64; 64], usize))
        ensures
            res.1 <= 64usize,
    {
        let mut out = [0u64; 64];
        let mut n: usize = 0;
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 {
                return (out, 0);
            }
            let min_ck = min_va >> 18u64;
            let mut hot_rem = match &self.hot {
                Some((hck, hch)) if *hck >= min_ck => Some((*hck, hch)),
                _ => None,
            };
            for (&ck, ch) in self.chunks.range(min_ck..) {
                if let Some((hck, hch)) = hot_rem {
                    if hck < ck {
                        let cbase = hck << 18u64;
                        for sl in 0..64usize {
                            if n >= 64usize { return (out, n); }
                            if hch.slots[sl].is_some() {
                                let va = cbase | ((sl as u64) << 12u64);
                                if va >= min_va {
                                    out[n] = va;
                                    n += 1;
                                }
                            }
                        }
                        hot_rem = None;
                    }
                }
                let cbase = ck << 18u64;
                for sl in 0..64usize {
                    if n >= 64usize { return (out, n); }
                    if ch.slots[sl].is_some() {
                        let va = cbase | ((sl as u64) << 12u64);
                        if va >= min_va {
                            out[n] = va;
                            n += 1;
                        }
                    }
                }
            }
            if let Some((hck, hch)) = hot_rem {
                let cbase = hck << 18u64;
                for sl in 0..64usize {
                    if n >= 64usize { return (out, n); }
                    if hch.slots[sl].is_some() {
                        let va = cbase | ((sl as u64) << 12u64);
                        if va >= min_va {
                            out[n] = va;
                            n += 1;
                        }
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            let mut keys: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.inner, min_va, u64::MAX, &mut keys);
            let mut i: usize = 0;
            while i < keys.len() && n < 64usize
                invariant
                    0 <= i <= keys@.len(),
                    0 <= n <= 64usize,
                    out@.len() == 64usize,
                decreases keys@.len() - i,
            {
                out[n] = keys[i];
                n += 1;
                i += 1;
            }
        }
        (out, n)
    }

    pub(crate) fn collect_all_keys(&self, out: &mut PagedVec<u64>) {
        #[cfg(not(verus_keep_ghost))]
        {
            if self.count == 0 { return; }
            let mut hot_rem = match &self.hot {
                Some((hck, hch)) => Some((*hck, hch)),
                None => None,
            };
            for (&ck, ch) in self.chunks.iter() {
                if let Some((hck, hch)) = hot_rem {
                    if hck < ck {
                        Self::push_chunk_keys_all(hck, hch, out);
                        hot_rem = None;
                    }
                }
                Self::push_chunk_keys_all(ck, ch, out);
            }
            if let Some((hck, hch)) = hot_rem {
                Self::push_chunk_keys_all(hck, hch, out);
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            vops::btree_keys_in_range_u64(&self.inner, 0, u64::MAX, out);
        }
    }

    #[cfg(not(verus_keep_ghost))]
    #[inline]
    fn push_chunk_keys_range(ck: u64, ch: &Arc<PageChunk>, start: u64, end: u64, out: &mut PagedVec<u64>) {
        let cbase = ck << 18u64;
        let sl_lo = if start > cbase { ((start - cbase) >> 12u64) as usize } else { 0usize };
        let cend = cbase.saturating_add(64u64 * PAGE);
        let sl_hi = if end < cend { (((end - cbase) + PAGE - 1) >> 12u64).min(64) as usize } else { 64usize };
        for sl in sl_lo..sl_hi {
            if ch.slots[sl].is_some() {
                let va = cbase | ((sl as u64) << 12u64);
                if va >= start && va < end {
                    out.push(va);
                }
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    #[inline]
    fn push_chunk_keys_all(ck: u64, ch: &Arc<PageChunk>, out: &mut PagedVec<u64>) {
        let cbase = ck << 18u64;
        for sl in 0..64usize {
            if ch.slots[sl].is_some() {
                out.push(cbase | ((sl as u64) << 12u64));
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    #[inline]
    fn free_chunk_batch(arc_c: Arc<PageChunk>, batch: &mut [u64; 64], cnt: &mut usize) {
        if Arc::strong_count(&arc_c) == 1 {
            match Arc::try_unwrap(arc_c) {
                Ok(mut ch) => {
                    for slot in ch.slots.iter_mut() {
                        if let Some(mf) = slot.take() {
                            let sf = mf.into_inner();
                            if Shared::strong_count(&sf) == 1 {
                                match Shared::try_into_inner(sf) {
                                    Ok(mut f) => {
                                        if f.1.is_none() && f.2.is_none() && f.0 != 0 {
                                            batch[*cnt] = p2v((f.0 as u64).wrapping_mul(PAGE));
                                            *cnt += 1;
                                            f.0 = 0;
                                            if *cnt == 64 {
                                                let _ = VM_EVENTS.pgfree.fetch_add_relaxed(*cnt as u64);
                                                crate::memory::free_pages_batch_order0(&batch[..*cnt]);
                                                *cnt = 0;
                                            }
                                        }
                                    }
                                    Err(shared_f) => drop(shared_f),
                                }
                            } else {
                                drop(sf);
                            }
                        }
                    }
                }
                Err(shared_c) => drop(shared_c),
            }
        } else {
            drop(arc_c);
        }
    }

    pub(crate) fn drop_and_batch_free(&mut self) {
        #[cfg(not(verus_keep_ghost))]
        {
            self.recycled = None;
            let hot = self.hot.take();
            if self.count == 0 {
                return;
            }
            let chunks = core::mem::take(&mut self.chunks);
            self.count = 0;
            let mut batch = [0u64; 64];
            let mut cnt: usize = 0;
            if let Some((_, arc_c)) = hot {
                Self::free_chunk_batch(arc_c, &mut batch, &mut cnt);
            }
            for (_, arc_c) in chunks {
                Self::free_chunk_batch(arc_c, &mut batch, &mut cnt);
            }
            if cnt > 0 {
                let _ = VM_EVENTS.pgfree.fetch_add_relaxed(cnt as u64);
                crate::memory::free_pages_batch_order0(&batch[..cnt]);
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            self.inner.clear();
        }
    }
}

pub struct Mm {
    pub id: u64,
    #[allow(dead_code)]
    pub(crate) asid_token: u64,
    pub text: Vec<Arc<TextRef>>,
    pub(crate) pt: PageTables,
    pub vmas: BTreeMap<u64, Vma>,
    pub(crate) vma_table: WfVmaTable,
    pub vmas_gen: u64,
    pub(crate) pages: PageMap,
    pub(crate) zero_pages: BTreeMap<u64, ()>,
    pub(crate) swap_pages: BTreeMap<u64, u64>,
    pub(crate) thp_blocks: BTreeMap<u64, Shared<ThpBlock>>,
    pub(crate) thp_subpages: BTreeMap<u64, (usize, Shared<ThpBlock>)>,
    pub(crate) vma_advice: BTreeMap<u64, u32>,
    pub(crate) committed_pages: u64,
    pub brk_start: u64,
    pub brk: u64,
    pub start_stack: u64,
    /// mm->saved_auxv: the auxiliary vector exec gave, or the one
    /// PR_SET_MM_AUXV / PR_SET_MM_MAP set, for /proc/<pid>/auxv.
    pub saved_auxv: Vec<u64>,
    /// mm->start_code, end_code, start_data, end_data: from the main image's
    /// PT_LOAD segments at exec, or from PR_SET_MM.
    pub start_code: u64,
    pub end_code: u64,
    pub start_data: u64,
    pub end_data: u64,
    pub mmap_hint: u64,
    pub(crate) free_hint: u64,
    pub vdso: u64,
    pub uffd: Option<WeakShared<crate::uffd::UserfaultFd>>,
    pub cg_owner_pid: u32,
    pub cg_charged_bytes: u64,
    pub mlockall_flags: u32,
    pub guard_pages: BTreeMap<u64, ()>,
    pub poisoned_pages: BTreeSet<u64>,
    pub(crate) poisoned_map: BTreeMap<u64, ()>,
    pub uffd_wp_pages: BTreeSet<u64>,
    pub(crate) uffd_wp_map: BTreeMap<u64, ()>,
    pub uffd_rwp_pages: BTreeSet<u64>,
    pub(crate) uffd_rwp_map: BTreeMap<u64, ()>,
    pub hugetlb_priv_resv: BTreeSet<u64>,
    pub hugetlb_priv_alloc: BTreeSet<u64>,
    pub membarrier_state: u32,
    pub(crate) maxrss_pages: usize,
    pub(crate) file_mapped_pages: usize,
    /// Where the next search for clean file pages to unmap begins.
    pub(crate) reclaim_cursor: u64,
    /// Reclaim has cleared access flags here: a fault may be for one of them.
    pub(crate) aged: bool,
    pub(crate) has_sealed: bool,
    pub(crate) vma_table_dirty: bool,
    pub(crate) ro_runs: Vec<RoRun>,
    pub(crate) ro_run_pages: usize,
    pub(crate) last_l3_2m: u64,
    pub(crate) last_l3_pfn: usize,
    pub(crate) file_ra: [(usize, Ino, u64, usize); 4],
    pub(crate) file_ra_rr: usize,
}

exec static MM_CLASS: LockClass = LockClass::new("mmap_lock");
pub type MmRef = Shared<Mutex<Mm>>;

pub fn sync_icache(va: u64, len: u64) {
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FlushIcacheRange(va, len), 0);
}

fn asid_for_root_locked(sr: &AsidSlots, root_pa: u64) -> u16
    requires
        sr.spec_wf(),
{
    let cur_gen = sr.alloc.generation();
    match sr.pa_to_tok.get(&root_pa) {
        Some(&tok) if crate::mmu::is_same_asid_gen(tok, cur_gen) => crate::mmu::asid_of(tok),
        _ => 0u16,
    }
}

/// ARMv8.4 `FEAT_TTL` soundness: only emit L3-leaf TTL hint when `last_level`
/// guarantees no 2 MiB L2 THP block or intermediate table entry lies in the flushed range.
const fn tlbi_leaf_ttl(last_level: bool) -> (ttl: u64)
    ensures
        last_level ==> ttl == crate::mmu::TLBI_TTL_4K_L3,
        !last_level ==> ttl == crate::mmu::TLBI_TTL_UNKNOWN,
{
    if last_level { crate::mmu::TLBI_TTL_4K_L3 } else { crate::mmu::TLBI_TTL_UNKNOWN }
}

fn tlb_flush_range_asid(asid: u16, start: u64, end: u64, last_level: bool) {
    if end <= start {
        return;
    }
    let mut cur = start & !0xfffu64;
    let end_up = (end.saturating_add(0xfffu64)) & !0xfffu64;
    if end_up <= cur {
        return;
    }
    let mut rem = (end_up - cur) >> 12u64;
    let leaf_ttl = tlbi_leaf_ttl(last_level);
    if rem == 1u64 {
        let arg = crate::mmu::tlbi_va_arg_ttl(asid, cur, leaf_ttl);
        let op = if last_level { crate::sysreg::CpuOp::TlbiVale1is } else { crate::sysreg::CpuOp::TlbiVae1is };
        let _ = crate::sysreg::cpu_op(op, arg);
        return;
    }
    if crate::mmu::has_tlbirange() && rem <= 4096u64 {
        let ttl_lvl = if last_level { 3u64 } else { 0u64 };
        let op = if last_level { crate::sysreg::CpuOp::TlbiRvale1is } else { crate::sysreg::CpuOp::TlbiRvae1is };
        while rem >= 2u64
            invariant
                ttl_lvl < 4u64,
            decreases rem,
        {
            let (sc, num, step) = crate::mmu::plan_tlbi_range_step(rem);
            let arg = crate::mmu::encode_tlbi_range_arg(asid, cur, num, sc, crate::mmu::TLBI_RANGE_TG_4K, ttl_lvl);
            let _ = crate::sysreg::cpu_op(op, arg);
            cur = cur.saturating_add(step << 12u64);
            rem -= step;
        }
        if rem == 1u64 {
            let arg = crate::mmu::tlbi_va_arg_ttl(asid, cur, leaf_ttl);
            let lop = if last_level { crate::sysreg::CpuOp::TlbiVale1is } else { crate::sysreg::CpuOp::TlbiVae1is };
            let _ = crate::sysreg::cpu_op(lop, arg);
        }
    } else {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiAside1is, (asid as u64) << 48);
    }
}

fn tlb_flush_page(va: u64, root_pa: u64) {
    if root_pa == 0 {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
        return;
    }
    let st = ASID_STATE.lock_irqsave_inv();
    let asid = asid_for_root_locked(st.borrow(), root_pa);
    if asid != 0 {
        let arg = crate::mmu::tlbi_va_arg_ttl(asid, va, crate::mmu::TLBI_TTL_4K_L3);
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVale1is, arg);
    } else {
        crate::sysreg::barrier_dsb_ishst_isb();
    }
    st.unlock();
}

fn tlb_flush_asid(root_pa: u64) {
    if root_pa == 0 {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
        return;
    }
    let st = ASID_STATE.lock_irqsave_inv();
    let asid = asid_for_root_locked(st.borrow(), root_pa);
    if asid != 0 {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiAside1is, (asid as u64) << 48);
    } else {
        crate::sysreg::barrier_dsb_ishst_isb();
    }
    st.unlock();
}

impl Mm {
    fn resolve_asid_fast(&mut self) -> u16 {
        let root_pa = self.pt.root_pa();
        if root_pa == 0 {
            return 0;
        }
        let cur_gen = ASID_GEN_FAST.load_relaxed();
        let a = crate::mmu::asid_of(self.asid_token);
        if a != 0 && crate::mmu::gen_of(self.asid_token) == cur_gen {
            return a;
        }
        let st = ASID_STATE.lock_irqsave_inv();
        let asid = asid_for_root_locked(st.borrow(), root_pa);
        let gen_now = st.borrow().alloc.generation();
        st.unlock();
        if asid != 0 {
            self.asid_token = (gen_now << 16) | (asid as u64);
        } else {
            self.asid_token = 0;
        }
        asid
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn has_thp_in_range(&self, start: u64, end: u64) -> bool {
        if self.thp_blocks.is_empty() || start >= end {
            return false;
        }
        let lo = start & !(HUGE_PAGE_SIZE - 1);
        vops::btree_has_key_in_range_u64(&self.thp_blocks, lo, end)
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn has_ro_run_in_range(&self, start: u64, end: u64) -> bool {
        if self.ro_runs.is_empty() || start >= end {
            return false;
        }
        let mut i: usize = 0;
        while i < self.ro_runs.len()
            invariant 0 <= i <= self.ro_runs@.len(),
            decreases self.ro_runs@.len() - i,
        {
            if self.ro_runs[i].end > start && self.ro_runs[i].start < end {
                return true;
            }
            i += 1;
        }
        false
    }

    fn tlb_flush_page_fast(&mut self, va: u64) {
        if self.pt.root_pa() == 0 {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
            return;
        }
        let asid = self.resolve_asid_fast();
        if asid != 0 {
            let ttl = if !self.has_thp_in_range(va, va.saturating_add(PAGE)) { crate::mmu::TLBI_TTL_4K_L3 } else { crate::mmu::TLBI_TTL_UNKNOWN };
            let arg = crate::mmu::tlbi_va_arg_ttl(asid, va, ttl);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVale1is, arg);
        } else {
            crate::sysreg::barrier_dsb_ishst_isb();
        }
    }

    fn tlb_flush_huge_2m_fast(&mut self, va_2m: u64) {
        if self.pt.root_pa() == 0 {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
            return;
        }
        let asid = self.resolve_asid_fast();
        if asid != 0 {
            let arg = crate::mmu::tlbi_va_arg_ttl(asid, va_2m, crate::mmu::TLBI_TTL_4K_L2);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVale1is, arg);
        } else {
            crate::sysreg::barrier_dsb_ishst_isb();
        }
    }

    fn tlb_flush_range_fast(&mut self, start: u64, end: u64, last_level: bool) {
        if self.pt.root_pa() == 0 {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
            return;
        }
        let asid = self.resolve_asid_fast();
        if asid != 0 {
            let ll = last_level && !self.has_thp_in_range(start, end);
            tlb_flush_range_asid(asid, start, end, ll);
        } else {
            crate::sysreg::barrier_dsb_ishst_isb();
        }
    }

    fn insert_poisoned(&mut self, p: u64) {
        self.poisoned_pages.insert(p);
        self.poisoned_map.insert(p, ());
    }

    fn remove_poisoned(&mut self, p: u64) {
        self.poisoned_pages.remove(&p);
        self.poisoned_map.remove(&p);
    }

    fn insert_uffd_wp(&mut self, p: u64) {
        self.uffd_wp_pages.insert(p);
        self.uffd_wp_map.insert(p, ());
    }

    fn remove_uffd_wp(&mut self, p: u64) {
        self.uffd_wp_pages.remove(&p);
        self.uffd_wp_map.remove(&p);
    }

    fn insert_uffd_rwp(&mut self, p: u64) {
        self.uffd_rwp_pages.insert(p);
        self.uffd_rwp_map.insert(p, ());
    }

    fn remove_uffd_rwp(&mut self, p: u64) {
        self.uffd_rwp_pages.remove(&p);
        self.uffd_rwp_map.remove(&p);
    }

    fn eff_prot_for(&self, page: u64, base_prot: u32) -> (prot: u32)
        ensures
            (prot & !base_prot) == 0u32,
    {
        proof {
            assert(
                (0u32 & !base_prot) == 0u32
                && ((base_prot & !PROT_WRITE) & !base_prot) == 0u32
                && (base_prot & !base_prot) == 0u32
            ) by (bit_vector)
                requires PROT_WRITE == 2u32;
        }
        if !self.uffd_rwp_pages.is_empty() && self.uffd_rwp_pages.contains(&page) {
            0u32
        } else if !self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&page) {
            base_prot & !PROT_WRITE
        } else {
            base_prot
        }
    }

    fn thp_split_if_needed(&mut self, va: u64) -> bool {
        let base_2m = va & !(HUGE_PAGE_SIZE - 1);
        let Some(blk) = self.thp_blocks.get(&base_2m).cloned() else {
            return true;
        };
        let root_pa = self.pt.root_pa();
        let prep = crate::memory::with_zone!(|z| self.pt.split_huge_2m_break(z, base_2m));
        let Some((l2_tbl, idx2, l3)) = prep else {
            return false;
        };
        if self.last_l3_2m == base_2m {
            self.last_l3_2m = u64::MAX;
            self.last_l3_pfn = 0;
        }
        self.thp_blocks.remove(&base_2m);
        tlb_flush_asid(root_pa);
        crate::memory::with_zone!(|z| {
            if idx2 < mm::pgtable::ENTRIES {
                self.pt.split_huge_2m_make(z, l2_tbl, idx2, l3);
            }
        });
        crate::sysreg::barrier_dsb_ishst_isb();
        let mut i: u64 = 0;
        while i < 512u64
            decreases 512u64 - i,
        {
            let sub_va = base_2m.saturating_add(i * PAGE);
            if !self.pages.contains_key(&sub_va) {
                self.thp_subpages.insert(sub_va, (blk.base_pfn.saturating_add(i as usize), blk.clone()));
            }
            i += 1;
        }
        let mut ts = THP_SYSCTL.lock_irqsave();
        ts.anon_split = ts.anon_split.saturating_add(1);
        true
    }

    fn vmas_pair_mergeable(&self, l: &Vma, r: &Vma) -> bool {
        let l_adv = match self.vma_advice.get(&l.start) { Some(&a) => a, None => 0 };
        let r_adv = match self.vma_advice.get(&r.start) { Some(&a) => a, None => 0 };
        let adv_eq = l_adv == r_adv;
        let (same_file, pgoff_ok) = match (&l.file, &r.file) {
            (None, None) => (true, true),
            (Some((f1, o1)), Some((f2, o2))) => {
                let sf = f1.fs.sb_id() == f2.fs.sb_id()
                    && f1.ino == f2.ino
                    && l.file_end == r.file_end;
                (sf, o1.saturating_add(l.end.saturating_sub(l.start)) == *o2)
            }
            _ => (false, false),
        };
        let anon_name_eq = match (&l.anon_name, &r.anon_name) {
            (None, None) => true,
            (Some(a), Some(b)) => vops::str_eq(a.as_str(), b.as_str()),
            _ => false,
        };
        !l.grows_down && !r.grows_down
            && !l.hugetlb && !r.hugetlb
            && l.special.is_none() && r.special.is_none()
            && l.sysv.is_none() && r.sysv.is_none()
            && l.is_brk == r.is_brk
            && l.locked == r.locked
            && l.may_write == r.may_write
            && l.wipe_on_fork == r.wipe_on_fork
            && l.dontdump == r.dontdump
            && l.sealed == r.sealed
            && anon_name_eq
            && adv_eq
            && vmas_can_merge(l.end, r.start, l.prot, r.prot, l.shared, r.shared, 0, 0, same_file, pgoff_ok)
    }

    pub fn set_vma_anon_name(&mut self, start: u64, end: u64, name: Option<Arc<String>>) -> Result<(), i32> {
        if start >= end || (start & (PAGE - 1)) != 0 || (end & (PAGE - 1)) != 0 || end > TASK_SIZE {
            return Err(vfs::errno::EINVAL);
        }
        let mut hit: Vec<u64> = Vec::new();
        self.collect_overlapping_vma_keys(start, end, &mut hit);
        let mut cov = start;
        let mut hi: usize = 0;
        while hi < hit.len() && cov < end
            invariant
                0usize <= hi <= hit@.len(),
                start <= cov <= end,
            decreases hit@.len() - hi,
        {
            if let Some(v) = self.vmas.get(&hit[hi]) {
                if v.start > cov {
                    return Err(vfs::errno::ENOMEM);
                }
                if v.end > cov {
                    if v.special.is_some() || v.sysv.is_some() {
                        return Err(vfs::errno::EINVAL);
                    }
                    if let Some((ref f, _)) = v.file {
                        if !is_anon_shmem_file(f) {
                            return Err(vfs::errno::EINVAL);
                        }
                    }
                    cov = if v.end < end { v.end } else { end };
                }
            }
            hi += 1;
        }
        if cov < end {
            return Err(vfs::errno::ENOMEM);
        }
        let mut wi: usize = 0;
        while wi < hit.len()
            invariant 0usize <= wi <= hit@.len(),
            decreases hit@.len() - wi,
        {
            let k = hit[wi];
            wi += 1;
            if let Some(v) = self.vmas.remove(&k) {
                let adv = if self.vma_advice.is_empty() { 0 } else { match self.vma_advice.remove(&k) { Some(a) => a, None => 0 } };
                let mid_k = self.split_one_vma(v, start, end, adv);
                if let Some(m) = self.vmas.get_mut(&mid_k) {
                    m.anon_name = name.clone();
                }
            }
        }
        let mut keys: Vec<u64> = Vec::new();
        self.collect_overlapping_vma_keys(start, end, &mut keys);
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0usize <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            let k = keys[ki];
            if self.vmas.contains_key(&k) { self.vma_try_merge(k); }
            ki += 1;
        }
        self.vma_table_dirty = true;
        self.vmas_gen = self.vmas_gen.wrapping_add(1);
        Ok(())
    }

    fn vma_try_merge(&mut self, start_key: u64) {
        let mut cur_k: u64 = start_key;
        let prev_opt = vops::btree_prev_key_u64(&self.vmas, cur_k);
        if let Some(prev_k) = prev_opt {
            let can = match (self.vmas.get(&prev_k), self.vmas.get(&cur_k)) {
                (Some(l), Some(r)) => self.vmas_pair_mergeable(l, r),
                _ => false,
            };
            if can {
                if let Some(r_vma) = self.vmas.remove(&cur_k) {
                    self.vma_advice.remove(&cur_k);
                    if let Some(l_vma) = self.vmas.get_mut(&prev_k) {
                        l_vma.end = r_vma.end;
                    }
                    cur_k = prev_k;
                    self.vmas_gen = self.vmas_gen.wrapping_add(1);
                }
            }
        }
        let next_opt = vops::btree_next_key_u64(&self.vmas, cur_k);
        if let Some(next_k) = next_opt {
            let can = match (self.vmas.get(&cur_k), self.vmas.get(&next_k)) {
                (Some(l), Some(r)) => self.vmas_pair_mergeable(l, r),
                _ => false,
            };
            if can {
                if let Some(r_vma) = self.vmas.remove(&next_k) {
                    self.vma_advice.remove(&next_k);
                    if let Some(l_vma) = self.vmas.get_mut(&cur_k) {
                        l_vma.end = r_vma.end;
                    }
                    self.vmas_gen = self.vmas_gen.wrapping_add(1);
                }
            }
        }
    }

    pub(crate) fn collect_overlapping_vma_keys(&self, start: u64, end: u64, out: &mut Vec<u64>) {
        if start >= end || self.vmas.is_empty() {
            return;
        }
        if let Some(pk) = vops::btree_prev_key_u64(&self.vmas, start) {
            if let Some(v) = self.vmas.get(&pk) {
                if v.end > start {
                    out.push(pk);
                }
            }
        }
        vops::btree_keys_in_range_u64(&self.vmas, start, end, out);
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn sync_vma_table(&mut self) {
        let mut spans: Vec<VmaSpan> = Vec::with_capacity(self.vmas.len());
        let mut it = self.vmas.iter();
        while let Some((_, v)) = it.next() {
            spans.push(make_vma_span(v.start, v.end, v.prot, v.locked, v.sealed, v.hugetlb, v.grows_down));
        }
        let _ = self.vma_table.rebuild_from_sorted(spans);
        self.vma_table_dirty = false;
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn update_committed(&mut self) {
        self.vma_table_dirty = true;
        let mut new_cp: u64 = 0;
        {
            let mut it = self.vmas.iter();
            while let Some((_, v)) = it.next() {
                if !v.shared && v.file.is_none() && v.special.is_none() && (v.prot & PROT_WRITE) != 0 {
                    new_cp = new_cp.saturating_add(v.end.saturating_sub(v.start) / PAGE);
                }
            }
        }
        let old_cp = self.committed_pages;
        if new_cp > old_cp {
            TOTAL_COMMITTED_PAGES.fetch_add(new_cp - old_cp);
        } else if old_cp > new_cp {
            TOTAL_COMMITTED_PAGES.fetch_sub(old_cp - new_cp);
        }
        self.committed_pages = new_cp;
        self.vmas_gen = self.vmas_gen.wrapping_add(1);
    }

    fn split_one_vma(&mut self, v: Vma, start: u64, end: u64, adv: u32) -> u64 {
        self.vmas_gen = self.vmas_gen.wrapping_add(1);
        if vma_range_is_wf(v.start, v.end) && vma_range_is_wf(start, end) && ranges_overlap(v.start, v.end, start, end) {
            let sp = split_vma_bounds(v.start, v.end, start, end);
            if sp.has_left {
                let mut l = v.clone();
                l.end = sp.mid_start;
                if adv != 0 { self.vma_advice.insert(l.start, adv); }
                self.vmas.insert(l.start, l);
            }
            if sp.has_right {
                let mut r = v.clone();
                vma_adv_off(&mut r, sp.right_off);
                r.start = sp.mid_end;
                if adv != 0 { self.vma_advice.insert(r.start, adv); }
                self.vmas.insert(r.start, r);
            }
            let mut m = v.clone();
            vma_adv_off(&mut m, sp.mid_off);
            m.start = sp.mid_start;
            m.end = sp.mid_end;
            if adv != 0 { self.vma_advice.insert(sp.mid_start, adv); }
            self.vmas.insert(sp.mid_start, m);
            sp.mid_start
        } else {
            let s = if v.start > start { v.start } else { start };
            let e = if v.end < end { v.end } else { end };
            if v.start < s {
                let mut l = v.clone();
                l.end = s;
                if adv != 0 { self.vma_advice.insert(l.start, adv); }
                self.vmas.insert(l.start, l);
            }
            if v.end > e {
                let mut r = v.clone();
                vma_adv_off(&mut r, e.saturating_sub(v.start));
                r.start = e;
                if adv != 0 { self.vma_advice.insert(r.start, adv); }
                self.vmas.insert(r.start, r);
            }
            let mut m = v.clone();
            vma_adv_off(&mut m, s.saturating_sub(v.start));
            m.start = s;
            m.end = e;
            if adv != 0 { self.vma_advice.insert(s, adv); }
            self.vmas.insert(s, m);
            s
        }
    }

    fn ensure_unshared_for_write(&mut self, page: u64, prot: u32) -> Result<(), i32> {
        let priv_hugetlb = match self.find(page) {
            Some(v) => v.hugetlb && !v.shared,
            None => false,
        };
        if priv_hugetlb {
            let va_hp = page & !(HUGE_PAGE_SIZE - 1);
            if !self.hugetlb_priv_alloc.contains(&va_hp) {
                let res = {
                    let mut pool = HUGE_POOL.lock_irqsave_inv();
                    let r = if self.hugetlb_priv_resv.contains(&va_hp) {
                        let r = pool.borrow_mut().alloc_from_reserve();
                        if r.is_ok() { self.hugetlb_priv_resv.remove(&va_hp); }
                        r
                    } else {
                        pool.borrow_mut().alloc_no_reserve()
                    };
                    pool.unlock();
                    r
                };
                res?;
                self.hugetlb_priv_alloc.insert(va_hp);
            }
        }
        let eff = if self.uffd_wp_pages.contains(&page) { prot & !PROT_WRITE } else { prot };
        let base_2m = page & !(HUGE_PAGE_SIZE - 1);
        let blk_shared = match self.thp_blocks.get(&base_2m) {
            Some(b) => Shared::strong_count(b) > 1,
            None => false,
        };
        if blk_shared && !self.thp_split_if_needed(page) {
            return Err(vfs::errno::ENOMEM);
        }
        if let Some((pfn, blk)) = self.thp_subpages.get(&page).cloned() {
            let sc_raw = Shared::strong_count(&blk);
            let sc = if sc_raw > 1 { sc_raw } else { 1 };
            if matches!(cow_write_decision(sc), CowWriteAction::CopyToNewFrame) {
                let nf = Frame::new_zeroed().ok_or(vfs::errno::ENOMEM)?;
                nf.copy_from_pfn(pfn);
                if !self.map_frame_ex(page, Shared::new(nf), eff, (eff & PROT_EXEC) != 0) {
                    return Err(vfs::errno::ENOMEM);
                }
            }
            return Ok(());
        }
        if self.zero_pages.contains_key(&page) {
            let nf = Frame::new_zeroed().ok_or(vfs::errno::ENOMEM)?;
            if !self.map_frame_ex(page, Shared::new(nf), eff, (eff & PROT_EXEC) != 0) {
                return Err(vfs::errno::ENOMEM);
            }
            return Ok(());
        }
        let (is_shared, shared_file, wr_allowed) = match self.find(page) {
            Some(v) => {
                let wr_ok = if v.special.is_some() {
                    v.may_write && (v.prot & PROT_WRITE) != 0
                } else if v.shared {
                    v.may_write && (v.prot & PROT_WRITE) != 0
                } else {
                    true
                };
                let sf = if v.shared && !v.hugetlb && v.special.is_none() {
                    match &v.file {
                        Some((f_ref, off)) => Some((f_ref.fs.sb_id(), f_ref.ino, off.saturating_add(page.saturating_sub(v.start)))),
                        None => None,
                    }
                } else {
                    None
                };
                (v.shared || v.special.is_some(), sf, wr_ok)
            }
            None => (false, None, false),
        };
        if !wr_allowed {
            return Err(vfs::errno::EIO);
        }
        if !is_shared && !self.ro_runs.is_empty() && !self.pages.contains_key(&page) {
            let mut ro_pfn: Option<usize> = None;
            let mut ri: usize = 0;
            while ri < self.ro_runs.len()
                invariant
                    0 <= ri <= self.ro_runs@.len(),
                decreases self.ro_runs@.len() - ri,
            {
                let rr = &self.ro_runs[ri];
                if rr.start <= page && page < rr.end {
                    let diff = page - rr.start;
                    let idx_u64 = diff >> 12u64;
                    if idx_u64 < 16u64 {
                        let idx = idx_u64 as usize;
                        if idx < rr.len {
                            ro_pfn = Some(rr.pfns[idx]);
                        }
                    }
                    break;
                }
                ri += 1;
            }
            if let Some(pfn) = ro_pfn {
                let mut ro_in: Option<RoRun> = None;
                let mut ro_ex: Vec<RoRun> = Vec::new();
                self.unmap_ro_runs_in_range(page, page.saturating_add(PAGE), &mut ro_in, &mut ro_ex);
                let nf = Frame::new_zeroed().ok_or(vfs::errno::ENOMEM)?;
                nf.copy_from_pfn(pfn);
                vfs::vops::drop_val(ro_in);
                vfs::vops::drop_val(ro_ex);
                if !self.map_frame_ex(page, Shared::new(nf), eff, (eff & PROT_EXEC) != 0) {
                    return Err(vfs::errno::ENOMEM);
                }
                return Ok(());
            }
        }
        if let Some((fp, ino, foff)) = shared_file {
            let mut pc_g = PAGE_CACHE.lock_irqsave();
            let pc = &mut *pc_g;
            if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                if let Some(ent) = sp.entries.get_mut(&foff) {
                    if !ent.dirty {
                        ent.dirty = true;
                        sp.dirty_count = sp.dirty_count.saturating_add(1);
                        pc.dirty_pages = pc.dirty_pages.saturating_add(1);
                        pc_sync_dirty_atomic(pc);
                    }
                }
            }
        }
        if !is_shared {
            if let Some((f_ref, sc)) = self.pages.get_with_rc(&page) {
                let f = f_ref.clone();
                let stored_refs = if sc > 1 { sc } else { 1 };
                if matches!(cow_write_decision(stored_refs), CowWriteAction::CopyToNewFrame) || f.is_file_backed() {
                    if stored_refs >= 2 {
                        let _ = cow_fault_unshare_refcount_step(stored_refs);
                    }
                    let nf = Frame::new_uninit().ok_or(vfs::errno::ENOMEM)?;
                    nf.copy_from(&f);
                    if !self.map_frame_ex(page, Shared::new(nf), eff, (eff & PROT_EXEC) != 0) {
                        return Err(vfs::errno::ENOMEM);
                    }
                }
            }
        }
        Ok(())
    }

    fn split_thp_range(&mut self, start: u64, end: u64) -> bool {
        if self.thp_blocks.is_empty() {
            return true;
        }
        let mut thp_hits: Vec<u64> = Vec::new();
        {
            let bkeys = vops::btree_keys(&self.thp_blocks);
            let mut bki: usize = 0;
            while bki < bkeys.len()
                decreases bkeys@.len() - bki,
            {
                let b = bkeys[bki];
                if b < end && b.saturating_add(HUGE_PAGE_SIZE) > start {
                    thp_hits.push(if b > start { b } else { start });
                }
                bki += 1;
            }
        }
        let mut all_ok = true;
        let mut i: usize = 0;
        while i < thp_hits.len()
            decreases thp_hits@.len() - i,
        {
            if !self.thp_split_if_needed(thp_hits[i]) {
                all_ok = false;
            }
            i += 1;
        }
        all_ok
    }

    /// Every page of `start..end` with an entry in one of the page maps.
    fn collect_vas_in_range(&self, start: u64, end: u64) -> PagedVec<u64> {
        let mut out: PagedVec<u64> = PagedVec::new();
        if start >= end {
            return out;
        }
        if end.saturating_sub(start) == PAGE {
            if self.pages.contains_key(&start)
                || (!self.zero_pages.is_empty() && self.zero_pages.contains_key(&start))
                || (!self.swap_pages.is_empty() && self.swap_pages.contains_key(&start))
                || (!self.thp_subpages.is_empty() && self.thp_subpages.contains_key(&start))
            {
                out.push(start);
            }
            return out;
        }
        self.pages.collect_keys_in_range(start, end, &mut out);
        if !self.zero_pages.is_empty() {
            vops::btree_keys_in_range_u64(&self.zero_pages, start, end, &mut out);
        }
        if !self.swap_pages.is_empty() {
            vops::btree_keys_in_range_u64(&self.swap_pages, start, end, &mut out);
        }
        if !self.thp_subpages.is_empty() {
            vops::btree_keys_in_range_u64(&self.thp_subpages, start, end, &mut out);
        }
        out
    }

    pub fn new() -> Option<MmRef> {
        ensure_mm_hooks();
        Self::new_inner(true)
    }

    fn new_inner(register: bool) -> Option<MmRef> {
        let pt = crate::memory::with_zone!(|z| PageTables::new(z))?;
        let id = NEXT_MM_ID.fetch_add(1);
        let mut rbuf = [0u8; 8];
        crate::random::fill(&mut rbuf);
        let pers = match crate::process::current_process() {
            Some(p) => p.personality.load(),
            None => 0,
        };
        let mmap_hint = aslr_mmap_top(MMAP_TOP - 0x1_0000_0000, vops::u64_from_le(rbuf), pers);
        let asid_token = {
            let mut st = ASID_STATE.lock_irqsave_inv();
            let (tok, rol) = asid_alloc_locked(st.borrow_mut(), pt.root_pa());
            if rol {
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
            }
            st.unlock();
            tok
        };
        let root_pa = pt.root_pa();
        let mm_ref = Shared::new(Mutex::new_with_tag(&MM_CLASS, Mm {
            id, asid_token, text: Vec::new(), pt,
            vmas: BTreeMap::new(), vma_table: WfVmaTable::new(), vmas_gen: 0, pages: PageMap::new(),
            zero_pages: BTreeMap::new(), swap_pages: BTreeMap::new(),
            thp_blocks: BTreeMap::new(), thp_subpages: BTreeMap::new(),
            vma_advice: BTreeMap::new(), committed_pages: 0,
            brk_start: 0, brk: 0, start_stack: 0, saved_auxv: Vec::new(),
            start_code: 0, end_code: 0, start_data: 0, end_data: 0, mmap_hint, free_hint: mmap_hint, vdso: 0, uffd: None,
            cg_owner_pid: 0, cg_charged_bytes: 0, mlockall_flags: 0,
            guard_pages: BTreeMap::new(), poisoned_pages: BTreeSet::new(),
            poisoned_map: BTreeMap::new(),
            uffd_wp_pages: BTreeSet::new(), uffd_wp_map: BTreeMap::new(),
            uffd_rwp_pages: BTreeSet::new(), uffd_rwp_map: BTreeMap::new(),
            hugetlb_priv_resv: BTreeSet::new(),
            hugetlb_priv_alloc: BTreeSet::new(), membarrier_state: 0, maxrss_pages: 0, file_mapped_pages: 0, reclaim_cursor: 0, aged: false, has_sealed: false,
            vma_table_dirty: false,
            ro_runs: Vec::new(),
            ro_run_pages: 0,
            last_l3_2m: u64::MAX,
            last_l3_pfn: 0,
            file_ra: [(0, 0, 0, 0); 4],
            file_ra_rr: 0,
        }, root_pa));
        if register {
            MM_REGISTRY.lock_irqsave().insert(id, Shared::downgrade(&mm_ref));
        }
        Some(mm_ref)
    }

    pub fn has_page(&self, va: u64) -> bool {
        let p = page_down(va);
        if self.pages.contains_key(&p)
            || self.zero_pages.contains_key(&p)
            || self.swap_pages.contains_key(&p)
            || self.thp_subpages.contains_key(&p)
            || self.thp_blocks.contains_key(&(p & !(HUGE_PAGE_SIZE - 1)))
        {
            return true;
        }
        let mut ri: usize = 0;
        while ri < self.ro_runs.len()
            invariant 0 <= ri <= self.ro_runs@.len(),
            decreases self.ro_runs@.len() - ri,
        {
            if self.ro_runs[ri].start <= p && p < self.ro_runs[ri].end {
                return true;
            }
            ri += 1;
        }
        false
    }

    fn copy_from_ro_run(&self, page: u64, pg_off: usize, out: &mut [u8]) -> bool {
        let mut ri: usize = 0;
        while ri < self.ro_runs.len()
            invariant 0 <= ri <= self.ro_runs@.len(),
            decreases self.ro_runs@.len() - ri,
        {
            let run = &self.ro_runs[ri];
            if run.start <= page && page < run.end {
                let idx = ((page - run.start) >> 12u64) as usize;
                if idx < run.len && idx < 16usize {
                    if let Some(ref p) = run.pages[idx] {
                        let s = p.as_slice();
                        if pg_off <= s.len() && out.len() <= s.len() - pg_off {
                            vops::slice_copy(out, &s[pg_off..pg_off + out.len()]);
                            return true;
                        }
                    }
                }
                return false;
            }
            ri += 1;
        }
        false
    }

    fn unmap_ro_runs_in_range(&mut self, start: u64, end: u64, out_inline: &mut Option<RoRun>, out_extra: &mut Vec<RoRun>) {
        if self.ro_runs.is_empty() || start >= end {
            return;
        }
        let mut min_s = u64::MAX;
        let mut max_e = 0u64;
        let mut any = false;
        let mut i: usize = 0;
        while i < self.ro_runs.len()
            invariant 0 <= i <= self.ro_runs@.len(),
            decreases self.ro_runs@.len() - i,
        {
            let hit = self.ro_runs[i].start < end && self.ro_runs[i].end > start;
            if hit {
                let r = self.ro_runs.swap_remove(i);
                self.ro_run_pages = self.ro_run_pages.saturating_sub(r.len);
                pt_unmap_contig_lockless(&mut self.pt, r.start, r.len);
                if r.start < min_s { min_s = r.start; }
                if r.end > max_e { max_e = r.end; }
                any = true;
                if out_inline.is_none() {
                    *out_inline = Some(r);
                } else {
                    out_extra.push(r);
                }
            } else {
                i += 1;
            }
        }
        if any && min_s < max_e {
            self.tlb_flush_range_fast(min_s, max_e, true);
        }
    }

    fn unmap_ro_runs_for_inode(&mut self, sb: usize, ino: Ino, out_inline: &mut Option<RoRun>, out_extra: &mut Vec<RoRun>) {
        if self.ro_runs.is_empty() {
            return;
        }
        let mut min_s = u64::MAX;
        let mut max_e = 0u64;
        let mut any = false;
        let mut i: usize = 0;
        while i < self.ro_runs.len()
            invariant 0 <= i <= self.ro_runs@.len(),
            decreases self.ro_runs@.len() - i,
        {
            let hit = self.ro_runs[i].sb == sb && self.ro_runs[i].ino == ino;
            if hit {
                let r = self.ro_runs.swap_remove(i);
                self.ro_run_pages = self.ro_run_pages.saturating_sub(r.len);
                pt_unmap_contig_lockless(&mut self.pt, r.start, r.len);
                if r.start < min_s { min_s = r.start; }
                if r.end > max_e { max_e = r.end; }
                any = true;
                if out_inline.is_none() {
                    *out_inline = Some(r);
                } else {
                    out_extra.push(r);
                }
            } else {
                i += 1;
            }
        }
        if any && min_s < max_e {
            self.tlb_flush_range_fast(min_s, max_e, true);
        }
    }

    pub fn install_uffd_page(&mut self, va: u64, f: Shared<Frame>) -> bool {
        let page = page_down(va);
        let Some(v_prot) = self.find(page).map(|v| v.prot) else { return false };
        let prot = if self.uffd_wp_pages.contains(&page) { v_prot & !PROT_WRITE } else { v_prot };
        self.map_frame_ex(page, f, prot, (prot & PROT_EXEC) != 0)
    }

    /// Atomically move a single page from `src` to `dst` under `mm.lock()` for `UFFDIO_MOVE`.
    /// Checks `dst` occupancy (`-EEXIST`) before `src` (`-ENOENT`) to match Linux 6.8+ semantics
    /// and avoid TOCTOU races with concurrent `UFFDIO_MOVE` callers.
    pub fn move_uffd_page(
        &mut self,
        dst: u64,
        src: u64,
        allow_src_holes: bool,
        fallback_frame: &mut Option<Shared<Frame>>,
    ) -> Result<(), i32> {
        let dst_p = page_down(dst);
        let src_p = page_down(src);
        let Some(dst_prot) = self.find(dst_p).map(|v| v.prot) else {
            return Err(vfs::errno::EFAULT);
        };
        if self.has_page(dst_p) {
            return Err(vfs::errno::EEXIST);
        }
        let (src_special, src_shared, src_prot) = match self.find(src_p) {
            Some(v) => (v.special.is_some(), v.shared, v.prot),
            None => return Err(vfs::errno::EFAULT),
        };
        if src_special {
            return Err(vfs::errno::EINVAL);
        }
        if !self.has_page(src_p) {
            return if allow_src_holes { Ok(()) } else { Err(vfs::errno::ENOENT) };
        }
        if !self.thp_blocks.is_empty() && !self.thp_split_if_needed(src_p) {
            return Err(vfs::errno::ENOMEM);
        }
        let fast_zero_copy = !src_shared
            && match self.pages.get_with_rc(&src_p) {
                Some((f_ref, sc)) => sc == 1 && !f_ref.is_file_backed(),
                None => false,
            };
        if fast_zero_copy {
            if let Some(f) = self.pages_remove(src_p) {
                rmap_remove_entry(f.0, self.id, src_p);
                let (zb, znp, zva) = crate::memory::zone_geom();
                if znp > 0 {
                    if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, src_p) {
                        self.pt.write_l3_entry_geom(zb, znp, zva, l3, src_p, 0);
                    } else {
                        crate::memory::with_zone!(|z| self.pt.unmap_page(z, src_p));
                    }
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, src_p));
                }
                self.tlb_flush_page_fast(src_p);
                let f_backup = f.clone();
                let eff = if self.uffd_wp_pages.contains(&dst_p) { dst_prot & !PROT_WRITE } else { dst_prot };
                if !self.map_frame_ex(dst_p, f, eff, (eff & PROT_EXEC) != 0) {
                    let src_eff = if self.uffd_wp_pages.contains(&src_p) { src_prot & !PROT_WRITE } else { src_prot };
                    let _ = self.map_frame_ex(src_p, f_backup, src_eff, (src_eff & PROT_EXEC) != 0);
                    return Err(vfs::errno::ENOMEM);
                }
                vops::drop_val(f_backup);
                return Ok(());
            }
        }
        if fallback_frame.is_none() {
            return Err(vfs::errno::EAGAIN);
        }
        if !self.swap_pages.is_empty() && self.swap_pages.contains_key(&src_p) {
            if self.fault_in(src_p, false, false).is_err() {
                return Err(vfs::errno::EFAULT);
            }
        }
        let Some(new_f) = vops::mem_replace(fallback_frame, None) else {
            return Err(vfs::errno::EAGAIN);
        };
        if !(!self.zero_pages.is_empty() && self.zero_pages.contains_key(&src_p)) {
            let mut tmp = [0u8; 4096usize];
            if let Some(sf) = self.pages.get(&src_p) {
                sf.read_bytes(0, &mut tmp);
            } else if self.read_bytes(src_p, &mut tmp).is_err() {
                *fallback_frame = Some(new_f);
                return Err(vfs::errno::EFAULT);
            }
            new_f.write_bytes(0, &tmp);
        }
        let new_backup = new_f.clone();
        if !self.install_uffd_page(dst_p, new_f) {
            *fallback_frame = Some(new_backup);
            return Err(vfs::errno::ENOMEM);
        }
        vops::drop_val(new_backup);
        if !self.ro_runs.is_empty() {
            let _ = self.discard(src_p, src_p.saturating_add(PAGE));
        } else {
            self.unmap_frame(src_p);
        }
        Ok(())
    }

    pub fn continue_uffd_page(&mut self, va: u64) -> Result<(), i32> {
        let page = page_down(va);
        let v = self.find(page).map(|v| v.clone_meta()).ok_or(vfs::errno::EFAULT)?;
        if self.has_page(page) { return Err(vfs::errno::EEXIST); }
        if !v.shared { return Err(vfs::errno::EINVAL); }
        let (ref f, off) = *v.file.as_ref().ok_or(vfs::errno::EINVAL)?;
        let foff = off.saturating_add(page.saturating_sub(v.start));
        let fp = f.fs.sb_id();
        let mark_dirty = !self.uffd_wp_pages.contains(&page) && (v.prot & PROT_WRITE) != 0;
        let hit = {
            let mut pc_g = PAGE_CACHE.lock_irqsave();
            let pc = &mut *pc_g;
            if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                if let Some(e) = sp.entries.get_mut(&foff) {
                    e.referenced = true;
                    if mark_dirty && !e.dirty {
                        e.dirty = true;
                        sp.dirty_count = sp.dirty_count.saturating_add(1);
                        pc.dirty_pages = pc.dirty_pages.saturating_add(1);
                        PAGE_CACHE_DIRTY_PAGES.store_relaxed(pc.dirty_pages);
                    }
                    Some(e.frame.clone())
                } else { None }
            } else { None }
        };
        let fr = if let Some(h) = hit {
            h
        } else {
            let fr_raw = Frame::new_zeroed_file().ok_or(vfs::errno::ENOMEM)?;
            let limit = if v.file_end > foff {
                let rem = (v.file_end - foff) as usize;
                if rem < PAGE as usize { rem } else { PAGE as usize }
            } else { 0 };
            let mut buf = [0u8; PAGE as usize];
            let mut got = 0usize;
            let mut read_err: Option<i32> = None;
            let stalled = refault_begin(&f.fs, fp, f.ino, foff, 1);
            while got < limit
                invariant
                    0 <= got <= limit,
                    limit <= PAGE as usize,
                    buf@.len() == PAGE as usize,
                decreases limit - got,
            {
                let rem_l = limit - got;
                match f.fs.read(f.ino, foff.saturating_add(got as u64), &mut buf[got..limit]) {
                    Ok(0) => break,
                    Ok(n) => {
                        let step = if n < rem_l { n } else { rem_l };
                        got += step;
                    }
                    Err(e) => {
                        read_err = Some(e);
                        break;
                    }
                }
            }
            if stalled {
                crate::psi::memstall_leave();
            }
            if let Some(e) = read_err {
                return Err(e);
            }
            if got > 0 && crate::syscall_fs::verify_fsverity_read(&f.fs, f.ino, foff, got).is_err() {
                return Err(vfs::errno::EIO);
            }
            fr_raw.write_bytes(0, &buf[..got]);
            let arc = Shared::new(fr_raw);
            let mut evicted_frames: Vec<Shared<Frame>> = Vec::new();
            let mut evicted_keys: Vec<(usize, Ino, u64)> = Vec::new();
            let res = {
                let mut pc_g = PAGE_CACHE.lock_irqsave();
                let pc = &mut *pc_g;
                pc_ensure_space(pc, fp, f.ino, &f.fs);
                let (existing_fr, dirty_added) = if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                    if let Some(ex) = sp.entries.get_mut(&foff) {
                        let d_add = if mark_dirty && !ex.dirty {
                            ex.dirty = true;
                            sp.dirty_count = sp.dirty_count.saturating_add(1);
                            1usize
                        } else {
                            0usize
                        };
                        (Some(ex.frame.clone()), d_add)
                    } else {
                        sp.entries.insert(foff, PageCacheEntry {
                            frame: arc.clone(), dirty: mark_dirty, referenced: true, active: false,
                        });
                        let d_add = if mark_dirty { sp.dirty_count = sp.dirty_count.saturating_add(1); 1usize } else { 0usize };
                        (None, d_add)
                    }
                } else {
                    (Some(arc.clone()), 0usize)
                };
                pc.dirty_pages = pc.dirty_pages.saturating_add(dirty_added);
                if dirty_added > 0 { pc_sync_dirty_atomic(pc); }
                if let Some(fr) = existing_fr {
                    fr
                } else {
                    pc.total_pages = pc.total_pages.saturating_add(1);
                    pc.inactive_pages = pc.inactive_pages.saturating_add(1);
                    pc_lru_push(pc, fp, f.ino, foff, &mut evicted_frames, &mut evicted_keys);
                    arc
                }
            };
            vfs::vops::drop_val(evicted_frames);
            {
                let mut fcr = FILE_CACHE_RESIDENT.lock_irqsave();
                fcr.remove_keys(&evicted_keys);
                fcr.insert(fp, f.ino, foff);
            }
            res
        };
        let prot = if self.uffd_wp_pages.contains(&page) { cow_ro_prot(v.prot) } else { v.prot };
        if !self.map_frame_ex(page, fr, prot, (prot & PROT_EXEC) != 0) {
            return Err(vfs::errno::ENOMEM);
        }
        Ok(())
    }

    pub fn set_uffd_wp(&mut self, start: u64, end: u64, wp: bool) -> bool {
        if start >= end { return true; }
        if !self.is_mapped(start, end) { return false; }
        let root_pa = self.pt.root_pa();
        let mut p = start;
        while p < end
            invariant
                start <= p <= end,
            decreases end - p,
        {
            if wp { self.insert_uffd_wp(p); } else { self.remove_uffd_wp(p); }
            if wp && !self.thp_split_if_needed(p) { return false; }
            if let Some((v_prot, is_shared)) = self.find(p).map(|v| (v.prot, v.shared || v.special.is_some())) {
                let eff = if wp { cow_ro_prot(v_prot) } else { v_prot };
                if let Some((f_ref, sc)) = self.pages.get_with_rc(&p) {
                    let f = f_ref.clone();
                    if !wp && !is_shared && (eff & PROT_WRITE) != 0 && (sc > 1 || f.is_file_backed()) {
                        let Some(nf) = Frame::new_uninit() else { return false };
                        nf.copy_from(&f);
                        if !self.map_frame_ex(p, Shared::new(nf), eff, false) { return false; }
                    } else {
                        let tp = if !is_shared && (sc > 1 || f.is_file_backed()) { cow_ro_prot(eff) } else { eff };
                        if !self.map_frame_ex(p, f, tp, false) { return false; }
                    }
                } else if let Some((pfn, blk)) = self.thp_subpages.get(&p).cloned() {
                    let tp = if Shared::strong_count(&blk) > 1 { cow_ro_prot(eff) } else { eff };
                    if !crate::memory::with_zone!(|z| self.pt.map(z, p, (pfn as u64).saturating_mul(PAGE), PAGE, user_attrs(tp))) {
                        return false;
                    }
                    tlb_flush_page(p, root_pa);
                }
            }
            match p.checked_add(PAGE) {
                Some(nxt) if nxt < end => { p = nxt; }
                _ => break,
            }
        }
        true
    }

    /// Linux 7.3 `UFFDIO_RWPROTECT`: mark pages inaccessible (`PROT_NONE`) while keeping frames
    /// resident in `self.pages`, or clear RWP protection and restore effective VMA permissions.
    pub fn set_uffd_rwp(&mut self, start: u64, end: u64, rwp: bool) -> bool {
        if start >= end { return true; }
        if !self.is_mapped(start, end) { return false; }
        let root_pa = self.pt.root_pa();
        let mut p = start;
        while p < end
            invariant
                start <= p <= end,
            decreases end - p,
        {
            if rwp { self.insert_uffd_rwp(p); } else { self.remove_uffd_rwp(p); }
            if rwp && !self.thp_split_if_needed(p) { return false; }
            if let Some((v_prot, is_shared)) = self.find(p).map(|v| (v.prot, v.shared || v.special.is_some())) {
                let eff = if rwp { 0u32 } else { self.eff_prot_for(p, v_prot) };
                if let Some((f_ref, sc)) = self.pages.get_with_rc(&p) {
                    let f = f_ref.clone();
                    let tp = if !rwp && !is_shared && (sc > 1 || f.is_file_backed()) {
                        cow_ro_prot(eff)
                    } else {
                        eff
                    };
                    if !self.map_frame_ex(p, f, tp, false) { return false; }
                } else if self.zero_pages.contains_key(&p) {
                    let zpa = crate::sched::zero_page_pa();
                    let tp = if rwp { 0u32 } else { cow_ro_prot(eff) };
                    if !crate::memory::with_zone!(|z| self.pt.map(z, p, zpa, PAGE, user_attrs(tp))) {
                        return false;
                    }
                    tlb_flush_page(p, root_pa);
                } else if let Some((pfn, blk)) = self.thp_subpages.get(&p).cloned() {
                    let tp = if !rwp && Shared::strong_count(&blk) > 1 { cow_ro_prot(eff) } else { eff };
                    if !crate::memory::with_zone!(|z| self.pt.map(z, p, (pfn as u64).saturating_mul(PAGE), PAGE, user_attrs(tp))) {
                        return false;
                    }
                    tlb_flush_page(p, root_pa);
                }
            }
            match p.checked_add(PAGE) {
                Some(nxt) if nxt < end => { p = nxt; }
                _ => break,
            }
        }
        true
    }

    pub fn clear_uffd_rwp_page(&mut self, page: u64) -> bool {
        let end = match page.checked_add(PAGE) {
            Some(e) => e,
            None => return false,
        };
        self.set_uffd_rwp(page, end, false)
    }

    #[allow(dead_code)]
    pub fn root_pa(&self) -> u64 { self.pt.root_pa() }

    pub fn sync_committed(&mut self) {
        self.update_committed();
    }

    pub fn find(&self, addr: u64) -> Option<&Vma> {
        match vops::btree_floor_val_u64(&self.vmas, addr) {
            Some(v) if addr < v.end => Some(v),
            _ => None,
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn pages_insert(&mut self, va: u64, f: Shared<Frame>) -> Option<Shared<Frame>> {
        if f.3 || f.1.is_some() {
            self.file_mapped_pages = self.file_mapped_pages.saturating_add(1);
        }
        let old = self.pages.insert(va, f);
        if let Some(ref o) = old {
            if o.3 || o.1.is_some() {
                self.file_mapped_pages = self.file_mapped_pages.saturating_sub(1);
            }
        }
        old
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub(crate) fn pages_remove(&mut self, va: u64) -> Option<Shared<Frame>> {
        let old = self.pages.remove(&va);
        if let Some(ref o) = old {
            if o.3 || o.1.is_some() {
                self.file_mapped_pages = self.file_mapped_pages.saturating_sub(1);
            }
        }
        old
    }

    /// Ultra-fast mapping path for fresh anonymous write faults where `thp_blocks`,
    /// `zero_pages`, `thp_subpages`, `swap_pages`, and any prior mapping at `va` have
    /// already been ruled out. Caches the most recent 2 MiB L3 page-table PFN on `Mm`.
    fn map_fresh_anon_frame(&mut self, va: u64, f: Shared<Frame>, prot: u32) -> bool {
        let pa = f.pa();
        let attrs = user_attrs(prot);
        let (zb, znp, zva) = crate::memory::zone_geom();
        let ok = if znp > 0 {
            let b2m = va & !(HUGE_PAGE_SIZE - 1);
            let cached_l3 = if self.last_l3_2m == b2m && self.last_l3_pfn != 0 {
                Some(self.last_l3_pfn)
            } else {
                let found = match self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    Some(l) => Some(l),
                    None => crate::memory::with_zone!(|z| self.pt.ensure_l3_table(z, va)),
                };
                if let Some(l) = found {
                    self.last_l3_2m = b2m;
                    self.last_l3_pfn = l;
                }
                found
            };
            match cached_l3 {
                Some(l3) => {
                    self.pt.write_l3_leaf_geom(zb, znp, zva, l3, va, pa, attrs);
                    true
                }
                None => crate::memory::with_zone!(|z| self.pt.map(z, va, pa, PAGE, attrs)),
            }
        } else {
            crate::memory::with_zone!(|z| self.pt.map(z, va, pa, PAGE, attrs))
        };
        if ok {
            self.pages.insert(va, f);
            crate::sysreg::barrier_dsb_ishst_isb();
        }
        ok
    }

    fn map_frame_ex(&mut self, va: u64, f: Shared<Frame>, prot: u32, need_icache: bool) -> bool {
        if !self.thp_blocks.is_empty() && !self.thp_split_if_needed(va) {
            return false;
        }
        let had_zero = !self.zero_pages.is_empty() && self.zero_pages.remove(&va).is_some();
        let had_sub = !self.thp_subpages.is_empty() && self.thp_subpages.remove(&va).is_some();
        let old_pfn = match self.pages.get(&va) {
            Some(o) => Some(o.0),
            None => None,
        };
        let removed_swap = if !self.swap_pages.is_empty() {
            self.swap_pages.remove(&va)
        } else {
            None
        };
        if need_icache {
            // The frame was filled through the D-cache (a file read, a fork
            // copy) and may have held other code before: make the I-side see
            // it before anything executes from it (__sync_icache_dcache()).
            f.sync_icache_if_needed();
        }
        let pa = f.pa();
        let new_pfn = f.0;
        let need_bbm = had_zero || had_sub || match old_pfn {
            Some(op) => op != new_pfn,
            None => false,
        };
        let (zb, znp, zva) = crate::memory::zone_geom();
        let cached_l3 = if znp > 0 { self.pt.find_l3_table_geom(zb, znp, zva, va) } else { None };
        if need_bbm {
            if let Some(l3) = cached_l3 {
                self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
            self.tlb_flush_page_fast(va);
        }
        let attrs = user_attrs(prot);
        let ok = if let Some(l3) = cached_l3 {
            self.pt.write_l3_leaf_geom(zb, znp, zva, l3, va, pa, attrs);
            true
        } else {
            crate::memory::with_zone!(|z| self.pt.map(z, va, pa, PAGE, attrs))
        };
        if ok {
            if let Some(spte) = removed_swap {
                swap_ref_dec_free(spte);
            }
            rmap_add_entry(new_pfn, self.id, va);
            let old = self.pages_insert(va, f);
            if let Some(o) = &old {
                if o.0 != new_pfn {
                    rmap_remove_entry(o.0, self.id, va);
                }
            }
            if !need_bbm && old_pfn.is_some() {
                // Same-frame permission upgrade/downgrade: evict any cached old PTE.
                self.tlb_flush_page_fast(va);
            } else {
                // Invalid -> valid transition (or old PTE was already BBM-flushed above):
                // ARMv8 TLBs never cache invalid PTEs, so DSB ISHST + ISB suffices.
                crate::sysreg::barrier_dsb_ishst_isb();
            }
        } else if let Some(spte) = removed_swap {
            self.swap_pages.insert(va, spte);
        }
        ok
    }

    fn unmap_frame(&mut self, va: u64) {
        // the PTE goes first, then the frame: freeing it while still mapped
        // would hand another process a page this one can still reach
        if !self.thp_blocks.is_empty() && !self.thp_split_if_needed(va) {
            return;
        }
        if let Some(f) = self.pages_remove(va) {
            let sc_raw = Shared::strong_count(&f);
            let sc = if sc_raw > 1 { sc_raw } else { 1 };
            let _ = cow_unmap_refcount_step(sc);
            rmap_remove_entry(f.0, self.id, va);
            let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
            self.tlb_flush_page_fast(va);
            if self.cg_charged_bytes >= PAGE && self.cg_owner_pid != 0 {
                self.cg_charged_bytes -= PAGE;
                crate::cgroup::uncharge_anon(self.cg_owner_pid, PAGE);
            }
            vfs::vops::drop_val(f);
        } else if (!self.zero_pages.is_empty() && self.zero_pages.remove(&va).is_some())
            || (!self.thp_subpages.is_empty() && self.thp_subpages.remove(&va).is_some())
        {
            let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
            self.tlb_flush_page_fast(va);
        } else if !self.swap_pages.is_empty() {
            if let Some(spte) = self.swap_pages.remove(&va) {
                let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
                swap_ref_dec_free(spte);
            }
        }
    }

    pub fn is_mapped(&self, start: u64, end: u64) -> bool {
        if start >= end {
            return true;
        }
        let mut a = start;
        while a < end
            invariant
                start <= a <= end,
            decreases end - a,
        {
            match self.find(a) {
                Some(v) => {
                    if v.end <= a {
                        return false;
                    }
                    a = if v.end < end { v.end } else { end };
                }
                None => return false,
            }
        }
        true
    }

    pub fn range_sealed(&self, start: u64, end: u64) -> bool {
        if !self.has_sealed || start >= end {
            return false;
        }
        let mut vkeys: Vec<u64> = Vec::new();
        self.collect_overlapping_vma_keys(start, end, &mut vkeys);
        let mut vi: usize = 0;
        while vi < vkeys.len()
            invariant 0 <= vi <= vkeys@.len(),
            decreases vkeys@.len() - vi,
        {
            if let Some(v) = self.vmas.get(&vkeys[vi]) {
                if v.end > start && v.sealed { return true; }
            }
            vi += 1;
        }
        false
    }

    /// Insert a VMA known to be disjoint from all existing VMAs (non-MAP_FIXED `find_free`).
    pub fn insert_disjoint(&mut self, v: Vma) {
        let s = v.start;
        let add_cp = if !v.shared && v.file.is_none() && v.special.is_none() && (v.prot & PROT_WRITE) != 0 {
            v.end.saturating_sub(v.start) / PAGE
        } else {
            0
        };
        self.vmas.insert(s, v);
        self.vma_try_merge(s);
        self.vma_table_dirty = true;
        self.vmas_gen = self.vmas_gen.wrapping_add(1);
        if add_cp > 0 {
            self.committed_pages = self.committed_pages.saturating_add(add_cp);
            TOTAL_COMMITTED_PAGES.fetch_add(add_cp);
        }
    }

    /// Insert a VMA, splitting or removing whatever it overlaps (MAP_FIXED) and merging compatible neighbors.
    pub fn insert(&mut self, v: Vma) {
        self.remove_range(v.start, v.end);
        self.insert_disjoint(v);
    }

    /// munmap(): drop mappings and pages in [start, end), splitting VMAs.
    pub fn remove_range(&mut self, start: u64, end: u64) {
        let mut deferred = self.remove_range_deferred(start, end);
        if let Some(u) = deferred.wake_uffd.take() {
            u.wake_faults();
        }
        vfs::vops::drop_val(deferred);
    }

    /// munmap() variant returning unmapped frames so callers can drop them outside `mm.lock()`.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn remove_range_deferred(&mut self, start: u64, end: u64) -> UnmapDeferred {
        if start >= end { return UnmapDeferred::empty(); }
        let span_pages = end.saturating_sub(start) / PAGE;
        // Fast single-VMA removal (1..=256 pages, no splits/hugetlb/aux maps/dirty file sync/uffd).
        if span_pages >= 1 && span_pages <= 256
            && self.uffd.is_none()
            && self.thp_blocks.is_empty()
            && self.thp_subpages.is_empty()
            && self.swap_pages.is_empty()
            && (self.guard_pages.is_empty() || !vops::btree_has_key_in_range_u64(&self.guard_pages, start, end))
            && self.poisoned_map.is_empty()
            && self.uffd_wp_map.is_empty()
            && self.uffd_rwp_map.is_empty()
        {
            let dirty_shared_file = PAGE_CACHE_DIRTY_PAGES.load_relaxed() != 0;
            let mut is_exact_end = false;
            let exact_fast = match self.vmas.get(&start) {
                Some(v) => {
                    is_exact_end = v.end == end;
                    let can_prefix_trim = v.end > end
                        && v.file.is_none()
                        && v.special.is_none()
                        && v.sysv.is_none()
                        && !v.grows_down
                        && v.anon_name.is_none();
                    (is_exact_end || can_prefix_trim)
                        && !v.hugetlb
                        && (self.zero_pages.is_empty()
                            || v.file.is_some()
                            || !vops::btree_has_key_in_range_u64(&self.zero_pages, start, end))
                }
                None => false,
            };
            if exact_fast {
                if let Some(mut v) = self.vmas.remove(&start) {
                    let sync_shared_file: Option<(Arc<FileRef>, u64)> = if dirty_shared_file
                        && v.shared
                        && v.may_write
                        && v.special.is_none()
                    {
                        match &v.file {
                            Some((fr, off)) => Some((fr.clone(), *off)),
                            None => None,
                        }
                    } else {
                        None
                    };
                    let sub_cp = if !v.shared && v.file.is_none() && v.special.is_none() && (v.prot & PROT_WRITE) != 0 {
                        span_pages
                    } else {
                        0u64
                    };
                    let mut def = UnmapDeferred::empty();
                    let is_file = v.file.is_some();
                    let is_shared = v.shared;
                    let cg_track = !(is_file && is_shared) && self.cg_owner_pid != 0;
                    if is_exact_end {
                        if !self.vma_advice.is_empty() {
                            let _ = self.vma_advice.remove(&start);
                        }
                        def.vma = Some(v);
                    } else {
                        if !self.vma_advice.is_empty() {
                            if let Some(adv) = self.vma_advice.remove(&start) {
                                self.vma_advice.insert(end, adv);
                            }
                        }
                        v.start = end;
                        self.vmas.insert(end, v);
                    }
                    if is_file && !self.ro_runs.is_empty() {
                        self.unmap_ro_runs_in_range(start, end, &mut def.inline_ro, &mut def.extra_ro);
                    }
                    if !self.pages.is_empty() {
                        if span_pages <= 16u64 {
                            if span_pages == 1u64 {
                                if let Some(f) = self.pages_remove(start) {
                                    #[cfg(verus_keep_ghost)]
                                    {
                                        let sc_raw = Shared::strong_count(&f);
                                        let sc = if sc_raw > 1 { sc_raw } else { 1 };
                                        let _ = cow_unmap_refcount_step(sc);
                                    }
                                    if let Some((ref fr, base_off)) = sync_shared_file {
                                        if Shared::strong_count(&f) <= 2 {
                                            def.dirty_sync.push((fr.clone(), base_off, f.clone()));
                                        }
                                    }
                                    def.inline_frames[0] = Some(f);
                                    let b2m_s = start & !(HUGE_PAGE_SIZE - 1);
                                    let cached_l3 = if self.last_l3_2m == b2m_s && self.last_l3_pfn != 0 {
                                        Some(self.last_l3_pfn)
                                    } else {
                                        None
                                    };
                                    let (zb, znp, zva) = if cached_l3.is_some() {
                                        crate::memory::zone_geom()
                                    } else {
                                        (0usize, 0usize, 0usize)
                                    };
                                    if let Some(l3) = cached_l3 {
                                        if znp > 0 {
                                            self.pt.write_l3_entry_geom(zb, znp, zva, l3, start, 0);
                                        } else {
                                            pt_unmap_slice_lockless(&mut self.pt, &[start]);
                                        }
                                    } else {
                                        pt_unmap_slice_lockless(&mut self.pt, &[start]);
                                    }
                                    self.tlb_flush_range_fast(start, end, true);
                                    if cg_track && self.cg_charged_bytes >= PAGE && self.cg_owner_pid != 0 {
                                        self.cg_charged_bytes -= PAGE;
                                        crate::cgroup::uncharge_anon(self.cg_owner_pid, PAGE);
                                    }
                                }
                            } else {
                                let (vas16, frames16, n_vas) = self.pages.remove_range_16(start, end);
                                if n_vas > 0 {
                                    def.inline_frames = frames16;
                                    let last_va = end.saturating_sub(PAGE);
                                    let b2m_s = start & !(HUGE_PAGE_SIZE - 1);
                                    let b2m_e = last_va & !(HUGE_PAGE_SIZE - 1);
                                    let cached_l3 = if b2m_s == b2m_e && self.last_l3_2m == b2m_s && self.last_l3_pfn != 0 {
                                        Some(self.last_l3_pfn)
                                    } else {
                                        None
                                    };
                                    let (zb, znp, zva) = if cached_l3.is_some() {
                                        crate::memory::zone_geom()
                                    } else {
                                        (0usize, 0usize, 0usize)
                                    };
                                    let fast_l3 = match cached_l3 {
                                        Some(l3) if znp > 0 => Some(l3),
                                        _ => None,
                                    };
                                    let mut file_dec: usize = 0;
                                    let mut cg_pages: u64 = 0;
                                    let mut ui: usize = 0;
                                    while ui < n_vas
                                        invariant
                                            0 <= ui <= n_vas <= 16usize,
                                            file_dec <= ui,
                                            cg_pages <= ui as u64,
                                        decreases n_vas - ui,
                                    {
                                        let p = vas16[ui];
                                        if let Some(ref f) = def.inline_frames[ui] {
                                            #[cfg(verus_keep_ghost)]
                                            {
                                                let sc_raw = Shared::strong_count(f);
                                                let sc = if sc_raw > 1 { sc_raw } else { 1 };
                                                let _ = cow_unmap_refcount_step(sc);
                                            }
                                            if f.3 || f.1.is_some() {
                                                file_dec += 1;
                                            }
                                            if cg_track {
                                                cg_pages += 1;
                                            }
                                            if let Some((ref fr, base_off)) = sync_shared_file {
                                                if Shared::strong_count(f) <= 2 {
                                                    def.dirty_sync.push((
                                                        fr.clone(),
                                                        base_off.saturating_add(p.saturating_sub(start)),
                                                        f.clone(),
                                                    ));
                                                }
                                            }
                                        }
                                        if let Some(l3) = fast_l3 {
                                            self.pt.write_l3_entry_geom(zb, znp, zva, l3, p, 0);
                                        }
                                        ui += 1;
                                    }
                                    if file_dec > 0 {
                                        self.file_mapped_pages = self.file_mapped_pages.saturating_sub(file_dec);
                                    }
                                    let mut cg_uncharge_total = 0u64;
                                    if cg_track && cg_pages > 0 {
                                        let sub = cg_pages.saturating_mul(PAGE).min(self.cg_charged_bytes);
                                        self.cg_charged_bytes -= sub;
                                        cg_uncharge_total = sub;
                                    }
                                    if fast_l3.is_none() {
                                        pt_unmap_slice_lockless(&mut self.pt, &vas16[..n_vas]);
                                    }
                                    self.tlb_flush_range_fast(start, end, true);
                                    if cg_uncharge_total > 0 && self.cg_owner_pid != 0 {
                                        crate::cgroup::uncharge_anon(self.cg_owner_pid, cg_uncharge_total);
                                    }
                                }
                            }
                        } else {
                            {
                                let mut vas = [0u64; 256];
                                let mut n_vas: usize = 0;
                                let mut tmp_v: PagedVec<u64> = PagedVec::new();
                                self.pages.collect_keys_in_range(start, end, &mut tmp_v);
                                while n_vas < tmp_v.len() && n_vas < 256usize
                                    invariant 0 <= n_vas <= tmp_v.count(), n_vas <= 256usize,
                                    decreases 256usize - n_vas,
                                {
                                    let Some(&kv) = tmp_v.get(n_vas) else { break };
                                    vas[n_vas] = kv;
                                    n_vas += 1;
                                }
                                if n_vas > 0 {
                                    let mut in_frames: [Option<Shared<Frame>>; 16] = [
                                        None, None, None, None, None, None, None, None,
                                        None, None, None, None, None, None, None, None,
                                    ];
                                    let mut slot: usize = 0;
                                    let mut cg_uncharge_total = 0u64;
                                    let mut ui: usize = 0;
                                    while ui < n_vas
                                        invariant 0 <= ui <= n_vas <= 256usize,
                                        decreases n_vas - ui,
                                    {
                                        let p = vas[ui];
                                        if let Some(f) = self.pages_remove(p) {
                                            #[cfg(verus_keep_ghost)]
                                            {
                                                let sc_raw = Shared::strong_count(&f);
                                                let sc = if sc_raw > 1 { sc_raw } else { 1 };
                                                let _ = cow_unmap_refcount_step(sc);
                                            }
                                            if let Some((ref fr, base_off)) = sync_shared_file {
                                                if Shared::strong_count(&f) <= 2 {
                                                    def.dirty_sync.push((
                                                        fr.clone(),
                                                        base_off.saturating_add(p.saturating_sub(start)),
                                                        f.clone(),
                                                    ));
                                                }
                                            }
                                            if slot < 16usize {
                                                in_frames[slot] = Some(f);
                                                slot += 1;
                                            } else {
                                                def.extra_frames.push(f);
                                            }
                                            if cg_track && self.cg_charged_bytes >= PAGE {
                                                self.cg_charged_bytes -= PAGE;
                                                cg_uncharge_total = cg_uncharge_total.saturating_add(PAGE);
                                            }
                                        }
                                        ui += 1;
                                    }
                                    def.inline_frames = in_frames;
                                    pt_unmap_slice_lockless(&mut self.pt, &vas[..n_vas]);
                                    self.tlb_flush_range_fast(start, end, true);
                                    if cg_uncharge_total > 0 && self.cg_owner_pid != 0 {
                                        crate::cgroup::uncharge_anon(self.cg_owner_pid, cg_uncharge_total);
                                    }
                                }
                            }
                        }
                    }
                    self.vma_table_dirty = true;
                    self.vmas_gen = self.vmas_gen.wrapping_add(1);
                    if end > self.free_hint {
                        self.free_hint = if end < self.mmap_hint { end } else { self.mmap_hint };
                    }
                    if sub_cp > 0 {
                        let d = if sub_cp < self.committed_pages { sub_cp } else { self.committed_pages };
                        self.committed_pages -= d;
                        TOTAL_COMMITTED_PAGES.fetch_sub(d);
                    }
                    return def;
                }
            }
        }
        let mut def = UnmapDeferred::empty();
        if !self.ro_runs.is_empty() {
            self.unmap_ro_runs_in_range(start, end, &mut def.inline_ro, &mut def.extra_ro);
        }
        let mut need_sync = false;
        let mut hit: Vec<u64> = Vec::new();
        self.collect_overlapping_vma_keys(start, end, &mut hit);
        if PAGE_CACHE_DIRTY_PAGES.load_relaxed() != 0 {
            let mut hi0: usize = 0;
            while hi0 < hit.len() {
                if let Some(v) = self.vmas.get(&hit[hi0]) {
                    if v.shared && v.may_write && !v.hugetlb && v.special.is_none() && v.file.is_some() {
                        need_sync = true;
                        break;
                    }
                }
                hi0 += 1;
            }
        }
        if need_sync {
            sync_range(self, start, end, true);
        }
        let had_hit = !hit.is_empty();
        let mut sub_cp = 0u64;
        let mut add_cp = 0u64;
        let mut check_hps: Vec<u64> = Vec::new();
        let mut hi: usize = 0;
        while hi < hit.len() {
            let k = hit[hi];
            hi += 1;
            let Some(v) = self.vmas.remove(&k) else { continue };
            let v_comm = !v.shared && v.file.is_none() && v.special.is_none() && (v.prot & PROT_WRITE) != 0;
            if v_comm {
                sub_cp = sub_cp.saturating_add(v.end.saturating_sub(v.start) / PAGE);
            }
            let adv = match self.vma_advice.remove(&k) { Some(a) => a, None => 0 };
            if v.hugetlb && !v.shared {
                let s0 = if v.start > start { v.start } else { start };
                let s = s0 & !(HUGE_PAGE_SIZE - 1);
                let mut e = if v.end < end { v.end } else { end };
                if (e & (HUGE_PAGE_SIZE - 1)) != 0 {
                    e = (e & !(HUGE_PAGE_SIZE - 1)).saturating_add(HUGE_PAGE_SIZE);
                }
                let mut cur = s;
                while cur < e {
                    check_hps.push(cur);
                    let Some(nxt) = cur.checked_add(HUGE_PAGE_SIZE) else { break };
                    cur = nxt;
                }
            }
            if vma_range_is_wf(v.start, v.end) && vma_range_is_wf(start, end) && ranges_overlap(v.start, v.end, start, end) {
                let sp = split_vma_bounds(v.start, v.end, start, end);
                if sp.has_left {
                    let mut left = v.clone();
                    left.end = sp.mid_start;
                    if v_comm { add_cp = add_cp.saturating_add(left.end.saturating_sub(left.start) / PAGE); }
                    if adv != 0 { self.vma_advice.insert(left.start, adv); }
                    self.vmas.insert(left.start, left);
                }
                if sp.has_right {
                    let mut right = v.clone();
                    vma_adv_off(&mut right, sp.right_off);
                    right.start = sp.mid_end;
                    if v_comm { add_cp = add_cp.saturating_add(right.end.saturating_sub(right.start) / PAGE); }
                    if adv != 0 { self.vma_advice.insert(right.start, adv); }
                    self.vmas.insert(right.start, right);
                }
            } else {
                if v.start < start {
                    let mut left = v.clone();
                    left.end = start;
                    if v_comm { add_cp = add_cp.saturating_add(left.end.saturating_sub(left.start) / PAGE); }
                    if adv != 0 { self.vma_advice.insert(left.start, adv); }
                    self.vmas.insert(left.start, left);
                }
                if v.end > end {
                    let mut right = v.clone();
                    vma_adv_off(&mut right, end.saturating_sub(v.start));
                    right.start = end;
                    if v_comm { add_cp = add_cp.saturating_add(right.end.saturating_sub(right.start) / PAGE); }
                    if adv != 0 { self.vma_advice.insert(right.start, adv); }
                    self.vmas.insert(right.start, right);
                }
            }
        }
        let mut free_cnt = 0u64;
        let mut unresv_cnt = 0u64;
        let mut chi: usize = 0;
        while chi < check_hps.len() {
            let va_hp = check_hps[chi];
            chi += 1;
            let mut still_covered = false;
            let mut vit = self.vmas.iter();
            while let Some((&vk, v)) = vit.next() {
                if vk >= va_hp.saturating_add(HUGE_PAGE_SIZE) { break; }
                if v.end > va_hp && v.hugetlb && !v.shared {
                    still_covered = true;
                    break;
                }
            }
            if !still_covered {
                if self.hugetlb_priv_alloc.remove(&va_hp) {
                    free_cnt = free_cnt.saturating_add(1);
                }
                if self.hugetlb_priv_resv.remove(&va_hp) {
                    unresv_cnt = unresv_cnt.saturating_add(1);
                }
            }
        }
        if free_cnt > 0 || unresv_cnt > 0 {
            let _ = hugetlb_op(HugetlbOp::ReleasePriv(free_cnt, unresv_cnt));
        }
        if !self.guard_pages.is_empty() {
            let mut gp: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.guard_pages, start, end, &mut gp);
            let mut gpi: usize = 0;
            while gpi < gp.len() { self.guard_pages.remove(&gp[gpi]); gpi += 1; }
        }
        if !self.poisoned_map.is_empty() {
            let mut pp: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.poisoned_map, start, end, &mut pp);
            let mut ppi: usize = 0;
            while ppi < pp.len() { self.remove_poisoned(pp[ppi]); ppi += 1; }
        }
        if !self.uffd_wp_map.is_empty() {
            let mut wp: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.uffd_wp_map, start, end, &mut wp);
            let mut wpi: usize = 0;
            while wpi < wp.len() { self.remove_uffd_wp(wp[wpi]); wpi += 1; }
        }
        if !self.uffd_rwp_map.is_empty() {
            let mut rwp: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.uffd_rwp_map, start, end, &mut rwp);
            let mut rwpi: usize = 0;
            while rwpi < rwp.len() { self.remove_uffd_rwp(rwp[rwpi]); rwpi += 1; }
        }
        if let Some(ref w) = self.uffd {
            if let Some(u) = w.upgrade() {
                if u.unregister_vma_range(start, end) {
                    def.wake_uffd = Some(u);
                }
            }
        }

        let mut full_thp_keep: Vec<Shared<ThpBlock>> = Vec::new();
        if !self.thp_blocks.is_empty() {
            let mut full_thp: Vec<u64> = Vec::new();
            {
                let bkeys = vops::btree_keys(&self.thp_blocks);
                let mut bki: usize = 0;
                while bki < bkeys.len()
                    decreases bkeys@.len() - bki,
                {
                    let b2m = bkeys[bki];
                    if b2m >= start && b2m.saturating_add(HUGE_PAGE_SIZE) <= end {
                        full_thp.push(b2m);
                    }
                    bki += 1;
                }
            }
            if !full_thp.is_empty() {
                let mut fi: usize = 0;
                while fi < full_thp.len()
                    decreases full_thp@.len() - fi,
                {
                    let b2m = full_thp[fi];
                    if let Some(blk) = self.thp_blocks.remove(&b2m) {
                        let _ = crate::memory::with_zone!(|z| self.pt.unmap_huge_2m(z, b2m));
                        if self.last_l3_2m == b2m {
                            self.last_l3_2m = u64::MAX;
                            self.last_l3_pfn = 0;
                        }
                        full_thp_keep.push(blk);
                    }
                    fi += 1;
                }
                if !full_thp_keep.is_empty() {
                    tlb_flush_asid(self.pt.root_pa());
                }
            }
        }
        vfs::vops::drop_val(full_thp_keep);

        let _ = self.split_thp_range(start, end);
        let to_unmap = self.collect_vas_in_range(start, end);
        let bulk_tlbi = to_unmap.len() >= 2;
        let reclaim_l3 = end.saturating_sub(start) >= HUGE_PAGE_SIZE;
        let mut touched_2m: Vec<u64> = Vec::new();
        let mut last_2m: u64 = u64::MAX;
        if bulk_tlbi {
            let mut pt_unmap_vas: PagedVec<u64> = PagedVec::new();
            let mut cg_uncharge_total = 0u64;
            let mut ui: usize = 0;
            while ui < to_unmap.len() {
                let Some(&p) = to_unmap.get(ui) else { break };
                if reclaim_l3 {
                    let b2m = p & !(HUGE_PAGE_SIZE - 1);
                    if b2m != last_2m {
                        touched_2m.push(b2m);
                        last_2m = b2m;
                    }
                }
                if let Some(f) = self.pages_remove(p) {
                    #[cfg(verus_keep_ghost)]
                    {
                        let sc_raw = Shared::strong_count(&f);
                        let sc = if sc_raw > 1 { sc_raw } else { 1 };
                        let _ = cow_unmap_refcount_step(sc);
                    }
                    pt_unmap_vas.push(p);
                    def.extra_frames.push(f);
                    if self.cg_charged_bytes >= PAGE && self.cg_owner_pid != 0 {
                        self.cg_charged_bytes -= PAGE;
                        cg_uncharge_total = cg_uncharge_total.saturating_add(PAGE);
                    }
                } else if (!self.zero_pages.is_empty() && self.zero_pages.remove(&p).is_some())
                    || (!self.thp_subpages.is_empty() && self.thp_subpages.remove(&p).is_some())
                {
                    pt_unmap_vas.push(p);
                } else if !self.swap_pages.is_empty() {
                    if let Some(spte) = self.swap_pages.remove(&p) {
                        pt_unmap_vas.push(p);
                        swap_ref_dec_free(spte);
                    }
                }
                ui += 1;
            }
            if !pt_unmap_vas.is_empty() {
                pt_unmap_batch_lockless(&mut self.pt, &pt_unmap_vas);
            }
            // Invalidate the unmapped range (O(1) FEAT_TLBIRANGE when supported) before freeing frames.
            self.tlb_flush_range_fast(start, end, !reclaim_l3);
            if cg_uncharge_total > 0 && self.cg_owner_pid != 0 {
                crate::cgroup::uncharge_anon(self.cg_owner_pid, cg_uncharge_total);
            }
        } else {
            let mut ui: usize = 0;
            while ui < to_unmap.len() {
                let Some(&p) = to_unmap.get(ui) else { break };
                if reclaim_l3 {
                    let b2m = p & !(HUGE_PAGE_SIZE - 1);
                    if b2m != last_2m {
                        touched_2m.push(b2m);
                        last_2m = b2m;
                    }
                }
                self.unmap_frame(p);
                ui += 1;
            }
        }
        if reclaim_l3 && !touched_2m.is_empty() {
            let mut detached_l3: Vec<usize> = Vec::new();
            let mut ti: usize = 0;
            while ti < touched_2m.len()
                decreases touched_2m@.len() - ti,
            {
                let b2m = touched_2m[ti];
                if self.last_l3_2m == b2m {
                    self.last_l3_2m = u64::MAX;
                    self.last_l3_pfn = 0;
                }
                if let Some(pfn) = crate::memory::with_zone!(|z| self.pt.detach_empty_l3_at(z, b2m)) {
                    detached_l3.push(pfn);
                }
                ti += 1;
            }
            if !detached_l3.is_empty() {
                tlb_flush_asid(self.pt.root_pa());
                let mut di: usize = 0;
                while di < detached_l3.len()
                    decreases detached_l3@.len() - di,
                {
                    let pfn = detached_l3[di];
                    crate::memory::with_zone!(|z| self.pt.free_detached_pfn(z, pfn));
                    di += 1;
                }
            }
        }
        if had_hit {
            self.vma_table_dirty = true;
            self.vmas_gen = self.vmas_gen.wrapping_add(1);
            if end > self.free_hint {
                self.free_hint = if end < self.mmap_hint { end } else { self.mmap_hint };
            }
            if add_cp > sub_cp {
                let d = add_cp - sub_cp;
                self.committed_pages = self.committed_pages.saturating_add(d);
                TOTAL_COMMITTED_PAGES.fetch_add(d);
            } else if sub_cp > add_cp {
                let diff = sub_cp - add_cp;
                let d = if diff < self.committed_pages { diff } else { self.committed_pages };
                self.committed_pages -= d;
                TOTAL_COMMITTED_PAGES.fetch_sub(d);
            }
        }
        def
    }

    pub fn set_vma_flag<F: Fn(&mut Vma)>(&mut self, start: u64, end: u64, apply: F) -> bool
        requires
            forall|v: &mut Vma| #[trigger] apply.requires((v,)),
    {
        if start >= end { return true; }
        if !self.is_mapped(start, end) { return false; }
        let mut hit: Vec<u64> = Vec::new();
        self.collect_overlapping_vma_keys(start, end, &mut hit);
        let mut hi: usize = 0;
        while hi < hit.len()
            invariant
                0 <= hi <= hit@.len(),
                forall|v: &mut Vma| #[trigger] apply.requires((v,)),
            decreases hit@.len() - hi,
        {
            let k = hit[hi];
            hi += 1;
            if let Some(v) = self.vmas.remove(&k) {
                let adv = match self.vma_advice.remove(&k) { Some(a) => a, None => 0 };
                let mid_k = self.split_one_vma(v, start, end, adv);
                if let Some(m) = self.vmas.get_mut(&mid_k) {
                    apply(m);
                }
            }
        }
        let mut keys: Vec<u64> = Vec::new();
        {
            let vkeys = vops::btree_keys(&self.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                decreases vkeys@.len() - vki,
            {
                let k = vkeys[vki];
                if k < end {
                    if let Some(v) = self.vmas.get(&k) {
                        if v.end > start { keys.push(k); }
                    }
                }
                vki += 1;
            }
        }
        let mut ki: usize = 0;
        while ki < keys.len()
            decreases keys@.len() - ki,
        {
            let k = keys[ki];
            if self.vmas.contains_key(&k) { self.vma_try_merge(k); }
            ki += 1;
        }
        self.update_committed();
        true
    }

    pub fn set_guard(&mut self, start: u64, end: u64, install: bool) -> bool {
        if start >= end { return true; }
        if !self.is_mapped(start, end) { return false; }
        if install {
            if !self.split_thp_range(start, end) {
                return false;
            }
            let to_unmap = self.collect_vas_in_range(start, end);
            let mut ui: usize = 0;
            while ui < to_unmap.len()
                decreases to_unmap.count() - ui,
            {
                let Some(&va) = to_unmap.get(ui) else { break };
                self.unmap_frame(va);
                ui += 1;
            }
        }
        let mut p = start;
        while p < end
            invariant
                start <= p <= end,
            decreases end - p,
        {
            if install { self.guard_pages.insert(p, ()); } else { self.guard_pages.remove(&p); }
            match p.checked_add(PAGE) {
                Some(nxt) if nxt < end => { p = nxt; }
                _ => break,
            }
        }
        true
    }

    pub fn poison_range(&mut self, start: u64, end: u64) -> bool {
        if start >= end { return true; }
        if !self.is_mapped(start, end) { return false; }
        if !self.split_thp_range(start, end) {
            return false;
        }
        let to_unmap = self.collect_vas_in_range(start, end);
        let mut ui: usize = 0;
        while ui < to_unmap.len()
            decreases to_unmap.count() - ui,
        {
            let Some(&va) = to_unmap.get(ui) else { break };
                self.unmap_frame(va);
            ui += 1;
        }
        let mut p = start;
        while p < end
            invariant
                start <= p <= end,
            decreases end - p,
        {
            self.insert_poisoned(p);
            match p.checked_add(PAGE) {
                Some(nxt) if nxt < end => { p = nxt; }
                _ => break,
            }
        }
        true
    }

    pub fn remap_move(&mut self, old: u64, ol: u64, new: u64, nl: u64, dontunmap: bool) -> Result<(), i32> {
        let mut nv = self.find(old).cloned().ok_or(vfs::errno::EFAULT)?;
        if old.saturating_add(ol) > nv.end {
            return Err(vfs::errno::EFAULT);
        }
        let old_adv = match self.vma_advice.get(&nv.start) { Some(&a) => a, None => 0 };
        let mv_len = if ol < nl { ol } else { nl };
        let mv_end = old.saturating_add(mv_len);
        if !self.split_thp_range(old, mv_end) {
            return Err(vfs::errno::ENOMEM);
        }
        let root_pa = self.pt.root_pa();
        let mut moved_pages: PagedVec<(u64, Shared<Frame>, bool)> = PagedVec::new();
        {
            let mut pkeys: PagedVec<u64> = PagedVec::new();
            self.pages.collect_keys_in_range(old, mv_end, &mut pkeys);
            let mut pki: usize = 0;
            while pki < pkeys.len()
                decreases pkeys.count() - pki,
            {
                let Some(&va) = pkeys.get(pki) else { break };
                if va >= old && va < mv_end {
                    if let Some((f, sc)) = self.pages.get_with_rc(&va) {
                        moved_pages.push((va - old, f.clone(), sc > 1));
                    }
                }
                pki += 1;
            }
        }
        let mut moved_zero: PagedVec<u64> = PagedVec::new();
        {
            let mut zkeys: PagedVec<u64> = PagedVec::new();
            vops::btree_keys_in_range_u64(&self.zero_pages, old, mv_end, &mut zkeys);
            let mut zki: usize = 0;
            while zki < zkeys.len()
                decreases zkeys.count() - zki,
            {
                let Some(&va) = zkeys.get(zki) else { break };
                if va >= old && va < mv_end { moved_zero.push(va - old); }
                zki += 1;
            }
        }
        let mut moved_swap: PagedVec<(u64, u64)> = PagedVec::new();
        {
            let mut swkeys: PagedVec<u64> = PagedVec::new();
            vops::btree_keys_in_range_u64(&self.swap_pages, old, mv_end, &mut swkeys);
            let mut swki: usize = 0;
            while swki < swkeys.len()
                decreases swkeys.count() - swki,
            {
                let Some(&va) = swkeys.get(swki) else { break };
                if va >= old && va < mv_end {
                    if let Some(&pte) = self.swap_pages.get(&va) {
                        moved_swap.push((va - old, pte));
                    }
                }
                swki += 1;
            }
        }
        let mut moved_subs: Vec<(u64, usize, Shared<ThpBlock>)> = Vec::new();
        {
            let skeys = vops::btree_keys(&self.thp_subpages);
            let mut ski: usize = 0;
            while ski < skeys.len()
                decreases skeys@.len() - ski,
            {
                let va = skeys[ski];
                if va >= old && va < mv_end {
                    if let Some((pfn, b)) = self.thp_subpages.get(&va) {
                        moved_subs.push((va - old, *pfn, b.clone()));
                    }
                }
                ski += 1;
            }
        }
        let mut pi: usize = 0;
        while pi < moved_pages.len()
            decreases moved_pages.count() - pi,
        {
            let Some(mp) = moved_pages.get(pi) else { break };
            let va = old.saturating_add(mp.0);
            if let Some(rm) = self.pages_remove(va) {
                rmap_remove_entry(rm.0, self.id, va);
            }
            let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
            tlb_flush_page(va, root_pa);
            pi += 1;
        }
        let mut zi: usize = 0;
        while zi < moved_zero.len()
            decreases moved_zero.count() - zi,
        {
            let Some(&mz) = moved_zero.get(zi) else { break };
            let va = old.saturating_add(mz);
            self.zero_pages.remove(&va);
            let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
            tlb_flush_page(va, root_pa);
            zi += 1;
        }
        let mut swi: usize = 0;
        while swi < moved_swap.len()
            decreases moved_swap.count() - swi,
        {
            let Some(ms) = moved_swap.get(swi) else { break };
            let va = old.saturating_add(ms.0);
            self.swap_pages.remove(&va);
            let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
            swi += 1;
        }
        let mut sui: usize = 0;
        while sui < moved_subs.len()
            decreases moved_subs@.len() - sui,
        {
            let va = old.saturating_add(moved_subs[sui].0);
            self.thp_subpages.remove(&va);
            let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
            tlb_flush_page(va, root_pa);
            sui += 1;
        }
        let mut old_priv_alloc: Vec<u64> = Vec::new();
        let mut old_priv_resv: Vec<u64> = Vec::new();
        if nv.hugetlb && !nv.shared && old < mv_end {
            let mut hp = old;
            while hp < mv_end
                invariant
                    old <= hp <= mv_end,
                decreases mv_end - hp,
            {
                if self.hugetlb_priv_alloc.remove(&hp) {
                    old_priv_alloc.push(hp - old);
                }
                if self.hugetlb_priv_resv.remove(&hp) {
                    old_priv_resv.push(hp - old);
                }
                match hp.checked_add(HUGE_PAGE_SIZE) {
                    Some(nxt) if nxt < mv_end => { hp = nxt; }
                    _ => break,
                }
            }
        }
        let adv_d = old.saturating_sub(nv.start);
        vma_adv_off(&mut nv, adv_d);
        nv.start = new;
        nv.end = new.saturating_add(nl);
        let nv_prot = nv.prot;
        let nv_may_write = nv.may_write;
        let is_shared = nv.shared || nv.special.is_some();
        let shared_file = nv.shared && !nv.hugetlb && nv.special.is_none() && nv.file.is_some();
        if !dontunmap {
            self.remove_range(old, old.saturating_add(ol));
        }
        self.insert(nv);
        if old_adv != 0 && self.vmas.contains_key(&new) {
            self.vma_advice.insert(new, old_adv);
            self.vma_try_merge(new);
        }
        let mut ai: usize = 0;
        while ai < old_priv_alloc.len()
            decreases old_priv_alloc@.len() - ai,
        {
            self.hugetlb_priv_alloc.insert(new.saturating_add(old_priv_alloc[ai]));
            ai += 1;
        }
        let mut ri: usize = 0;
        while ri < old_priv_resv.len()
            decreases old_priv_resv@.len() - ri,
        {
            self.hugetlb_priv_resv.insert(new.saturating_add(old_priv_resv[ri]));
            ri += 1;
        }
        let mut mpi: usize = 0;
        while mpi < moved_pages.len()
            decreases moved_pages.count() - mpi,
        {
            let Some(mp) = moved_pages.get(mpi) else { break };
            let off = mp.0;
            let f = mp.1.clone();
            let was_shared = mp.2;
            mpi += 1;
            let tp = if !nv_may_write || shared_file || (!is_shared && (was_shared || f.is_file_backed())) {
                cow_ro_prot(nv_prot)
            } else {
                nv_prot
            };
            self.map_frame_ex(new.saturating_add(off), f, tp, (nv_prot & PROT_EXEC) != 0);
        }
        let zpa = crate::sched::zero_page_pa();
        let mut mzi: usize = 0;
        while mzi < moved_zero.len()
            decreases moved_zero.count() - mzi,
        {
            let Some(&mz) = moved_zero.get(mzi) else { break };
            let va = new.saturating_add(mz);
            mzi += 1;
            if crate::memory::with_zone!(|z| self.pt.map(z, va, zpa, PAGE, user_attrs(cow_ro_prot(nv_prot)))) {
                tlb_flush_page(va, root_pa);
                self.zero_pages.insert(va, ());
            }
        }
        let mut mswi: usize = 0;
        while mswi < moved_swap.len()
            decreases moved_swap.count() - mswi,
        {
            let Some(ms) = moved_swap.get(mswi) else { break };
            let va = new.saturating_add(ms.0);
            let spte = ms.1;
            mswi += 1;
            if crate::memory::with_zone!(|z| self.pt.write_l3_raw(z, va, spte)) {
                self.swap_pages.insert(va, spte);
            } else {
                swap_ref_dec_free(spte);
            }
        }
        let mut msui: usize = 0;
        while msui < moved_subs.len()
            decreases moved_subs@.len() - msui,
        {
            let off = moved_subs[msui].0;
            let pfn = moved_subs[msui].1;
            let blk = moved_subs[msui].2.clone();
            msui += 1;
            let va = new.saturating_add(off);
            let tp = if !nv_may_write || Shared::strong_count(&blk) > 1 { cow_ro_prot(nv_prot) } else { nv_prot };
            if crate::memory::with_zone!(|z| self.pt.map(z, va, (pfn as u64).saturating_mul(PAGE), PAGE, user_attrs(tp))) {
                tlb_flush_page(va, root_pa);
                self.thp_subpages.insert(va, (pfn, blk));
            }
        }
        Ok(())
    }

    /// madvise(MADV_DONTNEED / MADV_FREE): drop the pages, keep the VMAs.
    pub fn discard(&mut self, start: u64, end: u64) -> bool {
        let (ok, deferred) = self.discard_deferred(start, end);
        drop_unmap_deferred(deferred);
        ok
    }

    /// Discard variant returning unmapped frames so callers can drop them outside `mm.lock()`.
    pub fn discard_deferred(&mut self, start: u64, end: u64) -> (bool, UnmapDeferred) {
        if start >= end { return (true, UnmapDeferred::empty()); }
        let span_pages = end.saturating_sub(start) / PAGE;
        // Fast single-VMA path for <= 64 pages (e.g. madvise_dontneed_64k, sust_mm_workset): zero heap Vecs.
        if span_pages >= 1 && span_pages <= 64
            && self.thp_blocks.is_empty()
            && self.thp_subpages.is_empty()
            && self.swap_pages.is_empty()
        {
            let fast_vma = match self.find(start) {
                Some(v) => v.end >= end && v.special.is_none() && !v.shared
                    && (self.zero_pages.is_empty() || v.file.is_some()),
                None => false,
            };
            if fast_vma {
                let mut def = UnmapDeferred::empty();
                if !self.ro_runs.is_empty() {
                    self.unmap_ro_runs_in_range(start, end, &mut def.inline_ro, &mut def.extra_ro);
                }
                if !self.pages.is_empty() {
                    if span_pages <= 16u64 {
                        if span_pages == 1u64 {
                            if let Some(f) = self.pages_remove(start) {
                                #[cfg(verus_keep_ghost)]
                                {
                                    let sc_raw = Shared::strong_count(&f);
                                    let sc = if sc_raw > 1 { sc_raw } else { 1 };
                                    let _ = cow_unmap_refcount_step(sc);
                                }
                                def.inline_frames[0] = Some(f);
                                let b2m_s = start & !(HUGE_PAGE_SIZE - 1);
                                let cached_l3 = if self.last_l3_2m == b2m_s && self.last_l3_pfn != 0 {
                                    Some(self.last_l3_pfn)
                                } else {
                                    None
                                };
                                let (zb, znp, zva) = if cached_l3.is_some() {
                                    crate::memory::zone_geom()
                                } else {
                                    (0usize, 0usize, 0usize)
                                };
                                if let Some(l3) = cached_l3 {
                                    if znp > 0 {
                                        self.pt.write_l3_entry_geom(zb, znp, zva, l3, start, 0);
                                    } else {
                                        pt_unmap_slice_lockless(&mut self.pt, &[start]);
                                    }
                                } else {
                                    pt_unmap_slice_lockless(&mut self.pt, &[start]);
                                }
                                self.tlb_flush_range_fast(start, end, true);
                                if self.cg_charged_bytes >= PAGE && self.cg_owner_pid != 0 {
                                    self.cg_charged_bytes -= PAGE;
                                    crate::cgroup::uncharge_anon(self.cg_owner_pid, PAGE);
                                }
                            }
                        } else {
                            let (vas16, frames16, n_vas) = self.pages.remove_range_16(start, end);
                            if n_vas > 0 {
                                def.inline_frames = frames16;
                                let last_va = end.saturating_sub(PAGE);
                                let b2m_s = start & !(HUGE_PAGE_SIZE - 1);
                                let b2m_e = last_va & !(HUGE_PAGE_SIZE - 1);
                                let cached_l3 = if b2m_s == b2m_e && self.last_l3_2m == b2m_s && self.last_l3_pfn != 0 {
                                    Some(self.last_l3_pfn)
                                } else {
                                    None
                                };
                                let (zb, znp, zva) = if cached_l3.is_some() {
                                    crate::memory::zone_geom()
                                } else {
                                    (0usize, 0usize, 0usize)
                                };
                                let fast_l3 = match cached_l3 {
                                    Some(l3) if znp > 0 => Some(l3),
                                    _ => None,
                                };
                                let mut file_dec: usize = 0;
                                let mut cg_pages: u64 = 0;
                                let cg_track = self.cg_owner_pid != 0;
                                let mut zi: usize = 0;
                                while zi < n_vas
                                    invariant
                                        0 <= zi <= n_vas <= 16usize,
                                        file_dec <= zi,
                                        cg_pages <= zi as u64,
                                    decreases n_vas - zi,
                                {
                                    let va = vas16[zi];
                                    if let Some(ref f) = def.inline_frames[zi] {
                                        #[cfg(verus_keep_ghost)]
                                        {
                                            let sc_raw = Shared::strong_count(f);
                                            let sc = if sc_raw > 1 { sc_raw } else { 1 };
                                            let _ = cow_unmap_refcount_step(sc);
                                        }
                                        if f.3 || f.1.is_some() {
                                            file_dec += 1;
                                        }
                                        if cg_track {
                                            cg_pages += 1;
                                        }
                                    }
                                    if let Some(l3) = fast_l3 {
                                        self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                                    }
                                    zi += 1;
                                }
                                if file_dec > 0 {
                                    self.file_mapped_pages = self.file_mapped_pages.saturating_sub(file_dec);
                                }
                                let mut cg_uncharge_total = 0u64;
                                if cg_track && cg_pages > 0 {
                                    let sub = cg_pages.saturating_mul(PAGE).min(self.cg_charged_bytes);
                                    self.cg_charged_bytes -= sub;
                                    cg_uncharge_total = sub;
                                }
                                if fast_l3.is_none() {
                                    pt_unmap_slice_lockless(&mut self.pt, &vas16[..n_vas]);
                                }
                                self.tlb_flush_range_fast(start, end, true);
                                if cg_uncharge_total > 0 && self.cg_owner_pid != 0 {
                                    crate::cgroup::uncharge_anon(self.cg_owner_pid, cg_uncharge_total);
                                }
                            }
                        }
                    } else {
                        let mut vas = [0u64; 64];
                        let mut n_vas: usize = 0;
                        {
                            let mut tmp_v: PagedVec<u64> = PagedVec::new();
                            self.pages.collect_keys_in_range(start, end, &mut tmp_v);
                            while n_vas < tmp_v.len() && n_vas < 64usize
                                invariant 0 <= n_vas <= tmp_v.count(), n_vas <= 64usize,
                                decreases 64usize - n_vas,
                            {
                                let Some(&kv) = tmp_v.get(n_vas) else { break };
                                vas[n_vas] = kv;
                                n_vas += 1;
                            }
                        }
                        if n_vas > 0 {
                            let mut in_frames: [Option<Shared<Frame>>; 16] = [
                                None, None, None, None, None, None, None, None,
                                None, None, None, None, None, None, None, None,
                            ];
                            let mut slot: usize = 0;
                            let mut cg_uncharge_total = 0u64;
                            let mut zi: usize = 0;
                            while zi < n_vas
                                invariant 0 <= zi <= n_vas <= 64usize,
                                decreases n_vas - zi,
                            {
                                let va = vas[zi];
                                if let Some(f) = self.pages_remove(va) {
                                    #[cfg(verus_keep_ghost)]
                                    {
                                        let sc_raw = Shared::strong_count(&f);
                                        let sc = if sc_raw > 1 { sc_raw } else { 1 };
                                        let _ = cow_unmap_refcount_step(sc);
                                    }
                                    if slot < 16usize {
                                        in_frames[slot] = Some(f);
                                        slot += 1;
                                    } else {
                                        def.extra_frames.push(f);
                                    }
                                    if self.cg_charged_bytes >= PAGE && self.cg_owner_pid != 0 {
                                        self.cg_charged_bytes -= PAGE;
                                        cg_uncharge_total = cg_uncharge_total.saturating_add(PAGE);
                                    }
                                }
                                zi += 1;
                            }
                            def.inline_frames = in_frames;
                            pt_unmap_slice_lockless(&mut self.pt, &vas[..n_vas]);
                            self.tlb_flush_range_fast(start, end, true);
                            if cg_uncharge_total > 0 && self.cg_owner_pid != 0 {
                                crate::cgroup::uncharge_anon(self.cg_owner_pid, cg_uncharge_total);
                            }
                        }
                    }
                }
                return (true, def);
            }
        }
        if !self.is_mapped(start, end) { return (false, UnmapDeferred::empty()); }
        let mut def = UnmapDeferred::empty();
        if !self.ro_runs.is_empty() {
            self.unmap_ro_runs_in_range(start, end, &mut def.inline_ro, &mut def.extra_ro);
        }
        if !self.split_thp_range(start, end) {
            return (false, def);
        }
        let to_zap = self.collect_vas_in_range(start, end);
        if to_zap.len() >= 2 {
            let mut pt_unmap_vas: PagedVec<u64> = PagedVec::new();
            let mut cg_uncharge_total = 0u64;
            let mut zi: usize = 0;
            while zi < to_zap.len()
                invariant 0 <= zi <= to_zap.count(),
                decreases to_zap.count() - zi,
            {
                let Some(&va) = to_zap.get(zi) else { break };
                zi += 1;
                let (is_spec, is_sh) = match self.find(va) {
                    Some(v) => (v.special.is_some(), v.shared),
                    None => (false, false),
                };
                if is_spec { continue; }
                if is_sh {
                    if let Some(f) = self.pages_remove(va) {
                        rmap_remove_entry(f.0, self.id, va);
                        pt_unmap_vas.push(va);
                        def.extra_frames.push(f);
                    }
                    continue;
                }
                if !self.thp_blocks.is_empty() && !self.thp_split_if_needed(va) {
                    continue;
                }
                if let Some(f) = self.pages_remove(va) {
                    #[cfg(verus_keep_ghost)]
                    {
                        let sc_raw = Shared::strong_count(&f);
                        let sc = if sc_raw > 1 { sc_raw } else { 1 };
                        let _ = cow_unmap_refcount_step(sc);
                    }
                    pt_unmap_vas.push(va);
                    def.extra_frames.push(f);
                    if self.cg_charged_bytes >= PAGE && self.cg_owner_pid != 0 {
                        self.cg_charged_bytes -= PAGE;
                        cg_uncharge_total = cg_uncharge_total.saturating_add(PAGE);
                    }
                } else if (!self.zero_pages.is_empty() && self.zero_pages.remove(&va).is_some())
                    || (!self.thp_subpages.is_empty() && self.thp_subpages.remove(&va).is_some())
                {
                    pt_unmap_vas.push(va);
                } else if !self.swap_pages.is_empty() {
                    if let Some(spte) = self.swap_pages.remove(&va) {
                        pt_unmap_vas.push(va);
                        swap_ref_dec_free(spte);
                    }
                }
            }
            if !pt_unmap_vas.is_empty() {
                pt_unmap_batch_lockless(&mut self.pt, &pt_unmap_vas);
                self.tlb_flush_range_fast(start, end, true);
            }
            if cg_uncharge_total > 0 && self.cg_owner_pid != 0 {
                crate::cgroup::uncharge_anon(self.cg_owner_pid, cg_uncharge_total);
            }
            return (true, def);
        }
        let root_pa = self.pt.root_pa();
        let mut zi: usize = 0;
        while zi < to_zap.len()
            decreases to_zap.count() - zi,
        {
            let Some(&va) = to_zap.get(zi) else { break };
            zi += 1;
            let (is_spec, is_sh) = match self.find(va) {
                Some(v) => (v.special.is_some(), v.shared),
                None => (false, false),
            };
            if is_spec { continue; }
            if is_sh {
                if let Some(f) = self.pages_remove(va) {
                    rmap_remove_entry(f.0, self.id, va);
                    let (zb, znp, zva) = crate::memory::zone_geom();
            if znp > 0 {
                if let Some(l3) = self.pt.find_l3_table_geom(zb, znp, zva, va) {
                    self.pt.write_l3_entry_geom(zb, znp, zva, l3, va, 0);
                } else {
                    crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                }
            } else {
                crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
            }
                    tlb_flush_page(va, root_pa);
                }
                continue;
            }
            self.unmap_frame(va);
        }
        (true, def)
    }

    /// mprotect().
    pub fn protect_single_page_fast(&mut self, start: u64, prot: u32, v_shared: bool, v_special: bool) -> bool {
        let page_info = match self.pages.get_with_rc(&start) {
            Some((f, sc)) => {
                let stored_refs = if sc > 1 { sc } else { 1 };
                Some((stored_refs, f.is_file_backed()))
            }
            None => None,
        };
        if let Some((stored_refs, has_extra)) = page_info {
            let eff = self.eff_prot_for(start, prot);
            let is_sh = v_shared || v_special;
            let tp = if !is_sh && (matches!(cow_write_decision(stored_refs), CowWriteAction::CopyToNewFrame) || has_extra) {
                cow_ro_prot(eff)
            } else {
                eff
            };
            if (eff & PROT_EXEC) == 0 {
                let updated = crate::memory::with_zone!(|z| self.pt.protect(z, start, PAGE, user_attrs(tp)));
                if updated {
                    self.tlb_flush_page_fast(start);
                    return true;
                }
            }
            if let Some(f) = self.pages.get(&start).cloned() {
                return self.map_frame_ex(start, f, tp, (eff & PROT_EXEC) != 0);
            }
        }
        true
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn protect(&mut self, start: u64, end: u64, prot: u32) -> bool {
        if start >= end { return true; }
        if !self.ro_runs.is_empty() {
            let mut ro_in: Option<RoRun> = None;
            let mut ro_ex: Vec<RoRun> = Vec::new();
            self.unmap_ro_runs_in_range(start, end, &mut ro_in, &mut ro_ex);
            vfs::vops::drop_val(ro_in);
            vfs::vops::drop_val(ro_ex);
        }
        let single_k: Option<(u64, u64, u64, u32, bool, bool, bool, bool)> = match self.vmas.get(&start) {
            Some(v) if v.end >= end => Some((start, v.start, v.end, v.prot, v.shared, v.special.is_some(), v.hugetlb, v.file.is_none())),
            _ => match vops::btree_prev_key_u64(&self.vmas, start) {
                Some(pk) => match self.vmas.get(&pk) {
                    Some(v) if v.end >= end => Some((pk, v.start, v.end, v.prot, v.shared, v.special.is_some(), v.hugetlb, v.file.is_none())),
                    _ => None,
                },
                None => None,
            },
        };
        if let Some((k, v_start, v_end, v_prot, v_shared, v_special, v_hugetlb, v_file_none)) = single_k {
            if v_prot != prot {
                let can_comm = !v_shared && v_file_none && !v_special;
                let mid_pages = end.saturating_sub(start) / PAGE;
                let old_comm = if can_comm && (v_prot & PROT_WRITE) != 0 { mid_pages } else { 0 };
                let new_comm = if can_comm && (prot & PROT_WRITE) != 0 { mid_pages } else { 0 };
                if v_start == start && v_end == end {
                    if let Some(m) = self.vmas.get_mut(&k) {
                        m.prot = prot;
                        if m.shared && !m.hugetlb && m.special.is_none() {
                            if (prot & PROT_WRITE) != 0 {
                                if m.wr_guard.is_none() {
                                    if let Some((ref f, _)) = m.file {
                                        if is_memfs_rorun_fs(f.fs.name()) {
                                            m.wr_guard = Some(WrMapGuard::new(f.fs.sb_id(), f.ino));
                                        }
                                    }
                                }
                            } else if m.wr_guard.is_some() {
                                m.wr_guard = None;
                            }
                        }
                    }
                    self.vma_try_merge(k);
                    self.vmas_gen = self.vmas_gen.wrapping_add(1);
                } else if v_start < start && v_end > end {
                    let adv = if self.vma_advice.is_empty() { 0 } else { match self.vma_advice.get(&k) { Some(a) => *a, None => 0 } };
                    let (mut mid, mut right) = {
                        let Some(l) = self.vmas.get_mut(&k) else { return false; };
                        let m = l.clone();
                        let r = l.clone();
                        l.end = start;
                        (m, r)
                    };
                    vma_adv_off(&mut mid, start.saturating_sub(v_start));
                    mid.start = start;
                    mid.end = end;
                    mid.prot = prot;
                    if mid.shared && !mid.hugetlb && mid.special.is_none() {
                        if (prot & PROT_WRITE) != 0 {
                            if mid.wr_guard.is_none() {
                                if let Some((ref f, _)) = mid.file {
                                    if is_memfs_rorun_fs(f.fs.name()) {
                                        mid.wr_guard = Some(WrMapGuard::new(f.fs.sb_id(), f.ino));
                                    }
                                }
                            }
                        } else if mid.wr_guard.is_some() {
                            mid.wr_guard = None;
                        }
                    }
                    vma_adv_off(&mut right, end.saturating_sub(v_start));
                    right.start = end;
                    right.end = v_end;
                    if adv != 0 {
                        self.vma_advice.insert(start, adv);
                        self.vma_advice.insert(end, adv);
                    }
                    self.vmas.insert(start, mid);
                    self.vmas.insert(end, right);
                    self.vmas_gen = self.vmas_gen.wrapping_add(1);
                } else if let Some(v) = self.vmas.remove(&k) {
                    let adv = if self.vma_advice.is_empty() { 0 } else { match self.vma_advice.remove(&k) { Some(a) => a, None => 0 } };
                    let mid_k = self.split_one_vma(v, start, end, adv);
                    if let Some(m) = self.vmas.get_mut(&mid_k) {
                        m.prot = prot;
                        if m.shared && !m.hugetlb && m.special.is_none() {
                            if (prot & PROT_WRITE) != 0 {
                                if m.wr_guard.is_none() {
                                    if let Some((ref f, _)) = m.file {
                                        if is_memfs_rorun_fs(f.fs.name()) {
                                            m.wr_guard = Some(WrMapGuard::new(f.fs.sb_id(), f.ino));
                                        }
                                    }
                                }
                            } else if m.wr_guard.is_some() {
                                m.wr_guard = None;
                            }
                        }
                    }
                    self.vma_try_merge(mid_k);
                }
                self.vma_table_dirty = true;
                if new_comm > old_comm {
                    let d = new_comm - old_comm;
                    self.committed_pages = self.committed_pages.saturating_add(d);
                    TOTAL_COMMITTED_PAGES.fetch_add(d);
                } else if old_comm > new_comm {
                    let diff = old_comm - new_comm;
                    let d = if diff < self.committed_pages { diff } else { self.committed_pages };
                    self.committed_pages -= d;
                    TOTAL_COMMITTED_PAGES.fetch_sub(d);
                }
            }
            if end.saturating_sub(start) == PAGE
                && !self.has_thp_in_range(start, end)
                && (self.zero_pages.is_empty() || !self.zero_pages.contains_key(&start))
                && (self.thp_subpages.is_empty() || !self.thp_subpages.contains_key(&start))
                && !(v_shared && !v_hugetlb && !v_special)
            {
                return self.protect_single_page_fast(start, prot, v_shared, v_special);
            }
        } else {
            if !self.is_mapped(start, end) { return false; }
            let mut hit: Vec<u64> = Vec::new();
            self.collect_overlapping_vma_keys(start, end, &mut hit);
            let mut old_comm = 0u64;
            let mut new_comm = 0u64;
            let mut hi: usize = 0;
            while hi < hit.len() {
                let k = hit[hi];
                hi += 1;
                if let Some(v) = self.vmas.remove(&k) {
                    let can_comm = !v.shared && v.file.is_none() && v.special.is_none();
                    let os = if v.start > start { v.start } else { start };
                    let oe = if v.end < end { v.end } else { end };
                    let mid_pages = oe.saturating_sub(os) / PAGE;
                    if can_comm && (v.prot & PROT_WRITE) != 0 {
                        old_comm = old_comm.saturating_add(mid_pages);
                    }
                    if can_comm && (prot & PROT_WRITE) != 0 {
                        new_comm = new_comm.saturating_add(mid_pages);
                    }
                    let adv = if self.vma_advice.is_empty() { 0 } else { match self.vma_advice.remove(&k) { Some(a) => a, None => 0 } };
                    let mid_k = self.split_one_vma(v, start, end, adv);
                    if let Some(m) = self.vmas.get_mut(&mid_k) {
                        m.prot = prot;
                        if m.shared && !m.hugetlb && m.special.is_none() {
                            if (prot & PROT_WRITE) != 0 {
                                if m.wr_guard.is_none() {
                                    if let Some((ref f, _)) = m.file {
                                        if is_memfs_rorun_fs(f.fs.name()) {
                                            m.wr_guard = Some(WrMapGuard::new(f.fs.sb_id(), f.ino));
                                        }
                                    }
                                }
                            } else if m.wr_guard.is_some() {
                                m.wr_guard = None;
                            }
                        }
                    }
                }
            }
            let mut keys: Vec<u64> = Vec::new();
            self.collect_overlapping_vma_keys(start, end, &mut keys);
            let mut ki: usize = 0;
            while ki < keys.len() {
                let k = keys[ki];
                if self.vmas.contains_key(&k) { self.vma_try_merge(k); }
                ki += 1;
            }
            self.vma_table_dirty = true;
            self.vmas_gen = self.vmas_gen.wrapping_add(1);
            if new_comm > old_comm {
                let d = new_comm - old_comm;
                self.committed_pages = self.committed_pages.saturating_add(d);
                TOTAL_COMMITTED_PAGES.fetch_add(d);
            } else if old_comm > new_comm {
                let diff = old_comm - new_comm;
                let d = if diff < self.committed_pages { diff } else { self.committed_pages };
                self.committed_pages -= d;
                TOTAL_COMMITTED_PAGES.fetch_sub(d);
            }
        }

        if !self.thp_blocks.is_empty() {
            let mut thp_all: Vec<u64> = Vec::new();
            {
                let mut it = self.thp_blocks.keys();
                while let Some(&b) = it.next() {
                    if b < end && b.saturating_add(HUGE_PAGE_SIZE) > start { thp_all.push(b); }
                }
            }
            let mut ti: usize = 0;
            while ti < thp_all.len() {
                let b2m = thp_all[ti];
                ti += 1;
                if b2m >= start && b2m.saturating_add(HUGE_PAGE_SIZE) <= end {
                    if let Some(blk) = self.thp_blocks.get(&b2m) {
                        let tp = if Shared::strong_count(blk) > 1 { cow_ro_prot(prot) } else { prot };
                        let _ = crate::memory::with_zone!(|z| {
                            self.pt.map_huge_2m(z, b2m, (blk.base_pfn as u64).saturating_mul(PAGE), user_attrs(tp))
                        });
                        self.tlb_flush_huge_2m_fast(b2m);
                    }
                } else if !self.thp_split_if_needed(if b2m > start { b2m } else { start }) {
                    return false;
                }
            }
        }
        let mut vas: PagedVec<u64> = PagedVec::new();
        if !self.pages.is_empty() {
            self.pages.collect_keys_in_range(start, end, &mut vas);
        }
        let bulk_tlbi = vas.len() >= 2;
        let mut need_asid_flush = false;
        let (zb, znp, zva) = crate::memory::zone_geom();
        let mut cached_2m: u64 = u64::MAX;
        let mut cached_l3: Option<usize> = None;
        let mut cached_vma: Option<(u64, u64, bool, bool)> = None;
        let mut vi: usize = 0;
        while vi < vas.len() {
            let Some(&va) = vas.get(vi) else { break };
            vi += 1;
            let eff = self.eff_prot_for(va, prot);
            let (shared_file, is_shared) = {
                let mut hit_c: Option<(bool, bool)> = None;
                if let Some((vs, ve, sf, sh)) = cached_vma {
                    if va >= vs && va < ve {
                        hit_c = Some((sf, sh));
                    }
                }
                match hit_c {
                    Some(pair) => pair,
                    None => match self.find(va) {
                        Some(v) => {
                            let sf = v.shared && !v.hugetlb && v.special.is_none() && v.file.is_some();
                            let sh = v.shared || v.special.is_some();
                            cached_vma = Some((v.start, v.end, sf, sh));
                            (sf, sh)
                        }
                        None => (false, false),
                    },
                }
            };
            let page_meta = match self.pages.get_with_rc(&va) {
                Some((f, sc)) => {
                    let stored_refs = if sc > 1 { sc } else { 1 };
                    Some((stored_refs, f.is_file_backed(), f.pa()))
                }
                None => None,
            };
            let Some((stored_refs, has_extra, fpa)) = page_meta else { continue };
            let tp = if (!is_shared && (matches!(cow_write_decision(stored_refs), CowWriteAction::CopyToNewFrame) || has_extra))
                || (shared_file && (eff & PROT_WRITE) != 0)
            {
                cow_ro_prot(eff)
            } else {
                eff
            };
            let prot_ok = if (eff & PROT_EXEC) != 0 {
                if let Some(f) = self.pages.get(&va).cloned() {
                    self.map_frame_ex(va, f, tp, true)
                } else {
                    true
                }
            } else {
                let b2m = va & !(HUGE_PAGE_SIZE - 1);
                if znp > 0 && b2m != cached_2m {
                    cached_2m = b2m;
                    cached_l3 = self.pt.find_l3_table_geom(zb, znp, zva, va);
                }
                let updated = if let Some(l3) = cached_l3 {
                    self.pt.write_l3_leaf_geom(zb, znp, zva, l3, va, fpa, user_attrs(tp));
                    true
                } else {
                    crate::memory::with_zone!(|z| self.pt.protect(z, va, PAGE, user_attrs(tp)))
                };
                if updated {
                    if bulk_tlbi {
                        need_asid_flush = true;
                    } else {
                        self.tlb_flush_page_fast(va);
                    }
                    true
                } else if let Some(f) = self.pages.get(&va).cloned() {
                    self.map_frame_ex(va, f, tp, false)
                } else {
                    true
                }
            };
            if !prot_ok {
                if need_asid_flush { self.tlb_flush_range_fast(start, end, true); }
                return false;
            }
        }
        if need_asid_flush {
            self.tlb_flush_range_fast(start, end, true);
        }
        if !self.zero_pages.is_empty() {
            let mut zvas: Vec<u64> = Vec::new();
            vops::btree_keys_in_range_u64(&self.zero_pages, start, end, &mut zvas);
            let zpa = crate::sched::zero_page_pa();
            let mut zvi: usize = 0;
            while zvi < zvas.len() {
                let va = zvas[zvi];
                zvi += 1;
                let eff = cow_ro_prot(if !self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&va) { cow_ro_prot(prot) } else { prot });
                if !crate::memory::with_zone!(|z| {
                    self.pt.protect(z, va, PAGE, user_attrs(eff))
                        || self.pt.map(z, va, zpa, PAGE, user_attrs(eff))
                }) {
                    return false;
                }
                self.tlb_flush_page_fast(va);
            }
        }
        if !self.thp_subpages.is_empty() {
            let mut svas: Vec<(u64, usize, Shared<ThpBlock>)> = Vec::new();
            {
                let mut it = self.thp_subpages.iter();
                while let Some((&va, (pfn, b))) = it.next() {
                    if va >= start && va < end { svas.push((va, *pfn, b.clone())); }
                }
            }
            let mut svi: usize = 0;
            while svi < svas.len() {
                let va = svas[svi].0;
                let pfn = svas[svi].1;
                let sc_raw = Shared::strong_count(&svas[svi].2);
                svi += 1;
                let sc = if sc_raw > 1 { sc_raw } else { 1 };
                let eff = if !self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&va) { cow_ro_prot(prot) } else { prot };
                let tp = if matches!(cow_write_decision(sc), CowWriteAction::CopyToNewFrame) { cow_ro_prot(eff) } else { eff };
                if !crate::memory::with_zone!(|z| {
                    self.pt.protect(z, va, PAGE, user_attrs(tp))
                        || self.pt.map(z, va, (pfn as u64).saturating_mul(PAGE), PAGE, user_attrs(tp))
                }) {
                    return false;
                }
                self.tlb_flush_page_fast(va);
            }
        }
        true
    }

    /// reset_mm_hiwater_rss(): the peak becomes the resident set now.
    pub(crate) fn reset_maxrss(&mut self) -> (r: usize)
        ensures
            final(self).maxrss_pages == r,
    {
        let r = self.resident_pages();
        self.maxrss_pages = r;
        r
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn record_maxrss(&mut self, maxrss_kb_opt: Option<&AtomicU64Cell>) {
        let res = self.resident_pages();
        if res <= self.maxrss_pages {
            return;
        }
        self.maxrss_pages = res;
        let kb = (res as u64).saturating_mul(4);
        if let Some(cell) = maxrss_kb_opt {
            let mut cur = cell.load_relaxed();
            while kb > cur {
                match cell.compare_exchange_weak(cur, kb) {
                    Ok(_) => break,
                    Err(x) => cur = x,
                }
            }
            return;
        }
        if let Some(p) = crate::process::current_process() {
            let mut cur = p.maxrss_kb.load_relaxed();
            while kb > cur {
                match p.maxrss_kb.compare_exchange_weak(cur, kb) {
                    Ok(_) => break,
                    Err(x) => cur = x,
                }
            }
        }
    }

    fn alloc_priv_hugetlb_if_needed(&mut self, page: u64) -> bool {
        let va_hp = page & !(HUGE_PAGE_SIZE - 1);
        if !self.hugetlb_priv_alloc.contains(&va_hp) {
            let mut pool = HUGE_POOL.lock_irqsave_inv();
            let ok = if self.hugetlb_priv_resv.contains(&va_hp) {
                let ok = pool.borrow_mut().alloc_from_reserve().is_ok();
                if ok { self.hugetlb_priv_resv.remove(&va_hp); }
                ok
            } else {
                pool.borrow_mut().alloc_no_reserve().is_ok()
            };
            pool.unlock();
            if !ok { return false; }
            self.hugetlb_priv_alloc.insert(va_hp);
        }
        true
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn is_range_empty_for_thp(&self, base_2m: u64) -> bool {
        let end_2m = base_2m.saturating_add(HUGE_PAGE_SIZE);
        if self.pages.first_key_in_range(base_2m, end_2m).is_some() { return false; }
        let mut it2 = self.zero_pages.keys();
        while let Some(&k) = it2.next() { if k >= base_2m && k < end_2m { return false; } }
        let mut it3 = self.swap_pages.keys();
        while let Some(&k) = it3.next() { if k >= base_2m && k < end_2m { return false; } }
        let mut it4 = self.thp_subpages.keys();
        while let Some(&k) = it4.next() { if k >= base_2m && k < end_2m { return false; } }
        let mut it5 = self.guard_pages.keys();
        while let Some(&k) = it5.next() { if k >= base_2m && k < end_2m { return false; } }
        let mut it6 = self.uffd_wp_map.keys();
        while let Some(&k) = it6.next() { if k >= base_2m && k < end_2m { return false; } }
        true
    }

    pub fn madvise(&mut self, start: u64, end: u64, advice: u32) -> Result<(), i32> {
        let deferred = self.madvise_deferred(start, end, advice)?;
        vfs::vops::drop_val(deferred);
        Ok(())
    }

    #[cfg_attr(not(verus_keep_ghost), inline(never))]
    fn madvise_pageout_cold(&mut self, start: u64, end: u64) -> Result<UnmapDeferred, i32> {
        if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
        let mut ro_def = UnmapDeferred::empty();
        if !self.ro_runs.is_empty() {
            self.unmap_ro_runs_in_range(start, end, &mut ro_def.inline_ro, &mut ro_def.extra_ro);
        }
        if !self.split_thp_range(start, end) {
            return Err(vfs::errno::ENOMEM);
        }
        let mut pages: PagedVec<u64> = PagedVec::new();
        self.pages.collect_keys_in_range(start, end, &mut pages);
        let root_pa = self.pt.root_pa();
        let mut buf = [0u8; PAGE as usize];
        let mut pi: usize = 0;
        while pi < pages.len()
            decreases pages.count() - pi,
        {
            let Some(&va) = pages.get(pi) else { break };
            pi += 1;
            let (skip, v_shared, v_has_file, v_special, v_prot) = match self.find(va) {
                Some(v) => (
                    v.special.is_some() || v.hugetlb || v.locked,
                    v.shared,
                    v.file.is_some(),
                    v.special.is_some(),
                    v.prot,
                ),
                None => continue,
            };
            if skip { continue; }
            let (is_anon, is_excl) = match self.pages.get_with_rc(&va) {
                Some((fr, sc)) => (
                    is_anon_resident_page(v_shared, v_has_file, v_special, fr.is_file_backed()),
                    sc == 1,
                ),
                None => continue,
            };
            if is_anon {
                if !is_excl || crate::zram::swap_totals_kb().1 < 4 { continue; }
                let Some(f) = self.pages.get(&va).cloned() else { continue };
                let _ = crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                tlb_flush_page(va, root_pa);
                f.read_bytes(0, &mut buf);
                if let Some(spte) = crate::zram::swap_alloc_out(&buf) {
                    let ok = crate::memory::with_zone!(|z| self.pt.write_l3_raw(z, va, spte));
                    if ok {
                        if let Some(rm) = self.pages_remove(va) {
                            rmap_remove_entry(rm.0, self.id, va);
                        }
                        let _ = VM_EVENTS.pgscan.fetch_add(1);
                        let _ = VM_EVENTS.pgsteal.fetch_add(1);
                        tlb_flush_page(va, root_pa);
                        self.swap_pages.insert(va, spte);
                        swap_ref_inc(spte);
                    } else {
                        crate::zram::swap_slot_io(spte, None, true);
                        let eff = self.eff_prot_for(va, v_prot);
                        let _ = crate::memory::with_zone!(|z| self.pt.map(z, va, f.pa(), PAGE, user_attrs(eff)));
                        tlb_flush_page(va, root_pa);
                    }
                } else {
                    let eff = self.eff_prot_for(va, v_prot);
                    let _ = crate::memory::with_zone!(|z| self.pt.map(z, va, f.pa(), PAGE, user_attrs(eff)));
                    tlb_flush_page(va, root_pa);
                }
            } else if v_has_file {
                if let Some(rm) = self.pages_remove(va) {
                    rmap_remove_entry(rm.0, self.id, va);
                    let _ = crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                    tlb_flush_page(va, root_pa);
                }
            }
        }
        if !self.thp_subpages.is_empty() {
            let mut sub_vas: Vec<u64> = Vec::new();
            {
                let skeys = vops::btree_keys(&self.thp_subpages);
                let mut ski: usize = 0;
                while ski < skeys.len()
                    decreases skeys@.len() - ski,
                {
                    let k = skeys[ski];
                    if k >= start && k < end {
                        sub_vas.push(k);
                    }
                    ski += 1;
                }
            }
            let mut si: usize = 0;
            while si < sub_vas.len()
                decreases sub_vas@.len() - si,
            {
                let va = sub_vas[si];
                si += 1;
                let (skip, v_prot) = match self.find(va) {
                    Some(v) => (
                        v.special.is_some() || v.hugetlb || v.locked || v.shared || v.file.is_some(),
                        v.prot,
                    ),
                    None => continue,
                };
                if skip { continue; }
                if crate::zram::swap_totals_kb().1 < 4 { break; }
                let Some((pfn, _blk)) = self.thp_subpages.get(&va).cloned() else { continue };
                let _ = crate::memory::with_zone!(|z| self.pt.unmap_page(z, va));
                tlb_flush_page(va, root_pa);
                let _ = frame_read_bytes_checked(
                    mm::addr_to_ptr(p2v((pfn as u64).saturating_mul(PAGE)) as usize),
                    0,
                    &mut buf,
                );
                let pa = (pfn as u64).saturating_mul(PAGE);
                if let Some(spte) = crate::zram::swap_alloc_out(&buf) {
                    let ok = crate::memory::with_zone!(|z| self.pt.write_l3_raw(z, va, spte));
                    if ok {
                        let _ = self.thp_subpages.remove(&va);
                        let _ = VM_EVENTS.pgscan.fetch_add(1);
                        let _ = VM_EVENTS.pgsteal.fetch_add(1);
                        tlb_flush_page(va, root_pa);
                        self.swap_pages.insert(va, spte);
                        swap_ref_inc(spte);
                    } else {
                        crate::zram::swap_slot_io(spte, None, true);
                        let eff = self.eff_prot_for(va, v_prot);
                        let _ = crate::memory::with_zone!(|z| self.pt.map(z, va, pa, PAGE, user_attrs(eff)));
                        tlb_flush_page(va, root_pa);
                    }
                } else {
                    let eff = self.eff_prot_for(va, v_prot);
                    let _ = crate::memory::with_zone!(|z| self.pt.map(z, va, pa, PAGE, user_attrs(eff)));
                    tlb_flush_page(va, root_pa);
                }
            }
        }
        Ok(ro_def)
    }

    pub fn collect_willneed_spans(&mut self, start: u64, end: u64) -> Result<Vec<WillneedSpan>, i32> {
        if !self.is_mapped(start, end) {
            return Err(vfs::errno::ENOMEM);
        }
        if start >= end {
            return Ok(Vec::new());
        }
        let mut spans: Vec<WillneedSpan> = Vec::new();
        let mut swap_cnt: usize = 0;
        let mut total_pages: usize = 0;
        let mut va = start;
        while va < end && spans.len() < 8usize && total_pages < 512usize
            invariant
                start <= va <= end,
                spans@.len() <= 8usize,
                total_pages <= 512usize,
                swap_cnt <= 64usize,
            decreases end - va,
        {
            let next_info = match self.find(va) {
                Some(v) => {
                    let v_end = if v.end < end { v.end } else { end };
                    match &v.file {
                        Some((ref f, voff)) if !is_memfs_rorun_fs(f.fs.name()) => {
                            let foff = voff.saturating_add(va.saturating_sub(v.start));
                            let mut rem_vma = v_end.saturating_sub(va);
                            if !v.shared {
                                if foff >= v.file_end {
                                    rem_vma = 0;
                                } else {
                                    let f_rem = v.file_end - foff;
                                    let f_rem_pg = f_rem.saturating_add(PAGE - 1) & !(PAGE - 1);
                                    if f_rem_pg < rem_vma {
                                        rem_vma = f_rem_pg;
                                    }
                                }
                            }
                            let max_by_rem = (rem_vma / PAGE) as usize;
                            let budget = 512usize - total_pages;
                            let take = if max_by_rem < budget { max_by_rem } else { budget };
                            if take > 0 && (take as u64).saturating_mul(PAGE) <= end - va {
                                Some((Some((f.clone(), foff, take)), v_end))
                            } else {
                                Some((None, v_end))
                            }
                        }
                        _ => Some((None, v_end)),
                    }
                }
                None => None,
            };
            match next_info {
                Some((Some((f, foff, take)), _ve)) => {
                    spans.push(WillneedSpan { file: f, foff, pages: take });
                    total_pages += take;
                    let step = (take as u64).saturating_mul(PAGE);
                    if step == 0 || step > end - va {
                        break;
                    }
                    va += step;
                }
                Some((None, ve)) => {
                    if ve <= va { break; }
                    if swap_cnt < 64usize && !self.swap_pages.is_empty() {
                        let mut swkeys: Vec<u64> = Vec::new();
                        vops::btree_keys_in_range_u64(&self.swap_pages, va, ve, &mut swkeys);
                        let mut ski: usize = 0;
                        while ski < swkeys.len() && swap_cnt < 64usize
                            invariant
                                0usize <= ski <= swkeys@.len(),
                                swap_cnt <= 64usize,
                            decreases swkeys@.len() - ski,
                        {
                            let sva = swkeys[ski];
                            ski += 1;
                            let _ = self.fault_in(sva, false, false);
                            swap_cnt += 1;
                        }
                    }
                    va = ve;
                }
                None => break,
            }
        }
        Ok(spans)
    }

    pub fn collect_remove_spans(&self, start: u64, end: u64) -> Result<Vec<(Arc<FileRef>, u64, u64)>, i32> {
        let mut spans: Vec<(Arc<FileRef>, u64, u64)> = Vec::new();
        if start >= end {
            return Ok(spans);
        }
        if !self.is_mapped(start, end) {
            return Err(vfs::errno::ENOMEM);
        }
        let mut vkeys: Vec<u64> = Vec::new();
        self.collect_overlapping_vma_keys(start, end, &mut vkeys);
        let mut vki: usize = 0;
        while vki < vkeys.len()
            invariant 0 <= vki <= vkeys@.len(),
            decreases vkeys@.len() - vki,
        {
            let k = vkeys[vki];
            vki += 1;
            if let Some(v) = self.vmas.get(&k) {
                if v.end <= start || v.start >= end {
                    continue;
                }
                if !v.shared || (v.prot & PROT_WRITE) == 0 || v.file.is_none() {
                    return Err(vfs::errno::EINVAL);
                }
                if v.sealed {
                    return Err(vfs::errno::EPERM);
                }
                if let Some((ref f, base_off)) = v.file {
                    if (crate::syscall_fs::memfd_seals(&f.fs, f.ino)
                        & (crate::syscall_fs::F_SEAL_WRITE | crate::syscall_fs::F_SEAL_FUTURE_WRITE)) != 0
                    {
                        return Err(vfs::errno::EPERM);
                    }
                    let lo = if v.start > start { v.start } else { start };
                    let hi = if v.end < end { v.end } else { end };
                    if hi > lo {
                        let foff = base_off.saturating_add(lo.saturating_sub(v.start));
                        let flen = hi - lo;
                        spans.push((f.clone(), foff, flen));
                    }
                }
            }
        }
        Ok(spans)
    }

    pub fn madvise_deferred(&mut self, start: u64, end: u64, advice: u32) -> Result<UnmapDeferred, i32> {
        if !madvise_is_known(advice) { return Err(vfs::errno::EINVAL); }
        if start >= end { return Ok(UnmapDeferred::empty()); }
        match advice {
            0 | 1 | 2 => {
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                let clear_mask = ADV_RANDOM | ADV_SEQUENTIAL;
                let set_bit = if advice == 1 { ADV_RANDOM } else if advice == 2 { ADV_SEQUENTIAL } else { 0 };
                let mut hit: Vec<u64> = Vec::new();
                self.collect_overlapping_vma_keys(start, end, &mut hit);
                let mut hi: usize = 0;
                while hi < hit.len()
                    decreases hit@.len() - hi,
                {
                    let k = hit[hi];
                    hi += 1;
                    if let Some(v) = self.vmas.remove(&k) {
                        let cur_adv = match self.vma_advice.remove(&k) { Some(a) => a, None => 0 };
                        let ms = if v.start > start { v.start } else { start };
                        let _ = self.split_one_vma(v, start, end, cur_adv);
                        let new_adv = (cur_adv & !clear_mask) | set_bit;
                        if new_adv != 0 { self.vma_advice.insert(ms, new_adv); } else { self.vma_advice.remove(&ms); }
                    }
                }
                let mut keys: Vec<u64> = Vec::new();
                self.collect_overlapping_vma_keys(start, end, &mut keys);
                let mut ki: usize = 0;
                while ki < keys.len()
                    decreases keys@.len() - ki,
                {
                    let k = keys[ki];
                    if self.vmas.contains_key(&k) { self.vma_try_merge(k); }
                    ki += 1;
                }
                self.vma_table_dirty = true;
                Ok(UnmapDeferred::empty())
            }
            3 => {
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                let mut va = start;
                let mut count = 0usize;
                while va < end && count < 256
                    invariant
                        start <= va <= end,
                        count <= 256,
                    decreases end - va,
                {
                    let has_file = match self.find(va) { Some(v) => v.file.is_some(), None => false };
                    if !self.has_page(va) && (self.swap_pages.contains_key(&va) || has_file) {
                        let _ = self.fault_in(va, false, false);
                        count += 1;
                    }
                    match va.checked_add(PAGE) {
                        Some(nxt) if nxt < end => { va = nxt; }
                        _ => break,
                    }
                }
                Ok(UnmapDeferred::empty())
            }
            4 | 8 => {
                let single_vma = match self.find(start) {
                    Some(v) => {
                        if v.end >= end {
                            Some((v.sealed, v.shared, v.file.is_some(), v.prot, v.locked))
                        } else {
                            None
                        }
                    }
                    None => None,
                };
                if let Some((sealed, shared, has_file, vprot, locked)) = single_vma {
                    if sealed && (!shared || !has_file || (vprot & PROT_WRITE) == 0) {
                        return Err(vfs::errno::EPERM);
                    }
                    if advice == 4 && locked { return Err(vfs::errno::EINVAL); }
                    if advice == 8 && (shared || has_file) { return Err(vfs::errno::EINVAL); }
                    let (_, deferred) = self.discard_deferred(start, end);
                    return Ok(deferred);
                }
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                {
                    let mut vkeys: Vec<u64> = Vec::new();
                    self.collect_overlapping_vma_keys(start, end, &mut vkeys);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        decreases vkeys@.len() - vki,
                    {
                        let k = vkeys[vki];
                        vki += 1;
                        if let Some(v) = self.vmas.get(&k) {
                            if v.end <= start { continue; }
                            if v.sealed && (!v.shared || v.file.is_none() || (v.prot & PROT_WRITE) == 0) {
                                return Err(vfs::errno::EPERM);
                            }
                            if advice == 4 && v.locked { return Err(vfs::errno::EINVAL); }
                            if advice == 8 && (v.shared || v.file.is_some()) { return Err(vfs::errno::EINVAL); }
                        }
                    }
                }
                let (_, deferred) = self.discard_deferred(start, end);
                Ok(deferred)
            }
            9 => {
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                {
                    let mut vkeys: Vec<u64> = Vec::new();
                    self.collect_overlapping_vma_keys(start, end, &mut vkeys);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        decreases vkeys@.len() - vki,
                    {
                        let k = vkeys[vki];
                        vki += 1;
                        if let Some(v) = self.vmas.get(&k) {
                            if v.end <= start { continue; }
                            if !v.shared || (v.prot & PROT_WRITE) == 0 || v.file.is_none() { return Err(vfs::errno::EINVAL); }
                            if v.sealed { return Err(vfs::errno::EPERM); }
                        }
                    }
                }
                let (_, deferred) = self.discard_deferred(start, end);
                Ok(deferred)
            }
            10..=15 => {
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                if advice == 12 || advice == 15 {
                    if !self.split_thp_range(start, end) {
                        return Err(vfs::errno::ENOMEM);
                    }
                }
                let mut hit: Vec<u64> = Vec::new();
                self.collect_overlapping_vma_keys(start, end, &mut hit);
                let mut hi: usize = 0;
                while hi < hit.len()
                    decreases hit@.len() - hi,
                {
                    let k = hit[hi];
                    hi += 1;
                    if let Some(v) = self.vmas.remove(&k) {
                        let cur_adv = match self.vma_advice.remove(&k) { Some(a) => a, None => 0 };
                        let ms = if v.start > start { v.start } else { start };
                        let _ = self.split_one_vma(v, start, end, cur_adv);
                        let new_adv = match advice {
                            10 => cur_adv | ADV_DONTFORK,
                            11 => cur_adv & !ADV_DONTFORK,
                            12 => cur_adv | ADV_MERGEABLE,
                            13 => cur_adv & !ADV_MERGEABLE,
                            14 => (cur_adv | ADV_HUGEPAGE) & !ADV_NOHUGEPAGE,
                            _ => (cur_adv | ADV_NOHUGEPAGE) & !ADV_HUGEPAGE,
                        };
                        if new_adv != 0 { self.vma_advice.insert(ms, new_adv); } else { self.vma_advice.remove(&ms); }
                    }
                }
                let mut keys: Vec<u64> = Vec::new();
                self.collect_overlapping_vma_keys(start, end, &mut keys);
                let mut ki: usize = 0;
                while ki < keys.len()
                    decreases keys@.len() - ki,
                {
                    let k = keys[ki];
                    if self.vmas.contains_key(&k) { self.vma_try_merge(k); }
                    ki += 1;
                }
                self.vma_table_dirty = true;
                Ok(UnmapDeferred::empty())
            }
            16 | 17 => {
                if self.set_vma_flag(start, end, |v: &mut Vma| { v.dontdump = advice == 16; }) {
                    Ok(UnmapDeferred::empty())
                } else {
                    Err(vfs::errno::ENOMEM)
                }
            }
            18 | 19 => {
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                {
                    let vkeys = vops::btree_keys(&self.vmas);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        decreases vkeys@.len() - vki,
                    {
                        let k = vkeys[vki];
                        vki += 1;
                        if k >= end { break; }
                        if let Some(v) = self.vmas.get(&k) {
                            if v.end > start && (v.shared || v.file.is_some()) {
                                return Err(vfs::errno::EINVAL);
                            }
                        }
                    }
                }
                self.set_vma_flag(start, end, |v: &mut Vma| { v.wipe_on_fork = advice == 18; });
                Ok(UnmapDeferred::empty())
            }
            20 => {
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                if !self.split_thp_range(start, end) {
                    return Err(vfs::errno::ENOMEM);
                }
                let mut file_keys: Vec<(usize, Ino, u64)> = Vec::new();
                {
                    let vkeys = vops::btree_keys(&self.vmas);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        decreases vkeys@.len() - vki,
                    {
                        let k = vkeys[vki];
                        vki += 1;
                        if k >= end { break; }
                        if let Some(v) = self.vmas.get(&k) {
                            if v.end <= start { continue; }
                            if let Some((ref f, off)) = v.file {
                                let fp = f.fs.sb_id();
                                let mut va = if v.start > start { v.start } else { start };
                                let e = if v.end < end { v.end } else { end };
                                if va < e && va >= v.start {
                                    let va0 = va;
                                    while va < e
                                        invariant
                                            v.start <= va <= e,
                                        decreases e - va,
                                    {
                                        file_keys.push((fp, f.ino, off.saturating_add(va - v.start)));
                                        match va.checked_add(PAGE) {
                                            Some(nxt) if nxt < e => { va = nxt; }
                                            _ => break,
                                        }
                                    }
                                    let _ = va0;
                                }
                            }
                        }
                    }
                }
                if !file_keys.is_empty() {
                    let mut pc = PAGE_CACHE.lock_irqsave();
                    let mut fi: usize = 0;
                    while fi < file_keys.len()
                        decreases file_keys@.len() - fi,
                    {
                        let (fp, ino, po) = file_keys[fi];
                        fi += 1;
                        let dec = if let Some(sp) = pc.spaces.get_mut(&(fp, ino)) {
                            if let Some(ent) = sp.entries.get_mut(&po) {
                                ent.referenced = false;
                                if ent.active { ent.active = false; true } else { false }
                            } else { false }
                        } else { false };
                        if dec {
                            pc.active_pages = pc.active_pages.saturating_sub(1);
                            pc.inactive_pages = pc.inactive_pages.saturating_add(1);
                        }
                    }
                }
                let mut hit: Vec<u64> = Vec::new();
                self.collect_overlapping_vma_keys(start, end, &mut hit);
                let mut hi: usize = 0;
                while hi < hit.len()
                    decreases hit@.len() - hi,
                {
                    let k = hit[hi];
                    hi += 1;
                    if let Some(v) = self.vmas.remove(&k) {
                        let cur_adv = match self.vma_advice.remove(&k) { Some(a) => a, None => 0 };
                        let ms = if v.start > start { v.start } else { start };
                        let _ = self.split_one_vma(v, start, end, cur_adv);
                        self.vma_advice.insert(ms, cur_adv | ADV_COLD);
                    }
                }
                self.vma_table_dirty = true;
                Ok(UnmapDeferred::empty())
            }
            21 => self.madvise_pageout_cold(start, end),
            22 | 23 => {
                if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
                let need_w = advice == 23;
                {
                    let vkeys = vops::btree_keys(&self.vmas);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        decreases vkeys@.len() - vki,
                    {
                        let k = vkeys[vki];
                        vki += 1;
                        if k >= end { break; }
                        if let Some(v) = self.vmas.get(&k) {
                            if v.end <= start { continue; }
                            if need_w && (v.prot & PROT_WRITE) == 0 { return Err(vfs::errno::EINVAL); }
                            if !need_w && (v.prot & PROT_READ) == 0 { return Err(vfs::errno::EINVAL); }
                        }
                    }
                }
                let mut va = start;
                while va < end
                    invariant
                        start <= va <= end,
                    decreases end - va,
                {
                    if self.poisoned_pages.contains(&va) { return Err(vfs::errno::EFAULT); }
                    if !self.has_page(va) || need_w {
                        match self.fault_in(va, need_w, false) {
                            Ok(()) => {}
                            Err(s) => return Err(if s == SIG_OOM_RETRY { vfs::errno::ENOMEM } else { vfs::errno::EFAULT }),
                        }
                        if need_w {
                            let vp = match self.find(va) { Some(v) => v.prot, None => PROT_READ | PROT_WRITE };
                            self.ensure_unshared_for_write(va, vp)?;
                        }
                    }
                    match va.checked_add(PAGE) {
                        Some(nxt) if nxt < end => { va = nxt; }
                        _ => break,
                    }
                }
                Ok(UnmapDeferred::empty())
            }
            100 | 101 => {
                if self.poison_range(start, end) { Ok(UnmapDeferred::empty()) } else { Err(vfs::errno::ENOMEM) }
            }
            102 | 103 => {
                if self.set_guard(start, end, advice == 102) { Ok(UnmapDeferred::empty()) } else { Err(vfs::errno::ENOMEM) }
            }
            _ => Err(vfs::errno::EINVAL),
        }
    }

    pub fn locked_pages(&self) -> usize {
        let mut total = 0usize;
        let vkeys = vops::btree_keys(&self.vmas);
        let mut vki: usize = 0;
        while vki < vkeys.len()
            decreases vkeys@.len() - vki,
        {
            if let Some(v) = self.vmas.get(&vkeys[vki]) {
                if v.locked {
                    total = total.saturating_add((v.end.saturating_sub(v.start) / PAGE) as usize);
                }
            }
            vki += 1;
        }
        total
    }

    pub fn mlock_range(&mut self, start: u64, end: u64, lock: bool, onfault: bool, rlim_bytes: u64, cap_ipc_lock: bool) -> Result<(), i32> {
        if start >= end { return Ok(()); }
        if !self.is_mapped(start, end) { return Err(vfs::errno::ENOMEM); }
        if lock && !cap_ipc_lock {
            if rlim_bytes == 0 { return Err(vfs::errno::EPERM); }
            let new_locked = if vma_range_is_wf(start, end) {
                if self.vma_table_dirty {
                    self.sync_vma_table();
                }
                self.vma_table.mlock_projected_bytes(start, end)
            } else {
                let mut nl = 0u64;
                let vkeys = vops::btree_keys(&self.vmas);
                let mut vki: usize = 0;
                while vki < vkeys.len()
                    decreases vkeys@.len() - vki,
                {
                    if let Some(v) = self.vmas.get(&vkeys[vki]) {
                        if v.end <= start || v.start >= end {
                            if v.locked { nl = nl.saturating_add(v.end.saturating_sub(v.start)); }
                        } else {
                            let s = if v.start > start { v.start } else { start };
                            let e = if v.end < end { v.end } else { end };
                            if v.locked {
                                nl = nl.saturating_add(s.saturating_sub(v.start)).saturating_add(v.end.saturating_sub(e));
                            }
                            nl = nl.saturating_add(e.saturating_sub(s));
                        }
                    }
                    vki += 1;
                }
                nl
            };
            if new_locked > rlim_bytes { return Err(vfs::errno::ENOMEM); }
        }
        let mut hit: Vec<u64> = Vec::new();
        {
            let vkeys = vops::btree_keys(&self.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                decreases vkeys@.len() - vki,
            {
                let k = vkeys[vki];
                if k < end {
                    if let Some(v) = self.vmas.get(&k) {
                        if v.end > start { hit.push(k); }
                    }
                }
                vki += 1;
            }
        }
        let mut hi: usize = 0;
        while hi < hit.len()
            decreases hit@.len() - hi,
        {
            let k = hit[hi];
            hi += 1;
            if let Some(v) = self.vmas.remove(&k) {
                let adv = match self.vma_advice.remove(&k) { Some(a) => a, None => 0 };
                let mid_k = self.split_one_vma(v, start, end, adv);
                if let Some(m) = self.vmas.get_mut(&mid_k) {
                    m.locked = lock;
                }
            }
        }
        let mut keys: Vec<u64> = Vec::new();
        {
            let vkeys = vops::btree_keys(&self.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                decreases vkeys@.len() - vki,
            {
                let k = vkeys[vki];
                if k < end {
                    if let Some(v) = self.vmas.get(&k) {
                        if v.end > start { keys.push(k); }
                    }
                }
                vki += 1;
            }
        }
        let mut ki: usize = 0;
        while ki < keys.len()
            decreases keys@.len() - ki,
        {
            let k = keys[ki];
            if self.vmas.contains_key(&k) { self.vma_try_merge(k); }
            ki += 1;
        }
        self.vma_table_dirty = true;
        if lock && !onfault {
            let mut va = start;
            while va < end
                invariant
                    start <= va <= end,
                decreases end - va,
            {
                let info = match self.find(va) {
                    Some(v) => Some((v.prot, v.file.is_none() && v.special.is_none())),
                    None => None,
                };
                if let Some((prot, is_anon)) = info {
                    let need_write = (prot & PROT_WRITE) != 0 && is_anon;
                    let need_fault = !self.has_page(va) || (need_write && self.zero_pages.contains_key(&va));
                    if (prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) != 0 && need_fault {
                        if let Err(SIG_OOM_RETRY) = self.fault_in(va, need_write, false) {
                            return Err(vfs::errno::ENOMEM);
                        }
                    }
                }
                match va.checked_add(PAGE) {
                    Some(nxt) if nxt < end => { va = nxt; }
                    _ => break,
                }
            }
        }
        Ok(())
    }

    pub fn mlockall(&mut self, flags: u32, rlim_bytes: u64, cap_ipc_lock: bool) -> Result<(), i32> {
        let mcl_current: u32 = 1;
        let mcl_future: u32 = 2;
        let mcl_onfault: u32 = 4;
        if flags == 0 || (flags & !(mcl_current | mcl_future | mcl_onfault)) != 0 {
            return Err(vfs::errno::EINVAL);
        }
        if !cap_ipc_lock && rlim_bytes == 0 {
            return Err(vfs::errno::EPERM);
        }
        if (flags & mcl_current) != 0 {
            let mut total: u64 = 0;
            {
                let vkeys = vops::btree_keys(&self.vmas);
                let mut vki: usize = 0;
                while vki < vkeys.len()
                    decreases vkeys@.len() - vki,
                {
                    if let Some(v) = self.vmas.get(&vkeys[vki]) {
                        total = total.saturating_add(v.end.saturating_sub(v.start));
                    }
                    vki += 1;
                }
            }
            if !cap_ipc_lock && total > rlim_bytes {
                return Err(vfs::errno::ENOMEM);
            }
            {
                let keys = vops::btree_keys(&self.vmas);
                let mut i: usize = 0;
                while i < keys.len()
                    decreases keys.len() - i,
                {
                    if let Some(v) = self.vmas.get_mut(&keys[i]) {
                        v.locked = true;
                    }
                    i = i + 1;
                }
            }
            self.vma_table_dirty = true;
            if (flags & mcl_onfault) == 0 {
                let mut ranges: Vec<(u64, u64, u32)> = Vec::new();
                {
                    let vkeys = vops::btree_keys(&self.vmas);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        decreases vkeys@.len() - vki,
                    {
                        if let Some(v) = self.vmas.get(&vkeys[vki]) {
                            ranges.push((v.start, v.end, v.prot));
                        }
                        vki += 1;
                    }
                }
                let mut ri: usize = 0;
                while ri < ranges.len()
                    decreases ranges@.len() - ri,
                {
                    let (s, e, prot) = ranges[ri];
                    ri += 1;
                    if (prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) == 0 || s >= e { continue; }
                    let mut va = s;
                    while va < e
                        invariant
                            s <= va <= e,
                        decreases e - va,
                    {
                        if !self.has_page(va) { let _ = self.fault_in(va, false, false); }
                        match va.checked_add(PAGE) {
                            Some(nxt) if nxt < e => { va = nxt; }
                            _ => break,
                        }
                    }
                }
            }
        }
        self.mlockall_flags = flags;
        Ok(())
    }

    pub fn munlockall(&mut self) {
        let keys = vops::btree_keys(&self.vmas);
        let mut i: usize = 0;
        while i < keys.len()
            decreases keys.len() - i,
        {
            if let Some(v) = self.vmas.get_mut(&keys[i]) {
                v.locked = false;
            }
            i = i + 1;
        }
        self.vma_table_dirty = true;
        self.mlockall_flags = 0;
    }

    /// A free range of `len` bytes, top-down below the ASLR mmap base, respecting `RLIMIT_AS`.
    pub fn find_free(&mut self, len: u64) -> Option<u64> {
        self.find_free_aligned(len, PAGE)
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn find_free_aligned(&mut self, len: u64, align: u64) -> Option<u64> {
        let rlim_as = crate::sched::current_rlimit_as_fast();
        if rlim_as < u64::MAX {
            let mut cur_as: u64 = 0;
            let mut it = self.vmas.iter();
            while let Some((_, v)) = it.next() {
                cur_as = cur_as.saturating_add(v.end.saturating_sub(v.start));
            }
            if cur_as.saturating_add(len) > rlim_as {
                return None;
            }
        }
        let hint = if self.free_hint < self.mmap_hint { self.free_hint } else { self.mmap_hint };
        let a_eff = if align > PAGE { align } else { PAGE };
        let mask = !(a_eff - 1);
        let mut pass: usize = 0;
        while pass < 2 {
            let mut top = if pass == 0 {
                hint
            } else if hint < self.mmap_hint {
                self.mmap_hint
            } else {
                break;
            };
            let mut iter_cnt: usize = 0;
            while iter_cnt < 100_000 {
                iter_cnt += 1;
                let Some(raw_start) = top.checked_sub(len) else { break; };
                let start = raw_start & mask;
                let limit = start.saturating_add(len);
                if start < MMAP_MIN_ADDR || (pass == 1 && limit <= hint) { break; }
                let overlap = match vops::btree_prev_key_u64(&self.vmas, limit) {
                    Some(pk) => match self.vmas.get(&pk) {
                        Some(v) if v.end > start => Some(v.start),
                        _ => None,
                    },
                    None => None,
                };
                if let Some(vs) = overlap {
                    top = vs;
                } else {
                    if align <= PAGE { self.free_hint = start; }
                    return Some(start);
                }
            }
            pass += 1;
        }
        None
    }

    /// Bring the page at `addr` in. Called with the mm locked.
    fn fault_in(&mut self, addr: u64, write: bool, exec: bool) -> Result<(), u32> {
        let mut none: Option<Shared<Frame>> = None;
        let mut cold_none: Option<ColdFileIoReq> = None;
        self.fault_in_with(addr, write, exec, &mut none, true, 0, None, &mut cold_none, false)
    }

    #[cfg_attr(not(verus_keep_ghost), inline(never))]
    fn read_file_page_into_frame(f: &FileRef, foff: u64, fr_raw: &Frame) -> Result<(), u32> {
        let mut buf = [0u8; PAGE as usize];
        let mut got = 0usize;
        while got < PAGE as usize
            invariant
                0 <= got <= PAGE as usize,
                buf@.len() == PAGE as usize,
            decreases (PAGE as usize) - got,
        {
            let rem_l = PAGE as usize - got;
            match f.fs.read(f.ino, foff.saturating_add(got as u64), &mut buf[got..]) {
                Ok(0) => break,
                Ok(n) => {
                    let step = if n < rem_l { n } else { rem_l };
                    if step == 0 { break; }
                    got += step;
                }
                Err(_) => return Err(crate::signal::SIGBUS),
            }
        }
        if got > 0 {
            if crate::syscall_fs::verify_fsverity_read(&f.fs, f.ino, foff, got).is_err() {
                return Err(crate::signal::SIGBUS);
            }
            fr_raw.write_bytes(0, &buf[..got]);
        }
        if got < PAGE as usize {
            fr_raw.zero_tail(got);
        }
        Ok(())
    }

    #[cfg_attr(not(verus_keep_ghost), inline(never))]
    fn fault_in_swap_cold(
        &mut self,
        page: u64,
        swap_pte: u64,
        eff_prot: u32,
        maxrss_kb_opt: Option<&AtomicU64Cell>,
    ) -> Result<(), u32> {
        let frame = Frame::new_zeroed().ok_or(SIG_OOM_RETRY)?;
        let last_ref = {
            let sr = SWAP_REFS.lock_irqsave();
            match sr.get(&swap_pte) { Some(&c) => c <= 1, None => true }
        };
        let mut buf = [0u8; PAGE as usize];
        let sw_t0 = crate::time::now_ns();
        crate::psi::memstall_enter();
        let read = crate::zram::swap_slot_io(swap_pte, Some(&mut buf), last_ref);
        crate::psi::memstall_leave();
        if !read {
            return Err(crate::signal::SIGBUS);
        }
        let _ = VM_EVENTS.refault_anon.fetch_add(1);
        let sw_dt = crate::time::now_ns().saturating_sub(sw_t0);
        let charge_pid = self.cg_owner_pid;
        if charge_pid != 0 && crate::cgroup::charge_anon(charge_pid, PAGE).is_err() {
            return Err(crate::signal::SIGKILL);
        }
        let _ = VM_EVENTS.pgmajfault.fetch_add(1);
        if let Some(p) = crate::sched::current_process_fast() {
            p.majflt.fetch_add(1);
            p.zram_refaults.fetch_add(1);
            p.zram_refault_ns.fetch_add(sw_dt);
            crate::cgroup::account_zram_refault(p.pid, sw_dt);
        }
        if !last_ref {
            swap_ref_dec_free(swap_pte);
        } else {
            SWAP_REFS.lock_irqsave().remove(&swap_pte);
        }
        frame.write_bytes(0, &buf);
        self.swap_pages.remove(&page);
        let ok = self.map_frame_ex(page, Shared::new(frame), eff_prot, (eff_prot & PROT_EXEC) != 0);
        if ok {
            if charge_pid != 0 {
                self.cg_charged_bytes = self.cg_charged_bytes.saturating_add(PAGE);
            }
            self.record_maxrss(maxrss_kb_opt);
            return Ok(());
        }
        if charge_pid != 0 {
            crate::cgroup::uncharge_anon(charge_pid, PAGE);
        }
        Err(SIG_OOM_RETRY)
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn fault_in_with(
        &mut self,
        addr: u64,
        write: bool,
        exec: bool,
        pre_frame: &mut Option<Shared<Frame>>,
        pre_zeroed: bool,
        cur_pid: u32,
        maxrss_kb_opt: Option<&AtomicU64Cell>,
        cold_io_out: &mut Option<ColdFileIoReq>,
        allow_cold_defer: bool,
    ) -> Result<(), u32> {
        let page = page_down(addr);
        if !self.guard_pages.is_empty() && self.guard_pages.contains_key(&page) { return Err(crate::signal::SIGSEGV); }
        if !self.poisoned_pages.is_empty() && self.poisoned_pages.contains(&page) {
            crate::numa_mm::memory_failure_record(page / PAGE, false, false);
            return Err(crate::signal::SIGBUS);
        }
        // A write to such a page is a copy-on-write fault, which maps it anew.
        if self.aged && !write && leaf_set_young(&self.pt, page).is_some() {
            return Ok(());
        }
        // Unified fast path for private COW and fresh anonymous write faults
        // (avoids `v.clone_meta()`, `current_process()`, parent Frame `Shared` clone/drop, and redundant PT walks).
        if write && !exec
            && !crate::numa_mm::PKEY_ACTIVE.load_relaxed()
            && self.swap_pages.is_empty()
            && (self.zero_pages.is_empty() || !self.zero_pages.contains_key(&page))
            && self.thp_blocks.is_empty()
            && self.thp_subpages.is_empty()
            && self.uffd_wp_pages.is_empty()
            && self.uffd_rwp_pages.is_empty()
        {
            let fast_vma: Option<(u32, bool)> = match self.find(addr) {
                Some(v) if v.special.is_none()
                    && !v.hugetlb
                    && !v.shared
                    && (v.prot & PROT_WRITE) != 0
                    && (v.prot & PROT_EXEC) == 0
                    && (v.file.is_none() || self.ro_runs.is_empty()) =>
                {
                    Some((v.prot, v.file.is_none() && v.end.saturating_sub(v.start) < HUGE_PAGE_SIZE))
                }
                _ => None,
            };
            if let Some((vp, anon_ok)) = fast_vma {
                let mut cow_res: Option<(usize, Shared<Frame>)> = None;
                let mut do_fresh_anon = false;
                match self.pages.get_with_rc(&page) {
                    Some((f_ref, sc)) => {
                        let stored_refs = if sc > 1 { sc } else { 1 };
                        let cow_shared = matches!(cow_write_decision(stored_refs), CowWriteAction::CopyToNewFrame)
                            || f_ref.is_file_backed();
                        if cow_shared {
                            let nf_sh = match pre_frame.take() {
                                Some(pf) => pf,
                                None => Shared::new(Frame::new_uninit().ok_or(SIG_OOM_RETRY)?),
                            };
                            nf_sh.copy_from(f_ref);
                            cow_res = Some((stored_refs, nf_sh));
                        }
                    }
                    None => {
                        if anon_ok && pre_frame.is_some() {
                            do_fresh_anon = true;
                        }
                    }
                }
                if let Some((stored_refs, nf_sh)) = cow_res {
                    if stored_refs >= 2 {
                        let _ = cow_fault_unshare_refcount_step(stored_refs);
                    }
                    let nf_pa = nf_sh.pa();
                    let attrs = user_attrs(vp);
                    let (zb, znp, zva) = crate::memory::zone_geom();
                    let cached_l3 = if znp > 0 {
                        let b2m = page & !(HUGE_PAGE_SIZE - 1);
                        if self.last_l3_2m == b2m && self.last_l3_pfn != 0 {
                            Some(self.last_l3_pfn)
                        } else {
                            let found = self.pt.find_l3_table_geom(zb, znp, zva, page);
                            if let Some(l) = found {
                                self.last_l3_2m = b2m;
                                self.last_l3_pfn = l;
                            }
                            found
                        }
                    } else {
                        None
                    };
                    let ok = if let Some(l3) = cached_l3 {
                        self.pt.write_l3_entry_geom(zb, znp, zva, l3, page, 0);
                        self.tlb_flush_page_fast(page);
                        self.pt.write_l3_leaf_geom(zb, znp, zva, l3, page, nf_pa, attrs);
                        crate::sysreg::barrier_dsb_ishst_isb();
                        true
                    } else {
                        crate::memory::with_zone!(|z| self.pt.unmap_page(z, page));
                        self.tlb_flush_page_fast(page);
                        let mapped = crate::memory::with_zone!(|z| self.pt.map(z, page, nf_pa, PAGE, attrs));
                        if mapped {
                            crate::sysreg::barrier_dsb_ishst_isb();
                        }
                        mapped
                    };
                    if ok {
                        let _old = self.pages_insert(page, nf_sh);
                        return Ok(());
                    }
                    return Err(SIG_OOM_RETRY);
                }
                if do_fresh_anon {
                    let charge_pid = if cur_pid != 0 {
                        cur_pid
                    } else {
                        match crate::process::current_process() {
                            Some(p) => p.pid,
                            None => 0u32,
                        }
                    };
                    if charge_pid != 0 {
                        if crate::cgroup::charge_anon(charge_pid, PAGE).is_err() {
                            return Err(crate::signal::SIGSEGV);
                        }
                        self.cg_owner_pid = charge_pid;
                        self.cg_charged_bytes = self.cg_charged_bytes.saturating_add(PAGE);
                    }
                    let Some(fr_sh) = pre_frame.take() else {
                        return Err(SIG_OOM_RETRY);
                    };
                    if !pre_zeroed {
                        fr_sh.zero_all();
                    }
                    let ok = self.map_fresh_anon_frame(page, fr_sh, vp);
                    if ok {
                        self.record_maxrss(maxrss_kb_opt);
                        return Ok(());
                    }
                    return Err(SIG_OOM_RETRY);
                }
            }
        }
        if !write && !exec
            && !crate::numa_mm::PKEY_ACTIVE.load_relaxed()
            && self.swap_pages.is_empty()
            && self.zero_pages.is_empty()
            && self.thp_blocks.is_empty()
            && self.thp_subpages.is_empty()
            && self.guard_pages.is_empty()
            && self.uffd_wp_pages.is_empty()
            && self.uffd_rwp_pages.is_empty()
            && self.uffd.is_none()
            && self.ro_runs.len() < 64usize
        {
            let mut pages_arc: [Option<Arc<Vec<u8>>>; 16] = [
                None, None, None, None, None, None, None, None,
                None, None, None, None, None, None, None, None,
            ];
            let ro_meta: Option<(usize, vfs::Ino, u64, u32, bool, bool, usize, usize, usize)> = match self.find(addr) {
                Some(v) if v.special.is_none()
                    && !v.hugetlb
                    && (v.prot & (PROT_WRITE | PROT_EXEC)) == 0
                    && (v.prot & PROT_READ) != 0 =>
                {
                    if let Some((ref f, off)) = v.file {
                        let shm_sid = SHM_FS_SB_ID.load_relaxed();
                        let fp = f.fs.sb_id();
                        let is_shm_f = shm_sid != 0 && shm_sid == fp;
                        let foff = off.saturating_add(page.saturating_sub(v.start));
                        let partial_tail = !v.shared && v.file_end < foff.saturating_add(PAGE);
                        if !partial_tail
                            && (v.file_end > foff || is_shm_f || v.shared)
                            && is_memfs_rorun_fs(f.fs.name())
                            && !crate::syscall_fs::FSVERITY_ACTIVE.load_relaxed()
                            && !wr_map_inode_maybe_active(fp, f.ino)
                            && !pc_inode_maybe_cached(fp, f.ino)
                        {
                            let mut max_end = page.saturating_add(16u64 * PAGE);
                            if v.end < max_end { max_end = v.end; }
                            if !v.shared && v.file_end < u64::MAX {
                                let rem_f = v.file_end.saturating_sub(foff);
                                let f_end_va = page.saturating_add(rem_f & !(PAGE - 1));
                                if f_end_va < max_end { max_end = f_end_va; }
                            }
                            let mut r_overlap = false;
                            if !self.ro_runs.is_empty() {
                                let mut ri: usize = 0;
                                while ri < self.ro_runs.len()
                                    invariant 0 <= ri <= self.ro_runs@.len(),
                                    decreases self.ro_runs@.len() - ri,
                                {
                                    if self.ro_runs[ri].end > page && self.ro_runs[ri].start < max_end {
                                        if self.ro_runs[ri].start <= page {
                                            r_overlap = true;
                                            break;
                                        } else {
                                            max_end = self.ro_runs[ri].start;
                                        }
                                    }
                                    ri += 1;
                                }
                            }
                            let mut p_overlap = false;
                            let mut want_pages: usize = 16usize;
                            if !r_overlap && !crate::syscall_fs::FSVERITY_ACTIVE.load_relaxed() {
                                #[cfg(not(verus_keep_ghost))]
                                {
                                    if !self.pages.is_empty() {
                                        if let Some(first_va) = self.pages.first_key_in_range(page, max_end) {
                                            if first_va == page {
                                                p_overlap = true;
                                            } else if first_va < max_end {
                                                max_end = first_va;
                                            }
                                        }
                                    }
                                    let span = (max_end.saturating_sub(page) >> 12u64) as usize;
                                    want_pages = span.clamp(1, 16);
                                }
                                #[cfg(verus_keep_ghost)]
                                {
                                    if self.pages.contains_key(&page) {
                                        p_overlap = true;
                                    } else {
                                        want_pages = 1usize;
                                        while want_pages < 16usize
                                            invariant 1 <= want_pages <= 16usize,
                                            decreases 16usize - want_pages,
                                        {
                                            let nva = page.saturating_add((want_pages as u64) * PAGE);
                                            if nva >= max_end || self.pages.contains_key(&nva) {
                                                break;
                                            }
                                            want_pages += 1;
                                        }
                                    }
                                }
                            }
                            if !r_overlap && !p_overlap {
                                if want_pages < 1usize { want_pages = 1usize; }
                                if want_pages > 16usize { want_pages = 16usize; }
                                match f.fs.read_pages_arc_fast(f.ino, (foff >> 12u64) as usize, &mut pages_arc[..want_pages]) {
                                    Ok(Some((filled_pgs, file_len, _attr))) => {
                                        Some((fp, f.ino, foff, v.prot, v.shared, v.file_end == u64::MAX, want_pages, filled_pgs, file_len))
                                    }
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((fp, ino, foff, v_prot, v_shared, need_size_check, want_pages, filled_pgs, file_len)) = ro_meta {
                if need_size_check {
                    let sz = file_len as u64;
                    let aligned = sz.saturating_add(PAGE - 1) & !(PAGE - 1);
                    if sz == 0 || foff >= aligned {
                        return Err(crate::signal::SIGBUS);
                    }
                }
                let max_by_len = if need_size_check {
                    let rem_b = (file_len as u64).saturating_sub(foff);
                    let p_rem = (rem_b.saturating_add(PAGE - 1) / PAGE) as usize;
                    if p_rem < 1 { 1 } else { p_rem }
                } else {
                    want_pages
                };
                let mut n_load = filled_pgs.min(want_pages).min(max_by_len).min(16usize);
                if n_load > 16usize { n_load = 16usize; }
                if n_load >= 1usize {
                    let mut pfns = [0usize; 16];
                    let mut all_ok = true;
                    let mut pi: usize = 0;
                    while pi < n_load
                        invariant 0 <= pi <= n_load <= 16usize,
                        decreases n_load - pi,
                    {
                        if let Some(ref p) = pages_arc[pi] {
                            if p.len() == (PAGE as usize) {
                                #[cfg(not(verus_keep_ghost))]
                                let pva = p.as_slice().as_ptr() as usize as u64;
                                #[cfg(verus_keep_ghost)]
                                let pva = crate::sched::slice_ptr_addr(p.as_slice());
                                if (pva & (PAGE - 1)) != 0 || pva < crate::memory::LINEAR {
                                    all_ok = false;
                                    break;
                                }
                                pfns[pi] = (v2p(pva) / PAGE) as usize;
                            } else {
                                all_ok = false;
                                break;
                            }
                        } else {
                            all_ok = false;
                            break;
                        }
                        pi += 1;
                    }
                    if all_ok {
                        let batch_prot = if v_shared { v_prot } else { cow_ro_prot(v_prot) };
                        let batch_attrs = user_attrs(batch_prot);
                        let mapped_n = pt_map_pfn_slice_fast(&mut self.pt, page, &pfns[..], n_load, batch_attrs, &mut self.last_l3_2m, &mut self.last_l3_pfn);
                        if mapped_n == 0 || mapped_n > n_load {
                            return Err(SIG_OOM_RETRY);
                        }
                        let mut di = mapped_n;
                        while di < n_load
                            invariant mapped_n <= di <= n_load <= 16usize,
                            decreases n_load - di,
                        {
                            let _ = vops::mem_replace(&mut pages_arc[di], None);
                            di += 1;
                        }
                        let run = RoRun::new(page, fp, ino, mapped_n, pfns, pages_arc);
                        self.ro_runs.push(run);
                        self.ro_run_pages = self.ro_run_pages.saturating_add(mapped_n);
                        crate::sysreg::barrier_dsb_ishst_isb();
                        return Ok(());
                    }
                }
            }
        }
        if !self.ro_runs.is_empty() {
            let mut ro_hit = false;
            let mut ri: usize = 0;
            while ri < self.ro_runs.len() {
                if self.ro_runs[ri].start <= page && page < self.ro_runs[ri].end {
                    ro_hit = true;
                    break;
                }
                ri += 1;
            }
            if ro_hit {
                let mut ro_in: Option<RoRun> = None;
                let mut ro_ex: Vec<RoRun> = Vec::new();
                self.unmap_ro_runs_in_range(page, page.saturating_add(PAGE), &mut ro_in, &mut ro_ex);
                vfs::vops::drop_val(ro_in);
                vfs::vops::drop_val(ro_ex);
            }
        }
        let v = match self.find(addr) {
            Some(v) => v.clone_meta(),
            None => {
                let st: Option<Vma> = match vops::btree_next_key_u64(&self.vmas, addr) {
                    Some(vk) => match self.vmas.get(&vk) {
                        Some(vv) if vv.grows_down => Some(vv.clone()),
                        _ => None,
                    },
                    None => None,
                };
                match st {
                    Some(mut s) => {
                        let rlim = match crate::process::current_process() {
                            Some(p) => {
                                let rv = p.rlimits.lock_irqsave()[3][0];
                                let cap = 128u64 << 20;
                                if rv < cap { rv } else { cap }
                            }
                            None => STACK_MAX,
                        };
                        let mut prev_end: u64 = 0;
                        {
                            let mut it = self.vmas.iter();
                            while let Some((&vk, vv)) = it.next() {
                                if vk < s.start {
                                    prev_end = vv.end;
                                } else {
                                    break;
                                }
                            }
                        }
                        if s.end.saturating_sub(page) <= rlim && page >= prev_end.saturating_add(STACK_GUARD_GAP_PAGES * PAGE) {
                            let adv = match self.vma_advice.remove(&s.start) { Some(a) => a, None => 0 };
                            self.vmas.remove(&s.start);
                            s.start = page;
                            if adv != 0 { self.vma_advice.insert(page, adv); }
                            self.vmas.insert(page, s.clone());
                            self.update_committed();
                            s
                        } else {
                            return Err(crate::signal::SIGSEGV);
                        }
                    }
                    None => return Err(crate::signal::SIGSEGV),
                }
            }
        };
        if write && (v.prot & PROT_WRITE) == 0 { return Err(crate::signal::SIGSEGV); }
        if exec && (v.prot & PROT_EXEC) == 0 { return Err(crate::signal::SIGSEGV); }
        if !write && !exec && (v.prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) == 0 { return Err(crate::signal::SIGSEGV); }
        if crate::numa_mm::PKEY_ACTIVE.load_relaxed() {
            let pid_chk = if cur_pid != 0 {
                cur_pid
            } else {
                match crate::process::current_process() {
                    Some(p) => p.pid,
                    None => 0u32,
                }
            };
            if let Some(sig) = crate::numa_mm::check_pkey_fault(pid_chk, addr, write, exec) {
                return Err(sig as u32);
            }
        }
        let eff_prot = self.eff_prot_for(page, v.prot);

        // 1. Swap-in from non-present swap PTE if previously paged out.
        if !self.swap_pages.is_empty() {
            if let Some(&swap_pte) = self.swap_pages.get(&page) {
                return self.fault_in_swap_cold(page, swap_pte, eff_prot, maxrss_kb_opt);
            }
        }

        // 2. Present 4 KiB frame: CoW break on write if shared/private-file,
        //    page_mkwrite dirty upgrade for MAP_SHARED file VMAs, else remap RO/RW.
        if let Some((f_ref, sc)) = self.pages.get_with_rc(&page) {
            let f = f_ref.clone();
            let stored_refs = if sc > 1 { sc } else { 1 };
            let cow_shared = matches!(cow_write_decision(stored_refs), CowWriteAction::CopyToNewFrame) || f.is_file_backed();
            if write && !v.shared && v.special.is_none() && cow_shared {
                if stored_refs >= 2 {
                    let _ = cow_fault_unshare_refcount_step(stored_refs);
                }
                let nf_sh = match pre_frame.take() {
                    Some(pf) => pf,
                    None => Shared::new(Frame::new_uninit().ok_or(SIG_OOM_RETRY)?),
                };
                nf_sh.copy_from(&f);
                let ok = self.map_frame_ex(page, nf_sh, eff_prot, (eff_prot & PROT_EXEC) != 0);
                return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
            }
            if v.shared && !v.hugetlb && v.special.is_none() {
                if let Some((ref f_ref, off)) = v.file {
                    if write && (eff_prot & PROT_WRITE) != 0 {
                        let foff = off.saturating_add(page.saturating_sub(v.start));
                        let fp = f_ref.fs.sb_id();
                        {
                            let mut pc_g = PAGE_CACHE.lock_irqsave();
                            let pc = &mut *pc_g;
                            if let Some(sp) = pc.spaces.get_mut(&(fp, f_ref.ino)) {
                                if let Some(ent) = sp.entries.get_mut(&foff) {
                                    ent.referenced = true;
                                    if !ent.dirty {
                                        ent.dirty = true;
                                        sp.dirty_count = sp.dirty_count.saturating_add(1);
                                        pc.dirty_pages = pc.dirty_pages.saturating_add(1);
                                        pc_sync_dirty_atomic(pc);
                                    }
                                }
                            }
                        }
                        if (eff_prot & PROT_EXEC) == 0 {
                            let updated = crate::memory::with_zone!(|z| self.pt.protect(z, page, PAGE, user_attrs(eff_prot)));
                            if updated {
                                self.tlb_flush_page_fast(page);
                                return Ok(());
                            }
                        }
                        let ok = self.map_frame_ex(page, f, eff_prot, (eff_prot & PROT_EXEC) != 0);
                        return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
                    }
                    let target_prot = if (eff_prot & PROT_WRITE) != 0 { cow_ro_prot(eff_prot) } else { eff_prot };
                    let ok = self.map_frame_ex(page, f, target_prot, false);
                    return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
                }
            }
            let target_prot = if !v.shared && cow_shared {
                cow_ro_prot(eff_prot)
            } else {
                eff_prot
            };
            let ok = self.map_frame_ex(page, f, target_prot, false);
            return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
        }

        // 3. Shared ZERO_PAGE: keep RO on read, allocate private frame on write.
        if !self.zero_pages.is_empty() && self.zero_pages.contains_key(&page) {
            if !write {
                let zpa = crate::sched::zero_page_pa();
                let ok = crate::memory::with_zone!(|z| {
                    self.pt.map(z, page, zpa, PAGE, user_attrs(cow_ro_prot(eff_prot)))
                });
                tlb_flush_page(page, self.pt.root_pa());
                return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
            }
            let nf_sh = match pre_frame.take() {
                Some(pf) => {
                    if !pre_zeroed { pf.zero_all(); }
                    pf
                }
                None => Shared::new(Frame::new_zeroed().ok_or(SIG_OOM_RETRY)?),
            };
            if self.map_frame_ex(page, nf_sh, eff_prot, (eff_prot & PROT_EXEC) != 0) {
                self.record_maxrss(maxrss_kb_opt);
                return Ok(());
            }
            return Err(SIG_OOM_RETRY);
        }

        // 4. Resident 2 MiB THP block or split subpage: break CoW on write if shared.
        let base_2m = page & !(HUGE_PAGE_SIZE - 1);
        if !self.thp_blocks.is_empty() {
            if let Some(blk) = self.thp_blocks.get(&base_2m).cloned() {
                if !write && !self.uffd_wp_pages.contains(&page) {
                    let target = if Shared::strong_count(&blk) > 2 { cow_ro_prot(v.prot) } else { v.prot };
                    let ok = crate::memory::with_zone!(|z| self.pt.map_huge_2m(z, base_2m, (blk.base_pfn as u64).saturating_mul(PAGE), user_attrs(target)));
                    tlb_flush_asid(self.pt.root_pa());
                    return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
                }
                if Shared::strong_count(&blk) > 2 {
                    if !self.thp_split_if_needed(page) {
                        return Err(SIG_OOM_RETRY);
                    }
                } else {
                    let ok = crate::memory::with_zone!(|z| self.pt.map_huge_2m(z, base_2m, (blk.base_pfn as u64).saturating_mul(PAGE), user_attrs(eff_prot)));
                    tlb_flush_asid(self.pt.root_pa());
                    return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
                }
            }
        }
        if !self.thp_subpages.is_empty() {
            if let Some((pfn, blk)) = self.thp_subpages.get(&page).cloned() {
                let sc_raw = Shared::strong_count(&blk);
                let sc = if sc_raw > 1 { sc_raw } else { 1 };
                let cow_shared = matches!(cow_write_decision(sc), CowWriteAction::CopyToNewFrame);
                if write && cow_shared {
                    let nf = Frame::new_uninit().ok_or(SIG_OOM_RETRY)?;
                    nf.copy_from_pfn(pfn);
                    let ok = self.map_frame_ex(page, Shared::new(nf), eff_prot, (eff_prot & PROT_EXEC) != 0);
                    return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
                }
                let target = if cow_shared { cow_ro_prot(eff_prot) } else { eff_prot };
                let ok = crate::memory::with_zone!(|z| self.pt.map(z, page, (pfn as u64).saturating_mul(PAGE), PAGE, user_attrs(target)));
                tlb_flush_page(page, self.pt.root_pa());
                return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
            }
        }

        // 5. Special mappings (vDSO, vvar, DMA).
        if let Some((_, pages, pgoff)) = &v.special {
            let Some(fr) = pages.get(pgoff.saturating_add((page.saturating_sub(v.start) / PAGE) as usize)).cloned() else { return Err(crate::signal::SIGSEGV) };
            let ok = self.map_frame_ex(page, fr, eff_prot, (eff_prot & PROT_EXEC) != 0);
            return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
        }

        // 6. Hugetlb backing (inlined backing frame lookup).
        if v.hugetlb {
            if let Some((f, off)) = &v.file {
                let foff = off.saturating_add(page.saturating_sub(v.start));
                let sz = match f.fs.getattr(f.ino) { Ok(a) => a.size, Err(_) => 0 };
                if foff >= sz { return Err(crate::signal::SIGBUS); }
                let fs_key = f.fs.sb_id();
                let hp_idx = foff / HUGE_PAGE_SIZE;
                let sub_idx = ((foff % HUGE_PAGE_SIZE) / PAGE) as u32;
                let existing = match HUGE_INODES.lock_irqsave().get(&(fs_key, f.ino)) {
                    Some(e) => e.allocated.get(&hp_idx).cloned(),
                    None => None,
                };
                let pg_lock = if let Some(pg) = existing {
                    Some(pg)
                } else if !v.shared {
                    None
                } else {
                    let mut map = HUGE_INODES.lock_irqsave();
                    if !map.contains_key(&(fs_key, f.ino)) {
                        map.insert((fs_key, f.ino), HugeInode::new());
                    }
                    if let Some(entry) = map.get_mut(&(fs_key, f.ino)) {
                        if let Some(pg) = entry.allocated.get(&hp_idx).cloned() {
                            Some(pg)
                        } else {
                            let mut pool = HUGE_POOL.lock_irqsave_inv();
                            let ok = if entry.reserved.contains_key(&hp_idx) {
                                let ok = pool.borrow_mut().alloc_from_reserve().is_ok();
                                if ok { entry.reserved.remove(&hp_idx); }
                                ok
                            } else {
                                pool.borrow_mut().alloc_no_reserve().is_ok()
                            };
                            pool.unlock();
                            if !ok { return Err(crate::signal::SIGBUS); }
                            let pg = Arc::new(SpinLock::new(&HUGE_SUB_CLASS, HugeBackingPage { subpages: BTreeMap::new() }));
                            entry.allocated.insert(hp_idx, pg.clone());
                            Some(pg)
                        }
                    } else {
                        None
                    }
                };
                if v.shared {
                    let Some(lock) = pg_lock else { return Err(crate::signal::SIGBUS); };
                    let hit = lock.lock_irqsave().subpages.get(&sub_idx).cloned();
                    let fr = if let Some(fr) = hit { fr } else {
                        let fresh = Shared::new(Frame::new_zeroed().ok_or(crate::signal::SIGBUS)?);
                        let mut lg = lock.lock_irqsave();
                        if let Some(ex) = lg.subpages.get(&sub_idx).cloned() {
                            ex
                        } else {
                            lg.subpages.insert(sub_idx, fresh.clone());
                            fresh
                        }
                    };
                    let ok = self.map_frame_ex(page, fr, eff_prot, (eff_prot & PROT_EXEC) != 0);
                    return if ok { Ok(()) } else { Err(crate::signal::SIGSEGV) };
                }
                if !self.alloc_priv_hugetlb_if_needed(page) { return Err(crate::signal::SIGBUS); }
                let src = match pg_lock {
                    Some(l) => l.lock_irqsave().subpages.get(&sub_idx).cloned(),
                    None => None,
                };
                let frame = if let Some(s) = src {
                    let f = Frame::new_uninit().ok_or(crate::signal::SIGBUS)?;
                    f.copy_from(&s);
                    f
                } else {
                    Frame::new_zeroed().ok_or(crate::signal::SIGBUS)?
                };
                let charge_pid = if cur_pid != 0 {
                    cur_pid
                } else {
                    match crate::process::current_process() {
                        Some(p) => p.pid,
                        None => 0u32,
                    }
                };
                if charge_pid != 0 {
                    if crate::cgroup::charge_anon(charge_pid, PAGE).is_err() { return Err(crate::signal::SIGSEGV); }
                    self.cg_owner_pid = charge_pid;
                    self.cg_charged_bytes = self.cg_charged_bytes.saturating_add(PAGE);
                }
                let ok = self.map_frame_ex(page, Shared::new(frame), eff_prot, (eff_prot & PROT_EXEC) != 0);
                if ok {
                    self.record_maxrss(maxrss_kb_opt);
                    return Ok(());
                }
                return Err(crate::signal::SIGSEGV);
            }
            if !self.alloc_priv_hugetlb_if_needed(page) { return Err(crate::signal::SIGBUS); }
            let frame = Frame::new_zeroed().ok_or(crate::signal::SIGBUS)?;
            let charge_pid = if cur_pid != 0 {
                cur_pid
            } else {
                match crate::process::current_process() {
                    Some(p) => p.pid,
                    None => 0u32,
                }
            };
            if charge_pid != 0 {
                if crate::cgroup::charge_anon(charge_pid, PAGE).is_err() { return Err(crate::signal::SIGSEGV); }
                self.cg_owner_pid = charge_pid;
                self.cg_charged_bytes = self.cg_charged_bytes.saturating_add(PAGE);
            }
            let ok = self.map_frame_ex(page, Shared::new(frame), eff_prot, (eff_prot & PROT_EXEC) != 0);
            if ok {
                self.record_maxrss(maxrss_kb_opt);
                return Ok(());
            }
            return Err(crate::signal::SIGSEGV);
        }

        // 7. File-backed VMAs: check bounds, share through unified AddressSpace page cache + fault-around.
        if let Some((f, off)) = &v.file {
            let vma_uffd_active = match &self.uffd {
                Some(w) => match w.upgrade() {
                    Some(u) => u.overlaps_range(v.start, v.end),
                    None => false,
                },
                None => false,
            };
            let shm_sid = SHM_FS_SB_ID.load_relaxed();
            let is_shm_f = shm_sid != 0 && shm_sid == f.fs.sb_id();
            let foff = off.saturating_add(page.saturating_sub(v.start));
            let fp = f.fs.sb_id();
            let partial_tail = !v.shared && v.file_end < foff.saturating_add(PAGE);
            let need_private_copy = !v.shared && (write || partial_tail);
            let mark_dirty = v.shared && write && (eff_prot & PROT_WRITE) != 0;
            // shmem_fault(): past the object's size is SIGBUS for shm-backed
            // mappings too (a shared anonymous mapping grown by mremap).
            let need_size_check = v.file_end == u64::MAX;
            let mut size_checked = !need_size_check;
            let warm_win_end = page.saturating_add(16u64 * PAGE);
            let aux_empty_warm = (self.guard_pages.is_empty()
                || !vops::btree_has_key_in_range_u64(&self.guard_pages, page, warm_win_end))
                && (self.zero_pages.is_empty()
                    || !vops::btree_has_key_in_range_u64(&self.zero_pages, page, warm_win_end))
                && (self.thp_subpages.is_empty()
                    || !vops::btree_has_key_in_range_u64(&self.thp_subpages, page, warm_win_end))
                && (self.swap_pages.is_empty()
                    || !vops::btree_has_key_in_range_u64(&self.swap_pages, page, warm_win_end))
                && (self.uffd_wp_map.is_empty()
                    || !vops::btree_has_key_in_range_u64(&self.uffd_wp_map, page, warm_win_end))
                && (self.uffd_rwp_map.is_empty()
                    || !vops::btree_has_key_in_range_u64(&self.uffd_rwp_map, page, warm_win_end))
                && (self.poisoned_map.is_empty()
                    || !vops::btree_has_key_in_range_u64(&self.poisoned_map, page, warm_win_end))
                && !self.has_ro_run_in_range(page, warm_win_end)
                && !self.has_thp_in_range(page, warm_win_end);
            // Zero-Frame / Zero-PageCache RoRun fast path for clean tmpfs/ramfs PROT_READ faults.
            if !vma_uffd_active
                && !write && !need_private_copy && !mark_dirty
                && (eff_prot & (PROT_WRITE | PROT_EXEC)) == 0
                && aux_empty_warm
                && self.ro_runs.len() < 64usize
                && is_memfs_rorun_fs(f.fs.name())
                && !wr_map_inode_maybe_active(fp, f.ino)
                && !pc_inode_maybe_cached(fp, f.ino)
                && !self.pages.contains_key(&page)
                && !self.has_thp_in_range(page, page.saturating_add(16u64 * PAGE))
                && (v.file_end > foff || is_shm_f || v.shared)
            {
                let mut max_end = page.saturating_add(16u64 * PAGE);
                if v.end < max_end { max_end = v.end; }
                if !v.shared && v.file_end < u64::MAX {
                    let rem_f = v.file_end.saturating_sub(foff);
                    let f_end_va = page.saturating_add(rem_f & !(PAGE - 1));
                    if f_end_va < max_end { max_end = f_end_va; }
                }
                let mut r_overlap = false;
                let mut ri: usize = 0;
                while ri < self.ro_runs.len() {
                    if self.ro_runs[ri].end > page && self.ro_runs[ri].start < max_end {
                        if self.ro_runs[ri].start <= page {
                            r_overlap = true;
                            break;
                        } else {
                            max_end = self.ro_runs[ri].start;
                        }
                    }
                    ri += 1;
                }
                if !r_overlap && !crate::syscall_fs::FSVERITY_ACTIVE.load_relaxed() {
                    #[cfg(not(verus_keep_ghost))]
                    let mut want_pages: usize = {
                        let probe_lo = page.saturating_add(PAGE);
                        if probe_lo < max_end {
                            if let Some(next_va) = self.pages.first_key_in_range(probe_lo, max_end) {
                                if next_va < max_end {
                                    max_end = next_va;
                                }
                            }
                        }
                        let span = (max_end.saturating_sub(page) >> 12u64) as usize;
                        span.clamp(1, 16)
                    };
                    #[cfg(verus_keep_ghost)]
                    let mut want_pages: usize = 1;
                    #[cfg(verus_keep_ghost)]
                    {
                        while want_pages < 16usize
                            invariant 1 <= want_pages <= 16usize,
                            decreases 16usize - want_pages,
                        {
                            let nva = page.saturating_add((want_pages as u64) * PAGE);
                            if nva >= max_end || self.pages.contains_key(&nva) {
                                break;
                            }
                            want_pages += 1;
                        }
                    }
                    if want_pages < 1usize { want_pages = 1usize; }
                    if want_pages > 16usize { want_pages = 16usize; }
                    let mut pages_arc: [Option<Arc<Vec<u8>>>; 16] = [
                        None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None,
                    ];
                    let rr = f.fs.read_pages_arc_fast(f.ino, (foff >> 12u64) as usize, &mut pages_arc[..want_pages]);
                    if let Ok(Some((filled_pgs, file_len, _attr))) = rr {
                        if need_size_check {
                            let sz = file_len as u64;
                            let aligned = sz.saturating_add(PAGE - 1) & !(PAGE - 1);
                            if sz == 0 || foff >= aligned {
                                return Err(crate::signal::SIGBUS);
                            }
                        }
                        let max_by_len = if need_size_check {
                            let rem_b = (file_len as u64).saturating_sub(foff);
                            let p_rem = (rem_b.saturating_add(PAGE - 1) / PAGE) as usize;
                            if p_rem < 1 { 1 } else { p_rem }
                        } else {
                            want_pages
                        };
                        let mut n_load = filled_pgs.min(want_pages).min(max_by_len).min(16usize);
                        if n_load > 16usize { n_load = 16usize; }
                        if n_load >= 1usize {
                            let mut pfns = [0usize; 16];
                            let mut all_ok = true;
                            let mut pi: usize = 0;
                            while pi < n_load
                                invariant
                                    0 <= pi <= n_load <= 16usize,
                                decreases n_load - pi,
                            {
                                if let Some(ref p) = pages_arc[pi] {
                                    if p.len() == (PAGE as usize) {
                                        #[cfg(not(verus_keep_ghost))]
                                        let pva = p.as_slice().as_ptr() as usize as u64;
                                        #[cfg(verus_keep_ghost)]
                                        let pva = crate::sched::slice_ptr_addr(p.as_slice());
                                        if (pva & (PAGE - 1)) != 0 || pva < crate::memory::LINEAR {
                                            all_ok = false;
                                            break;
                                        }
                                        let pfn_v = (v2p(pva) / PAGE) as usize;
                                        pfns[pi] = pfn_v;
                                    } else {
                                        all_ok = false;
                                        break;
                                    }
                                } else {
                                    all_ok = false;
                                    break;
                                }
                                pi += 1;
                            }
                            if all_ok {
                                let batch_prot = if v.shared { eff_prot } else { cow_ro_prot(eff_prot) };
                                let batch_attrs = user_attrs(batch_prot);
                                let mapped_n = pt_map_pfn_slice_fast(&mut self.pt, page, &pfns[..], n_load, batch_attrs, &mut self.last_l3_2m, &mut self.last_l3_pfn);
                                if mapped_n == 0 || mapped_n > n_load {
                                    return Err(SIG_OOM_RETRY);
                                }
                                let mut di = mapped_n;
                                while di < n_load
                                    invariant
                                        mapped_n <= di <= n_load <= 16usize,
                                    decreases n_load - di,
                                {
                                    let _ = vops::mem_replace(&mut pages_arc[di], None);
                                    di += 1;
                                }
                                let run = RoRun::new(page, fp, f.ino, mapped_n, pfns, pages_arc);
                                self.ro_runs.push(run);
                                self.ro_run_pages = self.ro_run_pages.saturating_add(mapped_n);
                                crate::sysreg::barrier_dsb_ishst_isb();
                                return Ok(());
                            }
                        }
                    }
                }
            }
            let cached_fr = if v.file_end > foff || is_shm_f || v.shared {
                let mut warm_frames: [Option<Shared<Frame>>; 16] = [
                    None, None, None, None, None, None, None, None,
                    None, None, None, None, None, None, None, None,
                ];
                let mut warm_cnt: usize = 0;
                let mut cached_sz: Option<u64> = None;
                let mut warm_max: usize = 1;
                if !vma_uffd_active && !need_private_copy && !mark_dirty && PAGE_CACHE_TOTAL_SPACES.load_relaxed() != 0 && pc_inode_maybe_cached(fp, f.ino) {
                    #[cfg(not(verus_keep_ghost))]
                    if aux_empty_warm {
                        let mut max_end = page.saturating_add(16u64 * PAGE).min(v.end);
                        if !v.shared && v.file_end < u64::MAX {
                            let f_end_va = page.saturating_add(v.file_end.saturating_sub(foff) & !(PAGE - 1));
                            if f_end_va < max_end { max_end = f_end_va; }
                        }
                        let probe_lo = page.saturating_add(PAGE);
                        if probe_lo < max_end {
                            if let Some(next_va) = self.pages.first_key_in_range(probe_lo, max_end) {
                                if next_va < max_end { max_end = next_va; }
                            }
                        }
                        warm_max = ((max_end.saturating_sub(page)) >> 12u64) as usize;
                        if warm_max < 1 { warm_max = 1; }
                        if warm_max > 16 { warm_max = 16; }
                    }
                }
                if PAGE_CACHE_TOTAL_SPACES.load_relaxed() != 0 && pc_inode_maybe_cached(fp, f.ino) {
                    let mut pc_g = PAGE_CACHE.lock_irqsave();
                    let pc = &mut *pc_g;
                    if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                        if let Some(ent) = sp.entries.get_mut(&foff) {
                            ent.referenced = true;
                            if mark_dirty {
                                ent.frame.4.store_relaxed(false);
                                if !ent.dirty {
                                    ent.dirty = true;
                                    sp.dirty_count = sp.dirty_count.saturating_add(1);
                                    pc.dirty_pages = pc.dirty_pages.saturating_add(1);
                                    PAGE_CACHE_DIRTY_PAGES.store_relaxed(pc.dirty_pages);
                                }
                            }
                            cached_sz = sp.cached_size;
                            warm_frames[0] = Some(ent.frame.clone());
                            warm_cnt = 1;
                            // Single-lock warm fault-around: collect up to 15 contiguous cached frames
                            // directly into stack array (zero heap Vec, zero self.pages BTree probing under PC lock).
                            if !vma_uffd_active && !need_private_copy && !mark_dirty {
                                #[cfg(not(verus_keep_ghost))]
                                if aux_empty_warm {
                                    if (foff & (PAGE - 1)) == 0 {
                                        let base_pg = (foff >> 12u64) as usize;
                                        if base_pg < PC_FAST_SLOTS && base_pg.saturating_add(warm_max) <= sp.entries.fast.len() {
                                            let mut ahead: usize = 1;
                                            while ahead < warm_max {
                                                if let Some(ref e) = sp.entries.fast[base_pg + ahead] {
                                                    warm_frames[warm_cnt] = Some(e.frame.clone());
                                                    warm_cnt += 1;
                                                    ahead += 1;
                                                } else {
                                                    break;
                                                }
                                            }
                                        } else {
                                            let mut ahead: usize = 1;
                                            while ahead < warm_max {
                                                let nfoff = foff.saturating_add((ahead as u64) * PAGE);
                                                if let Some(e) = sp.entries.get(&nfoff) {
                                                    warm_frames[warm_cnt] = Some(e.frame.clone());
                                                    warm_cnt += 1;
                                                    ahead += 1;
                                                } else {
                                                    break;
                                                }
                                            }
                                        }
                                    } else {
                                        let mut ahead: usize = 1;
                                        while ahead < warm_max {
                                            let nfoff = foff.saturating_add((ahead as u64) * PAGE);
                                            if let Some(e) = sp.entries.get(&nfoff) {
                                                warm_frames[warm_cnt] = Some(e.frame.clone());
                                                warm_cnt += 1;
                                                ahead += 1;
                                            } else {
                                                break;
                                            }
                                        }
                                    }
                                }
                                #[cfg(verus_keep_ghost)]
                                let _ = warm_max;
                                #[cfg(not(verus_keep_ghost))]
                                let start_slow = !aux_empty_warm;
                                #[cfg(verus_keep_ghost)]
                                let start_slow = true;
                                if start_slow {
                                    let mut ahead: u64 = 1;
                                    while ahead <= 15u64
                                        invariant
                                            1 <= ahead <= 16u64,
                                            warm_cnt == ahead as usize,
                                        decreases 16u64 - ahead,
                                    {
                                        let nva = page.saturating_add(ahead * PAGE);
                                        let nfoff = foff.saturating_add(ahead * PAGE);
                                        if nva >= v.end
                                            || (!v.shared && nfoff.saturating_add(PAGE) > v.file_end)
                                            || self.pages.contains_key(&nva)
                                            || (!aux_empty_warm && (
                                                (!self.zero_pages.is_empty() && self.zero_pages.contains_key(&nva))
                                                || (!self.thp_subpages.is_empty() && self.thp_subpages.contains_key(&nva))
                                                || (!self.swap_pages.is_empty() && self.swap_pages.contains_key(&nva))
                                                || (!self.guard_pages.is_empty() && self.guard_pages.contains_key(&nva))
                                                || (!self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&nva))
                                                || (!self.uffd_rwp_pages.is_empty() && self.uffd_rwp_pages.contains(&nva))
                                                || (!self.poisoned_pages.is_empty() && self.poisoned_pages.contains(&nva))
                                                || self.has_ro_run_in_range(nva, nva.saturating_add(PAGE))
                                                || self.has_thp_in_range(nva, nva.saturating_add(PAGE))
                                            ))
                                        {
                                            break;
                                        }
                                        if let Some(e) = sp.entries.get(&nfoff) {
                                            warm_frames[warm_cnt] = Some(e.frame.clone());
                                            warm_cnt += 1;
                                            ahead += 1;
                                        } else {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if warm_cnt > 0 {
                    if !size_checked {
                        let had_cached_sz = cached_sz.is_some();
                        let mut sz = match cached_sz {
                            Some(s) => s,
                            None => {
                                let s = match f.fs.getattr(f.ino) { Ok(a) => a.size, Err(_) => 0 };
                                if s > 0 {
                                    if let Some(sp) = PAGE_CACHE.lock_irqsave().spaces.get_mut(&(fp, f.ino)) {
                                        sp.cached_size = Some(s);
                                    }
                                }
                                s
                            }
                        };
                        let mut aligned = sz.saturating_add(PAGE - 1) & !(PAGE - 1);
                        if had_cached_sz && (sz == 0 || foff >= aligned) {
                            sz = match f.fs.getattr(f.ino) { Ok(a) => a.size, Err(_) => 0 };
                            if sz > 0 {
                                if let Some(sp) = PAGE_CACHE.lock_irqsave().spaces.get_mut(&(fp, f.ino)) {
                                    sp.cached_size = Some(sz);
                                }
                            }
                            aligned = sz.saturating_add(PAGE - 1) & !(PAGE - 1);
                        }
                        if sz == 0 || foff >= aligned {
                            return Err(crate::signal::SIGBUS);
                        }
                        let rem_b = sz.saturating_sub(foff);
                        let p_rem = (rem_b.saturating_add(PAGE - 1) / PAGE) as usize;
                        let max_by_len = if p_rem < 1 { 1 } else { p_rem };
                        if warm_cnt > max_by_len {
                            warm_cnt = max_by_len;
                        }
                    }
                    // Fast batched mapping for warm read/exec hits (shared or private).
                    if !need_private_copy && !mark_dirty && !crate::syscall_fs::FSVERITY_ACTIVE.load_relaxed() {
                        let batch_end = page.saturating_add((warm_cnt as u64).saturating_mul(PAGE));
                        if aux_empty_warm && !self.has_thp_in_range(page, batch_end) {
                            let batch_prot = if v.shared && (eff_prot & PROT_WRITE) == 0 {
                                eff_prot
                            } else {
                                cow_ro_prot(eff_prot)
                            };
                            let batch_exec = (eff_prot & PROT_EXEC) != 0;
                            if batch_exec {
                                let mut ai: usize = 0;
                                while ai < warm_cnt
                                    invariant 0 <= ai <= warm_cnt <= 16usize,
                                    decreases warm_cnt - ai,
                                {
                                    if let Some(ref fr_a) = warm_frames[ai] {
                                        fr_a.sync_icache_if_needed();
                                    }
                                    ai += 1;
                                }
                            }
                            let batch_attrs = user_attrs(batch_prot);
                            let mapped_n = pt_map_adj_opt_slice_fast(&mut self.pt, page, &warm_frames[..], warm_cnt, batch_attrs, &mut self.last_l3_2m, &mut self.last_l3_pfn);
                            if mapped_n == 0 {
                                return Err(SIG_OOM_RETRY);
                            }
                            let mut ins_file: usize = 0;
                            let mut mi: usize = 0;
                            while mi < mapped_n
                                invariant 0 <= mi <= mapped_n <= warm_cnt <= 16usize,
                                decreases mapped_n - mi,
                            {
                                if let Some(afr) = vops::mem_replace(&mut warm_frames[mi], None) {
                                    let nva = page.saturating_add((mi as u64) * PAGE);
                                    if afr.3 || afr.1.is_some() {
                                        ins_file = ins_file.saturating_add(1);
                                    }
                                    let old_opt = self.pages.insert(nva, afr);
                                    if let Some(o) = old_opt {
                                        if o.3 || o.1.is_some() {
                                            ins_file = ins_file.saturating_sub(1);
                                        }
                                    }
                                }
                                mi += 1;
                            }
                            self.file_mapped_pages = self.file_mapped_pages.saturating_add(ins_file);
                            crate::sysreg::barrier_dsb_ishst_isb();
                            return Ok(());
                        }
                        let map_prot = if v.shared && (eff_prot & PROT_WRITE) == 0 {
                            eff_prot
                        } else {
                            cow_ro_prot(eff_prot)
                        };
                        let map_exec = (eff_prot & PROT_EXEC) != 0;
                        let fr0 = match vops::mem_replace(&mut warm_frames[0], None) {
                            Some(f0) => f0,
                            None => return Err(SIG_OOM_RETRY),
                        };
                        if !self.map_frame_ex(page, fr0, map_prot, map_exec) {
                            return Err(SIG_OOM_RETRY);
                        }
                        let mut wi: usize = 1;
                        while wi < warm_cnt
                            invariant 1 <= wi <= warm_cnt <= 16usize,
                            decreases warm_cnt - wi,
                        {
                            if let Some(afr) = vops::mem_replace(&mut warm_frames[wi], None) {
                                let nva = page.saturating_add((wi as u64) * PAGE);
                                let _ = self.map_frame_ex(nva, afr, map_prot, map_exec);
                            }
                            wi += 1;
                        }
                        return Ok(());
                    }
                    vops::mem_replace(&mut warm_frames[0], None)
                } else {
                    // Cold fault: for memfs/tmpfs/shmem read/shared-read faults, batch up to 16 pages
                    // in one Fs lock + one PAGE_CACHE lock and map all pages in a single pt_map_adj_batch
                    // (zero redundant getattr, zero redundant PAGE_CACHE/FILE_CACHE_RESIDENT locks).
                    let mut batch_res: Option<Shared<Frame>> = None;
                    if !need_private_copy && !mark_dirty && !crate::syscall_fs::FSVERITY_ACTIVE.load_relaxed() {
                        let mut want_pages: usize = 1;
                        let aux_empty = self.zero_pages.is_empty()
                            && self.thp_subpages.is_empty()
                            && self.swap_pages.is_empty()
                            && self.guard_pages.is_empty()
                            && self.uffd_wp_pages.is_empty();
                        #[cfg(not(verus_keep_ghost))]
                        if !vma_uffd_active && aux_empty {
                            let mut max_end = page.saturating_add(16u64 * PAGE).min(v.end);
                            if !v.shared && v.file_end < u64::MAX {
                                let rem_f = v.file_end.saturating_sub(foff);
                                let f_end_va = page.saturating_add(rem_f & !(PAGE - 1));
                                if f_end_va < max_end {
                                    max_end = f_end_va;
                                }
                            }
                            let probe_lo = page.saturating_add(PAGE);
                            if probe_lo < max_end {
                                if let Some(next_va) = self.pages.first_key_in_range(probe_lo, max_end) {
                                    if next_va < max_end {
                                        max_end = next_va;
                                    }
                                }
                            }
                            let span = (max_end.saturating_sub(page) / PAGE) as usize;
                            want_pages = span.clamp(1, 16);
                        } else if !vma_uffd_active {
                            while want_pages < 16 {
                                let nva = page.saturating_add((want_pages as u64) * PAGE);
                                let nfoff = foff.saturating_add((want_pages as u64) * PAGE);
                                if nva >= v.end
                                    || (!v.shared && nfoff.saturating_add(PAGE) > v.file_end)
                                    || self.pages.contains_key(&nva)
                                    || (!self.zero_pages.is_empty() && self.zero_pages.contains_key(&nva))
                                    || (!self.thp_subpages.is_empty() && self.thp_subpages.contains_key(&nva))
                                    || (!self.swap_pages.is_empty() && self.swap_pages.contains_key(&nva))
                                    || (!self.guard_pages.is_empty() && self.guard_pages.contains_key(&nva))
                                    || (!self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&nva))
                                {
                                    break;
                                }
                                want_pages += 1;
                            }
                        }
                        #[cfg(verus_keep_ghost)]
                        {
                            let _ = aux_empty;
                            while !vma_uffd_active && want_pages < 16
                                invariant 1 <= want_pages <= 16usize,
                                decreases 16usize - want_pages,
                            {
                                let nva = page.saturating_add((want_pages as u64) * PAGE);
                                let nfoff = foff.saturating_add((want_pages as u64) * PAGE);
                                if nva >= v.end
                                    || (!v.shared && nfoff.saturating_add(PAGE) > v.file_end)
                                    || self.pages.contains_key(&nva)
                                    || (!self.zero_pages.is_empty() && self.zero_pages.contains_key(&nva))
                                    || (!self.thp_subpages.is_empty() && self.thp_subpages.contains_key(&nva))
                                    || (!self.swap_pages.is_empty() && self.swap_pages.contains_key(&nva))
                                    || (!self.guard_pages.is_empty() && self.guard_pages.contains_key(&nva))
                                    || (!self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&nva))
                                {
                                    break;
                                }
                                want_pages += 1;
                            }
                        }
                        let mut pages_arc: [Option<Arc<Vec<u8>>>; 16] = [
                            None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None,
                        ];
                        if let Ok(Some((filled_pgs, file_len, _atime_sec))) = f.fs.read_pages_arc_fast(f.ino, (foff >> 12u64) as usize, &mut pages_arc[..want_pages]) {
                            if !size_checked {
                                let sz = file_len as u64;
                                let aligned = sz.saturating_add(PAGE - 1) & !(PAGE - 1);
                                if sz == 0 || foff >= aligned {
                                    return Err(crate::signal::SIGBUS);
                                }
                                size_checked = true;
                            }
                            let max_by_len = if need_size_check {
                                let rem_b = (file_len as u64).saturating_sub(foff);
                                let p_rem = (rem_b.saturating_add(PAGE - 1) / PAGE) as usize;
                                if p_rem < 1 { 1 } else { p_rem }
                            } else {
                                want_pages
                            };
                            let n_load = filled_pgs.min(want_pages).min(max_by_len).min(16usize);
                            if n_load >= 1 {
                                let allow_zero_copy = is_memfs_rorun_fs(f.fs.name()) && (!v.shared || (eff_prot & PROT_WRITE) == 0);
                                let mut prepared: [Option<Shared<Frame>>; 16] = [
                                    None, None, None, None, None, None, None, None,
                                    None, None, None, None, None, None, None, None,
                                ];
                                let mut prep_cnt: usize = 0;
                                let mut pi: usize = 0;
                                while pi < n_load
                                    invariant
                                        0 <= pi <= n_load <= 16usize,
                                        prep_cnt == pi,
                                    decreases n_load - pi,
                                {
                                    let p_opt = vops::mem_replace(&mut pages_arc[pi], None);
                                    let fr_raw = match p_opt {
                                        Some(p) => {
                                            let zc = if allow_zero_copy {
                                                Frame::try_from_ram_page(p)
                                            } else {
                                                Err(p)
                                            };
                                            match zc {
                                                Ok(zf) => zf,
                                                Err(p) => {
                                                    let Some(f_new) = Frame::new_uninit_file() else {
                                                        if pi == 0 { return Err(SIG_OOM_RETRY); }
                                                        break;
                                                    };
                                                    let take = p.len().min(PAGE as usize);
                                                    if take > 0 {
                                                        f_new.write_bytes(0, &p.as_slice()[..take]);
                                                    }
                                                    if take < PAGE as usize {
                                                        f_new.zero_tail(take);
                                                    }
                                                    f_new
                                                }
                                            }
                                        }
                                        None => {
                                            let Some(f_new) = Frame::new_uninit_file() else {
                                                if pi == 0 { return Err(SIG_OOM_RETRY); }
                                                break;
                                            };
                                            f_new.zero_all();
                                            f_new
                                        }
                                    };
                                    prepared[prep_cnt] = Some(Shared::new(fr_raw));
                                    prep_cnt += 1;
                                    pi += 1;
                                }
                                let mut evicted_frames: Vec<Shared<Frame>> = Vec::new();
                                let mut evicted_keys: Vec<(usize, Ino, u64)> = Vec::new();
                                let mut lru_offs = [0u64; 16];
                                let mut lru_cnt: usize = 0;
                                let mut lru_contig = false;
                                {
                                    let mut pc_g = PAGE_CACHE.lock_irqsave();
                                    let pc = &mut *pc_g;
                                    let mut added: usize = 0;
                                    let end_pg_idx = ((foff >> 12u64) as usize).saturating_add(prep_cnt);
                                    #[cfg(not(verus_keep_ghost))]
                                    {
                                        if !pc.spaces.contains_key(&(fp, f.ino)) {
                                            let tag = pc_fs_tag(f.fs.name());
                                            pc_inode_bloom_inc(pc, fp, f.ino);
                                            PAGE_CACHE_TOTAL_SPACES.store_relaxed(PAGE_CACHE_TOTAL_SPACES.load_relaxed().saturating_add(1));
                                            if tag == 1u8 {
                                                PAGE_CACHE_MEMFS_SPACES.store_relaxed(PAGE_CACHE_MEMFS_SPACES.load_relaxed().saturating_add(1));
                                            } else if tag == 2u8 {
                                                PAGE_CACHE_EXT4_SPACES.store_relaxed(PAGE_CACHE_EXT4_SPACES.load_relaxed().saturating_add(1));
                                            }
                                            let mut entries = PageCacheEntries::new();
                                            entries.reserve_fast(end_pg_idx);
                                            pc.spaces.insert((fp, f.ino), AddressSpace {
                                                fs: f.fs.downgrade(),
                                                ino: f.ino,
                                                fs_tag: tag,
                                                entries,
                                                dirty_count: 0,
                                                cached_size: Some(file_len as u64),
                                            });
                                        }
                                        if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                                        if sp.cached_size.is_none() {
                                            sp.cached_size = Some(file_len as u64);
                                        }
                                        let was_empty = sp.entries.is_empty();
                                        let start_pg_idx = (foff >> 12u64) as usize;
                                        if was_empty && (foff & (PAGE - 1)) == 0 && end_pg_idx <= PC_FAST_SLOTS {
                                            if sp.entries.fast.len() < start_pg_idx {
                                                sp.entries.fast.resize_with(start_pg_idx, || None);
                                            }
                                            if sp.entries.fast.len() == start_pg_idx {
                                                let mut qi: usize = 0;
                                                while qi < prep_cnt {
                                                    if let Some(ref fr_q) = prepared[qi] {
                                                        sp.entries.fast.push(Some(PageCacheEntry {
                                                            frame: fr_q.clone(), dirty: false, referenced: true, active: false,
                                                        }));
                                                        added = added.saturating_add(1);
                                                    } else {
                                                        sp.entries.fast.push(None);
                                                    }
                                                    qi += 1;
                                                }
                                                sp.entries.count = sp.entries.count.saturating_add(added);
                                                lru_cnt = added;
                                                lru_contig = added == prep_cnt;
                                                if !lru_contig {
                                                    lru_cnt = 0;
                                                    let mut ri: usize = 0;
                                                    while ri < prep_cnt {
                                                        if prepared[ri].is_some() && lru_cnt < 16usize {
                                                            lru_offs[lru_cnt] = foff.saturating_add((ri as u64) * PAGE);
                                                            lru_cnt += 1;
                                                        }
                                                        ri += 1;
                                                    }
                                                }
                                            } else {
                                                let mut qi: usize = 0;
                                                while qi < prep_cnt {
                                                    let p_off = foff.saturating_add((qi as u64) * PAGE);
                                                    if let Some(ref fr_q) = prepared[qi] {
                                                        sp.entries.insert(p_off, PageCacheEntry {
                                                            frame: fr_q.clone(), dirty: false, referenced: true, active: false,
                                                        });
                                                        added = added.saturating_add(1);
                                                        if lru_cnt < 16usize {
                                                            lru_offs[lru_cnt] = p_off;
                                                            lru_cnt += 1;
                                                        }
                                                    }
                                                    qi += 1;
                                                }
                                            }
                                        } else {
                                            if !was_empty {
                                                sp.entries.reserve_fast(end_pg_idx);
                                            }
                                            let mut qi: usize = 0;
                                            while qi < prep_cnt {
                                                let p_off = foff.saturating_add((qi as u64) * PAGE);
                                                if !was_empty {
                                                    if let Some(ex) = sp.entries.get_mut(&p_off) {
                                                        ex.referenced = true;
                                                        if prepared[qi].is_some() {
                                                            prepared[qi] = Some(ex.frame.clone());
                                                        }
                                                        qi += 1;
                                                        continue;
                                                    }
                                                }
                                                if let Some(ref fr_q) = prepared[qi] {
                                                    sp.entries.insert(p_off, PageCacheEntry {
                                                        frame: fr_q.clone(), dirty: false, referenced: true, active: false,
                                                    });
                                                    added = added.saturating_add(1);
                                                    if lru_cnt < 16usize {
                                                        lru_offs[lru_cnt] = p_off;
                                                        lru_cnt += 1;
                                                    }
                                                }
                                                qi += 1;
                                            }
                                        }
                                        }
                                    }
                                    #[cfg(verus_keep_ghost)]
                                    {
                                        let _ = end_pg_idx;
                                        pc_ensure_space(pc, fp, f.ino, &f.fs);
                                        if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                                            let was_empty = sp.entries.is_empty();
                                            let mut qi: usize = 0;
                                            while qi < prep_cnt
                                                invariant
                                                    0 <= qi <= prep_cnt <= 16usize,
                                                    lru_cnt <= qi,
                                                decreases prep_cnt - qi,
                                            {
                                                let p_off = foff.saturating_add((qi as u64) * PAGE);
                                                if !was_empty {
                                                    if let Some(ex) = sp.entries.get_mut(&p_off) {
                                                        ex.referenced = true;
                                                        if prepared[qi].is_some() {
                                                            prepared[qi] = Some(ex.frame.clone());
                                                        }
                                                        qi += 1;
                                                        continue;
                                                    }
                                                }
                                                if let Some(ref fr_q) = prepared[qi] {
                                                    sp.entries.insert(p_off, PageCacheEntry {
                                                        frame: fr_q.clone(), dirty: false, referenced: true, active: false,
                                                    });
                                                    added = added.saturating_add(1);
                                                    if lru_cnt < 16usize {
                                                        lru_offs[lru_cnt] = p_off;
                                                        lru_cnt += 1;
                                                    }
                                                }
                                                qi += 1;
                                            }
                                        }
                                    }
                                    pc.total_pages = pc.total_pages.saturating_add(added);
                                    pc.inactive_pages = pc.inactive_pages.saturating_add(added);
                                    let max_p = pc_max_pages();
                                    let lru_cap = pc_lru_cap(max_p);
                                    if pc.total_pages < max_p && pc.lru.len().saturating_add(lru_cnt) < lru_cap {
                                        let mut li: usize = 0;
                                        while li < lru_cnt
                                            invariant 0 <= li <= lru_cnt <= 16usize,
                                            decreases lru_cnt - li,
                                        {
                                            let off_l = if lru_contig {
                                                foff.saturating_add((li as u64) * PAGE)
                                            } else {
                                                lru_offs[li]
                                            };
                                            pc.lru.push_back((fp, f.ino, off_l));
                                            li += 1;
                                        }
                                    } else {
                                        let mut li: usize = 0;
                                        while li < lru_cnt
                                            invariant 0 <= li <= lru_cnt <= 16usize,
                                            decreases lru_cnt - li,
                                        {
                                            let off_l = if lru_contig {
                                                foff.saturating_add((li as u64) * PAGE)
                                            } else {
                                                lru_offs[li]
                                            };
                                            pc_lru_push(pc, fp, f.ino, off_l, &mut evicted_frames, &mut evicted_keys);
                                            li += 1;
                                        }
                                    }
                                }
                                if !evicted_frames.is_empty() {
                                    vfs::vops::drop_val(evicted_frames);
                                }
                                if !evicted_keys.is_empty() {
                                    FILE_CACHE_RESIDENT.lock_irqsave().remove_keys(&evicted_keys);
                                }
                                let batch_end = page.saturating_add((prep_cnt as u64).saturating_mul(PAGE));
                                if prep_cnt > 0 && !self.has_thp_in_range(page, batch_end) {
                                    let batch_prot = if v.shared && (eff_prot & PROT_WRITE) == 0 {
                                        eff_prot
                                    } else {
                                        cow_ro_prot(eff_prot)
                                    };
                                    let batch_exec = (eff_prot & PROT_EXEC) != 0;
                                    if batch_exec {
                                        let mut ai: usize = 0;
                                        while ai < prep_cnt
                                            invariant 0 <= ai <= prep_cnt <= 16usize,
                                            decreases prep_cnt - ai,
                                        {
                                            if let Some(ref fr_a) = prepared[ai] {
                                                fr_a.sync_icache_if_needed();
                                            }
                                            ai += 1;
                                        }
                                    }
                                    let batch_attrs = user_attrs(batch_prot);
                                    let mapped_n = pt_map_adj_opt_slice_fast(&mut self.pt, page, &prepared[..], prep_cnt, batch_attrs, &mut self.last_l3_2m, &mut self.last_l3_pfn);
                                    if mapped_n == 0 {
                                        return Err(SIG_OOM_RETRY);
                                    }
                                    let mut ins_file: usize = 0;
                                    let mut mi: usize = 0;
                                    while mi < mapped_n
                                        invariant 0 <= mi <= mapped_n <= prep_cnt <= 16usize,
                                        decreases mapped_n - mi,
                                    {
                                        if let Some(afr) = vops::mem_replace(&mut prepared[mi], None) {
                                            let nva = page.saturating_add((mi as u64) * PAGE);
                                            if afr.3 || afr.1.is_some() {
                                                ins_file = ins_file.saturating_add(1);
                                            }
                                            let old_opt = self.pages.insert(nva, afr);
                                            if let Some(o) = old_opt {
                                                if o.3 || o.1.is_some() {
                                                    ins_file = ins_file.saturating_sub(1);
                                                }
                                            }
                                        }
                                        mi += 1;
                                    }
                                    self.file_mapped_pages = self.file_mapped_pages.saturating_add(ins_file);
                                    crate::sysreg::barrier_dsb_ishst_isb();
                                    return Ok(());
                                }
                                if prep_cnt > 0 {
                                    if let Some(fr0) = vops::mem_replace(&mut prepared[0], None) {
                                        batch_res = Some(fr0);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(fr) = batch_res {
                        Some(fr)
                    } else {
                        // Drop `mm.lock()` before blocking on disk-FS getattr/read so
                        // sibling threads (WebView/ART/Chromium) never stall on mmap_lock.
                        if allow_cold_defer && !is_memfs_rorun_fs(f.fs.name()) {
                            let mut defer_ra: usize = 1;
                            if !vma_uffd_active && !need_private_copy && !mark_dirty && aux_empty_warm {
                                let v_adv = if !self.vma_advice.is_empty() {
                                    match self.vma_advice.get(&v.start) { Some(&a) => a, None => 0 }
                                } else {
                                    0
                                };
                                let zfree = crate::memory::ZONE_FREE_PAGES.load_relaxed();
                                let max_ra: usize = if (v_adv & ADV_RANDOM) != 0 {
                                    1usize
                                } else {
                                    let base_ra: usize = if (v.prot & PROT_EXEC) != 0 || (v_adv & ADV_SEQUENTIAL) != 0 {
                                        if zfree > 32768 { 32usize } else { 16usize }
                                    } else {
                                        16usize
                                    };
                                    if zfree > 32768 {
                                        let mut matched_slot: Option<usize> = None;
                                        let mut ri: usize = 0;
                                        while ri < 4usize
                                            invariant
                                                0usize <= ri <= 4usize,
                                                matched_slot.is_some() ==> matched_slot.unwrap() < 4usize,
                                            decreases 4usize - ri,
                                        {
                                            let slot = self.file_ra[ri];
                                            if slot.0 == fp && slot.1 == f.ino {
                                                matched_slot = Some(ri);
                                                break;
                                            }
                                            ri += 1;
                                        }
                                        let (upd_idx, window): (usize, usize) = match matched_slot {
                                            Some(si) => {
                                                let slot = self.file_ra[si];
                                                let w = if foff >= slot.2.saturating_sub(PAGE)
                                                    && foff <= slot.2.saturating_add(4u64 * PAGE)
                                                {
                                                    let doubled = slot.3.saturating_mul(2);
                                                    if doubled > 128usize {
                                                        128usize
                                                    } else if doubled < base_ra {
                                                        base_ra
                                                    } else {
                                                        doubled
                                                    }
                                                } else {
                                                    base_ra
                                                };
                                                (si, w)
                                            }
                                            None => {
                                                let idx = self.file_ra_rr % 4usize;
                                                self.file_ra_rr = self.file_ra_rr.wrapping_add(1usize) % 4usize;
                                                (idx, base_ra)
                                            }
                                        };
                                        while defer_ra < window
                                            invariant 1 <= defer_ra <= window <= 128usize,
                                            decreases window - defer_ra,
                                        {
                                            let nva = page.saturating_add((defer_ra as u64) * PAGE);
                                            let nfoff = foff.saturating_add((defer_ra as u64) * PAGE);
                                            if nva >= v.end
                                                || (!v.shared && nfoff.saturating_add(PAGE) > v.file_end)
                                                || self.pages.contains_key(&nva)
                                            {
                                                break;
                                            }
                                            defer_ra += 1;
                                        }
                                        self.file_ra[upd_idx] = (
                                            fp,
                                            f.ino,
                                            foff.saturating_add((defer_ra as u64) * PAGE),
                                            defer_ra,
                                        );
                                        0usize // already populated `defer_ra`
                                    } else {
                                        base_ra
                                    }
                                };
                                while defer_ra < max_ra
                                    invariant 1 <= defer_ra <= 128usize, max_ra <= 128usize,
                                    decreases 128usize - defer_ra,
                                {
                                    let nva = page.saturating_add((defer_ra as u64) * PAGE);
                                    let nfoff = foff.saturating_add((defer_ra as u64) * PAGE);
                                    if nva >= v.end
                                        || (!v.shared && nfoff.saturating_add(PAGE) > v.file_end)
                                        || self.pages.contains_key(&nva)
                                    {
                                        break;
                                    }
                                    defer_ra += 1;
                                }
                            }
                            *cold_io_out = Some(ColdFileIoReq {
                                file: f.clone(),
                                foff,
                                ra_pages: defer_ra,
                                need_size_check: !size_checked,
                            });
                            return Err(SIG_COLD_IO_RETRY);
                        }
                        let mut cold_sz: Option<u64> = None;
                        if !size_checked {
                            let sz = match f.fs.getattr(f.ino) { Ok(a) => a.size, Err(_) => 0 };
                            let aligned = sz.saturating_add(PAGE - 1) & !(PAGE - 1);
                            if sz == 0 || foff >= aligned {
                                return Err(crate::signal::SIGBUS);
                            }
                            cold_sz = Some(sz);
                        }
                        // Cold ext4 / disk-FS readahead: read up to 16 contiguous pages (64 KiB)
                        // in one FS lock + one PAGE_CACHE lock and map all pages in a single batch.
                        if !vma_uffd_active && !need_private_copy && !mark_dirty && aux_empty_warm {
                            let mut ra_pages: usize = 1;
                            let sz_limit = match cold_sz {
                                Some(sz) => {
                                    let rem_b = sz.saturating_sub(foff);
                                    let p_rem = (rem_b.saturating_add(PAGE - 1) / PAGE) as usize;
                                    if p_rem < 1 { 1usize } else if p_rem > 16usize { 16usize } else { p_rem }
                                }
                                None => 16usize,
                            };
                            while ra_pages < sz_limit
                                invariant 1 <= ra_pages <= sz_limit <= 16usize,
                                decreases sz_limit - ra_pages,
                            {
                                let nva = page.saturating_add((ra_pages as u64) * PAGE);
                                let nfoff = foff.saturating_add((ra_pages as u64) * PAGE);
                                if nva >= v.end
                                    || (!v.shared && nfoff.saturating_add(PAGE) > v.file_end)
                                    || self.pages.contains_key(&nva)
                                {
                                    break;
                                }
                                ra_pages += 1;
                            }
                            let ra_end_va = page.saturating_add((ra_pages as u64).saturating_mul(PAGE));
                            if ra_pages > 1
                                && is_memfs_rorun_fs(f.fs.name())
                                && crate::memory::ZONE_FREE_PAGES.load_relaxed() > 16384
                                && !self.has_thp_in_range(page, ra_end_va)
                            {
                                let ra_len = ra_pages * (PAGE as usize);
                                let mut ra_buf = vops::vec_zeroed(ra_len);
                                let mut got_ra: usize = 0;
                                {
                                    let ra_s: &mut [u8] = ra_buf.as_mut_slice();
                                    while got_ra < ra_s.len()
                                        invariant
                                            0 <= got_ra <= ra_s@.len(),
                                            ra_s@.len() == ra_len,
                                        decreases ra_s@.len() - got_ra,
                                    {
                                        let rem_l = ra_s.len() - got_ra;
                                        match f.fs.read(f.ino, foff.saturating_add(got_ra as u64), &mut ra_s[got_ra..]) {
                                            Ok(0) => break,
                                            Ok(n) => {
                                                let step = if n < rem_l { n } else { rem_l };
                                                if step == 0 { break; }
                                                got_ra += step;
                                            }
                                            Err(_) => return Err(crate::signal::SIGBUS),
                                        }
                                    }
                                }
                                if got_ra > 0
                                    && crate::syscall_fs::verify_fsverity_read(&f.fs, f.ino, foff, got_ra).is_err()
                                {
                                    return Err(crate::signal::SIGBUS);
                                }
                                let n_pg_raw = if got_ra == 0 {
                                    1usize
                                } else {
                                    (got_ra + (PAGE as usize) - 1) / (PAGE as usize)
                                };
                                let n_pg = if n_pg_raw > ra_pages { ra_pages } else { n_pg_raw };
                                let mut ra_frames: [Option<Shared<Frame>>; 16] = [
                                    None, None, None, None, None, None, None, None,
                                    None, None, None, None, None, None, None, None,
                                ];
                                let mut built: usize = 0;
                                while built < n_pg
                                    invariant
                                        0 <= built <= n_pg <= ra_pages <= 16usize,
                                        0 <= got_ra <= ra_len,
                                        ra_buf@.len() == ra_len,
                                    decreases n_pg - built,
                                {
                                    let Some(fr_r) = Frame::new_uninit_file() else { break };
                                    let boff = built * (PAGE as usize);
                                    let avail = if got_ra > boff { got_ra - boff } else { 0usize };
                                    let take = if avail < (PAGE as usize) { avail } else { PAGE as usize };
                                    if take > 0 && boff <= ra_buf.len() && take <= ra_buf.len() - boff {
                                        fr_r.write_bytes(0, &ra_buf[boff..boff + take]);
                                    }
                                    if take < (PAGE as usize) {
                                        fr_r.zero_tail(take);
                                    }
                                    ra_frames[built] = Some(Shared::new(fr_r));
                                    built += 1;
                                }
                                if built > 0 {
                                    if !is_memfs_rorun_fs(f.fs.name()) {
                                        let _ = VM_EVENTS.pgmajfault.fetch_add(1);
                                    }
                                    let mut ev_frames: Vec<Shared<Frame>> = Vec::new();
                                    let mut ev_keys: Vec<(usize, Ino, u64)> = Vec::new();
                                    let mut ins_offs: [u64; 16] = [0u64; 16];
                                    let mut ins_n: usize = 0;
                                    {
                                        let mut pc_g = PAGE_CACHE.lock_irqsave();
                                        let pc = &mut *pc_g;
                                        pc_ensure_space(pc, fp, f.ino, &f.fs);
                                        if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                                            if let Some(csz) = cold_sz {
                                                sp.cached_size = Some(csz);
                                            }
                                        }
                                        let mut qi: usize = 0;
                                        while qi < built
                                            invariant
                                                0 <= qi <= built <= 16usize,
                                                0 <= ins_n <= qi,
                                            decreases built - qi,
                                        {
                                            let p_off = foff.saturating_add((qi as u64) * PAGE);
                                            let mut replaced: Option<Shared<Frame>> = None;
                                            let mut was_new = false;
                                            if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                                                if let Some(ex) = sp.entries.get_mut(&p_off) {
                                                    ex.referenced = true;
                                                    replaced = Some(ex.frame.clone());
                                                } else if let Some(ref fr_q) = ra_frames[qi] {
                                                    sp.entries.insert(p_off, PageCacheEntry {
                                                        frame: fr_q.clone(), dirty: false, referenced: true, active: false,
                                                    });
                                                    was_new = true;
                                                }
                                            }
                                            if let Some(rfr) = replaced {
                                                ra_frames[qi] = Some(rfr);
                                            } else if was_new {
                                                pc.total_pages = pc.total_pages.saturating_add(1);
                                                pc.inactive_pages = pc.inactive_pages.saturating_add(1);
                                                pc_lru_push(pc, fp, f.ino, p_off, &mut ev_frames, &mut ev_keys);
                                                ins_offs[ins_n] = p_off;
                                                ins_n += 1;
                                            }
                                            qi += 1;
                                        }
                                    }
                                    if !ev_frames.is_empty() {
                                        vfs::vops::drop_val(ev_frames);
                                    }
                                    if !ev_keys.is_empty() || ins_n > 0 {
                                        let mut fcr = FILE_CACHE_RESIDENT.lock_irqsave();
                                        if !ev_keys.is_empty() {
                                            fcr.remove_keys(&ev_keys);
                                        }
                                        let mut ii: usize = 0;
                                        while ii < ins_n
                                            invariant 0 <= ii <= ins_n <= 16usize,
                                            decreases ins_n - ii,
                                        {
                                            fcr.insert(fp, f.ino, ins_offs[ii]);
                                            ii += 1;
                                        }
                                    }
                                    let batch_prot = if v.shared && (eff_prot & PROT_WRITE) == 0 {
                                        eff_prot
                                    } else {
                                        cow_ro_prot(eff_prot)
                                    };
                                    if (eff_prot & PROT_EXEC) != 0 {
                                        let mut ai: usize = 0;
                                        while ai < built
                                            invariant 0 <= ai <= built <= 16usize,
                                            decreases built - ai,
                                        {
                                            if let Some(ref fr_a) = ra_frames[ai] {
                                                fr_a.sync_icache_if_needed();
                                            }
                                            ai += 1;
                                        }
                                    }
                                    let batch_attrs = user_attrs(batch_prot);
                                    let mapped_n = pt_map_adj_opt_slice_fast(&mut self.pt, page, &ra_frames[..], built, batch_attrs, &mut self.last_l3_2m, &mut self.last_l3_pfn);
                                    if mapped_n == 0 {
                                        return Err(SIG_OOM_RETRY);
                                    }
                                    let mut ins_file: usize = 0;
                                    let mut mi: usize = 0;
                                    while mi < mapped_n
                                        invariant 0 <= mi <= mapped_n <= built <= 16usize,
                                        decreases mapped_n - mi,
                                    {
                                        if let Some(afr) = vops::mem_replace(&mut ra_frames[mi], None) {
                                            let nva = page.saturating_add((mi as u64) * PAGE);
                                            if afr.3 || afr.1.is_some() {
                                                ins_file = ins_file.saturating_add(1);
                                            }
                                            let old_opt = self.pages.insert(nva, afr);
                                            if let Some(o) = old_opt {
                                                if o.3 || o.1.is_some() {
                                                    ins_file = ins_file.saturating_sub(1);
                                                }
                                            }
                                        }
                                        mi += 1;
                                    }
                                    self.file_mapped_pages = self.file_mapped_pages.saturating_add(ins_file);
                                    crate::sysreg::barrier_dsb_ishst_isb();
                                    return Ok(());
                                }
                            }
                        }
                        let fr_raw = Frame::new_uninit_file().ok_or(SIG_OOM_RETRY)?;
                        if !is_memfs_rorun_fs(f.fs.name()) {
                            let _ = VM_EVENTS.pgmajfault.fetch_add(1);
                        }
                        let stalled = refault_begin(&f.fs, fp, f.ino, foff, 1);
                        let read = Self::read_file_page_into_frame(f, foff, &fr_raw);
                        if stalled {
                            crate::psi::memstall_leave();
                        }
                        read?;
                        let arc = Shared::new(fr_raw);
                        let mut evicted_frames: Vec<Shared<Frame>> = Vec::new();
                        let mut evicted_keys: Vec<(usize, Ino, u64)> = Vec::new();
                        let res = {
                            let mut pc_g = PAGE_CACHE.lock_irqsave();
                            let pc = &mut *pc_g;
                            pc_ensure_space(pc, fp, f.ino, &f.fs);
                            let (existing_fr, dirty_added) = if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                                if let Some(csz) = cold_sz {
                                    sp.cached_size = Some(csz);
                                }
                                if let Some(ex) = sp.entries.get_mut(&foff) {
                                    let d_add = if mark_dirty && !ex.dirty {
                                        ex.dirty = true;
                                        sp.dirty_count = sp.dirty_count.saturating_add(1);
                                        1usize
                                    } else {
                                        0usize
                                    };
                                    (Some(ex.frame.clone()), d_add)
                                } else {
                                    sp.entries.insert(foff, PageCacheEntry {
                                        frame: arc.clone(), dirty: mark_dirty, referenced: true, active: false,
                                    });
                                    let d_add = if mark_dirty { sp.dirty_count = sp.dirty_count.saturating_add(1); 1usize } else { 0usize };
                                    (None, d_add)
                                }
                            } else {
                                (Some(arc.clone()), 0usize)
                            };
                            pc.dirty_pages = pc.dirty_pages.saturating_add(dirty_added);
                            if dirty_added > 0 { pc_sync_dirty_atomic(pc); }
                            if let Some(fr) = existing_fr {
                                fr
                            } else {
                                pc.total_pages = pc.total_pages.saturating_add(1);
                                pc.inactive_pages = pc.inactive_pages.saturating_add(1);
                                pc_lru_push(pc, fp, f.ino, foff, &mut evicted_frames, &mut evicted_keys);
                                arc
                            }
                        };
                        vfs::vops::drop_val(evicted_frames);
                        {
                            let mut fcr = FILE_CACHE_RESIDENT.lock_irqsave();
                            fcr.remove_keys(&evicted_keys);
                            fcr.insert(fp, f.ino, foff);
                        }
                        Some(res)
                    }
                }
            } else {
                None
            };
            if v.shared {
                let fr = cached_fr.ok_or(SIG_OOM_RETRY)?;
                let map_prot = if mark_dirty || (eff_prot & PROT_WRITE) == 0 {
                    eff_prot
                } else {
                    cow_ro_prot(eff_prot)
                };
                let ok = self.map_frame_ex(page, fr, map_prot, (eff_prot & PROT_EXEC) != 0);
                // Fault-around up to 15 adjacent pages (64 KiB, matching Linux) in one batched lock.
                if ok && !vma_uffd_active {
                    let mut adj_list: Vec<(u64, Shared<Frame>)> = Vec::new();
                    let simple_pt = !self.has_thp_in_range(page, page.saturating_add(16u64 * PAGE));
                    let adj_prot = if (eff_prot & PROT_WRITE) != 0 { cow_ro_prot(eff_prot) } else { eff_prot };
                    let adj_exec = (eff_prot & PROT_EXEC) != 0;
                    {
                        let pc = PAGE_CACHE.lock_irqsave();
                        if let Some(sp) = pc.spaces.get(&(fp, f.ino)) {
                            let mut ahead: u64 = 1;
                            while ahead <= 15u64
                                invariant 1 <= ahead <= 16,
                            {
                                let nva = page.saturating_add(ahead * PAGE);
                                let nfoff = foff.saturating_add(ahead * PAGE);
                                ahead += 1;
                                if nva >= v.end { break; }
                                if self.pages.contains_key(&nva)
                                    || (!self.zero_pages.is_empty() && self.zero_pages.contains_key(&nva))
                                    || (!self.thp_subpages.is_empty() && self.thp_subpages.contains_key(&nva))
                                    || (!self.swap_pages.is_empty() && self.swap_pages.contains_key(&nva))
                                    || (!self.guard_pages.is_empty() && self.guard_pages.contains_key(&nva))
                                    || (!self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&nva))
                                    || (!self.uffd_rwp_pages.is_empty() && self.uffd_rwp_pages.contains(&nva))
                                    || (!self.poisoned_pages.is_empty() && self.poisoned_pages.contains(&nva))
                                    || self.has_ro_run_in_range(nva, nva.saturating_add(PAGE))
                                    || self.has_thp_in_range(nva, nva.saturating_add(PAGE))
                                {
                                    break;
                                }
                                if let Some(e) = sp.entries.get(&nfoff) {
                                    adj_list.push((nva, e.frame.clone()));
                                } else {
                                    break;
                                }
                            }
                        }
                    }
                    if !adj_list.is_empty() {
                        if simple_pt {
                            let adj_attrs = user_attrs(adj_prot);
                            if adj_exec {
                                let mut ai: usize = 0;
                                while ai < adj_list.len() {
                                    adj_list[ai].1.sync_icache_if_needed();
                                    ai += 1;
                                }
                            }
                            let mapped_n = pt_map_adj_batch_fast(&mut self.pt, &adj_list, adj_attrs);
                            let mut ai: usize = 0;
                            while ai < mapped_n && ai < adj_list.len()
                                invariant
                                    0 <= ai <= adj_list@.len(),
                            {
                                let nva = adj_list[ai].0;
                                let afr = adj_list[ai].1.clone();
                                self.pages_insert(nva, afr);
                                ai += 1;
                            }
                            if mapped_n > 0 {
                                crate::sysreg::barrier_dsb_ishst_isb();
                            }
                        } else {
                            let mut ai: usize = 0;
                            while ai < adj_list.len() {
                                let nva = adj_list[ai].0;
                                let afr = adj_list[ai].1.clone();
                                let _ = self.map_frame_ex(nva, afr, adj_prot, adj_exec);
                                ai += 1;
                            }
                        }
                    }
                }
                return if ok { Ok(()) } else { Err(SIG_OOM_RETRY) };
            }
            // Private file mapping: share read-only from AddressSpace on read/exec fault, CoW copy on write.
            if !need_private_copy {
                if let Some(fr) = cached_fr {
                    let ok = self.map_frame_ex(page, fr, cow_ro_prot(eff_prot), (eff_prot & PROT_EXEC) != 0);
                    if ok {
                        if !vma_uffd_active {
                            let mut adj_list: Vec<(u64, Shared<Frame>)> = Vec::new();
                            let simple_pt = !self.has_thp_in_range(page, page.saturating_add(16u64 * PAGE));
                            let adj_prot = cow_ro_prot(eff_prot);
                            let adj_exec = (eff_prot & PROT_EXEC) != 0;
                            {
                                let pc = PAGE_CACHE.lock_irqsave();
                                if let Some(sp) = pc.spaces.get(&(fp, f.ino)) {
                                    let mut ahead: u64 = 1;
                                    while ahead <= 15u64
                                        invariant 1 <= ahead <= 16,
                                    {
                                        let nva = page.saturating_add(ahead * PAGE);
                                        let nfoff = foff.saturating_add(ahead * PAGE);
                                        ahead += 1;
                                        if nva >= v.end
                                            || nfoff.saturating_add(PAGE) > v.file_end
                                            || self.pages.contains_key(&nva)
                                            || (!self.zero_pages.is_empty() && self.zero_pages.contains_key(&nva))
                                            || (!self.thp_subpages.is_empty() && self.thp_subpages.contains_key(&nva))
                                            || (!self.swap_pages.is_empty() && self.swap_pages.contains_key(&nva))
                                            || (!self.guard_pages.is_empty() && self.guard_pages.contains_key(&nva))
                                            || (!self.uffd_wp_pages.is_empty() && self.uffd_wp_pages.contains(&nva))
                                            || (!self.uffd_rwp_pages.is_empty() && self.uffd_rwp_pages.contains(&nva))
                                            || (!self.poisoned_pages.is_empty() && self.poisoned_pages.contains(&nva))
                                            || self.has_ro_run_in_range(nva, nva.saturating_add(PAGE))
                                            || self.has_thp_in_range(nva, nva.saturating_add(PAGE))
                                        {
                                            break;
                                        }
                                        if let Some(e) = sp.entries.get(&nfoff) {
                                            adj_list.push((nva, e.frame.clone()));
                                        } else {
                                            break;
                                        }
                                    }
                                }
                            }
                            if !adj_list.is_empty() {
                                if simple_pt {
                                    let adj_attrs = user_attrs(adj_prot);
                                    if adj_exec {
                                        let mut ai: usize = 0;
                                        while ai < adj_list.len() {
                                            adj_list[ai].1.sync_icache_if_needed();
                                            ai += 1;
                                        }
                                    }
                                    let mapped_n = pt_map_adj_batch_fast(&mut self.pt, &adj_list, adj_attrs);
                                    let mut ai: usize = 0;
                                    while ai < mapped_n && ai < adj_list.len()
                                        invariant
                                            0 <= ai <= adj_list@.len(),
                                    {
                                        let nva = adj_list[ai].0;
                                        let afr = adj_list[ai].1.clone();
                                        self.pages_insert(nva, afr);
                                        ai += 1;
                                    }
                                    if mapped_n > 0 {
                                        crate::sysreg::barrier_dsb_ishst_isb();
                                    }
                                } else {
                                    let mut ai: usize = 0;
                                    while ai < adj_list.len() {
                                        let nva = adj_list[ai].0;
                                        let afr = adj_list[ai].1.clone();
                                        let _ = self.map_frame_ex(nva, afr, adj_prot, adj_exec);
                                        ai += 1;
                                    }
                                }
                            }
                        }
                        return Ok(());
                    }
                    return Err(SIG_OOM_RETRY);
                }
            }
            let priv_fr = Frame::new_zeroed().ok_or(SIG_OOM_RETRY)?;
            if let Some(src) = cached_fr {
                let keep = if v.file_end > foff {
                    let rem = (v.file_end - foff) as usize;
                    if rem < PAGE as usize { rem } else { PAGE as usize }
                } else { 0 };
                if keep >= PAGE as usize {
                    priv_fr.copy_from(&src);
                } else if keep > 0 {
                    priv_fr.copy_from(&src);
                    priv_fr.zero_tail(keep);
                }
            }
            let charge_pid = if cur_pid != 0 {
                cur_pid
            } else {
                match crate::process::current_process() {
                    Some(p) => p.pid,
                    None => 0u32,
                }
            };
            if charge_pid != 0 {
                if crate::cgroup::charge_anon(charge_pid, PAGE).is_err() { return Err(crate::signal::SIGSEGV); }
                self.cg_owner_pid = charge_pid;
                self.cg_charged_bytes = self.cg_charged_bytes.saturating_add(PAGE);
            }
            let ok = self.map_frame_ex(page, Shared::new(priv_fr), eff_prot, (eff_prot & PROT_EXEC) != 0);
            if ok {
                self.record_maxrss(maxrss_kb_opt);
                return Ok(());
            }
            return Err(SIG_OOM_RETRY);
        }

        // 8. Anonymous private page fault: try 2 MiB THP when mode == always, else shared ZERO_PAGE on read, else 4 KiB frame.
        // (`THP_MADVISE` promotes dense 2 MiB windows via `compact_mm_thp`/`MADV_COLLAPSE` so sparse MADV_HUGEPAGE arenas do not bloat RSS.)
        if write && !v.shared && !v.grows_down && v.end.saturating_sub(v.start) >= HUGE_PAGE_SIZE {
            let thp_en = THP_ENABLED_FAST.load_relaxed();
            if thp_en == THP_ALWAYS {
                let adv = if !self.vma_advice.is_empty() {
                    match self.vma_advice.get(&v.start) { Some(&a) => a, None => 0 }
                } else {
                    0
                };
                if (adv & ADV_MERGEABLE) == 0 && thp_eligible_vma(thp_en, v.start, v.end, page, false, (adv & ADV_HUGEPAGE) != 0, (adv & ADV_NOHUGEPAGE) != 0, false) {
                    if self.is_range_empty_for_thp(base_2m) {
                        let rsv_raw = (crate::memory::total_kb() / 4) / 16;
                        let thp_rsv = (if rsv_raw < 2048 { rsv_raw } else { 2048 }) + 512;
                        let va_2m_opt = if crate::memory::ZONE_FREE_PAGES.load_relaxed() > thp_rsv {
                            crate::memory::alloc_pages(9)
                        } else {
                            None
                        };
                        if let Some(va_2m) = va_2m_opt {
                            let mut zi: u64 = 0;
                            while zi < 512u64 {
                                crate::sched::zero_frame_page(mm::addr_to_ptr(va_2m.saturating_add(zi * PAGE) as usize));
                                zi += 1;
                            }
                            let pa_2m = v2p(va_2m);
                            let ok = crate::memory::with_zone!(|z| self.pt.map_huge_2m(z, base_2m, pa_2m, user_attrs(eff_prot)));
                            if ok {
                                crate::sysreg::barrier_dsb_ishst_isb();
                                if self.last_l3_2m == base_2m {
                                    self.last_l3_2m = u64::MAX;
                                    self.last_l3_pfn = 0;
                                }
                                self.thp_blocks.insert(base_2m, Shared::new(ThpBlock { base_pfn: (pa_2m / PAGE) as usize }));
                                {
                                    let mut t = THP_SYSCTL.lock_irqsave();
                                    t.anon_alloc = t.anon_alloc.saturating_add(1);
                                }
                                self.record_maxrss(maxrss_kb_opt);
                                return Ok(());
                            } else {
                                crate::memory::free_pages(va_2m, 9);
                            }
                        } else {
                            let mut t = THP_SYSCTL.lock_irqsave();
                            t.anon_fallback = t.anon_fallback.saturating_add(1);
                        }
                    }
                }
            }
        }
        if !write && !v.shared && (self.uffd_wp_pages.is_empty() || !self.uffd_wp_pages.contains(&page)) {
            let zpa = crate::sched::zero_page_pa();
            let ok = crate::memory::with_zone!(|z| {
                self.pt.map(z, page, zpa, PAGE, user_attrs(cow_ro_prot(eff_prot)))
            });
            if ok {
                crate::sysreg::barrier_dsb_ishst_isb();
                self.zero_pages.insert(page, ());
                return Ok(());
            }
            return Err(SIG_OOM_RETRY);
        }
        let fr_sh = match pre_frame.take() {
            Some(pf) => {
                if !pre_zeroed { pf.zero_all(); }
                pf
            }
            None => Shared::new(Frame::new_zeroed().ok_or(SIG_OOM_RETRY)?),
        };
        let charge_pid = if cur_pid != 0 {
            cur_pid
        } else {
            match crate::process::current_process() {
                Some(p) => p.pid,
                None => 0u32,
            }
        };
        if charge_pid != 0 {
            if crate::cgroup::charge_anon(charge_pid, PAGE).is_err() { return Err(crate::signal::SIGSEGV); }
            self.cg_owner_pid = charge_pid;
            self.cg_charged_bytes = self.cg_charged_bytes.saturating_add(PAGE);
        }
        let ok = self.map_frame_ex(page, fr_sh, eff_prot, (eff_prot & PROT_EXEC) != 0);
        if ok {
            self.record_maxrss(maxrss_kb_opt);
            Ok(())
        } else {
            Err(SIG_OOM_RETRY)
        }
    }

    pub fn map_vdso(&mut self) -> Option<u64> {
        let v = crate::vdso::get()?;
        let tns = crate::nsproxy::current().time;
        tns.freeze_and_init_vvar();
        let vvar = crate::vdso::vvar_frames(tns.vvar_page.clone())?;
        let dlen = (vvar.len() as u64).saturating_mul(PAGE);
        let tlen = (v.text.len() as u64).saturating_mul(PAGE);
        let total_len = dlen.saturating_add(tlen);
        let start = self.find_free(total_len)?;
        self.insert(Vma { start, end: start.saturating_add(dlen), prot: PROT_READ, shared: true, file: None, grows_down: false, is_brk: false,
                          file_end: 0, sysv: None, special: Some(("[vvar]", vvar, 0)), locked: false,
                          may_write: false, wipe_on_fork: false, dontdump: false, sealed: false, hugetlb: false, anon_name: None, wr_guard: None });
        let vend = start.saturating_add(dlen);
        self.insert(Vma { start: vend, end: vend.saturating_add(tlen), prot: PROT_READ | PROT_EXEC, shared: true, file: None,
                          grows_down: false, is_brk: false, file_end: 0, sysv: None, special: Some(("[vdso]", v.text.clone(), 0)), locked: false,
                          may_write: false, wipe_on_fork: false, dontdump: false, sealed: false, hugetlb: false, anon_name: None, wr_guard: None });
        self.vdso = vend;
        Some(self.vdso)
    }

    pub fn set_timens_vvar(&mut self, timens_page: Option<Shared<Frame>>) {
        let Some(vvar) = crate::vdso::vvar_frames(timens_page) else { return };
        let mut key_opt: Option<u64> = None;
        {
            let vkeys = vops::btree_keys(&self.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                decreases vkeys@.len() - vki,
            {
                let k = vkeys[vki];
                if let Some(v) = self.vmas.get(&k) {
                    if let Some((name, _, _)) = &v.special {
                        if vops::str_eq(*name, "[vvar]") {
                            key_opt = Some(k);
                            break;
                        }
                    }
                }
                vki += 1;
            }
        }
        let Some(key) = key_opt else { return };
        let Some((start, end)) = ({
            if let Some(v) = self.vmas.get_mut(&key) {
                v.special = Some(("[vvar]", vvar, 0));
                Some((v.start, v.end))
            } else {
                None
            }
        }) else { return };
        let mut mapped: PagedVec<u64> = PagedVec::new();
        self.pages.collect_keys_in_range(start, end, &mut mapped);
        let mut mi: usize = 0;
        while mi < mapped.len()
            decreases mapped.count() - mi,
        {
            let Some(&va) = mapped.get(mi) else { break };
            let _ = self.unmap_frame(va);
            mi += 1;
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn fork_step_page(
        va: u64,
        f: &Shared<Frame>,
        c: &mut Mm,
        parent_pt: &mut PageTables,
        parent_root: u64,
        zb: usize,
        znp: usize,
        zva: usize,
        can_clone_pages: bool,
        cached_2m: &mut u64,
        p_l3: &mut Option<usize>,
        c_l3: &mut Option<usize>,
        prev_prot: &mut u32,
        prev_attrs: &mut Attrs,
        cached_vma: &mut Option<(u64, u64, u32, bool, bool, bool, bool)>,
        wp_count: &mut usize,
        last_wp_va: &mut u64,
        total_actual_wp: &mut usize,
        last_actual_wp_va_all: &mut u64,
    ) -> bool {
        let vinfo = match *cached_vma {
            Some((vs, ve, vp, vsh, vw, vh, vsf)) if va >= vs && va < ve => {
                Some((vp, vsh, vw, vh, vsf))
            }
            _ => match c.find(va) {
                Some(v) => {
                    let is_sh = v.shared || v.special.is_some();
                    let wipe = v.wipe_on_fork && !v.shared && v.file.is_none();
                    let sh_file = v.shared && !v.hugetlb && v.special.is_none() && v.file.is_some();
                    *cached_vma = Some((v.start, v.end, v.prot, is_sh, wipe, v.hugetlb, sh_file));
                    Some((v.prot, is_sh, wipe, v.hugetlb, sh_file))
                }
                None => None,
            },
        };
        let Some((v_prot, is_shared, wipe, v_hugetlb, sh_file)) = vinfo else {
            if can_clone_pages {
                let _ = c.pages_remove(va);
            }
            return true;
        };
        if wipe { return true; }
        if v_hugetlb && !is_shared && (v_prot & PROT_WRITE) != 0 {
            let va_hp = va & !(HUGE_PAGE_SIZE - 1);
            if !c.hugetlb_priv_alloc.contains(&va_hp) {
                let ok = {
                    let mut pool = HUGE_POOL.lock_irqsave_inv();
                    let ok = pool.borrow_mut().alloc_no_reserve().is_ok();
                    pool.unlock();
                    ok
                };
                if !ok { return false; }
                c.hugetlb_priv_alloc.insert(va_hp);
            }
            let Some(nf) = Frame::new_uninit() else { return false };
            nf.copy_from(f);
            if !c.map_frame_ex(va, Shared::new(nf), v_prot, (v_prot & PROT_EXEC) != 0) { return false; }
            return true;
        }
        let map_prot = if is_shared && !(sh_file && (v_prot & PROT_WRITE) != 0) { v_prot } else { cow_ro_prot(v_prot) };
        if map_prot != *prev_prot {
            *prev_prot = map_prot;
            *prev_attrs = user_attrs(map_prot);
        }
        let attrs = *prev_attrs;
        let need_wp = !is_shared && (v_prot & PROT_WRITE) != 0;
        if need_wp {
            #[cfg(verus_keep_ghost)]
            {
                let sc_raw = Shared::strong_count(f);
                let sc = if sc_raw > 1 { sc_raw } else { 1 };
                let _ = cow_fork_refcount_step(sc);
            }
            *wp_count = (*wp_count).saturating_add(1);
            *last_wp_va = va;
        }
        let pa = f.pa();
        if !can_clone_pages {
            c.pages_insert(va, f.clone());
        }
        if znp > 0 {
            let b2m = va & !(HUGE_PAGE_SIZE - 1);
            if b2m != *cached_2m {
                *cached_2m = b2m;
                *p_l3 = parent_pt.find_l3_table_geom(zb, znp, zva, va);
                *c_l3 = match c.pt.find_l3_table_geom(zb, znp, zva, va) {
                    Some(l) => Some(l),
                    None => crate::memory::with_zone!(|z| c.pt.ensure_l3_table(z, va)),
                };
            }
            if let (Some(pl3), Some(cl3)) = (*p_l3, *c_l3) {
                if parent_pt.cow_l3_leaf_geom(zb, znp, zva, pl3, cl3, va, pa, attrs, need_wp) {
                    *total_actual_wp = (*total_actual_wp).saturating_add(1);
                    *last_actual_wp_va_all = va;
                }
            } else {
                if need_wp {
                    let _ = crate::memory::with_zone!(|z| parent_pt.map(z, va, pa, PAGE, attrs));
                    *total_actual_wp = (*total_actual_wp).saturating_add(1);
                    *last_actual_wp_va_all = va;
                }
                if let Some(cl3) = *c_l3 {
                    c.pt.write_l3_leaf_geom(zb, znp, zva, cl3, va, pa, attrs);
                } else if !crate::memory::with_zone!(|z| c.pt.map(z, va, pa, PAGE, attrs)) {
                    if *total_actual_wp == 1 {
                        tlb_flush_page(*last_actual_wp_va_all, parent_root);
                    } else if *total_actual_wp > 1 {
                        tlb_flush_asid(parent_root);
                    }
                    return false;
                }
            }
        } else {
            if need_wp {
                let _ = crate::memory::with_zone!(|z| parent_pt.map(z, va, pa, PAGE, attrs));
                *total_actual_wp = (*total_actual_wp).saturating_add(1);
                *last_actual_wp_va_all = va;
            }
            if !crate::memory::with_zone!(|z| c.pt.map(z, va, pa, PAGE, attrs)) {
                if *total_actual_wp == 1 {
                    tlb_flush_page(*last_actual_wp_va_all, parent_root);
                } else if *total_actual_wp > 1 {
                    tlb_flush_asid(parent_root);
                }
                return false;
            }
        }
        true
    }

    /// True CoW fork(): share pages read-only via `Shared<Frame>` + write-protect parent PTEs,
    /// clone zero-page/THP/swap references, skip `MADV_DONTFORK` and `wipe_on_fork` pages.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn fork(&self) -> Option<MmRef> {
        if OVERCOMMIT_MODE_FAST.load_relaxed() == OVERCOMMIT_NEVER {
            let oc = *OVERCOMMIT_SYSCTL.lock_irqsave();
            if oc.mode == OVERCOMMIT_NEVER {
                let mut add_kb: u64 = 0;
                {
                    let mut it = self.vmas.iter();
                    while let Some((k, v)) = it.next() {
                        let adv = match self.vma_advice.get(k) { Some(&a) => a, None => 0 };
                        if (adv & ADV_DONTFORK) == 0 && !v.shared && v.file.is_none() && v.special.is_none() && (v.prot & PROT_WRITE) != 0 {
                            add_kb = add_kb.saturating_add(v.end.saturating_sub(v.start) / 1024);
                        }
                    }
                }
                let total_kb = crate::memory::total_kb() as u64;
                if total_kb > 0 {
                    let swap_kb = crate::zram::swap_totals_kb().0;
                    let committed_kb = TOTAL_COMMITTED_PAGES.load().saturating_mul(4);
                    if !overcommit_allowed(oc.mode, add_kb, committed_kb, total_kb, swap_kb, oc.ratio, oc.kbytes) {
                        return None;
                    }
                }
            }
        }
        let pt = crate::memory::with_zone!(|z| PageTables::new(z))?;
        let id = NEXT_MM_ID.fetch_add(1);
        let asid_token = {
            let mut st = ASID_STATE.lock_irqsave_inv();
            let (tok, rol) = asid_alloc_locked(st.borrow_mut(), pt.root_pa());
            if rol {
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
            }
            st.unlock();
            tok
        };
        let mut c = Mm {
            id, asid_token, text: self.text.clone(), pt,
            vmas: BTreeMap::new(), vma_table: WfVmaTable::new(), vmas_gen: 0, pages: PageMap::new(),
            zero_pages: BTreeMap::new(), swap_pages: BTreeMap::new(),
            thp_blocks: BTreeMap::new(), thp_subpages: BTreeMap::new(),
            vma_advice: BTreeMap::new(), committed_pages: 0,
            brk_start: self.brk_start, brk: self.brk, start_stack: self.start_stack, saved_auxv: self.saved_auxv.clone(),
            start_code: self.start_code, end_code: self.end_code, start_data: self.start_data, end_data: self.end_data,
            mmap_hint: self.mmap_hint, free_hint: self.free_hint,
            vdso: self.vdso, uffd: None, cg_owner_pid: 0, cg_charged_bytes: 0,
            mlockall_flags: 0, guard_pages: BTreeMap::new(), poisoned_pages: BTreeSet::new(),
            poisoned_map: BTreeMap::new(),
            uffd_wp_pages: BTreeSet::new(), uffd_wp_map: BTreeMap::new(),
            uffd_rwp_pages: BTreeSet::new(), uffd_rwp_map: BTreeMap::new(),
            hugetlb_priv_resv: BTreeSet::new(),
            hugetlb_priv_alloc: BTreeSet::new(), membarrier_state: self.membarrier_state,
            maxrss_pages: 0, file_mapped_pages: 0, reclaim_cursor: 0, aged: self.aged, has_sealed: self.has_sealed,
            vma_table_dirty: true,
            ro_runs: Vec::new(),
            ro_run_pages: 0,
            last_l3_2m: u64::MAX,
            last_l3_pfn: 0,
            file_ra: [(0, 0, 0, 0); 4],
            file_ra_rr: 0,
        };
        let mut can_clone_pages = true;
        {
            let mut it = self.vmas.iter();
            while let Some((&k, v)) = it.next() {
                let orig_adv = match self.vma_advice.get(&k) { Some(&a) => a, None => 0 };
                if (orig_adv & ADV_DONTFORK) != 0 {
                    can_clone_pages = false;
                    continue;
                }
                if (v.wipe_on_fork && !v.shared && v.file.is_none())
                    || (v.hugetlb && !v.shared && (v.prot & PROT_WRITE) != 0)
                {
                    can_clone_pages = false;
                }
                let adv = if !v.shared && v.file.is_none() && v.special.is_none() {
                    orig_adv | ADV_FORKED_ANON
                } else {
                    orig_adv
                };
                let mut nv = v.clone();
                nv.locked = false;
                c.vmas.insert(k, nv);
                if adv != 0 { c.vma_advice.insert(k, adv); }
            }
        }
        {
            let mut it = self.guard_pages.keys();
            while let Some(&p) = it.next() {
                if c.find(p).is_some() { c.guard_pages.insert(p, ()); }
            }
        }
        {
            let mut it = self.poisoned_map.keys();
            while let Some(&p) = it.next() {
                if c.find(p).is_some() { c.insert_poisoned(p); }
            }
        }
        let parent_root = self.pt.root_pa();
        let mut parent_pt = PageTables { root: self.pt.root, tables: self.pt.tables };
        if can_clone_pages && !self.pages.is_empty() {
            c.pages = self.pages.clone_map();
            c.file_mapped_pages = self.file_mapped_pages;
        }
        if !self.pages.is_empty() {
            // Lock-free page-table CoW fork via `zone_geom()`: walks `self.pages` once, caches L3
            // table PFNs per 2 MiB block, and only locks `Zone` when allocating a missing child L3.
            let (zb, znp, zva) = crate::memory::zone_geom();
            let mut cached_2m: u64 = u64::MAX;
            let mut p_l3: Option<usize> = None;
            let mut c_l3: Option<usize> = None;
            let mut prev_prot: u32 = u32::MAX;
            let mut prev_attrs: Attrs = user_attrs(0);
            let mut cached_vma: Option<(u64, u64, u32, bool, bool, bool, bool)> = None;
            let mut wp_count: usize = 0;
            let mut last_wp_va: u64 = 0;
            let mut total_actual_wp: usize = 0;
            let mut last_actual_wp_va_all: u64 = 0;
            #[cfg(not(verus_keep_ghost))]
            {
                let mut chunks_it = self.pages.chunks.iter();
                let mut next_chunk = chunks_it.next();
                let mut hot_rem = self.pages.hot.as_ref().map(|(hck, hch)| (*hck, hch));
                loop {
                    let (ck, chunk): (u64, &Arc<PageChunk>) = match (hot_rem, next_chunk) {
                        (Some((hck, hch)), Some((&bck, _))) if hck < bck => {
                            hot_rem = None;
                            (hck, hch)
                        }
                        (_, Some((&bck, bch))) => {
                            next_chunk = chunks_it.next();
                            (bck, bch)
                        }
                        (Some((hck, hch)), None) => {
                            hot_rem = None;
                            (hck, hch)
                        }
                        (None, None) => break,
                    };
                    let cbase = ck << 18u64;
                    let mut sl: usize = 0;
                    while sl < 64usize {
                        if let Some(ref mf) = chunk.slots[sl] {
                            let va = cbase | ((sl as u64) << 12u64);
                            if !Self::fork_step_page(
                                va, &mf.0, &mut c, &mut parent_pt, parent_root, zb, znp, zva,
                                can_clone_pages, &mut cached_2m, &mut p_l3, &mut c_l3,
                                &mut prev_prot, &mut prev_attrs, &mut cached_vma,
                                &mut wp_count, &mut last_wp_va,
                                &mut total_actual_wp, &mut last_actual_wp_va_all,
                            ) {
                                return None;
                            }
                        }
                        sl += 1;
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let mut pit = self.pages.inner.iter();
                while let Some((&va, f)) = pit.next() {
                    if !Self::fork_step_page(
                        va, f, &mut c, &mut parent_pt, parent_root, zb, znp, zva,
                        can_clone_pages, &mut cached_2m, &mut p_l3, &mut c_l3,
                        &mut prev_prot, &mut prev_attrs, &mut cached_vma,
                        &mut wp_count, &mut last_wp_va,
                        &mut total_actual_wp, &mut last_actual_wp_va_all,
                    ) {
                        return None;
                    }
                }
            }
            if total_actual_wp == 1 {
                tlb_flush_page(last_actual_wp_va_all, parent_root);
            } else if total_actual_wp > 1 {
                tlb_flush_asid(parent_root);
            }
            let _ = (wp_count, last_wp_va);
        }
        let zpa = crate::sched::zero_page_pa();
        {
            let mut zit = self.zero_pages.keys();
            while let Some(&zva) = zit.next() {
                let Some(v) = c.find(zva) else { continue };
                if v.wipe_on_fork && !v.shared && v.file.is_none() { continue; }
                let map_prot = cow_ro_prot(v.prot);
                let ok = crate::memory::with_zone!(|z| c.pt.map(z, zva, zpa, PAGE, user_attrs(map_prot)));
                if ok { c.zero_pages.insert(zva, ()); }
            }
        }
        {
            let mut swit = self.swap_pages.iter();
            while let Some((&sva, &pte)) = swit.next() {
                let Some(v) = c.find(sva) else { continue };
                if v.wipe_on_fork && !v.shared && v.file.is_none() { continue; }
                let ok = crate::memory::with_zone!(|z| c.pt.write_l3_raw(z, sva, pte));
                if ok {
                    swap_ref_inc(pte);
                    c.swap_pages.insert(sva, pte);
                }
            }
        }
        let mut need_parent_flush = false;
        {
            let mut bit = self.thp_blocks.iter();
            while let Some((&base_2m, blk)) = bit.next() {
                let Some((v_prot, wipe)) = c.find(base_2m).map(|v| (v.prot, v.wipe_on_fork && !v.shared && v.file.is_none())) else { continue };
                if wipe { continue; }
                let map_prot = cow_ro_prot(v_prot);
                let pa = (blk.base_pfn as u64).saturating_mul(PAGE);
                if (v_prot & PROT_WRITE) != 0 {
                    let _ = crate::memory::with_zone!(|z| parent_pt.map_huge_2m(z, base_2m, pa, user_attrs(map_prot)));
                    need_parent_flush = true;
                }
                let ok = crate::memory::with_zone!(|z| c.pt.map_huge_2m(z, base_2m, pa, user_attrs(map_prot)));
                if ok { c.thp_blocks.insert(base_2m, blk.clone()); }
            }
        }
        {
            let mut sit = self.thp_subpages.iter();
            while let Some((&va, (pfn, blk))) = sit.next() {
                let Some((v_prot, wipe)) = c.find(va).map(|v| (v.prot, v.wipe_on_fork && !v.shared && v.file.is_none())) else { continue };
                if wipe { continue; }
                let map_prot = cow_ro_prot(v_prot);
                let pa = (*pfn as u64).saturating_mul(PAGE);
                if (v_prot & PROT_WRITE) != 0 {
                    let _ = crate::memory::with_zone!(|z| parent_pt.map(z, va, pa, PAGE, user_attrs(map_prot)));
                    need_parent_flush = true;
                }
                let ok = crate::memory::with_zone!(|z| c.pt.map(z, va, pa, PAGE, user_attrs(map_prot)));
                if ok { c.thp_subpages.insert(va, (*pfn, blk.clone())); }
            }
        }
        if need_parent_flush {
            tlb_flush_asid(parent_root);
        }
        c.update_committed();
        let root_pa = c.pt.root_pa();
        let mm_ref = Shared::new(Mutex::new_with_tag(&MM_CLASS, c, root_pa));
        MM_REGISTRY.lock_irqsave().insert(id, Shared::downgrade(&mm_ref));
        Some(mm_ref)
    }

    pub fn resident_pages(&self) -> usize {
        self.pages
            .len()
            .saturating_add(self.thp_blocks.len().saturating_mul(512))
            .saturating_add(self.thp_subpages.len())
            .saturating_add(self.ro_run_pages)
    }

    pub fn try_premap_rorun(&mut self, start: u64) {
        if self.ro_runs.len() >= 64usize
            || !self.uffd_wp_pages.is_empty()
        {
            return;
        }
        let info = match self.vmas.get(&start) {
            Some(v) => {
                let len = v.end.saturating_sub(v.start);
                if (v.prot & (PROT_WRITE | PROT_EXEC)) != 0
                    || (v.prot & PROT_READ) == 0
                    || v.hugetlb
                    || v.special.is_some()
                    || len < PAGE
                    || len > 16u64 * PAGE
                    || (!self.guard_pages.is_empty() && vops::btree_has_key_in_range_u64(&self.guard_pages, v.start, v.end))
                {
                    None
                } else if let Some((ref f, off)) = v.file {
                    let sb = f.fs.sb_id();
                    if is_memfs_rorun_fs(f.fs.name())
                        && !wr_map_inode_maybe_active(sb, f.ino)
                        && !pc_inode_maybe_cached(sb, f.ino)
                    {
                        Some((f.fs.clone(), sb, f.ino, off, len, v.prot, v.shared))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            None => None,
        };
        let Some((fs, fp, ino, off, len, prot, is_shared)) = info else { return };
        let v_end = start.saturating_add(len);
        if self.has_thp_in_range(start, v_end) {
            return;
        }
        let mut ri: usize = 0;
        while ri < self.ro_runs.len()
            invariant 0 <= ri <= self.ro_runs@.len(),
            decreases self.ro_runs@.len() - ri,
        {
            if self.ro_runs[ri].end > start && self.ro_runs[ri].start < v_end {
                return;
            }
            ri += 1;
        }
        let want_pages = (len >> 12u64) as usize;
        if want_pages < 1usize || want_pages > 16usize || crate::syscall_fs::FSVERITY_ACTIVE.load_relaxed() {
            return;
        }
        let mut pages_arc: [Option<Arc<Vec<u8>>>; 16] = [
            None, None, None, None, None, None, None, None,
            None, None, None, None, None, None, None, None,
        ];
        if let Ok(Some((filled_pgs, file_len, _atime_sec))) = fs.read_pages_arc_fast(ino, (off >> 12u64) as usize, &mut pages_arc[..want_pages]) {
            let fsz = file_len as u64;
            if fsz <= off {
                return;
            }
            let rem_b = fsz.saturating_sub(off);
            let p_rem = (rem_b.saturating_add(PAGE - 1) / PAGE) as usize;
            let mut n_load = filled_pgs;
            if want_pages < n_load { n_load = want_pages; }
            if p_rem < n_load { n_load = p_rem; }
            if n_load > 16usize { n_load = 16usize; }
            if n_load == 0 {
                return;
            }
            let mut pfns = [0usize; 16];
            let mut all_ok = true;
            let mut pi: usize = 0;
            while pi < n_load
                invariant 0 <= pi <= n_load <= 16usize,
                decreases n_load - pi,
            {
                if let Some(ref p) = pages_arc[pi] {
                    if p.len() == (PAGE as usize) {
                        #[cfg(not(verus_keep_ghost))]
                        let pva = p.as_slice().as_ptr() as usize as u64;
                        #[cfg(verus_keep_ghost)]
                        let pva = crate::sched::slice_ptr_addr(p.as_slice());
                        if (pva & (PAGE - 1)) != 0 || pva < crate::memory::LINEAR {
                            all_ok = false;
                            break;
                        }
                        pfns[pi] = (v2p(pva) / PAGE) as usize;
                    } else {
                        all_ok = false;
                        break;
                    }
                } else {
                    all_ok = false;
                    break;
                }
                pi += 1;
            }
            if all_ok {
                let batch_prot = if is_shared { prot } else { cow_ro_prot(prot) };
                let batch_attrs = user_attrs(batch_prot);
                let mapped_n = pt_map_pfn_slice_fast(&mut self.pt, start, &pfns[..], n_load, batch_attrs, &mut self.last_l3_2m, &mut self.last_l3_pfn);
                if mapped_n == 0 || mapped_n > n_load {
                    return;
                }
                let mut di = mapped_n;
                while di < n_load
                    invariant mapped_n <= di <= n_load <= 16usize,
                    decreases n_load - di,
                {
                    let _ = vops::mem_replace(&mut pages_arc[di], None);
                    di += 1;
                }
                let run = RoRun::new(start, fp, ino, mapped_n, pfns, pages_arc);
                self.ro_runs.push(run);
                self.ro_run_pages = self.ro_run_pages.saturating_add(mapped_n);
                crate::sysreg::barrier_dsb_ishst_isb();
            }
        }
    }

    pub fn pfn_of(&self, va: u64) -> Option<u64> {
        let p = page_down(va);
        if let Some(f) = self.pages.get(&p) { return Some(f.0 as u64); }
        if self.zero_pages.contains_key(&p) { return Some(crate::sched::zero_page_pa() / PAGE); }
        if let Some(&(pfn, _)) = self.thp_subpages.get(&p) { return Some(pfn as u64); }
        let b = p & !(HUGE_PAGE_SIZE - 1);
        if let Some(blk) = self.thp_blocks.get(&b) { return Some(blk.base_pfn.saturating_add(((p.saturating_sub(b)) / PAGE) as usize) as u64); }
        let mut ri: usize = 0;
        while ri < self.ro_runs.len()
            invariant 0 <= ri <= self.ro_runs@.len(),
            decreases self.ro_runs@.len() - ri,
        {
            let r = &self.ro_runs[ri];
            if r.start <= p && p < r.end {
                let idx = ((p - r.start) >> 12u64) as usize;
                if idx < r.len && idx < 16usize {
                    return Some(r.pfns[idx] as u64);
                }
            }
            ri += 1;
        }
        None
    }

    pub fn read_bytes(&mut self, addr: u64, out: &mut [u8]) -> Result<(), i32> {
        if out.is_empty() { return Ok(()); }
        let end = addr.checked_add(out.len() as u64).ok_or(vfs::errno::EIO)?;
        if addr >= TASK_SIZE || end > TASK_SIZE { return Err(vfs::errno::EIO); }
        let out_len = out.len();
        let mut off = 0usize;
        while off < out_len
            invariant
                0 <= off <= out_len,
                out_len == out@.len(),
            decreases out_len - off,
        {
            let va = addr.saturating_add(off as u64);
            let (page, pg_off, take) = page_chunk(va, out_len - off);
            if self.find(va).is_none() { return Err(vfs::errno::EIO); }
            if !self.has_page(page) {
                match self.fault_in(page, false, false) {
                    Ok(()) => {}
                    Err(_) => return Err(vfs::errno::EIO),
                }
            }
            if let Some(f) = self.pages.get(&page) {
                f.read_bytes(pg_off, &mut out[off..off + take]);
            } else if !self.ro_runs.is_empty() && self.copy_from_ro_run(page, pg_off, &mut out[off..off + take]) {
            } else if self.zero_pages.contains_key(&page) {
                vops::slice_fill(&mut out[off..off + take], 0u8);
            } else if let Some(&(pfn, _)) = self.thp_subpages.get(&page) {
                let _ = frame_read_bytes_checked(mm::addr_to_ptr(p2v((pfn as u64).saturating_mul(PAGE)) as usize), pg_off, &mut out[off..off + take]);
            } else if let Some(blk) = self.thp_blocks.get(&(page & !(HUGE_PAGE_SIZE - 1))) {
                let sub = ((page & (HUGE_PAGE_SIZE - 1)) / PAGE) as usize;
                let _ = frame_read_bytes_checked(mm::addr_to_ptr(p2v((blk.base_pfn.saturating_add(sub) as u64).saturating_mul(PAGE)) as usize), pg_off, &mut out[off..off + take]);
            } else { return Err(vfs::errno::EIO); }
            off += take;
        }
        Ok(())
    }

    pub fn write_bytes(&mut self, addr: u64, data: &[u8]) -> Result<(), i32> {
        if data.is_empty() { return Ok(()); }
        let end = addr.checked_add(data.len() as u64).ok_or(vfs::errno::EIO)?;
        if addr >= TASK_SIZE || end > TASK_SIZE { return Err(vfs::errno::EIO); }
        let dlen = data.len();
        let mut off = 0usize;
        while off < dlen
            invariant
                0 <= off <= dlen,
                dlen == data@.len(),
            decreases dlen - off,
        {
            let va = addr.saturating_add(off as u64);
            let (page, pg_off, take) = page_chunk(va, dlen - off);
            let (is_exec, v_prot, wr_allowed) = match self.find(va) {
                Some(v) => {
                    let wr_ok = if v.special.is_some() {
                        v.may_write && (v.prot & PROT_WRITE) != 0
                    } else if v.shared {
                        v.may_write && (v.prot & PROT_WRITE) != 0
                    } else {
                        true
                    };
                    ((v.prot & PROT_EXEC) != 0, v.prot, wr_ok)
                }
                None => return Err(vfs::errno::EIO),
            };
            if !wr_allowed {
                return Err(vfs::errno::EIO);
            }
            if !self.ro_runs.is_empty() {
                let mut ro_in: Option<RoRun> = None;
                let mut ro_ex: Vec<RoRun> = Vec::new();
                self.unmap_ro_runs_in_range(page, page.saturating_add(PAGE), &mut ro_in, &mut ro_ex);
                vfs::vops::drop_val(ro_in);
                vfs::vops::drop_val(ro_ex);
            }
            if !self.has_page(page) {
                match self.fault_in(page, (v_prot & PROT_WRITE) != 0, false) {
                    Ok(()) => {}
                    Err(_) => return Err(vfs::errno::EIO),
                }
            }
            self.ensure_unshared_for_write(page, v_prot)?;
            if let Some(f) = self.pages.get(&page) {
                f.write_bytes(pg_off, &data[off..off + take]);
                if is_exec { sync_icache(f.va() as u64, PAGE); }
            } else if let Some(&(pfn, _)) = self.thp_subpages.get(&page) {
                let va_k = p2v((pfn as u64).saturating_mul(PAGE));
                let _ = frame_write_bytes_checked(mm::addr_to_ptr(va_k as usize), pg_off, &data[off..off + take]);
                if is_exec { sync_icache(va_k, PAGE); }
            } else if let Some(blk) = self.thp_blocks.get(&(page & !(HUGE_PAGE_SIZE - 1))) {
                let sub = ((page & (HUGE_PAGE_SIZE - 1)) / PAGE) as usize;
                let va_k = p2v((blk.base_pfn.saturating_add(sub) as u64).saturating_mul(PAGE));
                let _ = frame_write_bytes_checked(mm::addr_to_ptr(va_k as usize), pg_off, &data[off..off + take]);
                if is_exec { sync_icache(va_k, PAGE); }
            } else { return Err(vfs::errno::EIO); }
            off += take;
        }
        Ok(())
    }

    pub fn read_bytes_user(&mut self, addr: u64, out: &mut [u8]) -> Result<usize, i32> {
        if out.is_empty() { return Ok(0); }
        let end = addr.checked_add(out.len() as u64).ok_or(vfs::errno::EFAULT)?;
        if addr >= TASK_SIZE || end > TASK_SIZE { return Err(vfs::errno::EFAULT); }
        let out_len = out.len();
        let mut off = 0usize;
        while off < out_len
            invariant
                0 <= off <= out_len,
                out_len == out@.len(),
            decreases out_len - off,
        {
            let va = addr.saturating_add(off as u64);
            let (page, pg_off, take) = page_chunk(va, out_len - off);
            let allowed = match self.find(va) { Some(v) => (v.prot & PROT_READ) != 0, None => false };
            if !allowed { return if off > 0 { Ok(off) } else { Err(vfs::errno::EFAULT) }; }
            if !self.has_page(page) && self.fault_in(page, false, false).is_err() {
                return if off > 0 { Ok(off) } else { Err(vfs::errno::EFAULT) };
            }
            if let Some(f) = self.pages.get(&page) {
                f.read_bytes(pg_off, &mut out[off..off + take]);
            } else if !self.ro_runs.is_empty() && self.copy_from_ro_run(page, pg_off, &mut out[off..off + take]) {
            } else if self.zero_pages.contains_key(&page) {
                vops::slice_fill(&mut out[off..off + take], 0u8);
            } else if let Some(&(pfn, _)) = self.thp_subpages.get(&page) {
                let _ = frame_read_bytes_checked(mm::addr_to_ptr(p2v((pfn as u64).saturating_mul(PAGE)) as usize), pg_off, &mut out[off..off + take]);
            } else if let Some(blk) = self.thp_blocks.get(&(page & !(HUGE_PAGE_SIZE - 1))) {
                let sub = ((page & (HUGE_PAGE_SIZE - 1)) / PAGE) as usize;
                let _ = frame_read_bytes_checked(mm::addr_to_ptr(p2v((blk.base_pfn.saturating_add(sub) as u64).saturating_mul(PAGE)) as usize), pg_off, &mut out[off..off + take]);
            } else {
                return if off > 0 { Ok(off) } else { Err(vfs::errno::EFAULT) };
            }
            off += take;
        }
        Ok(off)
    }

    pub fn write_bytes_user(&mut self, addr: u64, data: &[u8]) -> Result<usize, i32> {
        if data.is_empty() { return Ok(0); }
        let end = addr.checked_add(data.len() as u64).ok_or(vfs::errno::EFAULT)?;
        if addr >= TASK_SIZE || end > TASK_SIZE { return Err(vfs::errno::EFAULT); }
        let dlen = data.len();
        let mut off = 0usize;
        while off < dlen
            invariant
                0 <= off <= dlen,
                dlen == data@.len(),
            decreases dlen - off,
        {
            let va = addr.saturating_add(off as u64);
            let (page, pg_off, take) = page_chunk(va, dlen - off);
            let (allowed, is_exec, v_prot) = match self.find(va) {
                Some(v) => ((v.prot & PROT_WRITE) != 0, (v.prot & PROT_EXEC) != 0, v.prot),
                None => (false, false, 0),
            };
            if !allowed { return if off > 0 { Ok(off) } else { Err(vfs::errno::EFAULT) }; }
            if !self.ro_runs.is_empty() {
                let mut ro_in: Option<RoRun> = None;
                let mut ro_ex: Vec<RoRun> = Vec::new();
                self.unmap_ro_runs_in_range(page, page.saturating_add(PAGE), &mut ro_in, &mut ro_ex);
                vfs::vops::drop_val(ro_in);
                vfs::vops::drop_val(ro_ex);
            }
            if !self.has_page(page) && self.fault_in(page, true, false).is_err() {
                return if off > 0 { Ok(off) } else { Err(vfs::errno::EFAULT) };
            }
            if let Err(e) = self.ensure_unshared_for_write(page, v_prot) {
                return if off > 0 { Ok(off) } else { Err(e) };
            }
            if let Some(f) = self.pages.get(&page) {
                f.write_bytes(pg_off, &data[off..off + take]);
                if is_exec { sync_icache(f.va() as u64, PAGE); }
            } else if let Some(&(pfn, _)) = self.thp_subpages.get(&page) {
                let va_k = p2v((pfn as u64).saturating_mul(PAGE));
                let _ = frame_write_bytes_checked(mm::addr_to_ptr(va_k as usize), pg_off, &data[off..off + take]);
                if is_exec { sync_icache(va_k, PAGE); }
            } else if let Some(blk) = self.thp_blocks.get(&(page & !(HUGE_PAGE_SIZE - 1))) {
                let sub = ((page & (HUGE_PAGE_SIZE - 1)) / PAGE) as usize;
                let va_k = p2v((blk.base_pfn.saturating_add(sub) as u64).saturating_mul(PAGE));
                let _ = frame_write_bytes_checked(mm::addr_to_ptr(va_k as usize), pg_off, &data[off..off + take]);
                if is_exec { sync_icache(va_k, PAGE); }
            } else {
                return if off > 0 { Ok(off) } else { Err(vfs::errno::EFAULT) };
            }
            off += take;
        }
        Ok(off)
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn drop_inner(&mut self) {
        MM_REGISTRY.lock_irqsave().remove(&self.id);
        if self.file_mapped_pages > 0 && PAGE_CACHE_DIRTY_PAGES.load_relaxed() != 0 {
            sync_range(self, 0, TASK_SIZE, true);
        }
        if self.committed_pages > 0 {
            TOTAL_COMMITTED_PAGES.fetch_sub(self.committed_pages);
            self.committed_pages = 0;
        }
        let mut swap_vals: Vec<u64> = Vec::new();
        if !self.swap_pages.is_empty() {
            let mut it = self.swap_pages.iter();
            while let Some((_, &pte)) = it.next() {
                swap_vals.push(pte);
            }
            self.swap_pages.clear();
        }
        let mut swi: usize = 0;
        while swi < swap_vals.len() {
            swap_ref_dec_free(swap_vals[swi]);
            swi += 1;
        }
        self.vmas.clear();
        self.vma_table.clear();
        self.pages.drop_and_batch_free();
        self.ro_runs.clear();
        self.ro_run_pages = 0;
        self.file_mapped_pages = 0;
        self.zero_pages.clear();
        self.thp_subpages.clear();
        self.thp_blocks.clear();
        let a = self.hugetlb_priv_alloc.len() as u64;
        let r = self.hugetlb_priv_resv.len() as u64;
        if a > 0 || r > 0 { let _ = hugetlb_op(HugetlbOp::ReleasePriv(a, r)); }
        self.hugetlb_priv_alloc.clear();
        self.hugetlb_priv_resv.clear();
        if self.cg_charged_bytes > 0 && self.cg_owner_pid != 0 {
            crate::cgroup::uncharge_anon(self.cg_owner_pid, self.cg_charged_bytes);
            self.cg_charged_bytes = 0;
        }
        let root_pa = self.pt.root_pa();
        {
            let mut st = ASID_STATE.lock_irqsave_inv();
            // The ASID stays taken (in `asid_to_pa`) until the next rollover
            // flushes the TLB: this mm's entries may still be there. One kept
            // over a rollover lies ahead of the allocator, which would hand it
            // to a new process, and that would see this one's memory.
            let _ = st.borrow_mut().pa_to_tok.remove(&root_pa);
            let mut c: usize = 0;
            while c < crate::percpu::MAX_CPUS
                invariant
                    0 <= c <= crate::percpu::MAX_CPUS,
                    st@.spec_wf(),
            {
                if st.borrow().cpu_pa[c] == root_pa {
                    st.borrow_mut().cpu_pa[c] = 0;
                    st.borrow_mut().cpu_asid[c] = 0;
                }
                if CPU_ACTIVE_PA[c].load_relaxed() == root_pa {
                    CPU_ACTIVE_PA[c].store(0);
                    CPU_ACTIVE_GEN[c].store_relaxed(u64::MAX);
                }
                c += 1;
            }
            st.unlock();
        }
        // Free page-table levels iteratively (bottom up without recursive outside_fn).
        let (zb, znp, zva) = crate::memory::zone_geom();
        #[cfg(not(verus_keep_ghost))]
        {
            let mut stack: [(usize, usize); 32] = [(0usize, 0usize); 32];
            let mut sp: usize = 1;
            stack[0] = (self.pt.root, 0usize);
            let mut extra_stack: Vec<(usize, usize)> = Vec::new();
            let mut free_vas: [u64; 32] = [0u64; 32];
            let mut f_cnt: usize = 0;
            let mut children: [usize; 64] = [0usize; 64];
            while sp > 0 || !extra_stack.is_empty() {
                let (pfn, level) = if let Some(x) = extra_stack.pop() {
                    x
                } else {
                    sp -= 1;
                    stack[sp]
                };
                if level < 3 {
                    if znp > 0 {
                        let mut chunk: usize = 0;
                        while chunk < 8 {
                            let start = chunk * 64;
                            let cnt = self.pt.collect_table_children_geom_chunk(
                                zb, znp, zva, pfn, start, start + 64, &mut children,
                            );
                            let mut ci: usize = 0;
                            while ci < cnt {
                                let nxt = (children[ci], level + 1);
                                if sp < 32 {
                                    stack[sp] = nxt;
                                    sp += 1;
                                } else {
                                    extra_stack.push(nxt);
                                }
                                ci += 1;
                            }
                            chunk += 1;
                        }
                    } else {
                        collect_pt_children_slow(pfn, level, &mut extra_stack);
                    }
                }
                // Free `pfn` ONLY AFTER reading all of its child table entries above.
                free_vas[f_cnt] = p2v((pfn as u64).wrapping_mul(PAGE));
                f_cnt += 1;
                if f_cnt == 32 {
                    crate::memory::free_pages_batch_order0(&free_vas[..f_cnt]);
                    f_cnt = 0;
                }
            }
            if f_cnt > 0 {
                crate::memory::free_pages_batch_order0(&free_vas[..f_cnt]);
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            let mut stack: Vec<(usize, usize)> = Vec::with_capacity(64);
            let mut free_list: Vec<usize> = Vec::with_capacity(64);
            let mut children: [usize; 64] = [0usize; 64];
            stack.push((self.pt.root, 0usize));
            while let Some((pfn, level)) = stack.pop() {
                free_list.push(pfn);
                if level < 3 {
                    if znp > 0 {
                        let mut chunk: usize = 0;
                        while chunk < 8
                            invariant
                                0 <= chunk <= 8usize,
                                level < 3,
                            decreases 8usize - chunk,
                        {
                            let start = chunk * 64;
                            let cnt = self.pt.collect_table_children_geom_chunk(
                                zb, znp, zva, pfn, start, start + 64, &mut children,
                            );
                            let mut ci: usize = 0;
                            while ci < cnt
                                invariant
                                    0 <= ci <= cnt <= 64usize,
                                    level < 3,
                            {
                                stack.push((children[ci], level + 1));
                                ci += 1;
                            }
                            chunk += 1;
                        }
                    } else {
                        collect_pt_children_slow(pfn, level, &mut stack);
                    }
                }
            }
            let mut fi: usize = free_list.len();
            while fi > 0
                invariant
                    fi <= free_list@.len(),
            {
                fi -= 1;
                crate::memory::free_pages(p2v((free_list[fi] as u64).saturating_mul(PAGE)), 0);
            }
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn collect_pt_children_slow(pfn: usize, level: usize, out: &mut Vec<(usize, usize)>)
    requires
        level < 3,
{
    let mut tbl_buf = [0u8; 4096];
    let tbl_va = p2v((pfn as u64).saturating_mul(PAGE));
    crate::memory::read_virt_bytes(tbl_va, &mut tbl_buf);
    let mut i: usize = 0;
    while i < 512
        invariant
            0 <= i <= 512,
            level < 3,
        decreases 512usize - i,
    {
        let off = i * 8;
        let e = vops::u64_from_le([
            tbl_buf[off],
            tbl_buf[off + 1],
            tbl_buf[off + 2],
            tbl_buf[off + 3],
            tbl_buf[off + 4],
            tbl_buf[off + 5],
            tbl_buf[off + 6],
            tbl_buf[off + 7],
        ]);
        if (e & 3) == 3 {
            out.push((((e & 0x0000_ffff_ffff_f000) / PAGE) as usize, level + 1));
        }
        i += 1;
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Mm {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

pub fn root_of(m: &MmRef) -> u64 {
    m.tag()
}

// ---- the current address space (ARM64 16-bit hardware ASIDs + FEAT_TTCNP) ---------

/// Load `mm` into TTBR0 with its 16-bit hardware ASID (`[63:48]`) and `CnP` bit 0,
/// flushing TLB only on ASID generation rollover (`tlbi vmalle1is`).
pub fn activate(root_pa: Option<u64>) {
    if let Some(pa) = root_pa {
        if pa != 0 {
            let f = crate::sysreg::irq_save();
            let cpu = crate::percpu::this_cpu();
            if cpu < crate::percpu::MAX_CPUS {
                let gen = ASID_GEN_FAST.load_relaxed();
                if CPU_ACTIVE_PA[cpu].load_relaxed() == pa && CPU_ACTIVE_GEN[cpu].load_relaxed() == gen {
                    crate::sysreg::irq_restore(f);
                    return;
                }
            }
            crate::sysreg::irq_restore(f);
        }
    }
    let mut st = ASID_STATE.lock_irqsave_inv();
    let cpu = crate::percpu::this_cpu();
    let cnp = crate::mmu::has_cnp();
    let (val, rolled) = match root_pa {
        None => {
            if cpu < crate::percpu::MAX_CPUS {
                st.borrow_mut().cpu_pa[cpu] = 0;
                st.borrow_mut().cpu_asid[cpu] = 0;
                CPU_ACTIVE_PA[cpu].store(0);
                CPU_ACTIVE_GEN[cpu].store_relaxed(u64::MAX);
            }
            (crate::mmu::encode_ttbr0_cnp(0, crate::sched::empty_table_pa(), cnp), false)
        }
        Some(pa) => {
            let cur_gen = st.borrow().alloc.generation();
            let found = match st.borrow().pa_to_tok.get(&pa) {
                Some(&tok) if crate::mmu::is_same_asid_gen(tok, cur_gen) => crate::mmu::asid_of(tok),
                _ => 0u16,
            };
            let (a, r) = if found != 0 {
                (found, false)
            } else {
                let (tok, r) = asid_alloc_locked(st.borrow_mut(), pa);
                (crate::mmu::asid_of(tok), r)
            };
            let final_gen = st.borrow().alloc.generation();
            if cpu < crate::percpu::MAX_CPUS {
                st.borrow_mut().cpu_pa[cpu] = pa;
                st.borrow_mut().cpu_asid[cpu] = a;
                CPU_ACTIVE_PA[cpu].store(pa);
                CPU_ACTIVE_GEN[cpu].store_relaxed(final_gen);
            }
            (crate::mmu::encode_ttbr0_cnp(a, pa, cnp), r)
        }
    };
    let cur_ttbr0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadTtbr0El1, 0);
    if !rolled && cur_ttbr0 == val {
        st.unlock();
        return;
    }
    if rolled {
        let _ = crate::sysreg::cpu_op(
            crate::sysreg::CpuOp::WriteTtbr0El1(false),
            crate::mmu::encode_ttbr0_cnp(0, crate::sched::empty_table_pa(), cnp),
        );
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::TlbiVmalle1is, 0);
    }
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteTtbr0El1(false), val);
    st.unlock();
}

/// Detach this CPU from the boot identity-map `boot_l0` (`nG = 0`, 1 GiB blocks)
/// and invalidate all global + non-global TLB entries so stale 1 GiB identity entries
/// cannot conflict with per-process ASID user mappings.
pub fn detach_boot_ttbr0() {
    let mut st = ASID_STATE.lock_irqsave_inv();
    let cpu = crate::percpu::this_cpu();
    if cpu < crate::percpu::MAX_CPUS {
        st.borrow_mut().cpu_pa[cpu] = 0;
        st.borrow_mut().cpu_asid[cpu] = 0;
        CPU_ACTIVE_PA[cpu].store(0);
        CPU_ACTIVE_GEN[cpu].store_relaxed(u64::MAX);
    }
    let _ = crate::sysreg::cpu_op(
        crate::sysreg::CpuOp::WriteTtbr0El1(true),
        crate::mmu::encode_ttbr0_cnp(0, crate::sched::empty_table_pa(), crate::mmu::has_cnp()),
    );
    st.unlock();
}

/// A zeroed transfer buffer of up to `want` bytes. When free memory runs low it
/// asks for no more than the largest free block: evicting the page cache to
/// join pages into a larger one costs more than extra transfers.
pub fn io_buffer(want: usize) -> (v: Vec<u8>)
    ensures
        v@.len() <= want,
        want > 0 ==> v@.len() > 0,
        v@.len() == want || v@.len() >= 4096,
        want % 4096 == 0 ==> v@.len() % 4096 == 0,
{
    if want > 4096 && crate::memory::ZONE_FREE_PAGES.load_relaxed() <= 65536 {
        let max_ord = crate::memory::with_zone!(|z| mm::buddy::zone_max_free_order(z));
        let max_bytes: usize = if max_ord < 10 { 4096usize << max_ord } else { 4_194_304 };
        if max_bytes < want {
            proof {
                assert(max_ord < 10 ==> (4096usize << max_ord) % 4096 == 0 && (4096usize << max_ord) >= 4096) by (bit_vector);
            }
            return vops::vec_zeroed_upto(max_bytes);
        }
    }
    vops::vec_zeroed_upto(want)
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn populate_file_cache_chunk(
    f: &Arc<FileRef>,
    foff: u64,
    req_pages: usize,
    need_size_check: bool,
    count_majflt: bool,
    majflt_opt: Option<&AtomicU64Cell>,
) -> Result<bool, u32> {
    let fp = f.fs.sb_id();
    if PAGE_CACHE_TOTAL_SPACES.load_relaxed() != 0 && pc_inode_maybe_cached(fp, f.ino) {
        let pc_g = PAGE_CACHE.lock_irqsave();
        if let Some(sp) = pc_g.spaces.get(&(fp, f.ino)) {
            if sp.entries.get(&foff).is_some() {
                if count_majflt || req_pages <= 1 {
                    return Ok(false);
                }
                let last_foff = foff.saturating_add(((req_pages - 1) as u64).saturating_mul(4096u64));
                if sp.entries.get(&last_foff).is_some() {
                    return Ok(false);
                }
            }
        }
    }
    const PG64: u64 = 4096;
    const PG: usize = 4096;
    let mut cold_sz: Option<u64> = None;
    let max_ra_cap: usize = if crate::memory::ZONE_FREE_PAGES.load_relaxed() > 32768 {
        128usize
    } else {
        32usize
    };
    let mut ra_pages: usize = if req_pages < 1 {
        1usize
    } else if req_pages > max_ra_cap {
        max_ra_cap
    } else {
        req_pages
    };
    if need_size_check {
        let sz = match f.fs.getattr(f.ino) { Ok(a) => a.size, Err(_) => 0 };
        let aligned = sz.saturating_add(PG64 - 1) & !(PG64 - 1);
        if sz == 0 || foff >= aligned {
            return Err(crate::signal::SIGBUS);
        }
        cold_sz = Some(sz);
        let rem_b = sz.saturating_sub(foff);
        let p_rem_u64 = rem_b.saturating_add(PG64 - 1) / PG64;
        let lim = if p_rem_u64 < 1u64 {
            1usize
        } else if p_rem_u64 > (max_ra_cap as u64) {
            max_ra_cap
        } else {
            p_rem_u64 as usize
        };
        if ra_pages > lim {
            ra_pages = lim;
        }
    }
    let free_p = crate::memory::ZONE_FREE_PAGES.load_relaxed();
    if free_p <= 16384 {
        if count_majflt {
            // Reclaim keeps memory near this level while it is short, and a
            // read for each page would then make every fault wait for the disk.
            let cap: usize = if free_p > zone_watermarks().0 { 16 } else { 1 };
            if ra_pages > cap {
                ra_pages = cap;
            }
        } else {
            return Ok(false);
        }
    }
    let mut ra_buf = io_buffer(ra_pages * PG);
    let ra_len = ra_buf.len();
    ra_pages = ra_len / PG;
    let mut got_ra: usize = 0;
    let mut read_err: Option<i32> = None;
    let stalled = refault_begin(&f.fs, fp, f.ino, foff, ra_pages);
    {
        let ra_s: &mut [u8] = ra_buf.as_mut_slice();
        while got_ra < ra_s.len()
            invariant
                0 <= got_ra <= ra_s@.len(),
                ra_s@.len() == ra_len,
            decreases ra_s@.len() - got_ra,
        {
            let rem_l = ra_s.len() - got_ra;
            match f.fs.read(f.ino, foff.saturating_add(got_ra as u64), &mut ra_s[got_ra..]) {
                Ok(0) => break,
                Ok(n) => {
                    let step = if n < rem_l { n } else { rem_l };
                    if step == 0 { break; }
                    got_ra += step;
                }
                Err(e) => {
                    read_err = Some(e);
                    break;
                }
            }
        }
    }
    if stalled {
        crate::psi::memstall_leave();
    }
    if let Some(e) = read_err {
        if !count_majflt {
            return Ok(false);
        }
        // Out of memory is not an I/O error: reclaim and fault again.
        return Err(if e == vfs::errno::ENOMEM { SIG_OOM_RETRY } else { crate::signal::SIGBUS });
    }
    if got_ra > 0 && crate::syscall_fs::verify_fsverity_read(&f.fs, f.ino, foff, got_ra).is_err() {
        return if count_majflt { Err(crate::signal::SIGBUS) } else { Ok(false) };
    }
    if !count_majflt && got_ra == 0 {
        return Ok(false);
    }
    let n_pg_raw = if got_ra == 0 {
        1usize
    } else {
        (got_ra + (PG - 1)) / PG
    };
    let n_pg = if n_pg_raw > ra_pages { ra_pages } else { n_pg_raw };
    let mut ra_frames: Vec<Shared<Frame>> = Vec::with_capacity(n_pg);
    let mut built: usize = 0;
    while built < n_pg
        invariant
            0 <= built <= n_pg <= ra_pages <= 128usize,
            ra_frames@.len() == built,
            0 <= got_ra <= ra_len,
            ra_len == ra_pages * PG,
            ra_buf@.len() == ra_len,
        decreases n_pg - built,
    {
        let Some(fr_r) = Frame::new_uninit_file() else { break };
        let boff = built * PG;
        let avail = if got_ra > boff { got_ra - boff } else { 0usize };
        let take = if avail < PG { avail } else { PG };
        if take > 0 && boff <= ra_buf.len() && take <= ra_buf.len() - boff {
            fr_r.write_bytes(0, &ra_buf[boff..boff + take]);
        }
        if take < PG {
            fr_r.zero_tail(take);
        }
        ra_frames.push(Shared::new(fr_r));
        built += 1;
    }
    if built == 0 {
        return if count_majflt { Err(SIG_OOM_RETRY) } else { Ok(false) };
    }
    if count_majflt {
        let _ = VM_EVENTS.pgmajfault.fetch_add(1);
        if let Some(m) = majflt_opt {
            let _ = m.fetch_add_relaxed(1);
        }
    }
    let mut ev_frames: Vec<Shared<Frame>> = Vec::new();
    let mut ev_keys: Vec<(usize, Ino, u64)> = Vec::new();
    let mut ins_offs: Vec<u64> = Vec::with_capacity(built);
    {
        let mut pc_g = PAGE_CACHE.lock_irqsave();
        let pc = &mut *pc_g;
        pc_ensure_space(pc, fp, f.ino, &f.fs);
        if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
            if let Some(csz) = cold_sz {
                sp.cached_size = Some(csz);
            }
        }
        let mut qi: usize = 0;
        while qi < built
            invariant
                0 <= qi <= built == ra_frames@.len(),
            decreases built - qi,
        {
            let p_off = foff.saturating_add((qi as u64).saturating_mul(PG64));
            let mut was_new = false;
            if let Some(sp) = pc.spaces.get_mut(&(fp, f.ino)) {
                if let Some(ex) = sp.entries.get_mut(&p_off) {
                    ex.referenced = true;
                } else {
                    sp.entries.insert(p_off, PageCacheEntry {
                        frame: ra_frames[qi].clone(), dirty: false, referenced: true, active: false,
                    });
                    was_new = true;
                }
            }
            if was_new {
                pc.total_pages = pc.total_pages.saturating_add(1);
                pc.inactive_pages = pc.inactive_pages.saturating_add(1);
                pc_lru_push(pc, fp, f.ino, p_off, &mut ev_frames, &mut ev_keys);
                ins_offs.push(p_off);
            }
            qi += 1;
        }
    }
    if !ev_frames.is_empty() {
        vops::drop_val(ev_frames);
    }
    if !ev_keys.is_empty() || !ins_offs.is_empty() {
        let mut fcr = FILE_CACHE_RESIDENT.lock_irqsave();
        if !ev_keys.is_empty() {
            fcr.remove_keys(&ev_keys);
        }
        let mut ii: usize = 0;
        while ii < ins_offs.len()
            invariant 0 <= ii <= ins_offs@.len(),
            decreases ins_offs@.len() - ii,
        {
            fcr.insert(fp, f.ino, ins_offs[ii]);
            ii += 1;
        }
    }
    Ok(true)
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn populate_cold_file_io(
    req: ColdFileIoReq,
    majflt_opt: Option<&AtomicU64Cell>,
) -> Result<bool, u32> {
    populate_file_cache_chunk(&req.file, req.foff, req.ra_pages, req.need_size_check, true, majflt_opt)
}

pub fn populate_willneed_spans(spans: &Vec<WillneedSpan>) {
    if spans.is_empty() || crate::memory::ZONE_FREE_PAGES.load_relaxed() <= 16384 {
        return;
    }
    let max_chunk: usize = if crate::memory::ZONE_FREE_PAGES.load_relaxed() > 32768 {
        128usize
    } else {
        32usize
    };
    let mut si: usize = 0;
    while si < spans.len()
        invariant
            0usize <= si <= spans@.len(),
            max_chunk >= 1usize,
        decreases spans@.len() - si,
    {
        let sp = &spans[si];
        si += 1;
        let mut done: usize = 0;
        let tot = sp.pages;
        while done < tot
            invariant
                0usize <= done <= tot,
                max_chunk >= 1usize,
            decreases tot - done,
        {
            if crate::memory::ZONE_FREE_PAGES.load_relaxed() <= 16384 {
                return;
            }
            let rem = tot - done;
            let chunk = if rem > max_chunk { max_chunk } else { rem };
            let cur_foff = sp.foff.saturating_add((done as u64).saturating_mul(4096u64));
            let _ = populate_file_cache_chunk(&sp.file, cur_foff, chunk, done == 0, false, None);
            done += chunk;
        }
    }
}

enum UffdFaultAction {
    None,
    Missing(Shared<crate::uffd::UserfaultFd>, u64),
    Wp(Shared<crate::uffd::UserfaultFd>),
    Rwp(Shared<crate::uffd::UserfaultFd>, bool),
}

fn shmem_backing_page_present(f: &FileRef, foff: u64, is_hugetlb: bool) -> bool {
    let fp = f.fs.sb_id();
    if is_hugetlb {
        let hp_idx = foff / HUGE_PAGE_SIZE;
        return match HUGE_INODES.lock_irqsave().get(&(fp, f.ino)) {
            Some(e) => e.allocated.contains_key(&hp_idx),
            None => false,
        };
    }
    if PAGE_CACHE_TOTAL_SPACES.load_relaxed() != 0 && pc_inode_maybe_cached(fp, f.ino) {
        let in_pc = match PAGE_CACHE.lock_irqsave().spaces.get(&(fp, f.ino)) {
            Some(sp) => sp.entries.contains_key(&foff),
            None => false,
        };
        if in_pc {
            return true;
        }
    }
    match f.fs.seek_data(f.ino, foff) {
        Ok(d_off) => d_off == foff,
        Err(_) => false,
    }
}

/// Handle a fault at `addr` for the current process, reclaiming or invoking badness-scored
/// OOM killer + reap instead of ever returning SIGSEGV or panicking on OOM.
pub fn handle_fault(addr: u64, write: bool, exec: bool) -> Result<(), u32> {
    handle_fault_inner(addr, write, exec, false, false)
}

pub fn handle_fault_ex(addr: u64, write: bool, exec: bool, is_perm: bool) -> Result<(), u32> {
    handle_fault_inner(addr, write, exec, is_perm, true)
}

#[verifier::exec_allows_no_decreases_clause]
fn handle_fault_inner(addr: u64, write: bool, exec: bool, is_perm: bool, from_user: bool) -> Result<(), u32> {
    let addr = crate::uaccess::untagged_user_va(addr);
    let _ = VM_EVENTS.pgfault.fetch_add_relaxed(1);
    ensure_mm_hooks();
    let Some(proc_cur) = crate::process::current_process() else { return Err(crate::signal::SIGSEGV) };
    let mm = proc_cur.mm.lock_irqsave().clone();
    let page = page_down(addr);
    let pre_zeroed = !is_perm;
    // Pre-allocate an anonymous write-fault frame OUTSIDE `mm.lock()`.
    // Skip 4 KiB DC ZVA zeroing on hardware permission (COW) faults because the
    // full frame will immediately be overwritten from the shared parent frame.
    let mut pre_frame: Option<Shared<Frame>> = if write {
        let f_opt = if is_perm { Frame::new_uninit() } else { Frame::new_zeroed() };
        match f_opt {
            Some(f) => Some(Shared::new(f)),
            None => None,
        }
    } else {
        None
    };
    // Single-lock fast path when no userfaultfd event applies (99.999% of faults).
    let mut fast_oom = false;
    let mut fast_res: Option<Result<(), u32>> = None;
    let mut cold_io_req: Option<ColdFileIoReq> = None;
    let action = {
        let mut g = mm.lock();
        if !g.guard_pages.is_empty() && g.guard_pages.contains_key(&page) {
            fast_res = Some(Err(crate::signal::SIGSEGV));
            UffdFaultAction::None
        } else if !g.poisoned_pages.is_empty() && g.poisoned_pages.contains(&page) {
            fast_res = Some(Err(crate::signal::SIGBUS));
            UffdFaultAction::None
        } else {
            let mut try_normal_fault = true;
            let mut uffd_act = UffdFaultAction::None;
            let u_opt = match &g.uffd { Some(w) => w.upgrade(), None => None };
            if let Some(u) = u_opt {
                if let Some(v) = g.find(addr) {
                    let allow = !(write && (v.prot & PROT_WRITE) == 0)
                        && !(exec && (v.prot & PROT_EXEC) == 0)
                        && (write || exec || (v.prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) != 0);
                    if allow {
                        if !g.has_page(page) {
                            let minor_hit = if v.shared
                                && u.is_registered_mode(page, crate::uffd::UFFDIO_REGISTER_MODE_MINOR)
                            {
                                match &v.file {
                                    Some((ref f, off)) => shmem_backing_page_present(
                                        f,
                                        off.saturating_add(page.saturating_sub(v.start)),
                                        v.hugetlb,
                                    ),
                                    None => false,
                                }
                            } else {
                                false
                            };
                            if minor_hit {
                                try_normal_fault = false;
                                if u.has_sigbus() {
                                    fast_res = Some(Err(crate::signal::SIGBUS));
                                } else {
                                    uffd_act = UffdFaultAction::Missing(u, crate::uffd::UFFD_PAGEFAULT_FLAG_MINOR);
                                }
                            } else if u.is_registered_mode(page, crate::uffd::UFFDIO_REGISTER_MODE_MISSING) {
                                try_normal_fault = false;
                                if u.has_sigbus() {
                                    fast_res = Some(Err(crate::signal::SIGBUS));
                                } else {
                                    uffd_act = UffdFaultAction::Missing(u, 0);
                                }
                            }
                        } else if !g.uffd_rwp_pages.is_empty()
                            && g.uffd_rwp_pages.contains(&page)
                            && u.is_registered_mode(page, crate::uffd::UFFDIO_REGISTER_MODE_RWP)
                        {
                            if u.is_rwp_async() {
                                let _ = g.clear_uffd_rwp_page(page);
                            } else {
                                try_normal_fault = false;
                                if u.has_sigbus() {
                                    fast_res = Some(Err(crate::signal::SIGBUS));
                                } else {
                                    uffd_act = UffdFaultAction::Rwp(u, write);
                                }
                            }
                        } else if write && g.uffd_wp_pages.contains(&page) && u.is_registered_mode(page, crate::uffd::UFFDIO_REGISTER_MODE_WP) {
                            try_normal_fault = false;
                            if u.has_sigbus() {
                                fast_res = Some(Err(crate::signal::SIGBUS));
                            } else {
                                uffd_act = UffdFaultAction::Wp(u);
                            }
                        }
                    }
                }
            }
            if !try_normal_fault {
                uffd_act
            } else if (proc_cur.pending.load_relaxed() & (1u64 << (crate::signal::SIGKILL - 1))) != 0 {
                fast_res = Some(Err(crate::signal::SIGKILL));
                UffdFaultAction::None
            } else {
                let maj0 = proc_cur.majflt.load_relaxed();
                match g.fault_in_with(addr, write, exec, &mut pre_frame, pre_zeroed, proc_cur.pid, Some(&proc_cur.maxrss_kb), &mut cold_io_req, true) {
                    Ok(()) => {
                        if proc_cur.majflt.load_relaxed() == maj0 {
                            proc_cur.minflt.fetch_add_relaxed(1);
                        }
                        fast_res = Some(Ok(()));
                        UffdFaultAction::None
                    }
                    Err(SIG_COLD_IO_RETRY) => {
                        UffdFaultAction::None
                    }
                    Err(SIG_OOM_RETRY) => {
                        fast_oom = true;
                        UffdFaultAction::None
                    }
                    Err(e) => {
                        fast_res = Some(Err(e));
                        UffdFaultAction::None
                    }
                }
            }
        }
    };
    if let Some(req) = vops::mem_replace(&mut cold_io_req, None) {
        match populate_cold_file_io(req, Some(&proc_cur.majflt)) {
            Ok(did_io) => {
                let retry_res = {
                    let mut g = mm.lock();
                    let mut no_cold: Option<ColdFileIoReq> = None;
                    g.fault_in_with(addr, write, exec, &mut pre_frame, pre_zeroed, proc_cur.pid, Some(&proc_cur.maxrss_kb), &mut no_cold, false)
                };
                match retry_res {
                    Ok(()) => {
                        if !did_io {
                            proc_cur.minflt.fetch_add_relaxed(1);
                        }
                        fast_res = Some(Ok(()));
                    }
                    Err(SIG_OOM_RETRY) => {
                        fast_oom = true;
                    }
                    Err(e) => {
                        fast_res = Some(Err(e));
                    }
                }
            }
            Err(SIG_OOM_RETRY) => {
                fast_oom = true;
            }
            Err(e) => {
                fast_res = Some(Err(e));
            }
        }
    }
    vfs::vops::drop_val(pre_frame);
    if let Some(r) = fast_res {
        if r.is_ok() {
            handle_cgroup_mem_high();
        }
        return r;
    }
    let _ = fast_oom;
    match action {
        UffdFaultAction::Missing(u, extra) => return u.handle_missing_fault(page, write, extra, from_user),
        UffdFaultAction::Wp(u) => return u.handle_wp_fault(page, from_user),
        UffdFaultAction::Rwp(u, is_write) => return u.handle_rwp_fault(page, is_write, from_user),
        UffdFaultAction::None => {}
    }

    let mut oom_stalls: usize = 0;
    let mut no_progress: usize = 0;
    let mut total_iters: usize = 0;
    let mut wait_iters: usize = 0;
    while total_iters < 512 && oom_stalls < 16 {
        if crate::signal::fatal_pending_for_current() {
            return Err(crate::signal::SIGKILL);
        }
        let res = {
            let mut g = mm.lock();
            g.fault_in(addr, write, exec)
        };
        match res {
            Ok(()) => {
                handle_cgroup_mem_high();
                return Ok(());
            }
            Err(SIG_OOM_RETRY) => {
                let (min_rsv, _low_wmark, high_wmark) = zone_watermarks();
                let cur_free = crate::memory::ZONE_FREE_PAGES.load();
                let raw_need = high_wmark.saturating_sub(cur_free);
                let need = if raw_need < 1024 { 1024 } else if raw_need > 4096 { 4096 } else { raw_need };
                if RECLAIM_IN_PROGRESS.load_relaxed() {
                    wait_iters = wait_iters.saturating_add(1);
                    if wait_iters > 4096 {
                        total_iters = total_iters.saturating_add(1);
                    }
                    crate::time::sleep_ns(1_000_000);
                    continue;
                }
                total_iters = total_iters.saturating_add(1);
                let reclaimed = reclaim_pages(need);
                let compacted = compact_zone();
                if crate::memory::ZONE_FREE_PAGES.load() > min_rsv {
                    oom_stalls = 0;
                    no_progress = 0;
                    total_iters = 0;
                    wait_iters = 0;
                    continue;
                }
                if reclaimed >= 32 || compacted > 0 {
                    oom_stalls = 0;
                    no_progress = 0;
                    continue;
                }
                // One round that frees nothing proves little: another thread
                // may have been the one reclaiming, or held the locks, and
                // freed pages may sit in the per-CPU lists. Linux kills after
                // MAX_RECLAIM_RETRIES (16) rounds in a row.
                if no_progress < 16 {
                    no_progress += 1;
                    crate::memory::drain_all_pcp();
                    crate::time::sleep_ns(1_000_000);
                    continue;
                }
                no_progress = 0;
                // Badness-scored OOM killer: pick highest-scoring killable process (never PID 1, adj == -1000).
                let totalpages = (crate::memory::total_kb() as u64) / 4;
                let cur_pid = match crate::process::current_process() { Some(p) => p.pid, None => 0 };
                let mut procs: Vec<Arc<crate::process::Process>> = Vec::new();
                {
                    let pg = crate::process::PROCS.lock_irqsave();
                    let mut pit = pg.iter();
                    while let Some((_, p)) = pit.next() {
                        procs.push(p.clone());
                    }
                }
                let mut best: Option<(u64, Arc<crate::process::Process>)> = None;
                let mut any_dying = false;
                let mut pi: usize = 0;
                while pi < procs.len() {
                    let p = procs[pi].clone();
                    pi += 1;
                    if p.pid <= 1 || p.exiting.load() || p.zombie.load() {
                        continue;
                    }
                    if (p.pending.load() & (1u64 << (crate::signal::SIGKILL - 1))) != 0 {
                        any_dying = true;
                        continue;
                    }
                    let adj = p.oom_score_adj.load();
                    let p_mm = p.mm.lock_irqsave().clone();
                    let (rss, swp, pt) = if p.pid != cur_pid {
                        if let Some(g) = p_mm.try_lock() {
                            (g.resident_pages() as u64, g.swap_pages.len() as u64, g.pt.tables as u64)
                        } else {
                            (p.maxrss_kb.load() / 4, 0, 1)
                        }
                    } else {
                        let g = mm.lock();
                        (g.resident_pages() as u64, g.swap_pages.len() as u64, g.pt.tables as u64)
                    };
                    if let Some(score) = calc_oom_badness(p.pid, rss, swp, pt, adj, totalpages) {
                        let better = match best { None => true, Some((b, _)) => score > b };
                        if better {
                            best = Some((score, p));
                        }
                    }
                }
                if any_dying {
                    wait_iters = wait_iters.saturating_add(1);
                    if wait_iters > 4096 {
                        total_iters = total_iters.saturating_add(1);
                    }
                    crate::time::sleep_ns(2_000_000);
                    continue;
                }
                if crate::memory::ZONE_FREE_PAGES.load() > min_rsv {
                    oom_stalls = 0;
                    total_iters = 0;
                    wait_iters = 0;
                    continue;
                }
                oom_stalls += 1;
                let Some((best_score, victim)) = best else {
                    return Err(crate::signal::SIGKILL);
                };
                {
                    let vname = victim.comm.lock_irqsave().clone();
                    let (free_kb, _) = crate::memory::meminfo();
                    let mut ln = crate::console::KLine::new();
                    ln.push_str("Out of memory: Killed process ");
                    ln.push_dec_u64(victim.pid as u64);
                    ln.push_str(" (");
                    ln.push_str(vname.as_str());
                    ln.push_str(") score=");
                    ln.push_dec_u64(best_score);
                    ln.push_str(" free=");
                    ln.push_dec_u64(free_kb as u64);
                    ln.push_str("kB");
                    ln.print_line();
                }
                crate::signal::send_process(&victim, crate::signal::SIGKILL);
                if victim.pid == cur_pid {
                    return Err(crate::signal::SIGKILL);
                }
                // Immediate OOM reap of victim's private frames in fixed stack batches (zero heap allocation).
                let v_mm = victim.mm.lock_irqsave().clone();
                if let Some(mut vg) = v_mm.try_lock() {
                    let mut batch = [0u64; 64];
                    let mut cursor: u64 = 0;
                    loop {
                        let (scan, sc_n) = vg.pages.collect_keys_from(cursor);
                        if sc_n == 0 { break; }
                        let mut n = 0usize;
                        let mut pki: usize = 0;
                        while pki < sc_n
                            invariant
                                0 <= pki <= sc_n <= 64,
                                n <= 64,
                                scan@.len() == 64,
                                batch@.len() == 64,
                            decreases sc_n - pki,
                        {
                            let va = scan[pki];
                            pki += 1;
                            let priv_anon = match vg.find(va) {
                                Some(v) => !v.shared && v.special.is_none() && v.file.is_none(),
                                None => false,
                            };
                            if priv_anon && n < 64 {
                                batch[n] = va;
                                n += 1;
                            }
                        }
                        let last_va = scan[sc_n - 1];
                        let mut bi: usize = 0;
                        while bi < n
                            invariant
                                0 <= bi <= n,
                                n <= 64,
                                batch@.len() == 64,
                            decreases n - bi,
                        {
                            vg.unmap_frame(batch[bi]);
                            bi += 1;
                        }
                        if last_va >= u64::MAX - PAGE { break; }
                        let next_c = last_va.saturating_add(PAGE);
                        if next_c <= cursor { break; }
                        cursor = next_c;
                    }
                    loop {
                        let b_opt = match vg.thp_blocks.keys().next() { Some(&b) => Some(b), None => None };
                        let Some(b) = b_opt else { break };
                        let mut ti: u64 = 0;
                        while ti < 512u64 { vg.unmap_frame(b.saturating_add(ti * PAGE)); ti += 1; }
                    }
                    loop {
                        let mut n = 0usize;
                        {
                            let mut it = vg.thp_subpages.keys();
                            while let Some(&va) = it.next()
                                invariant
                                    n <= 64,
                                    batch@.len() == 64,
                            {
                                if n == 64 { break; }
                                batch[n] = va;
                                n += 1;
                            }
                        }
                        if n == 0 { break; }
                        let mut bi: usize = 0;
                        while bi < n
                            invariant
                                0 <= bi <= n,
                                n <= 64,
                                batch@.len() == 64,
                        {
                            vg.unmap_frame(batch[bi]);
                            bi += 1;
                        }
                    }
                    loop {
                        let mut n = 0usize;
                        {
                            let mut it = vg.zero_pages.keys();
                            while let Some(&va) = it.next()
                                invariant
                                    n <= 64,
                                    batch@.len() == 64,
                            {
                                if n == 64 { break; }
                                batch[n] = va;
                                n += 1;
                            }
                        }
                        if n == 0 { break; }
                        let mut bi: usize = 0;
                        while bi < n
                            invariant
                                0 <= bi <= n,
                                n <= 64,
                                batch@.len() == 64,
                        {
                            vg.unmap_frame(batch[bi]);
                            bi += 1;
                        }
                    }
                    vfs::vops::drop_val(vg);
                    let _ = compact_zone();
                } else {
                    crate::time::sleep_ns(1_000_000);
                };
            }
            Err(sig) => return Err(sig),
        }
    }
    Err(crate::signal::SIGKILL)
}

pub fn user_fault(regs: &mut PtRegs, far: u64, esr: u64) {
    let exec = (esr >> 26) == 0x20;
    let is_cm = (esr & (1 << 8)) != 0;
    let write = !exec && !is_cm && (esr & (1 << 6)) != 0;
    let is_perm = !exec && (esr & 0x3cu64) == 0x0cu64;
    if let Err(sig) = handle_fault_ex(far, write, exec, is_perm) {
        if !crate::signal::fatal_pending_for_current() {
            let mut code: i32 = 0;
            if sig == crate::signal::SIGSEGV {
                if let Some(p) = crate::process::current_process() {
                    let mm = p.mm.lock_irqsave().clone();
                    let g = mm.lock();
                    if let Some(v) = g.find(far) {
                        let want = if exec {
                            PROT_EXEC
                        } else if write {
                            PROT_WRITE
                        } else {
                            PROT_READ | PROT_WRITE | PROT_EXEC
                        };
                        if (v.prot & want) == 0 {
                            code = 2;
                        }
                    }
                }
            }
            crate::signal::force_with_esr(regs, sig, far, esr, code);
        }
    }
}

pub fn fp_trap(_regs: &mut PtRegs) {
    enable_fp();
}

pub fn enable_fp() {
    let v = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadCpacrEl1, 0) | (3 << 20);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteCpacrEl1, v);
    crate::sysreg::isb();
}

} // verus!
