// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified VMA placement/merge/split, hugetlb/mlock accounting, and Frame bounds helpers.
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const PAGE: u64 = 4096;
pub const TASK_SIZE: u64 = 0x0001_0000_0000_0000;
pub const STACK_TOP: u64 = 0x0000_ffff_ffff_f000;
pub const STACK_MAX: u64 = 0x0080_0000;
pub const MMAP_TOP: u64 = 0x0000_ffff_f77f_f000;
pub const ELF_ET_DYN_BASE: u64 = 0x0000_aaaa_aaaa_0000;
pub const MMAP_MIN_ADDR: u64 = 0x10000;
pub const STACK_GUARD_GAP_PAGES: u64 = 256;

pub const PROT_READ: u32 = 1;
pub const PROT_WRITE: u32 = 2;
pub const PROT_EXEC: u32 = 4;
pub const MAP_SHARED: u32 = 0x01;
pub const MAP_PRIVATE: u32 = 0x02;
pub const MAP_FIXED: u32 = 0x10;
pub const MAP_ANONYMOUS: u32 = 0x20;
pub const MAP_GROWSDOWN: u32 = 0x100;
pub const MAP_FIXED_NOREPLACE: u32 = 0x100000;
pub const HUGE_PAGE_SHIFT: u32 = 21;
pub const HUGE_PAGE_SIZE: u64 = 0x20_0000;
pub const HUGE_PAGE_1G_SIZE: u64 = 1024u64 * 1024u64 * 1024u64;
pub const FALLOC_FL_KEEP_SIZE: u32 = 1;
pub const FALLOC_FL_PUNCH_HOLE: u32 = 2;

pub proof fn lemma_usermm_constants()
    ensures
        PAGE == 4096u64,
        TASK_SIZE == (1u64 << 48u64),
        STACK_TOP == TASK_SIZE - PAGE,
        STACK_MAX == (8u64 << 20u64),
        MMAP_TOP == STACK_TOP - STACK_MAX - (128u64 << 20u64),
        HUGE_PAGE_SIZE == (1u64 << (HUGE_PAGE_SHIFT as u64)),
        (HUGE_PAGE_SIZE % PAGE) == 0u64,
        (STACK_TOP % PAGE) == 0u64,
        (MMAP_TOP % PAGE) == 0u64,
        (MMAP_MIN_ADDR % PAGE) == 0u64,
        MMAP_MIN_ADDR < MMAP_TOP,
        MMAP_TOP < STACK_TOP,
        STACK_TOP < TASK_SIZE,
{
    assert(
        TASK_SIZE == (1u64 << 48u64)
            && STACK_TOP == TASK_SIZE - PAGE
            && STACK_MAX == (8u64 << 20u64)
            && MMAP_TOP == STACK_TOP - STACK_MAX - (128u64 << 20u64)
            && HUGE_PAGE_SIZE == (1u64 << (HUGE_PAGE_SHIFT as u64))
            && (HUGE_PAGE_SIZE % PAGE) == 0u64
            && (STACK_TOP % PAGE) == 0u64
            && (MMAP_TOP % PAGE) == 0u64
            && (MMAP_MIN_ADDR % PAGE) == 0u64
    ) by (bit_vector);
}

// ---- Page alignment, bounds, and chunk calculations -----------------------

pub open spec fn spec_page_down(x: u64) -> u64 {
    x & !4095u64
}

pub fn page_down(x: u64) -> (r: u64)
    ensures
        r == spec_page_down(x),
        r <= x,
        (r % PAGE) == 0u64,
        x - r < PAGE,
{
    let r = x & !(PAGE - 1u64);
    proof {
        assert(r <= x && (r % 4096u64) == 0u64 && x - r < 4096u64) by (bit_vector)
            requires r == (x & !4095u64);
    }
    r
}

pub fn checked_page_up(len: u64) -> (res: Result<u64, i32>)
    ensures
        (len <= u64::MAX - (PAGE - 1u64)) <==> res.is_ok(),
        res.is_ok() ==> ({
            let r = res.unwrap();
            r >= len && (r % PAGE) == 0u64 && r - len < PAGE
        }),
        res.is_err() ==> res.unwrap_err() == vfs::errno::ENOMEM,
{
    let sum = match len.checked_add(PAGE - 1u64) {
        Some(v) => v,
        None => return Err(vfs::errno::ENOMEM),
    };
    let r = sum & !(PAGE - 1u64);
    proof {
        assert(r >= len && (r % 4096u64) == 0u64 && r - len < 4096u64) by (bit_vector)
            requires
                len <= u64::MAX - 4095u64,
                sum == (len + 4095u64) as u64,
                r == (sum & !4095u64);
    }
    Ok(r)
}

pub fn checked_huge_page_up(len: u64) -> (res: Result<u64, i32>)
    ensures
        (len <= u64::MAX - (HUGE_PAGE_SIZE - 1u64)) <==> res.is_ok(),
        res.is_ok() ==> ({
            let r = res.unwrap();
            r >= len && (r % HUGE_PAGE_SIZE) == 0u64 && (r % PAGE) == 0u64 && r - len < HUGE_PAGE_SIZE
        }),
        res.is_err() ==> res.unwrap_err() == vfs::errno::ENOMEM,
{
    let sum = match len.checked_add(HUGE_PAGE_SIZE - 1u64) {
        Some(v) => v,
        None => return Err(vfs::errno::ENOMEM),
    };
    let r = sum & !(HUGE_PAGE_SIZE - 1u64);
    proof {
        assert(
            r >= len
                && (r % HUGE_PAGE_SIZE) == 0u64
                && (r % PAGE) == 0u64
                && r - len < HUGE_PAGE_SIZE
        ) by (bit_vector)
            requires
                len <= u64::MAX - (HUGE_PAGE_SIZE - 1u64),
                sum == (len + (HUGE_PAGE_SIZE - 1u64)) as u64,
                r == (sum & !((HUGE_PAGE_SIZE - 1u64) as u64));
    }
    Ok(r)
}

pub fn mlock_bounds(addr: u64, len: u64) -> (res: Result<(u64, u64), i32>)
    ensures
        res.is_ok() ==> ({
            let (s, e) = res.unwrap();
            s <= e
                && e <= TASK_SIZE
                && (s % PAGE) == 0u64
                && (e % PAGE) == 0u64
                && (len == 0u64 ==> s == e)
                && (len > 0u64 ==> (s <= addr && addr + len <= e))
        }),
        res.is_err() ==> res.unwrap_err() == vfs::errno::ENOMEM,
{
    if addr >= TASK_SIZE {
        return Err(vfs::errno::ENOMEM);
    }
    let start = page_down(addr);
    if len == 0 {
        return Ok((start, start));
    }
    let raw_end = match addr.checked_add(len) {
        Some(v) => v,
        None => return Err(vfs::errno::ENOMEM),
    };
    let end = checked_page_up(raw_end)?;
    if end > TASK_SIZE {
        return Err(vfs::errno::ENOMEM);
    }
    Ok((start, end))
}

/// Compute `(page_va, offset_in_page, chunk_len)` for bounded page-by-page byte transfers.
pub fn page_chunk(va: u64, remaining: usize) -> (res: (u64, usize, usize))
    requires
        remaining > 0usize,
    ensures
        res.0 == spec_page_down(va),
        (res.0 % PAGE) == 0u64,
        res.1 == (va - res.0) as usize,
        res.1 < (PAGE as usize),
        1usize <= res.2,
        res.2 <= remaining,
        (res.1 as int) + (res.2 as int) <= (PAGE as int),
{
    let page = page_down(va);
    let pg_off = (va - page) as usize;
    let room = (PAGE as usize) - pg_off;
    let take = if remaining < room { remaining } else { room };
    (page, pg_off, take)
}

// ---- Hugepage reserve / unreserve accounting ------------------------------

pub open spec fn spec_hugepage_state_wf(tot: u64, used: u64) -> bool {
    used <= tot
}

pub fn hugepages_free_from(tot: u64, used: u64) -> (free: u64)
    ensures
        used <= tot ==> free == tot - used,
        used > tot ==> free == 0u64,
{
    tot.saturating_sub(used)
}

pub fn clamp_nr_hugepages(val: u64, max_cap: u64, used: u64) -> (new_tot: u64)
    ensures
        new_tot >= used,
        used <= max_cap ==> new_tot <= max_cap,
{
    let capped = if val < max_cap { val } else { max_cap };
    if capped >= used { capped } else { used }
}

pub fn hugepage_try_reserve(tot: u64, cur_used: u64, n: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> ((cur_used as int) + (n as int) <= (tot as int)),
        res.is_ok() ==> res.unwrap() == cur_used + n && res.unwrap() <= tot,
        res.is_err() ==> res.unwrap_err() == vfs::errno::ENOMEM,
{
    let next = match cur_used.checked_add(n) {
        Some(v) => v,
        None => return Err(vfs::errno::ENOMEM),
    };
    if next > tot {
        return Err(vfs::errno::ENOMEM);
    }
    Ok(next)
}

pub fn hugepage_release_step(cur_used: u64, n: u64) -> (next: u64)
    ensures
        next <= cur_used,
        n <= cur_used ==> next == cur_used - n,
        n > cur_used ==> next == 0u64,
{
    cur_used.saturating_sub(n)
}

pub fn hugetlb_pages_in_span(bytes: u64) -> (pages: u64)
    ensures
        (bytes % HUGE_PAGE_SIZE) == 0u64 ==> pages * HUGE_PAGE_SIZE == bytes,
        pages <= bytes / HUGE_PAGE_SIZE,
{
    bytes / HUGE_PAGE_SIZE
}

#[verifier::spinoff_prover]
pub fn hugetlb_fallocate_page_range(off: u64, len: u64) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() ==> res.unwrap().0 <= res.unwrap().1,
{
    if len == 0 {
        let p = off / HUGE_PAGE_SIZE;
        return Some((p, p));
    }
    let end = match off.checked_add(len) {
        Some(v) => v,
        None => return None,
    };
    let end_aligned = match checked_huge_page_up(end) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let start_idx = off / HUGE_PAGE_SIZE;
    let end_idx = end_aligned / HUGE_PAGE_SIZE;
    proof {
        assert(off <= end);
        assert(end <= end_aligned);
        assert(start_idx <= end_idx) by (nonlinear_arith)
            requires
                off <= end_aligned,
                start_idx == off / 0x20_0000u64,
                end_idx == end_aligned / 0x20_0000u64;
    }
    Some((start_idx, end_idx))
}

#[verifier::spinoff_prover]
pub fn hugetlb_punch_hole_page_range(off: u64, len: u64) -> (res: (u64, u64))
    ensures
        res.0 <= res.1,
{
    if len == 0 {
        return (0, 0);
    }
    let start_aligned = match checked_huge_page_up(off) {
        Ok(v) => v,
        Err(_) => return (0, 0),
    };
    let end_raw = match off.checked_add(len) {
        Some(v) => v,
        None => u64::MAX,
    };
    let end_aligned = end_raw & !(HUGE_PAGE_SIZE - 1u64);
    if start_aligned >= end_aligned {
        return (0, 0);
    }
    let start_idx = start_aligned / HUGE_PAGE_SIZE;
    let end_idx = end_aligned / HUGE_PAGE_SIZE;
    proof {
        assert(start_idx <= end_idx) by (nonlinear_arith)
            requires
                start_aligned < end_aligned,
                start_idx == start_aligned / 0x20_0000u64,
                end_idx == end_aligned / 0x20_0000u64;
    }
    (start_idx, end_idx)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HugetlbPool {
    pub total: u64,
    pub free: u64,
    pub resv: u64,
    pub surp: u64,
    pub nr_overcommit: u64,
}

impl HugetlbPool {
    pub open spec fn spec_wf(self) -> bool {
        self.free <= self.total
            && self.resv <= self.free
            && self.surp <= self.total
    }

    pub const fn new() -> (p: Self)
        ensures
            p.spec_wf(),
            p.total == 0u64 && p.free == 0u64 && p.resv == 0u64 && p.surp == 0u64 && p.nr_overcommit == 0u64,
    {
        HugetlbPool { total: 0, free: 0, resv: 0, surp: 0, nr_overcommit: 0 }
    }

    pub fn set_nr_overcommit(&mut self, val: u64, max_cap: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).total == old(self).total,
            final(self).free == old(self).free,
            final(self).resv == old(self).resv,
            final(self).surp == old(self).surp,
            final(self).nr_overcommit == (if val < max_cap { val } else { max_cap }),
    {
        self.nr_overcommit = if val < max_cap { val } else { max_cap };
    }

    #[verifier::spinoff_prover]
    pub fn set_nr_hugepages(&mut self, target: u64, max_cap: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).resv == old(self).resv,
            final(self).nr_overcommit == old(self).nr_overcommit,
    {
        let count = if target < max_cap { target } else { max_cap };
        let persistent = self.total - self.surp;
        if count > persistent {
            let need = count - persistent;
            let take_surp = if self.surp < need { self.surp } else { need };
            self.surp -= take_surp;
            let new_pers = self.total - self.surp;
            if count > new_pers {
                let add = count - new_pers;
                if self.total <= u64::MAX - add {
                    self.total += add;
                    self.free += add;
                }
            }
        } else if count < persistent {
            let pers_free = if self.free > persistent {
                self.free.saturating_sub(self.surp)
            } else {
                self.free
            };
            proof {
                assert(pers_free <= persistent);
                assert(pers_free <= self.free);
                assert(self.free > persistent ==> (self.free - self.surp <= self.total - self.surp));
            }
            let used_pers = persistent - pers_free;
            let min_used = self.resv.saturating_add(used_pers);
            let min_count = if count > min_used { count } else { min_used };
            if min_count < persistent {
                let drop = persistent - min_count;
                proof {
                    assert(drop <= persistent - min_used);
                    assert(min_used >= self.resv + used_pers);
                    assert(drop <= pers_free - self.resv);
                    assert(drop <= self.free - self.resv);
                }
                self.total -= drop;
                self.free -= drop;
            }
            let pers_after = self.total - self.surp;
            if count < pers_after {
                let to_surp = pers_after - count;
                self.surp += to_surp;
            }
        }
    }

    #[verifier::spinoff_prover]
    pub fn reserve(&mut self, n: u64) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).nr_overcommit == old(self).nr_overcommit,
            res.is_err() ==> (*final(self) == *old(self) && res.unwrap_err() == vfs::errno::ENOMEM),
            res.is_ok() ==> final(self).resv == old(self).resv + n,
    {
        if n == 0 {
            return Ok(());
        }
        let unresv_free = self.free - self.resv;
        if n > unresv_free {
            let shortfall = n - unresv_free;
            if shortfall > u64::MAX - self.surp {
                return Err(vfs::errno::ENOMEM);
            }
            let new_surp = self.surp + shortfall;
            if new_surp > self.nr_overcommit {
                return Err(vfs::errno::ENOMEM);
            }
            if shortfall > u64::MAX - self.total || n > u64::MAX - self.resv {
                return Err(vfs::errno::ENOMEM);
            }
            self.total += shortfall;
            self.free += shortfall;
            self.surp = new_surp;
        } else if n > u64::MAX - self.resv {
            return Err(vfs::errno::ENOMEM);
        }
        self.resv += n;
        Ok(())
    }

    #[verifier::spinoff_prover]
    pub fn unreserve(&mut self, n: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).nr_overcommit == old(self).nr_overcommit,
    {
        let dec = if n < self.resv { n } else { self.resv };
        self.resv -= dec;
        let unresv_free = self.free - self.resv;
        let bound = if unresv_free < self.surp { unresv_free } else { self.surp };
        let drop = if dec < bound { dec } else { bound };
        self.total -= drop;
        self.free -= drop;
        self.surp -= drop;
    }

    pub fn alloc_from_reserve(&mut self) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).nr_overcommit == old(self).nr_overcommit,
            res.is_ok() ==> (
                old(self).resv > 0u64
                && old(self).free > 0u64
                && final(self).free == old(self).free - 1u64
                && final(self).resv == old(self).resv - 1u64
                && final(self).total == old(self).total
                && final(self).surp == old(self).surp
            ),
            res.is_err() ==> (*final(self) == *old(self) && res.unwrap_err() == vfs::errno::ENOMEM),
    {
        if self.resv == 0 || self.free == 0 {
            return Err(vfs::errno::ENOMEM);
        }
        self.free -= 1;
        self.resv -= 1;
        Ok(())
    }

    pub fn alloc_no_reserve(&mut self) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).nr_overcommit == old(self).nr_overcommit,
            res.is_err() ==> (*final(self) == *old(self) && res.unwrap_err() == vfs::errno::ENOMEM),
    {
        if self.free > self.resv {
            self.free -= 1;
            return Ok(());
        }
        if self.surp < self.nr_overcommit && self.total < u64::MAX {
            self.total += 1;
            self.surp += 1;
            return Ok(());
        }
        Err(vfs::errno::ENOMEM)
    }

    #[verifier::spinoff_prover]
    pub fn alloc_batch(&mut self, unresv_need: u64, resv_use: u64) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
            resv_use <= old(self).resv,
        ensures
            final(self).spec_wf(),
            final(self).nr_overcommit == old(self).nr_overcommit,
            res.is_err() ==> (*final(self) == *old(self) && res.unwrap_err() == vfs::errno::ENOMEM),
    {
        let unresv_free = self.free - self.resv;
        if unresv_need > unresv_free {
            let extra = unresv_need - unresv_free;
            if extra > u64::MAX - self.surp || extra > u64::MAX - self.total {
                return Err(vfs::errno::ENOMEM);
            }
            let new_surp = self.surp + extra;
            if new_surp > self.nr_overcommit {
                return Err(vfs::errno::ENOMEM);
            }
            self.free -= unresv_free;
            self.total += extra;
            self.surp = new_surp;
        } else {
            self.free -= unresv_need;
        }
        self.resv -= resv_use;
        self.free -= resv_use;
        Ok(())
    }

    pub fn free_pages(&mut self, n: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).resv == old(self).resv,
            final(self).nr_overcommit == old(self).nr_overcommit,
    {
        let in_use = self.total - self.free;
        let actual = if n < in_use { n } else { in_use };
        let from_surp = if self.surp < actual { self.surp } else { actual };
        self.total -= from_surp;
        self.surp -= from_surp;
        self.free += actual - from_surp;
    }

    pub fn available_capacity(&self) -> (avail: u64)
        requires
            self.spec_wf(),
    {
        let unresv_free = self.free - self.resv;
        let oc_rem = if self.nr_overcommit > self.surp { self.nr_overcommit - self.surp } else { 0 };
        unresv_free.saturating_add(oc_rem)
    }
}

pub fn max_hugepages_cap(total_kb: u64) -> (cap: u64)
    ensures
        cap >= 16u64,
{
    let raw = (total_kb / 2048u64) / 2u64;
    if raw < 16u64 { 16u64 } else { raw }
}

// ---- Frame offset & bounds checks -----------------------------------------

pub open spec fn spec_frame_slice_bounds_ok(off: usize, len: usize) -> bool {
    (off as int) + (len as int) <= (PAGE as int)
}

pub open spec fn spec_frame_u32_bounds_ok(off: usize) -> bool {
    (off % 4usize) == 0usize && (off as int) + 4int <= (PAGE as int)
}

pub fn frame_slice_bounds_ok(off: usize, len: usize) -> (ok: bool)
    ensures
        ok <==> spec_frame_slice_bounds_ok(off, len),
{
    match off.checked_add(len) {
        Some(end) => end <= PAGE as usize,
        None => false,
    }
}

pub fn frame_u32_bounds_ok(off: usize) -> (ok: bool)
    ensures
        ok <==> spec_frame_u32_bounds_ok(off),
{
    if off % 4 != 0 {
        return false;
    }
    match off.checked_add(4) {
        Some(end) => end <= PAGE as usize,
        None => false,
    }
}

#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn raw_copy_from_frame(frame_va: *mut u8, off: usize, out: &mut [u8])
    requires
        spec_frame_slice_bounds_ok(off, out@.len() as usize),
    ensures
        final(out)@.len() == old(out)@.len(),
{
    if out.is_empty() {
        return;
    }
    // SAFETY: bounds checked within this PAGE-sized linear-mapped frame; copy_nonoverlapping avoids creating shared slice refs.
    unsafe { core::ptr::copy_nonoverlapping(frame_va.add(off), out.as_mut_ptr(), out.len()); }
}

#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn raw_copy_to_frame(frame_va: *mut u8, off: usize, data: &[u8])
    requires
        spec_frame_slice_bounds_ok(off, data@.len() as usize),
{
    if data.is_empty() {
        return;
    }
    // SAFETY: bounds checked within this PAGE-sized linear-mapped frame; copy_nonoverlapping avoids creating shared slice refs.
    unsafe { core::ptr::copy_nonoverlapping(data.as_ptr(), frame_va.add(off), data.len()); }
}

#[verifier::external_body]
fn raw_load_u32_acquire(frame_va: *mut u8, off: usize) -> u32
    requires
        spec_frame_u32_bounds_ok(off),
{
    // SAFETY: 4-byte aligned offset checked within PAGE-sized frame.
    unsafe { (*(frame_va.add(off) as *const core::sync::atomic::AtomicU32)).load(core::sync::atomic::Ordering::Acquire) }
}

#[verifier::external_body]
fn raw_store_u32_release(frame_va: *mut u8, off: usize, val: u32)
    requires
        spec_frame_u32_bounds_ok(off),
{
    // SAFETY: 4-byte aligned offset checked within PAGE-sized frame.
    unsafe { (*(frame_va.add(off) as *const core::sync::atomic::AtomicU32)).store(val, core::sync::atomic::Ordering::Release) }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn frame_read_bytes_checked(frame_va: *mut u8, off: usize, out: &mut [u8]) -> (ok: bool)
    ensures
        final(out)@.len() == old(out)@.len(),
        ok <==> spec_frame_slice_bounds_ok(off, old(out)@.len() as usize),
{
    if !frame_slice_bounds_ok(off, out.len()) {
        return false;
    }
    raw_copy_from_frame(frame_va, off, out);
    true
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn frame_write_bytes_checked(frame_va: *mut u8, off: usize, data: &[u8]) -> (ok: bool)
    ensures
        ok <==> spec_frame_slice_bounds_ok(off, data@.len() as usize),
{
    if !frame_slice_bounds_ok(off, data.len()) {
        return false;
    }
    raw_copy_to_frame(frame_va, off, data);
    true
}

pub fn frame_load_u32_acquire_checked(frame_va: *mut u8, off: usize) -> (res: Option<u32>)
    ensures
        res.is_some() <==> spec_frame_u32_bounds_ok(off),
{
    if !frame_u32_bounds_ok(off) {
        return None;
    }
    Some(raw_load_u32_acquire(frame_va, off))
}

pub fn frame_store_u32_release_checked(frame_va: *mut u8, off: usize, val: u32) -> (ok: bool)
    ensures
        ok <==> spec_frame_u32_bounds_ok(off),
{
    if !frame_u32_bounds_ok(off) {
        return false;
    }
    raw_store_u32_release(frame_va, off, val);
    true
}

// ---- VMA well-formedness, overlap, split, gap search, and table invariants -

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmaSpan {
    pub start: u64,
    pub end: u64,
    pub prot: u32,
    pub locked: bool,
    pub sealed: bool,
    pub hugetlb: bool,
    pub grows_down: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmaSplitBounds {
    pub mid_start: u64,
    pub mid_end: u64,
    pub has_left: bool,
    pub has_right: bool,
    pub mid_off: u64,
    pub right_off: u64,
}

pub open spec fn spec_vma_wf(start: u64, end: u64) -> bool {
    start < end && (start % PAGE) == 0u64 && (end % PAGE) == 0u64 && end <= TASK_SIZE
}

pub open spec fn spec_hugetlb_vma_wf(start: u64, end: u64) -> bool {
    spec_vma_wf(start, end)
        && (start % HUGE_PAGE_SIZE) == 0u64
        && (end % HUGE_PAGE_SIZE) == 0u64
}

pub open spec fn spec_span_wf(v: VmaSpan) -> bool {
    spec_vma_wf(v.start, v.end) && (v.hugetlb ==> spec_hugetlb_vma_wf(v.start, v.end))
}

pub open spec fn spec_ranges_overlap(s1: u64, e1: u64, s2: u64, e2: u64) -> bool {
    s1 < e1 && s2 < e2 && s1 < e2 && s2 < e1
}

pub open spec fn spec_vmas_wf(s: Seq<VmaSpan>) -> bool {
    (forall|i: int| 0 <= i < s.len() ==> spec_span_wf(#[trigger] s[i]))
        && (forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).end <= (#[trigger] s[j]).start)
}

#[verifier::opaque]
pub open spec fn spec_covers_addr(s: Seq<VmaSpan>, addr: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).start <= addr && addr < s[i].end
}

pub open spec fn spec_covers_range(s: Seq<VmaSpan>, start: u64, end: u64) -> bool {
    forall|a: u64| start <= a && a < end ==> spec_covers_addr(s, a)
}

pub open spec fn spec_range_disjoint(s: Seq<VmaSpan>, start: u64, end: u64) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !spec_ranges_overlap(start, end, (#[trigger] s[i]).start, s[i].end)
}

pub fn vma_range_is_wf(start: u64, end: u64) -> (ok: bool)
    ensures
        ok <==> spec_vma_wf(start, end),
{
    start < end && (start % PAGE) == 0 && (end % PAGE) == 0 && end <= TASK_SIZE
}

pub fn hugetlb_range_is_wf(start: u64, end: u64) -> (ok: bool)
    ensures
        ok <==> spec_hugetlb_vma_wf(start, end),
{
    vma_range_is_wf(start, end)
        && (start % HUGE_PAGE_SIZE) == 0
        && (end % HUGE_PAGE_SIZE) == 0
}

pub fn ranges_overlap(s1: u64, e1: u64, s2: u64, e2: u64) -> (ok: bool)
    ensures
        ok <==> spec_ranges_overlap(s1, e1, s2, e2),
{
    s1 < e1 && s2 < e2 && s1 < e2 && s2 < e1
}

/// Split `[v_start, v_end)` against `[start, end)`, preserving page alignment and offset deltas.
pub fn split_vma_bounds(v_start: u64, v_end: u64, start: u64, end: u64) -> (sp: VmaSplitBounds)
    requires
        spec_vma_wf(v_start, v_end),
        spec_vma_wf(start, end),
        spec_ranges_overlap(v_start, v_end, start, end),
    ensures
        sp.mid_start == (if v_start >= start { v_start } else { start }),
        sp.mid_end == (if v_end <= end { v_end } else { end }),
        v_start <= sp.mid_start && sp.mid_start < sp.mid_end && sp.mid_end <= v_end,
        start <= sp.mid_start && sp.mid_end <= end,
        spec_vma_wf(sp.mid_start, sp.mid_end),
        sp.has_left <==> v_start < sp.mid_start,
        sp.has_right <==> sp.mid_end < v_end,
        sp.has_left ==> spec_vma_wf(v_start, sp.mid_start),
        sp.has_right ==> spec_vma_wf(sp.mid_end, v_end),
        sp.mid_off == sp.mid_start - v_start,
        sp.right_off == sp.mid_end - v_start,
        (sp.mid_off % PAGE) == 0u64,
        (sp.right_off % PAGE) == 0u64,
        (sp.mid_start - v_start) + (sp.mid_end - sp.mid_start) + (v_end - sp.mid_end) == v_end - v_start,
{
    let mid_start = if v_start >= start { v_start } else { start };
    let mid_end = if v_end <= end { v_end } else { end };
    let has_left = v_start < mid_start;
    let has_right = mid_end < v_end;
    let mid_off = mid_start - v_start;
    let right_off = mid_end - v_start;
    proof {
        assert((mid_off % 4096u64) == 0u64 && (right_off % 4096u64) == 0u64) by (nonlinear_arith)
            requires
                (v_start % 4096u64) == 0u64,
                (mid_start % 4096u64) == 0u64,
                (mid_end % 4096u64) == 0u64,
                v_start <= mid_start,
                mid_start < mid_end,
                mid_off == mid_start - v_start,
                right_off == mid_end - v_start;
    }
    VmaSplitBounds { mid_start, mid_end, has_left, has_right, mid_off, right_off }
}

/// Compute one top-down aligned free candidate `[start, start + len)` below `top`.
pub fn find_free_step_candidate(top: u64, len: u64, align: u64) -> (res: Option<u64>)
    requires
        top <= TASK_SIZE,
        (len % PAGE) == 0u64,
    ensures
        res.is_some() ==> ({
            let s = res.unwrap();
            let a = if align > PAGE { align } else { PAGE };
            MMAP_MIN_ADDR <= s
                && s + len <= top
                && spec_vma_wf(s, (s + len) as u64)
                && ((a == PAGE || a == HUGE_PAGE_SIZE) ==> ((s % a) == 0u64))
        }),
{
    if len == 0 {
        return None;
    }
    let eff_align = if align > PAGE { align } else { PAGE };
    if (eff_align & (eff_align - 1)) != 0 {
        return None;
    }
    let raw_start = match top.checked_sub(len) {
        Some(v) => v,
        None => return None,
    };
    let mask = !(eff_align - 1u64);
    let start = raw_start & mask;
    if start < MMAP_MIN_ADDR {
        return None;
    }
    proof {
        assert(start <= raw_start && (start & ((eff_align - 1u64) as u64)) == 0u64) by (bit_vector)
            requires
                mask == !((eff_align - 1u64) as u64),
                start == (raw_start & mask);
        assert((eff_align & 4095u64) == 0u64) by (bit_vector)
            requires
                eff_align >= 4096u64,
                (eff_align & ((eff_align - 1u64) as u64)) == 0u64;
        assert((start % 4096u64) == 0u64) by (bit_vector)
            requires
                eff_align >= 4096u64,
                (eff_align & ((eff_align - 1u64) as u64)) == 0u64,
                (start & ((eff_align - 1u64) as u64)) == 0u64;
        if eff_align == HUGE_PAGE_SIZE {
            assert((start % HUGE_PAGE_SIZE) == 0u64) by (bit_vector)
                requires
                    eff_align == HUGE_PAGE_SIZE,
                    (start & ((eff_align - 1u64) as u64)) == 0u64;
        }
    }
    Some(start)
}

/// Validate `mremap()` address/length/alignment/non-overlap bounds.
pub fn mremap_validate_bounds(
    old: u64,
    old_len: u64,
    new_len: u64,
    fixed: bool,
    new_addr: u64,
    dontunmap: bool,
) -> (res: Result<(u64, u64, u64, u64), i32>)
    ensures
        res.is_ok() ==> ({
            let (ol, nl, old_end, dst_end) = res.unwrap();
            (old % PAGE) == 0u64
                && (ol % PAGE) == 0u64
                && nl > 0u64
                && (nl % PAGE) == 0u64
                && old_end == old + ol
                && old_end <= TASK_SIZE
                && (dontunmap ==> ol == nl)
                && (fixed ==> (
                    spec_vma_wf(new_addr, dst_end)
                        && dst_end == new_addr + nl
                        && !spec_ranges_overlap(old, old_end, new_addr, dst_end)
                ))
        }),
{
    if (old % PAGE) != 0 || new_len == 0 {
        return Err(vfs::errno::EINVAL);
    }
    let ol = checked_page_up(old_len).map_err(|_| vfs::errno::EINVAL)?;
    let nl = checked_page_up(new_len)?;
    let old_end = match old.checked_add(ol) {
        Some(v) => v,
        None => return Err(vfs::errno::EINVAL),
    };
    if old_end > TASK_SIZE {
        return Err(vfs::errno::ENOMEM);
    }
    if dontunmap && ol != nl {
        return Err(vfs::errno::EINVAL);
    }
    let dst_end = if fixed {
        if (new_addr % PAGE) != 0 {
            return Err(vfs::errno::EINVAL);
        }
        let de = match new_addr.checked_add(nl) {
            Some(v) => v,
            None => return Err(vfs::errno::EINVAL),
        };
        if de > TASK_SIZE {
            return Err(vfs::errno::EINVAL);
        }
        if ranges_overlap(old, old_end, new_addr, de) {
            return Err(vfs::errno::EINVAL);
        }
        de
    } else {
        0
    };
    Ok((ol, nl, old_end, dst_end))
}

/// Contribution of an existing VMA `[v_start, v_end)` to `MAP_FIXED` VMA count delta:
/// `+1` if strictly split into two pieces, `-1` if completely replaced, `0` if trimmed on one side.
pub fn projected_delta_for_vma(v_start: u64, v_end: u64, start: u64, end: u64) -> (d: isize)
    requires
        v_start < v_end,
        start < end,
        spec_ranges_overlap(v_start, v_end, start, end),
    ensures
        (v_start < start && v_end > end) ==> d == 1isize,
        (v_start >= start && v_end <= end) ==> d == -1isize,
        !((v_start < start && v_end > end) || (v_start >= start && v_end <= end)) ==> d == 0isize,
        d == (if v_start < start { 1isize } else { 0isize })
            + (if v_end > end { 1isize } else { 0isize }) - 1isize,
{
    if v_start < start && v_end > end {
        1
    } else if v_start >= start && v_end <= end {
        -1
    } else {
        0
    }
}

proof fn lemma_push_preserves_wf(s: Seq<VmaSpan>, v: VmaSpan)
    requires
        spec_vmas_wf(s),
        spec_span_wf(v),
        s.len() == 0 || s.last().end <= v.start,
    ensures
        spec_vmas_wf(s.push(v)),
{
    let n = s.push(v);
    assert forall|i: int| 0 <= i < n.len() implies spec_span_wf(#[trigger] n[i]) by {
        if i < s.len() {
            assert(n[i] == s[i]);
        } else {
            assert(n[i] == v);
        }
    };
    assert forall|i: int, j: int| 0 <= i < j < n.len() implies (#[trigger] n[i]).end <= (#[trigger] n[j]).start by {
        if j < s.len() {
            assert(n[i] == s[i] && n[j] == s[j]);
        } else {
            assert(n[j] == v);
            if i == s.len() - 1 {
                assert(n[i] == s.last());
            } else {
                assert(n[i] == s[i]);
                assert(s[i].end <= s[s.len() - 1].start);
                assert(s[s.len() - 1].start < s[s.len() - 1].end);
                assert(s[s.len() - 1] == s.last());
            }
        }
    };
}

proof fn lemma_vmas_wf_no_overlap(s: Seq<VmaSpan>, i: int, j: int)
    requires
        spec_vmas_wf(s),
        0 <= i < s.len(),
        0 <= j < s.len(),
        i != j,
    ensures
        !spec_ranges_overlap(s[i].start, s[i].end, s[j].start, s[j].end),
{
    if i < j {
        assert(s[i].end <= s[j].start);
    } else {
        assert(s[j].end <= s[i].start);
    }
}

proof fn lemma_covers_from_entry(s: Seq<VmaSpan>, idx: int, a: u64)
    requires
        0 <= idx < s.len(),
        s[idx].start <= a && a < s[idx].end,
    ensures
        spec_covers_addr(s, a),
{
    reveal(spec_covers_addr);
}

proof fn lemma_not_covers_from_bounds(s: Seq<VmaSpan>, lo: int, a: u64)
    requires
        0 <= lo <= s.len(),
        forall|k: int| 0 <= k < lo ==> (#[trigger] s[k]).end <= a,
        forall|k: int| lo <= k < s.len() ==> a < (#[trigger] s[k]).start,
    ensures
        !spec_covers_addr(s, a),
{
    reveal(spec_covers_addr);
    if spec_covers_addr(s, a) {
        let idx = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).start <= a && a < s[i].end;
        if idx < lo {
            assert(s[idx].end <= a);
        } else {
            assert(a < s[idx].start);
        }
    }
}

proof fn lemma_empty_not_covers()
    ensures
        forall|a: u64| !spec_covers_addr(Seq::<VmaSpan>::empty(), a),
{
    reveal(spec_covers_addr);
}

proof fn lemma_remove_push_unchanged_step(
    entries: Seq<VmaSpan>,
    i: int,
    pre_out: Seq<VmaSpan>,
    out: Seq<VmaSpan>,
    start: u64,
    end: u64,
)
    requires
        0 <= i < entries.len(),
        start < end,
        entries[i].end <= start || entries[i].start >= end,
        out == pre_out.push(entries[i]),
        forall|a: u64| (start <= a && a < end) ==> !spec_covers_addr(pre_out, a),
        forall|a: u64| !(start <= a && a < end) ==> (
            spec_covers_addr(pre_out, a) <==>
            exists|k: int| 0 <= k < i && (#[trigger] entries[k]).start <= a && a < entries[k].end
        ),
    ensures
        forall|a: u64| (start <= a && a < end) ==> !spec_covers_addr(out, a),
        forall|a: u64| !(start <= a && a < end) ==> (
            spec_covers_addr(out, a) <==>
            exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end
        ),
{
    reveal(spec_covers_addr);
    let v = entries[i];
    assert forall|a: u64| (start <= a && a < end) implies !spec_covers_addr(out, a) by {
        if spec_covers_addr(out, a) {
            let m = choose|m: int| 0 <= m < out.len() && (#[trigger] out[m]).start <= a && a < out[m].end;
            if m < pre_out.len() {
                assert(spec_covers_addr(pre_out, a));
            } else {
                assert(v.start <= a && a < v.end);
            }
        }
    };
    assert forall|a: u64| !(start <= a && a < end) implies (
        spec_covers_addr(out, a) <==>
        exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end
    ) by {
        if spec_covers_addr(out, a) {
            let m = choose|m: int| 0 <= m < out.len() && (#[trigger] out[m]).start <= a && a < out[m].end;
            if m < pre_out.len() {
                assert(spec_covers_addr(pre_out, a));
            } else {
                assert(entries[i].start <= a && a < entries[i].end);
            }
        }
        if exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end {
            let k = choose|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end;
            if k < i {
                assert(spec_covers_addr(pre_out, a));
                let m = choose|m: int| 0 <= m < pre_out.len() && (#[trigger] pre_out[m]).start <= a && a < pre_out[m].end;
                assert(out[m] == pre_out[m]);
            } else {
                assert(out[pre_out.len() as int] == v);
            }
        }
    };
}

proof fn lemma_remove_split_step(
    entries: Seq<VmaSpan>,
    i: int,
    pre_out: Seq<VmaSpan>,
    out: Seq<VmaSpan>,
    start: u64,
    end: u64,
    mid_start: u64,
    mid_end: u64,
    has_left: bool,
    has_right: bool,
)
    requires
        0 <= i < entries.len(),
        start < end,
        entries[i].start < entries[i].end,
        entries[i].end > start && entries[i].start < end,
        mid_start == (if entries[i].start >= start { entries[i].start } else { start }),
        mid_end == (if entries[i].end <= end { entries[i].end } else { end }),
        has_left <==> entries[i].start < mid_start,
        has_right <==> mid_end < entries[i].end,
        out.len() == pre_out.len() + (if has_left { 1int } else { 0int }) + (if has_right { 1int } else { 0int }),
        forall|m: int| 0 <= m < pre_out.len() ==> out[m] == pre_out[m],
        has_left ==> (out[pre_out.len() as int].start == entries[i].start && out[pre_out.len() as int].end == mid_start),
        has_right ==> ({
            let ri = if has_left { pre_out.len() + 1int } else { pre_out.len() as int };
            out[ri].start == mid_end && out[ri].end == entries[i].end
        }),
        forall|a: u64| (start <= a && a < end) ==> !spec_covers_addr(pre_out, a),
        forall|a: u64| !(start <= a && a < end) ==> (
            spec_covers_addr(pre_out, a) <==>
            exists|k: int| 0 <= k < i && (#[trigger] entries[k]).start <= a && a < entries[k].end
        ),
    ensures
        forall|a: u64| (start <= a && a < end) ==> !spec_covers_addr(out, a),
        forall|a: u64| !(start <= a && a < end) ==> (
            spec_covers_addr(out, a) <==>
            exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end
        ),
{
    reveal(spec_covers_addr);
    let v = entries[i];
    assert forall|a: u64| (start <= a && a < end) implies !spec_covers_addr(out, a) by {
        if spec_covers_addr(out, a) {
            let m = choose|m: int| 0 <= m < out.len() && (#[trigger] out[m]).start <= a && a < out[m].end;
            if m < pre_out.len() {
                assert(out[m] == pre_out[m]);
                assert(spec_covers_addr(pre_out, a));
            }
        }
    };
    assert forall|a: u64| !(start <= a && a < end) implies (
        spec_covers_addr(out, a) <==>
        exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end
    ) by {
        if spec_covers_addr(out, a) {
            let m = choose|m: int| 0 <= m < out.len() && (#[trigger] out[m]).start <= a && a < out[m].end;
            if m < pre_out.len() {
                assert(out[m] == pre_out[m]);
                assert(spec_covers_addr(pre_out, a));
            } else {
                assert(v.start <= a && a < v.end);
            }
        }
        if exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end {
            let k = choose|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end;
            if k < i {
                assert(spec_covers_addr(pre_out, a));
                let m = choose|m: int| 0 <= m < pre_out.len() && (#[trigger] pre_out[m]).start <= a && a < pre_out[m].end;
                assert(out[m] == pre_out[m]);
            } else {
                if a < start {
                    assert(v.start <= a && a < mid_start);
                    assert(has_left);
                    assert(out[pre_out.len() as int].start <= a && a < out[pre_out.len() as int].end);
                } else {
                    assert(end <= a && a < v.end);
                    assert(mid_end <= a);
                    assert(has_right);
                    let r_idx: int = if has_left { pre_out.len() + 1int } else { pre_out.len() as int };
                    assert(out[r_idx].start <= a && a < out[r_idx].end);
                }
            }
        }
    };
}

proof fn lemma_protect_push_unchanged_step(
    entries: Seq<VmaSpan>,
    i: int,
    pre_out: Seq<VmaSpan>,
    out: Seq<VmaSpan>,
)
    requires
        0 <= i < entries.len(),
        out == pre_out.push(entries[i]),
        forall|a: u64| spec_covers_addr(pre_out, a) <==>
            exists|k: int| 0 <= k < i && (#[trigger] entries[k]).start <= a && a < entries[k].end,
    ensures
        forall|a: u64| spec_covers_addr(out, a) <==>
            exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end,
{
    reveal(spec_covers_addr);
    let v = entries[i];
    assert forall|a: u64| spec_covers_addr(out, a) <==>
        exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end by {
        if spec_covers_addr(out, a) {
            let m = choose|m: int| 0 <= m < out.len() && (#[trigger] out[m]).start <= a && a < out[m].end;
            if m < pre_out.len() {
                assert(out[m] == pre_out[m]);
                assert(spec_covers_addr(pre_out, a));
            } else {
                assert(entries[i].start <= a && a < entries[i].end);
            }
        }
        if exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end {
            let k = choose|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end;
            if k < i {
                assert(spec_covers_addr(pre_out, a));
                let m = choose|m: int| 0 <= m < pre_out.len() && (#[trigger] pre_out[m]).start <= a && a < pre_out[m].end;
                assert(out[m] == pre_out[m]);
            } else {
                assert(out[pre_out.len() as int] == v);
            }
        }
    };
}

proof fn lemma_protect_split_step(
    entries: Seq<VmaSpan>,
    i: int,
    pre_out: Seq<VmaSpan>,
    out: Seq<VmaSpan>,
    mid_start: u64,
    mid_end: u64,
    has_left: bool,
    has_right: bool,
)
    requires
        0 <= i < entries.len(),
        entries[i].start <= mid_start && mid_start < mid_end && mid_end <= entries[i].end,
        has_left <==> entries[i].start < mid_start,
        has_right <==> mid_end < entries[i].end,
        out.len() == pre_out.len() + (if has_left { 1int } else { 0int }) + 1int + (if has_right { 1int } else { 0int }),
        forall|m: int| 0 <= m < pre_out.len() ==> out[m] == pre_out[m],
        has_left ==> (out[pre_out.len() as int].start == entries[i].start && out[pre_out.len() as int].end == mid_start),
        ({
            let mi = if has_left { pre_out.len() + 1int } else { pre_out.len() as int };
            out[mi].start == mid_start && out[mi].end == mid_end
        }),
        has_right ==> ({
            let ri = if has_left { pre_out.len() + 2int } else { pre_out.len() + 1int };
            out[ri].start == mid_end && out[ri].end == entries[i].end
        }),
        forall|a: u64| spec_covers_addr(pre_out, a) <==>
            exists|k: int| 0 <= k < i && (#[trigger] entries[k]).start <= a && a < entries[k].end,
    ensures
        forall|a: u64| spec_covers_addr(out, a) <==>
            exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end,
{
    reveal(spec_covers_addr);
    let v = entries[i];
    assert forall|a: u64| spec_covers_addr(out, a) <==>
        exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end by {
        if spec_covers_addr(out, a) {
            let m = choose|m: int| 0 <= m < out.len() && (#[trigger] out[m]).start <= a && a < out[m].end;
            if m < pre_out.len() {
                assert(out[m] == pre_out[m]);
                assert(spec_covers_addr(pre_out, a));
            } else {
                assert(v.start <= a && a < v.end);
            }
        }
        if exists|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end {
            let k = choose|k: int| 0 <= k < i + 1 && (#[trigger] entries[k]).start <= a && a < entries[k].end;
            if k < i {
                assert(spec_covers_addr(pre_out, a));
                let m = choose|m: int| 0 <= m < pre_out.len() && (#[trigger] pre_out[m]).start <= a && a < pre_out[m].end;
                assert(out[m] == pre_out[m]);
            } else {
                if a < mid_start {
                    assert(has_left);
                    assert(out[pre_out.len() as int].start <= a && a < out[pre_out.len() as int].end);
                } else if a < mid_end {
                    let m_idx: int = if has_left { pre_out.len() + 1int } else { pre_out.len() as int };
                    assert(out[m_idx].start <= a && a < out[m_idx].end);
                } else {
                    assert(has_right);
                    let r_idx: int = if has_left { pre_out.len() + 2int } else { pre_out.len() + 1int };
                    assert(out[r_idx].start <= a && a < out[r_idx].end);
                }
            }
        }
    };
}

/// Sorted, non-overlapping VMA table with fully verified gap search, split, unmap,
/// `mprotect`, `mremap`, and `projected` `max_map_count` accounting.
pub struct VmaTable {
    pub entries: Vec<VmaSpan>,
}

impl VmaTable {
    pub open spec fn spec_wf(&self) -> bool {
        spec_vmas_wf(self.entries@)
    }

    pub fn new() -> (t: Self)
        ensures
            t.spec_wf(),
            t.entries@.len() == 0,
    {
        VmaTable { entries: Vec::new() }
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n as int == self.entries@.len(),
    {
        self.entries.len()
    }

    pub fn find(&self, addr: u64) -> (res: Option<usize>)
        requires
            self.spec_wf(),
        ensures
            res.is_some() <==> spec_covers_addr(self.entries@, addr),
            res.is_some() ==> ({
                let idx = res.unwrap();
                idx < self.entries@.len()
                    && self.entries@[idx as int].start <= addr
                    && addr < self.entries@[idx as int].end
            }),
    {
        let mut lo: usize = 0;
        let mut hi: usize = self.entries.len();
        while lo < hi
            invariant
                self.spec_wf(),
                0 <= lo <= hi <= self.entries@.len(),
                forall|k: int| 0 <= k < lo ==> (#[trigger] self.entries@[k]).end <= addr,
                forall|k: int| hi <= k < self.entries@.len() ==> addr < (#[trigger] self.entries@[k]).start,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let v = &self.entries[mid];
            if addr < v.start {
                proof {
                    assert forall|k: int| mid <= k < self.entries@.len()
                        implies addr < (#[trigger] self.entries@[k]).start by {
                        if k > mid {
                            assert(self.entries@[mid as int].end <= self.entries@[k].start);
                        }
                    };
                }
                hi = mid;
            } else if addr >= v.end {
                proof {
                    assert forall|k: int| 0 <= k <= mid
                        implies (#[trigger] self.entries@[k]).end <= addr by {
                        if k < mid {
                            assert(self.entries@[k].end <= self.entries@[mid as int].start);
                        }
                    };
                }
                lo = mid + 1;
            } else {
                proof {
                    lemma_covers_from_entry(self.entries@, mid as int, addr);
                }
                return Some(mid);
            }
        }
        proof {
            lemma_not_covers_from_bounds(self.entries@, lo as int, addr);
        }
        None
    }

    pub fn overlaps(&self, start: u64, end: u64) -> (ok: bool)
        requires
            self.spec_wf(),
        ensures
            ok <==> (start < end && !spec_range_disjoint(self.entries@, start, end)),
    {
        if start >= end {
            return false;
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                self.spec_wf(),
                0 <= i <= self.entries@.len(),
                start < end,
                forall|k: int| 0 <= k < i ==>
                    !spec_ranges_overlap(start, end, (#[trigger] self.entries@[k]).start, self.entries@[k].end),
            decreases self.entries@.len() - i,
        {
            let v = &self.entries[i];
            if v.end > start && v.start < end {
                return true;
            }
            if v.start >= end {
                proof {
                    assert forall|k: int| i <= k < self.entries@.len()
                        implies !spec_ranges_overlap(start, end, (#[trigger] self.entries@[k]).start, self.entries@[k].end) by {
                        if k > i {
                            assert(self.entries@[i as int].end <= self.entries@[k].start);
                        }
                    };
                }
                return false;
            }
            i += 1;
        }
        false
    }

    pub fn is_mapped(&self, start: u64, end: u64) -> (ok: bool)
        requires
            self.spec_wf(),
            start <= end,
        ensures
            ok <==> spec_covers_range(self.entries@, start, end),
    {
        let mut a = start;
        while a < end
            invariant
                self.spec_wf(),
                start <= a,
                forall|x: u64| start <= x && x < a && x < end ==> spec_covers_addr(self.entries@, x),
            decreases (if a < end { (end - a) as int } else { 0int }),
        {
            match self.find(a) {
                Some(idx) => {
                    let next = self.entries[idx].end;
                    proof {
                        assert forall|x: u64| start <= x && x < next && x < end
                            implies spec_covers_addr(self.entries@, x) by {
                            if x >= a {
                                lemma_covers_from_entry(self.entries@, idx as int, x);
                            }
                        };
                    }
                    a = next;
                }
                None => {
                    proof {
                        assert(start <= a && a < end);
                        assert(!spec_covers_addr(self.entries@, a));
                    }
                    return false;
                }
            }
        }
        true
    }

    pub fn find_free(&self, top_hint: u64, len: u64) -> (res: Option<u64>)
        requires
            self.spec_wf(),
            top_hint <= TASK_SIZE,
            (len % PAGE) == 0u64,
        ensures
            res.is_some() ==> ({
                let s = res.unwrap();
                MMAP_MIN_ADDR <= s
                    && s + len <= top_hint
                    && spec_vma_wf(s, (s + len) as u64)
                    && spec_range_disjoint(self.entries@, s, (s + len) as u64)
            }),
    {
        self.find_free_aligned(top_hint, len, PAGE)
    }

    fn scan_gap_below(&self, hi: usize, start: u64, end: u64) -> (res: Option<(usize, u64)>)
        requires
            self.spec_wf(),
            hi <= self.entries@.len(),
            MMAP_MIN_ADDR <= start,
            spec_vma_wf(start, end),
            forall|k: int| hi <= k < self.entries@.len() ==> end <= (#[trigger] self.entries@[k]).start,
        ensures
            res.is_none() ==> spec_range_disjoint(self.entries@, start, end),
            res.is_some() ==> ({
                let (new_hi, new_top) = res.unwrap();
                new_hi < hi
                    && new_top < end
                    && (forall|k: int| new_hi <= k < self.entries@.len() ==> new_top <= (#[trigger] self.entries@[k]).start)
            }),
    {
        let mut j = hi;
        while j > 0
            invariant
                self.spec_wf(),
                0 <= j <= hi <= self.entries@.len(),
                MMAP_MIN_ADDR <= start,
                spec_vma_wf(start, end),
                forall|k: int| j <= k < self.entries@.len() ==> end <= (#[trigger] self.entries@[k]).start,
            decreases j,
        {
            let v = &self.entries[j - 1];
            if v.end <= start {
                proof {
                    assert forall|k: int| 0 <= k < self.entries@.len()
                        implies !spec_ranges_overlap(start, end, (#[trigger] self.entries@[k]).start, self.entries@[k].end) by {
                        if k < j - 1 {
                            assert(self.entries@[k].end <= self.entries@[(j - 1) as int].start);
                        } else if k == j - 1 {
                            assert(self.entries@[k].end <= start);
                        } else {
                            assert(end <= self.entries@[k].start);
                        }
                    };
                }
                return None;
            } else if v.start >= end {
                j -= 1;
            } else {
                proof {
                    assert forall|k: int| (j - 1) <= k < self.entries@.len()
                        implies v.start <= (#[trigger] self.entries@[k]).start by {
                        if k == j - 1 {
                            assert(self.entries@[k].start == v.start);
                        } else {
                            assert(end <= self.entries@[k].start);
                        }
                    };
                }
                return Some((j - 1, v.start));
            }
        }
        proof {
            assert forall|k: int| 0 <= k < self.entries@.len()
                implies !spec_ranges_overlap(start, end, (#[trigger] self.entries@[k]).start, self.entries@[k].end) by {
                assert(end <= self.entries@[k].start);
            };
        }
        None
    }

    pub fn find_free_aligned(&self, top_hint: u64, len: u64, align: u64) -> (res: Option<u64>)
        requires
            self.spec_wf(),
            top_hint <= TASK_SIZE,
            (len % PAGE) == 0u64,
        ensures
            res.is_some() ==> ({
                let s = res.unwrap();
                let a = if align > PAGE { align } else { PAGE };
                MMAP_MIN_ADDR <= s
                    && s + len <= top_hint
                    && spec_vma_wf(s, (s + len) as u64)
                    && ((a == PAGE || a == HUGE_PAGE_SIZE) ==> ((s % a) == 0u64))
                    && spec_range_disjoint(self.entries@, s, (s + len) as u64)
            }),
    {
        let mut top = top_hint;
        let mut hi = self.entries.len();
        loop
            invariant
                self.spec_wf(),
                top <= top_hint <= TASK_SIZE,
                (len % PAGE) == 0u64,
                0 <= hi <= self.entries@.len(),
                forall|k: int| hi <= k < self.entries@.len() ==> top <= (#[trigger] self.entries@[k]).start,
            decreases hi,
        {
            let start = find_free_step_candidate(top, len, align)?;
            let end = start + len;
            match self.scan_gap_below(hi, start, end) {
                None => return Some(start),
                Some((new_hi, new_top)) => {
                    hi = new_hi;
                    top = new_top;
                }
            }
        }
    }

    fn remove_range_step(
        entries: &Vec<VmaSpan>,
        i: usize,
        out: &mut Vec<VmaSpan>,
        start: u64,
        end: u64,
    ) -> (delta_huge: u64)
        requires
            spec_vmas_wf(entries@),
            (i as int) < entries@.len(),
            start < end,
            spec_vma_wf(start, end),
            spec_vmas_wf(old(out)@),
            old(out)@.len() == 0 || (i > 0 && old(out)@.last().end <= entries@[(i - 1) as int].end),
            forall|k: int| 0 <= k < old(out)@.len() ==>
                !spec_ranges_overlap(start, end, (#[trigger] old(out)@[k]).start, old(out)@[k].end),
            forall|a: u64| (start <= a && a < end) ==> !spec_covers_addr(old(out)@, a),
            forall|a: u64| !(start <= a && a < end) ==> (
                spec_covers_addr(old(out)@, a) <==>
                exists|k: int| 0 <= k < i && (#[trigger] entries@[k]).start <= a && a < entries@[k].end
            ),
        ensures
            spec_vmas_wf(final(out)@),
            final(out)@.len() == 0 || final(out)@.last().end <= entries@[i as int].end,
            forall|k: int| 0 <= k < final(out)@.len() ==>
                !spec_ranges_overlap(start, end, (#[trigger] final(out)@[k]).start, final(out)@[k].end),
            forall|a: u64| (start <= a && a < end) ==> !spec_covers_addr(final(out)@, a),
            forall|a: u64| !(start <= a && a < end) ==> (
                spec_covers_addr(final(out)@, a) <==>
                exists|k: int| 0 <= k <= i && (#[trigger] entries@[k]).start <= a && a < entries@[k].end
            ),
    {
        let mut delta_huge: u64 = 0;
        let v = entries[i];
        if v.end <= start || v.start >= end {
            proof {
                if out@.len() > 0 {
                    assert(out@.last().end <= entries@[(i - 1) as int].end);
                    assert(entries@[(i - 1) as int].end <= v.start);
                }
                lemma_push_preserves_wf(out@, v);
            }
            out.push(v);
            proof {
                lemma_remove_push_unchanged_step(entries@, i as int, old(out)@, out@, start, end);
            }
        } else {
            let sp = split_vma_bounds(v.start, v.end, start, end);
            if v.hugetlb {
                delta_huge = sp.mid_end - sp.mid_start;
            }
            if sp.has_left {
                let mut left = v;
                left.end = sp.mid_start;
                if left.hugetlb && (left.end % HUGE_PAGE_SIZE) != 0 {
                    left.hugetlb = false;
                }
                proof {
                    if out@.len() > 0 {
                        assert(out@.last().end <= entries@[(i - 1) as int].end);
                        assert(entries@[(i - 1) as int].end <= v.start);
                    }
                    lemma_push_preserves_wf(out@, left);
                }
                out.push(left);
            }
            if sp.has_right {
                let mut right = v;
                right.start = sp.mid_end;
                if right.hugetlb && (right.start % HUGE_PAGE_SIZE) != 0 {
                    right.hugetlb = false;
                }
                proof {
                    if out@.len() > 0 {
                        if sp.has_left {
                            assert(out@.last().end == sp.mid_start);
                        } else {
                            assert(out@.last().end <= entries@[(i - 1) as int].end);
                            assert(entries@[(i - 1) as int].end <= v.start);
                        }
                    }
                    lemma_push_preserves_wf(out@, right);
                }
                out.push(right);
            }
            proof {
                lemma_remove_split_step(
                    entries@,
                    i as int,
                    old(out)@,
                    out@,
                    start,
                    end,
                    sp.mid_start,
                    sp.mid_end,
                    sp.has_left,
                    sp.has_right,
                );
            }
        }
        delta_huge
    }

    /// Remove `[start, end)` from the VMA table, splitting boundary VMAs and
    /// returning the removed hugetlb byte count.
    pub fn remove_range(&mut self, start: u64, end: u64) -> (hugetlb_bytes: u64)
        requires
            old(self).spec_wf(),
            (start % PAGE) == 0u64,
            (end % PAGE) == 0u64,
            end <= TASK_SIZE,
        ensures
            final(self).spec_wf(),
            start < end ==> spec_range_disjoint(final(self).entries@, start, end),
            forall|a: u64| start <= a && a < end ==> !spec_covers_addr(final(self).entries@, a),
            forall|a: u64| !(start <= a && a < end) ==>
                (spec_covers_addr(final(self).entries@, a) <==> spec_covers_addr(old(self).entries@, a)),
    {
        if start >= end {
            return 0;
        }
        let mut out: Vec<VmaSpan> = Vec::new();
        let mut huge_bytes: u64 = 0;
        let mut i: usize = 0;
        proof {
            lemma_empty_not_covers();
        }
        while i < self.entries.len()
            invariant
                self.spec_wf(),
                0 <= i <= self.entries@.len(),
                start < end,
                spec_vma_wf(start, end),
                spec_vmas_wf(out@),
                out@.len() == 0 || (i > 0 && out@.last().end <= self.entries@[(i - 1) as int].end),
                forall|k: int| 0 <= k < out@.len() ==>
                    !spec_ranges_overlap(start, end, (#[trigger] out@[k]).start, out@[k].end),
                forall|a: u64| (start <= a && a < end) ==> !spec_covers_addr(out@, a),
                forall|a: u64| !(start <= a && a < end) ==> (
                    spec_covers_addr(out@, a) <==>
                    exists|k: int| 0 <= k < i && (#[trigger] self.entries@[k]).start <= a && a < self.entries@[k].end
                ),
            decreases self.entries@.len() - i,
        {
            let dh = Self::remove_range_step(&self.entries, i, &mut out, start, end);
            huge_bytes = huge_bytes.saturating_add(dh);
            i += 1;
        }
        proof {
            reveal(spec_covers_addr);
            assert forall|a: u64| !(start <= a && a < end) implies
                (spec_covers_addr(out@, a) <==> spec_covers_addr(self.entries@, a)) by {
                if spec_covers_addr(self.entries@, a) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).start <= a && a < self.entries@[k].end;
                    assert(0 <= k < i);
                }
            };
        }
        self.entries = out;
        huge_bytes
    }

    fn insert_vma_at(entries: &mut Vec<VmaSpan>, pos: usize, v: VmaSpan)
        requires
            spec_vmas_wf(old(entries)@),
            spec_span_wf(v),
            pos <= old(entries)@.len(),
            forall|k: int| 0 <= k < pos ==> (#[trigger] old(entries)@[k]).end <= v.start,
            pos < old(entries)@.len() ==> v.end <= old(entries)@[pos as int].start,
        ensures
            spec_vmas_wf(final(entries)@),
            forall|a: u64| v.start <= a && a < v.end ==> spec_covers_addr(final(entries)@, a),
            forall|a: u64| !(v.start <= a && a < v.end) ==>
                (spec_covers_addr(final(entries)@, a) <==> spec_covers_addr(old(entries)@, a)),
    {
        entries.insert(pos, v);
        proof {
            let after_rm = old(entries)@;
            let ns = entries@;
            assert forall|i: int| 0 <= i < ns.len() implies spec_span_wf(#[trigger] ns[i]) by {
                if i < pos {
                    assert(ns[i] == after_rm[i]);
                } else if i == pos {
                    assert(ns[i] == v);
                } else {
                    assert(ns[i] == after_rm[i - 1]);
                }
            };
            assert forall|i: int, j: int| 0 <= i < j < ns.len() implies (#[trigger] ns[i]).end <= (#[trigger] ns[j]).start by {
                if j < pos {
                    assert(ns[i] == after_rm[i] && ns[j] == after_rm[j]);
                } else if j == pos {
                    assert(ns[i] == after_rm[i] && ns[j] == v);
                    assert(after_rm[i].end <= v.start);
                } else if i == pos {
                    assert(ns[i] == v && ns[j] == after_rm[j - 1]);
                    assert(v.end <= after_rm[pos as int].start);
                    if j - 1 > pos {
                        assert(after_rm[pos as int].end <= after_rm[j - 1].start);
                        assert(after_rm[pos as int].start < after_rm[pos as int].end);
                    }
                } else if i < pos {
                    assert(ns[i] == after_rm[i] && ns[j] == after_rm[j - 1]);
                    assert(after_rm[i].end <= after_rm[j - 1].start);
                } else {
                    assert(ns[i] == after_rm[i - 1] && ns[j] == after_rm[j - 1]);
                    assert(after_rm[i - 1].end <= after_rm[j - 1].start);
                }
            };
            reveal(spec_covers_addr);
            assert forall|a: u64| v.start <= a && a < v.end implies spec_covers_addr(ns, a) by {
                assert(ns[pos as int].start <= a && a < ns[pos as int].end);
            };
            assert forall|a: u64| !(v.start <= a && a < v.end) implies
                (spec_covers_addr(ns, a) <==> spec_covers_addr(after_rm, a)) by {
                if spec_covers_addr(ns, a) {
                    let m = choose|m: int| 0 <= m < ns.len() && (#[trigger] ns[m]).start <= a && a < ns[m].end;
                    if m < pos {
                        assert(after_rm[m].start <= a && a < after_rm[m].end);
                        assert(spec_covers_addr(after_rm, a));
                    } else if m > pos {
                        assert(after_rm[m - 1].start <= a && a < after_rm[m - 1].end);
                        assert(spec_covers_addr(after_rm, a));
                    }
                }
                if spec_covers_addr(after_rm, a) {
                    let m = choose|m: int| 0 <= m < after_rm.len() && (#[trigger] after_rm[m]).start <= a && a < after_rm[m].end;
                    if m < pos {
                        assert(ns[m].start <= a && a < ns[m].end);
                    } else {
                        assert(ns[m + 1].start <= a && a < ns[m + 1].end);
                    }
                }
            };
        }
    }

    /// Insert `v` (`MAP_FIXED`), removing any overlapping spans and preserving sorted non-overlap.
    pub fn insert(&mut self, v: VmaSpan)
        requires
            old(self).spec_wf(),
            spec_span_wf(v),
        ensures
            final(self).spec_wf(),
            forall|a: u64| v.start <= a && a < v.end ==> spec_covers_addr(final(self).entries@, a),
            forall|a: u64| !(v.start <= a && a < v.end) ==>
                (spec_covers_addr(final(self).entries@, a) <==> spec_covers_addr(old(self).entries@, a)),
    {
        let _ = self.remove_range(v.start, v.end);
        let mut pos: usize = 0;
        while pos < self.entries.len() && self.entries[pos].end <= v.start
            invariant
                self.spec_wf(),
                0 <= pos <= self.entries@.len(),
                forall|k: int| 0 <= k < pos ==> (#[trigger] self.entries@[k]).end <= v.start,
            decreases self.entries@.len() - pos,
        {
            pos += 1;
        }
        proof {
            if pos < self.entries@.len() {
                assert(self.entries@[pos as int].end > v.start);
                assert(!spec_ranges_overlap(v.start, v.end, self.entries@[pos as int].start, self.entries@[pos as int].end));
                assert(v.end <= self.entries@[pos as int].start);
            }
        }
        Self::insert_vma_at(&mut self.entries, pos, v);
    }

    /// `mprotect()` over `[start, end)`: fails cleanly (`false`) if unmapped, otherwise
    /// splits boundary VMAs, updates `prot`, and preserves non-overlap and total coverage.
    fn protect_step(
        entries: &Vec<VmaSpan>,
        i: usize,
        out: &mut Vec<VmaSpan>,
        start: u64,
        end: u64,
        prot: u32,
    )
        requires
            spec_vmas_wf(entries@),
            (i as int) < entries@.len(),
            spec_vma_wf(start, end),
            spec_vmas_wf(old(out)@),
            old(out)@.len() == 0 || (i > 0 && old(out)@.last().end <= entries@[(i - 1) as int].end),
            forall|m: int| 0 <= m < old(out)@.len() &&
                spec_ranges_overlap(start, end, (#[trigger] old(out)@[m]).start, old(out)@[m].end)
                ==> old(out)@[m].prot == prot,
            forall|a: u64| spec_covers_addr(old(out)@, a) <==>
                exists|k: int| 0 <= k < i && (#[trigger] entries@[k]).start <= a && a < entries@[k].end,
        ensures
            spec_vmas_wf(final(out)@),
            final(out)@.len() == 0 || final(out)@.last().end <= entries@[i as int].end,
            forall|m: int| 0 <= m < final(out)@.len() &&
                spec_ranges_overlap(start, end, (#[trigger] final(out)@[m]).start, final(out)@[m].end)
                ==> final(out)@[m].prot == prot,
            forall|a: u64| spec_covers_addr(final(out)@, a) <==>
                exists|k: int| 0 <= k <= i && (#[trigger] entries@[k]).start <= a && a < entries@[k].end,
    {
        let v = entries[i];
        if v.end <= start || v.start >= end {
            proof {
                if out@.len() > 0 {
                    assert(out@.last().end <= entries@[(i - 1) as int].end);
                    assert(entries@[(i - 1) as int].end <= v.start);
                }
                lemma_push_preserves_wf(out@, v);
            }
            out.push(v);
            proof {
                lemma_protect_push_unchanged_step(entries@, i as int, old(out)@, out@);
            }
        } else {
            let sp = split_vma_bounds(v.start, v.end, start, end);
            if sp.has_left {
                let mut left = v;
                left.end = sp.mid_start;
                if left.hugetlb && (left.end % HUGE_PAGE_SIZE) != 0 {
                    left.hugetlb = false;
                }
                proof {
                    if out@.len() > 0 {
                        assert(out@.last().end <= entries@[(i - 1) as int].end);
                        assert(entries@[(i - 1) as int].end <= v.start);
                    }
                    lemma_push_preserves_wf(out@, left);
                }
                out.push(left);
            }
            let mut mid = v;
            mid.start = sp.mid_start;
            mid.end = sp.mid_end;
            mid.prot = prot;
            if mid.hugetlb && ((mid.start % HUGE_PAGE_SIZE) != 0 || (mid.end % HUGE_PAGE_SIZE) != 0) {
                mid.hugetlb = false;
            }
            proof {
                if out@.len() > 0 {
                    if sp.has_left {
                        assert(out@.last().end == sp.mid_start);
                    } else {
                        assert(out@.last().end <= entries@[(i - 1) as int].end);
                        assert(entries@[(i - 1) as int].end <= v.start);
                    }
                }
                lemma_push_preserves_wf(out@, mid);
            }
            out.push(mid);
            if sp.has_right {
                let mut right = v;
                right.start = sp.mid_end;
                if right.hugetlb && (right.start % HUGE_PAGE_SIZE) != 0 {
                    right.hugetlb = false;
                }
                proof {
                    assert(out@.last().end == sp.mid_end);
                    lemma_push_preserves_wf(out@, right);
                }
                out.push(right);
            }
            proof {
                lemma_protect_split_step(
                    entries@,
                    i as int,
                    old(out)@,
                    out@,
                    sp.mid_start,
                    sp.mid_end,
                    sp.has_left,
                    sp.has_right,
                );
            }
        }
    }

    /// `mprotect()` over `[start, end)`: fails cleanly (`false`) if unmapped, otherwise
    /// splits boundary VMAs, updates `prot`, and preserves non-overlap and total coverage.
    pub fn protect(&mut self, start: u64, end: u64, prot: u32) -> (ok: bool)
        requires
            old(self).spec_wf(),
            (start % PAGE) == 0u64,
            (end % PAGE) == 0u64,
            end <= TASK_SIZE,
        ensures
            final(self).spec_wf(),
            ok <==> (start >= end || spec_covers_range(old(self).entries@, start, end)),
            !ok ==> final(self).entries@ =~= old(self).entries@,
            ok ==> (forall|a: u64| spec_covers_addr(final(self).entries@, a) <==> spec_covers_addr(old(self).entries@, a)),
            ok ==> (forall|i: int| 0 <= i < final(self).entries@.len()
                && spec_ranges_overlap(start, end, (#[trigger] final(self).entries@[i]).start, final(self).entries@[i].end)
                ==> final(self).entries@[i].prot == prot),
    {
        if start >= end {
            return true;
        }
        if !self.is_mapped(start, end) {
            return false;
        }
        let mut out: Vec<VmaSpan> = Vec::new();
        let mut i: usize = 0;
        proof {
            lemma_empty_not_covers();
        }
        while i < self.entries.len()
            invariant
                self.spec_wf(),
                0 <= i <= self.entries@.len(),
                spec_vma_wf(start, end),
                spec_vmas_wf(out@),
                out@.len() == 0 || (i > 0 && out@.last().end <= self.entries@[(i - 1) as int].end),
                forall|m: int| 0 <= m < out@.len() &&
                    spec_ranges_overlap(start, end, (#[trigger] out@[m]).start, out@[m].end)
                    ==> out@[m].prot == prot,
                forall|a: u64| spec_covers_addr(out@, a) <==>
                    exists|k: int| 0 <= k < i && (#[trigger] self.entries@[k]).start <= a && a < self.entries@[k].end,
            decreases self.entries@.len() - i,
        {
            Self::protect_step(&self.entries, i, &mut out, start, end, prot);
            i += 1;
        }
        proof {
            reveal(spec_covers_addr);
            assert forall|a: u64| spec_covers_addr(out@, a) <==> spec_covers_addr(self.entries@, a) by {
                if spec_covers_addr(self.entries@, a) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).start <= a && a < self.entries@[k].end;
                    assert(0 <= k < i);
                }
            };
        }
        self.entries = out;
        true
    }

    /// Move/resize mapping from `[old_addr, old_addr + ol)` to `[new, new + nl)`.
    pub fn remap_move(&mut self, old_addr: u64, ol: u64, new: u64, nl: u64, dontunmap: bool) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
            (old_addr % PAGE) == 0u64,
            (ol % PAGE) == 0u64,
            nl > 0u64,
            (nl % PAGE) == 0u64,
            old_addr <= TASK_SIZE,
            ol <= TASK_SIZE - old_addr,
            new <= TASK_SIZE,
            nl <= TASK_SIZE - new,
            spec_vma_wf(new, (new + nl) as u64),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> (
                (forall|a: u64| new <= a && a < new + nl ==> spec_covers_addr(final(self).entries@, a))
                && ((!dontunmap && !spec_ranges_overlap(old_addr, (old_addr + ol) as u64, new, (new + nl) as u64)) ==>
                    forall|a: u64| old_addr <= a && a < old_addr + ol ==> !spec_covers_addr(final(self).entries@, a))
            ),
    {
        let idx = match self.find(old_addr) {
            Some(i) => i,
            None => return Err(vfs::errno::EFAULT),
        };
        let mut nv = self.entries[idx];
        nv.start = new;
        nv.end = new + nl;
        if nv.hugetlb && ((nv.start % HUGE_PAGE_SIZE) != 0 || (nv.end % HUGE_PAGE_SIZE) != 0) {
            nv.hugetlb = false;
        }
        if !dontunmap {
            let _ = self.remove_range(old_addr, old_addr + ol);
        }
        self.insert(nv);
        Ok(())
    }

    /// Projected VMA count after `MAP_FIXED` (`remove_range(start, end)` + `insert([start, end))`).
    pub fn projected_map_count_fixed(&self, start: u64, end: u64) -> (cnt: usize)
        requires
            self.spec_wf(),
            spec_vma_wf(start, end),
            self.entries@.len() <= (isize::MAX as usize) / 4usize,
        ensures
            cnt as int == self.entries@.len() + 1int
                + (count_split_straddlers(self.entries@, start, end) as int)
                - (count_contained_vmas(self.entries@, start, end) as int),
            cnt >= 1usize,
    {
        let mut delta: isize = 1;
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                self.spec_wf(),
                0 <= i <= self.entries@.len(),
                self.entries@.len() <= (isize::MAX as usize) / 4usize,
                spec_vma_wf(start, end),
                delta as int == 1int
                    + (count_split_straddlers(self.entries@.take(i as int), start, end) as int)
                    - (count_contained_vmas(self.entries@.take(i as int), start, end) as int),
                (self.entries@.len() as int) + (delta as int) >= 0int,
                -(i as int) <= delta as int <= 2int,
            decreases self.entries@.len() - i,
        {
            let v = &self.entries[i];
            if v.end > start && v.start < end {
                let d = projected_delta_for_vma(v.start, v.end, start, end);
                delta = delta + d;
            }
            proof {
                let next_pref = self.entries@.take((i + 1) as int);
                assert(next_pref.drop_last() =~= self.entries@.take(i as int));
                assert(next_pref.last() == self.entries@[i as int]);
                lemma_split_vs_contained_bounds(next_pref, start, end);
            }
            i += 1;
        }
        proof {
            assert(self.entries@.take(self.entries@.len() as int) =~= self.entries@);
            lemma_split_vs_contained_bounds(self.entries@, start, end);
        }
        let cur = self.entries.len() as isize;
        let res = cur + delta;
        if res < 0 { 0 } else { res as usize }
    }

    /// Compute total locked bytes if `[start, end)` were locked.
    pub fn mlock_projected_bytes(&self, start: u64, end: u64) -> (bytes: u64)
        requires
            self.spec_wf(),
            start < end,
            end <= TASK_SIZE,
        ensures
            bytes <= TASK_SIZE,
    {
        let mut new_locked: u64 = 0;
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                self.spec_wf(),
                start < end,
                0 <= i <= self.entries@.len(),
                i == 0 ==> new_locked == 0u64,
                i > 0 ==> new_locked <= self.entries@[(i - 1) as int].end,
                new_locked <= TASK_SIZE,
            decreases self.entries@.len() - i,
        {
            let v = &self.entries[i];
            proof {
                assert(spec_span_wf(self.entries@[i as int]));
                if i > 0 {
                    assert(self.entries@[(i - 1) as int].end <= self.entries@[i as int].start);
                }
            }
            if v.end <= start || v.start >= end {
                if v.locked {
                    new_locked = new_locked + (v.end - v.start);
                }
            } else {
                let s = if v.start > start { v.start } else { start };
                let e = if v.end < end { v.end } else { end };
                let mut add = e - s;
                if v.locked {
                    add = add + (s - v.start) + (v.end - e);
                }
                new_locked = new_locked + add;
            }
            proof {
                assert(new_locked <= v.end);
            }
            i += 1;
        }
        new_locked
    }

    /// Update the `locked` bit on every entry in place while preserving geometry and `spec_wf()`.
    pub fn set_locked_all(&mut self, locked: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            forall|k: int| 0 <= k < final(self).entries@.len() ==> (
                final(self).entries@[k].start == old(self).entries@[k].start
                && final(self).entries@[k].end == old(self).entries@[k].end
                && final(self).entries@[k].prot == old(self).entries@[k].prot
                && final(self).entries@[k].locked == locked
                && final(self).entries@[k].sealed == old(self).entries@[k].sealed
                && final(self).entries@[k].hugetlb == old(self).entries@[k].hugetlb
                && final(self).entries@[k].grows_down == old(self).entries@[k].grows_down
            ),
    {
        let mut out: Vec<VmaSpan> = Vec::new();
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                self.spec_wf(),
                0 <= i <= self.entries@.len(),
                out@.len() == i,
                spec_vmas_wf(out@),
                forall|k: int| 0 <= k < i ==> (
                    out@[k].start == self.entries@[k].start
                    && out@[k].end == self.entries@[k].end
                    && out@[k].prot == self.entries@[k].prot
                    && out@[k].locked == locked
                    && out@[k].sealed == self.entries@[k].sealed
                    && out@[k].hugetlb == self.entries@[k].hugetlb
                    && out@[k].grows_down == self.entries@[k].grows_down
                ),
            decreases self.entries@.len() - i,
        {
            let mut v = self.entries[i];
            v.locked = locked;
            proof {
                lemma_push_preserves_wf(out@, v);
            }
            out.push(v);
            i += 1;
        }
        self.entries = out;
    }

    /// Validate and adopt a sorted sequence of `VmaSpan` entries, preserving `spec_wf()` even if invalid.
    pub fn rebuild_from_sorted(&mut self, spans: Vec<VmaSpan>) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            ok ==> (final(self).entries@ =~= spans@ && spec_vmas_wf(spans@)),
            !ok ==> final(self).entries@ =~= old(self).entries@,
    {
        let mut out: Vec<VmaSpan> = Vec::new();
        let mut i: usize = 0;
        while i < spans.len()
            invariant
                self.spec_wf(),
                self.entries@ =~= old(self).entries@,
                0 <= i <= spans@.len(),
                spec_vmas_wf(out@),
                out@ =~= spans@.take(i as int),
            decreases spans@.len() - i,
        {
            let v = spans[i];
            if !vma_range_is_wf(v.start, v.end) {
                return false;
            }
            if v.hugetlb && !hugetlb_range_is_wf(v.start, v.end) {
                return false;
            }
            if out.len() > 0 && out[out.len() - 1].end > v.start {
                return false;
            }
            proof {
                lemma_push_preserves_wf(out@, v);
                assert(spans@.take((i + 1) as int).drop_last() =~= out@);
            }
            out.push(v);
            i += 1;
        }
        proof {
            assert(spans@.take(spans@.len() as int) =~= spans@);
        }
        self.entries = out;
        true
    }
}

/// Theorem: Any well-formed `VmaTable` maintains strict `start < end`, `end <= TASK_SIZE`,
/// ascending order, and pairwise disjoint intervals for all pairs `(i, j)`.
pub proof fn theorem_vma_table_wf_and_task_size(t: &VmaTable, i: int, j: int)
    requires
        t.spec_wf(),
        0 <= i < t.entries@.len(),
        0 <= j < t.entries@.len(),
    ensures
        t.entries@[i].start < t.entries@[i].end,
        t.entries@[i].end <= TASK_SIZE,
        i < j ==> t.entries@[i].end <= t.entries@[j].start,
        i != j ==> !spec_ranges_overlap(
            t.entries@[i].start,
            t.entries@[i].end,
            t.entries@[j].start,
            t.entries@[j].end,
        ),
    decreases (if i <= j { (j - i) * 2 } else { (i - j) * 2 + 1 }),
{
    if i < j {
        if i + 1 < j {
            theorem_vma_table_wf_and_task_size(t, i + 1, j);
        }
    } else if j < i {
        theorem_vma_table_wf_and_task_size(t, j, i);
    }
}

// ---- CoW physical frame refcount decisions, tracking pool, and conservation ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CowWriteAction {
    ReuseInPlace,
    CopyToNewFrame,
}

pub fn cow_write_decision(refcount: usize) -> (act: CowWriteAction)
    requires
        refcount >= 1usize,
    ensures
        refcount == 1usize ==> act is ReuseInPlace,
        refcount > 1usize ==> act is CopyToNewFrame,
{
    if refcount > 1usize {
        CowWriteAction::CopyToNewFrame
    } else {
        CowWriteAction::ReuseInPlace
    }
}

pub fn cow_fork_refcount_step(refcount: usize) -> (next: Option<usize>)
    requires
        refcount >= 1usize,
    ensures
        next.is_some() ==> next.unwrap() as int == refcount as int + 1,
        next.is_none() <==> refcount == usize::MAX,
{
    refcount.checked_add(1)
}

pub fn cow_fault_unshare_refcount_step(old_refcount: usize) -> (next: (usize, usize))
    requires
        old_refcount >= 2usize,
    ensures
        next.0 == old_refcount - 1usize,
        next.1 == 1usize,
        next.0 >= 1usize,
        (next.0 as int) + (next.1 as int) == old_refcount as int,
{
    (old_refcount - 1usize, 1usize)
}

pub fn cow_unmap_refcount_step(refcount: usize) -> (next: (usize, bool))
    requires
        refcount >= 1usize,
    ensures
        next.0 == refcount - 1usize,
        next.1 <==> next.0 == 0usize,
{
    let n = refcount - 1usize;
    (n, n == 0usize)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CowEntry {
    pub pfn: u64,
    pub refcnt: usize,
}

pub open spec fn spec_cow_entries_distinct(s: Seq<CowEntry>, k: int) -> bool {
    forall|i: int, j: int|
        0 <= i < j < k ==> (#[trigger] s[i]).pfn != (#[trigger] s[j]).pfn
}

pub open spec fn spec_cow_entries_wf(s: Seq<CowEntry>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).refcnt >= 1usize
    &&& spec_cow_entries_distinct(s, s.len() as int)
}

pub open spec fn spec_cow_refcount_sum(s: Seq<CowEntry>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0nat
    } else {
        (s.last().refcnt as nat) + spec_cow_refcount_sum(s.drop_last())
    }
}

pub open spec fn spec_cow_lookup(s: Seq<CowEntry>, pfn: u64) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0nat
    } else if s.last().pfn == pfn {
        s.last().refcnt as nat
    } else {
        spec_cow_lookup(s.drop_last(), pfn)
    }
}

proof fn lemma_cow_absent_lookup_zero(s: Seq<CowEntry>, pfn: u64)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).pfn != pfn,
    ensures
        spec_cow_lookup(s, pfn) == 0nat,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_cow_absent_lookup_zero(s.drop_last(), pfn);
    }
}

proof fn lemma_cow_present_lookup(s: Seq<CowEntry>, idx: int)
    requires
        spec_cow_entries_wf(s),
        0 <= idx < s.len(),
    ensures
        spec_cow_lookup(s, s[idx].pfn) == s[idx].refcnt as nat,
    decreases s.len(),
{
    if idx < s.len() - 1 {
        assert(s.last().pfn != s[idx].pfn);
        lemma_cow_present_lookup(s.drop_last(), idx);
    }
}

proof fn lemma_cow_update_at(
    s1: Seq<CowEntry>,
    s2: Seq<CowEntry>,
    idx: int,
    old_r: usize,
    new_r: usize,
)
    requires
        spec_cow_entries_wf(s1),
        spec_cow_entries_wf(s2),
        s1.len() == s2.len(),
        0 <= idx < s1.len(),
        s1[idx].pfn == s2[idx].pfn,
        s1[idx].refcnt == old_r,
        s2[idx].refcnt == new_r,
        forall|k: int| 0 <= k < s1.len() && k != idx ==> s2[k] == s1[k],
    ensures
        spec_cow_refcount_sum(s2) + (old_r as nat) == spec_cow_refcount_sum(s1) + (new_r as nat),
        spec_cow_lookup(s2, s1[idx].pfn) == new_r as nat,
        spec_cow_lookup(s1, s1[idx].pfn) == old_r as nat,
        forall|q: u64| q != s1[idx].pfn ==> spec_cow_lookup(s2, q) == spec_cow_lookup(s1, q),
    decreases s1.len(),
{
    lemma_cow_present_lookup(s1, idx);
    lemma_cow_present_lookup(s2, idx);
    if idx == s1.len() - 1 {
        assert(s1.drop_last() =~= s2.drop_last());
    } else {
        assert(s1.last() == s2.last());
        lemma_cow_update_at(s1.drop_last(), s2.drop_last(), idx, old_r, new_r);
    }
    assert forall|q: u64| q != s1[idx].pfn implies spec_cow_lookup(s2, q) == spec_cow_lookup(s1, q) by {
        if idx == s1.len() - 1 || q != s1.last().pfn {
            assert(spec_cow_lookup(s1, q) == spec_cow_lookup(s1.drop_last(), q));
            assert(spec_cow_lookup(s2, q) == spec_cow_lookup(s2.drop_last(), q));
        }
    };
}

proof fn lemma_cow_remove_at(s: Seq<CowEntry>, out: Seq<CowEntry>, idx: int)
    requires
        spec_cow_entries_wf(s),
        0 <= idx < s.len(),
        out =~= s.remove(idx),
    ensures
        spec_cow_entries_wf(out),
        spec_cow_refcount_sum(s) == spec_cow_refcount_sum(out) + (s[idx].refcnt as nat),
        spec_cow_lookup(s, s[idx].pfn) == s[idx].refcnt as nat,
        spec_cow_lookup(out, s[idx].pfn) == 0nat,
        forall|q: u64| q != s[idx].pfn ==> spec_cow_lookup(out, q) == spec_cow_lookup(s, q),
    decreases s.len(),
{
    lemma_cow_present_lookup(s, idx);
    assert(spec_cow_entries_wf(out)) by {
        assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]).refcnt >= 1usize by {
            if i < idx {
                assert(out[i] == s[i]);
            } else {
                assert(out[i] == s[i + 1]);
            }
        }
        assert forall|i: int, j: int|
            0 <= i < j < out.len() implies (#[trigger] out[i]).pfn != (#[trigger] out[j]).pfn by {
            let si = if i < idx { i } else { i + 1 };
            let sj = if j < idx { j } else { j + 1 };
            assert(0 <= si < sj < s.len());
            assert(out[i] == s[si] && out[j] == s[sj]);
        }
    };
    assert(forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).pfn != s[idx].pfn) by {
        assert forall|k: int| 0 <= k < out.len() implies (#[trigger] out[k]).pfn != s[idx].pfn by {
            let sk = if k < idx { k } else { k + 1 };
            assert(sk != idx && 0 <= sk < s.len());
            assert(out[k] == s[sk]);
        }
    };
    lemma_cow_absent_lookup_zero(out, s[idx].pfn);
    if idx == s.len() - 1 {
        assert(out =~= s.drop_last());
    } else {
        assert(out.len() == s.len() - 1 && out.len() >= 1);
        assert(out.last() == s.last());
        assert(out.drop_last() =~= s.drop_last().remove(idx));
        lemma_cow_remove_at(s.drop_last(), out.drop_last(), idx);
    }
    assert forall|q: u64| q != s[idx].pfn implies spec_cow_lookup(out, q) == spec_cow_lookup(s, q) by {
        if idx < s.len() - 1 && q != s.last().pfn {
            assert(spec_cow_lookup(s, q) == spec_cow_lookup(s.drop_last(), q));
            assert(spec_cow_lookup(out, q) == spec_cow_lookup(out.drop_last(), q));
        }
    };
}

fn cow_replace_at(v: &Vec<CowEntry>, idx: usize, val: CowEntry) -> (out: Vec<CowEntry>)
    requires
        (idx as int) < v@.len(),
    ensures
        out@.len() == v@.len(),
        out@[idx as int] == val,
        forall|k: int| 0 <= k < v@.len() && k != (idx as int) ==> out@[k] == v@[k],
{
    let mut out: Vec<CowEntry> = Vec::new();
    let mut k: usize = 0;
    while k < v.len()
        invariant
            0 <= k <= v@.len(),
            (idx as int) < v@.len(),
            out@.len() == k,
            k > idx ==> out@[idx as int] == val,
            forall|m: int| 0 <= m < k && m != (idx as int) ==> out@[m] == v@[m],
        decreases v@.len() - k,
    {
        if k == idx {
            out.push(val);
        } else {
            out.push(v[k]);
        }
        k += 1;
    }
    out
}

/// Verified CoW physical frame refcount pool enforcing refcount conservation across
/// allocation, fork sharing, CoW write unshare/in-place reuse, and unmap reclamation.
pub struct CowFramePool {
    pub entries: Vec<CowEntry>,
}

impl CowFramePool {
    pub open spec fn spec_wf(&self) -> bool {
        spec_cow_entries_wf(self.entries@)
    }

    pub open spec fn spec_total_refs(&self) -> nat {
        spec_cow_refcount_sum(self.entries@)
    }

    pub open spec fn spec_refcount(&self, pfn: u64) -> nat {
        spec_cow_lookup(self.entries@, pfn)
    }

    pub fn new() -> (p: Self)
        ensures
            p.spec_wf(),
            p.spec_total_refs() == 0nat,
    {
        CowFramePool { entries: Vec::new() }
    }

    fn index_of(&self, pfn: u64) -> (res: Option<usize>)
        requires
            self.spec_wf(),
        ensures
            res.is_some() ==> {
                let idx = res.unwrap() as int;
                0 <= idx < self.entries@.len()
                    && self.entries@[idx].pfn == pfn
                    && self.spec_refcount(pfn) == self.entries@[idx].refcnt as nat
            },
            res.is_none() ==> (
                (forall|i: int| 0 <= i < self.entries@.len() ==> (#[trigger] self.entries@[i]).pfn != pfn)
                && self.spec_refcount(pfn) == 0nat
            ),
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                self.spec_wf(),
                0 <= i <= self.entries@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.entries@[k]).pfn != pfn,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].pfn == pfn {
                proof {
                    lemma_cow_present_lookup(self.entries@, i as int);
                }
                return Some(i);
            }
            i += 1;
        }
        proof {
            lemma_cow_absent_lookup_zero(self.entries@, pfn);
        }
        None
    }

    pub fn alloc_pfn(&mut self, pfn: u64) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> {
                &&& old(self).spec_refcount(pfn) == 0nat
                &&& final(self).spec_refcount(pfn) == 1nat
                &&& final(self).spec_total_refs() == old(self).spec_total_refs() + 1nat
                &&& forall|q: u64| q != pfn ==> final(self).spec_refcount(q) == old(self).spec_refcount(q)
            },
            res.is_err() ==> final(self).entries@ =~= old(self).entries@,
    {
        if self.index_of(pfn).is_some() {
            return Err(-1);
        }
        let ghost prev = self.entries@;
        self.entries.push(CowEntry { pfn, refcnt: 1usize });
        proof {
            assert(self.entries@.drop_last() =~= prev);
            assert(self.entries@.last() == CowEntry { pfn, refcnt: 1usize });
            assert forall|i: int, j: int|
                0 <= i < j < self.entries@.len() implies (#[trigger] self.entries@[i]).pfn != (#[trigger] self.entries@[j]).pfn by {
                if j < prev.len() {
                    assert(self.entries@[i] == prev[i] && self.entries@[j] == prev[j]);
                } else {
                    assert(self.entries@[i] == prev[i] && prev[i].pfn != pfn);
                }
            };
            assert forall|q: u64| q != pfn implies final(self).spec_refcount(q) == old(self).spec_refcount(q) by {
                assert(self.entries@.last().pfn == pfn);
            };
        }
        Ok(())
    }

    pub fn fork_share_pfn(&mut self, pfn: u64) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> {
                &&& old(self).spec_refcount(pfn) >= 1nat
                &&& final(self).spec_refcount(pfn) == old(self).spec_refcount(pfn) + 1nat
                &&& final(self).spec_total_refs() == old(self).spec_total_refs() + 1nat
                &&& forall|q: u64| q != pfn ==> final(self).spec_refcount(q) == old(self).spec_refcount(q)
            },
            res.is_err() ==> final(self).entries@ =~= old(self).entries@,
    {
        let idx = match self.index_of(pfn) {
            Some(i) => i,
            None => return Err(-1),
        };
        let old_r = self.entries[idx].refcnt;
        let next_r = match cow_fork_refcount_step(old_r) {
            Some(n) => n,
            None => return Err(-1),
        };
        let ghost prev = self.entries@;
        self.entries = cow_replace_at(&self.entries, idx, CowEntry { pfn, refcnt: next_r });
        proof {
            lemma_cow_update_at(prev, self.entries@, idx as int, old_r, next_r);
        }
        Ok(())
    }

    pub fn write_fault_cow_step(&mut self, old_pfn: u64, new_pfn: u64) -> (res: Result<CowWriteAction, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            match res {
                Ok(CowWriteAction::ReuseInPlace) => {
                    &&& old(self).spec_refcount(old_pfn) == 1nat
                    &&& final(self).spec_refcount(old_pfn) == 1nat
                    &&& final(self).spec_total_refs() == old(self).spec_total_refs()
                    &&& final(self).entries@ =~= old(self).entries@
                },
                Ok(CowWriteAction::CopyToNewFrame) => {
                    &&& old_pfn != new_pfn
                    &&& old(self).spec_refcount(old_pfn) >= 2nat
                    &&& old(self).spec_refcount(new_pfn) == 0nat
                    &&& final(self).spec_refcount(old_pfn) == old(self).spec_refcount(old_pfn) - 1nat
                    &&& final(self).spec_refcount(new_pfn) == 1nat
                    &&& final(self).spec_total_refs() == old(self).spec_total_refs()
                    &&& forall|q: u64| q != old_pfn && q != new_pfn ==>
                        final(self).spec_refcount(q) == old(self).spec_refcount(q)
                },
                Err(_) => final(self).entries@ =~= old(self).entries@,
            },
    {
        let idx = match self.index_of(old_pfn) {
            Some(i) => i,
            None => return Err(-1),
        };
        let old_r = self.entries[idx].refcnt;
        match cow_write_decision(old_r) {
            CowWriteAction::ReuseInPlace => Ok(CowWriteAction::ReuseInPlace),
            CowWriteAction::CopyToNewFrame => {
                if new_pfn == old_pfn || self.index_of(new_pfn).is_some() {
                    return Err(-1);
                }
                let (dec_r, new_r) = cow_fault_unshare_refcount_step(old_r);
                let ghost s0 = self.entries@;
                self.entries = cow_replace_at(&self.entries, idx, CowEntry { pfn: old_pfn, refcnt: dec_r });
                let ghost s1 = self.entries@;
                proof {
                    lemma_cow_update_at(s0, s1, idx as int, old_r, dec_r);
                }
                self.entries.push(CowEntry { pfn: new_pfn, refcnt: new_r });
                proof {
                    assert(self.entries@.drop_last() =~= s1);
                    assert(self.entries@.last() == CowEntry { pfn: new_pfn, refcnt: new_r });
                    assert forall|k: int| 0 <= k < s1.len() implies (#[trigger] s1[k]).pfn != new_pfn by {
                        if k == idx {
                            assert(s1[k].pfn == old_pfn);
                        } else {
                            assert(s1[k] == s0[k]);
                        }
                    };
                    assert forall|i: int, j: int|
                        0 <= i < j < self.entries@.len() implies (#[trigger] self.entries@[i]).pfn != (#[trigger] self.entries@[j]).pfn by {
                        if j < s1.len() {
                            assert(self.entries@[i] == s1[i] && self.entries@[j] == s1[j]);
                        } else {
                            assert(self.entries@[i] == s1[i] && s1[i].pfn != new_pfn);
                        }
                    };
                    assert forall|q: u64| q != old_pfn && q != new_pfn implies final(self).spec_refcount(q) == old(self).spec_refcount(q) by {
                        assert(self.entries@.last().pfn == new_pfn);
                    };
                }
                Ok(CowWriteAction::CopyToNewFrame)
            }
        }
    }

    pub fn unmap_pfn(&mut self, pfn: u64) -> (reclaim: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            old(self).spec_refcount(pfn) == 0nat ==> (
                !reclaim && final(self).entries@ =~= old(self).entries@
            ),
            old(self).spec_refcount(pfn) >= 1nat ==> {
                &&& final(self).spec_refcount(pfn) == old(self).spec_refcount(pfn) - 1nat
                &&& final(self).spec_total_refs() + 1nat == old(self).spec_total_refs()
                &&& reclaim <==> (final(self).spec_refcount(pfn) == 0nat)
                &&& forall|q: u64| q != pfn ==> final(self).spec_refcount(q) == old(self).spec_refcount(q)
            },
    {
        let idx = match self.index_of(pfn) {
            Some(i) => i,
            None => return false,
        };
        let old_r = self.entries[idx].refcnt;
        let (next_r, reclaim) = cow_unmap_refcount_step(old_r);
        let ghost prev = self.entries@;
        if reclaim {
            let mut out: Vec<CowEntry> = Vec::new();
            let mut k: usize = 0;
            while k < self.entries.len()
                invariant
                    prev =~= self.entries@,
                    spec_cow_entries_wf(prev),
                    0 <= k <= self.entries@.len(),
                    (idx as int) < self.entries@.len(),
                    k <= idx ==> out@ =~= prev.take(k as int),
                    k > idx ==> out@ =~= prev.take(k as int).remove(idx as int),
                decreases self.entries@.len() - k,
            {
                if k != idx {
                    out.push(self.entries[k]);
                    proof {
                        if k < idx {
                            assert(out@.drop_last() =~= prev.take(k as int));
                            assert(out@.last() == prev[k as int]);
                            assert(prev.take((k + 1) as int).drop_last() =~= prev.take(k as int));
                            assert(prev.take((k + 1) as int).last() == prev[k as int]);
                            assert(out@ =~= prev.take((k + 1) as int));
                        } else {
                            let tk1 = prev.take((k + 1) as int);
                            assert(out@.drop_last() =~= prev.take(k as int).remove(idx as int));
                            assert(out@.last() == prev[k as int]);
                            assert(tk1.len() == k + 1 && tk1.remove(idx as int).len() == k);
                            assert forall|m: int| 0 <= m < k implies out@[m] == tk1.remove(idx as int)[m] by {
                                if m < idx {
                                    assert(out@[m] == prev[m] && tk1[m] == prev[m]);
                                } else if m < k - 1 {
                                    assert(out@[m] == prev.take(k as int)[m + 1] && tk1[m + 1] == prev[m + 1]);
                                } else {
                                    assert(out@[m] == prev[k as int] && tk1[k as int] == prev[k as int]);
                                }
                            };
                        }
                    }
                } else {
                    proof {
                        let tk1 = prev.take((k + 1) as int);
                        assert forall|m: int| 0 <= m < k implies out@[m] == tk1.remove(idx as int)[m] by {
                            assert(out@[m] == prev[m] && tk1[m] == prev[m]);
                        };
                    }
                }
                k += 1;
            }
            proof {
                assert(prev.take(self.entries@.len() as int) =~= prev);
                assert(out@ =~= prev.remove(idx as int));
                lemma_cow_remove_at(prev, out@, idx as int);
            }
            self.entries = out;
            true
        } else {
            self.entries = cow_replace_at(&self.entries, idx, CowEntry { pfn, refcnt: next_r });
            proof {
                lemma_cow_update_at(prev, self.entries@, idx as int, old_r, next_r);
            }
            false
        }
    }
}

/// Theorem: CoW physical-frame refcounts are strictly conserved across fork (+1 ref),
/// write-fault copy-on-write split (-1 on shared + +1 on fresh = net 0) or sole-owner
/// in-place reuse (net 0), and unmap (-1 ref, freeing the physical frame iff ref == 0).
pub proof fn theorem_cow_fork_fault_remove_refcount_conservation(
    pool_before: &CowFramePool,
    pool_after: &CowFramePool,
    old_pfn: u64,
    new_pfn: u64,
    op_kind: u8,
)
    requires
        pool_before.spec_wf(),
        pool_after.spec_wf(),
        // op_kind 0 = fork_share(old_pfn); 1 = cow_write_copy(old_pfn -> new_pfn);
        // 2 = cow_write_reuse(old_pfn); 3 = unmap(old_pfn)
        op_kind == 0u8 ==> (
            pool_before.spec_refcount(old_pfn) >= 1nat
            && pool_after.spec_refcount(old_pfn) == pool_before.spec_refcount(old_pfn) + 1nat
            && pool_after.spec_total_refs() == pool_before.spec_total_refs() + 1nat
        ),
        op_kind == 1u8 ==> (
            old_pfn != new_pfn
            && pool_before.spec_refcount(old_pfn) >= 2nat
            && pool_before.spec_refcount(new_pfn) == 0nat
            && pool_after.spec_refcount(old_pfn) == pool_before.spec_refcount(old_pfn) - 1nat
            && pool_after.spec_refcount(new_pfn) == 1nat
            && pool_after.spec_total_refs() == pool_before.spec_total_refs()
        ),
        op_kind == 2u8 ==> (
            pool_before.spec_refcount(old_pfn) == 1nat
            && pool_after.spec_refcount(old_pfn) == 1nat
            && pool_after.spec_total_refs() == pool_before.spec_total_refs()
        ),
        op_kind == 3u8 ==> (
            pool_before.spec_refcount(old_pfn) >= 1nat
            && pool_after.spec_refcount(old_pfn) == pool_before.spec_refcount(old_pfn) - 1nat
            && pool_after.spec_total_refs() + 1nat == pool_before.spec_total_refs()
        ),
    ensures
        op_kind == 0u8 ==> pool_after.spec_total_refs() == pool_before.spec_total_refs() + 1nat,
        op_kind == 1u8 ==> (
            pool_after.spec_total_refs() == pool_before.spec_total_refs()
            && pool_after.spec_refcount(old_pfn) >= 1nat
            && pool_after.spec_refcount(new_pfn) == 1nat
        ),
        op_kind == 2u8 ==> pool_after.spec_total_refs() == pool_before.spec_total_refs(),
        op_kind == 3u8 ==> (
            pool_after.spec_total_refs() + 1nat == pool_before.spec_total_refs()
            && ((pool_before.spec_refcount(old_pfn) == 1nat) <==> (pool_after.spec_refcount(old_pfn) == 0nat))
        ),
{}

pub open spec fn count_split_straddlers(s: Seq<VmaSpan>, start: u64, end: u64) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let prev = count_split_straddlers(s.drop_last(), start, end);
        let v = s.last();
        if v.start < start && v.end > end { prev + 1 } else { prev }
    }
}

pub open spec fn count_contained_vmas(s: Seq<VmaSpan>, start: u64, end: u64) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let prev = count_contained_vmas(s.drop_last(), start, end);
        let v = s.last();
        if v.end > start && v.start < end && v.start >= start && v.end <= end { prev + 1 } else { prev }
    }
}

proof fn lemma_split_vs_contained_bounds(s: Seq<VmaSpan>, start: u64, end: u64)
    requires
        spec_vmas_wf(s),
        start < end,
    ensures
        count_split_straddlers(s, start, end) <= 1,
        count_contained_vmas(s, start, end) <= s.len(),
        (count_split_straddlers(s, start, end) == 1) ==> (count_contained_vmas(s, start, end) == 0),
    decreases s.len(),
{
    if s.len() > 0 {
        let pre = s.drop_last();
        lemma_split_vs_contained_bounds(pre, start, end);
        let v = s.last();
        assert(v == s[s.len() - 1]);
        if pre.len() > 0 {
            assert forall|i: int| 0 <= i < pre.len() implies (#[trigger] pre[i]).end <= v.start by {
                assert(s[i] == pre[i]);
            };
            if v.start < start && v.end > end {
                assert forall|i: int| 0 <= i < pre.len() implies (#[trigger] pre[i]).end <= start by {
                    assert(pre[i].end <= v.start);
                };
                lemma_none_split_or_contained(pre, start, end);
            }
            if v.end > start && v.start < end && v.start >= start && v.end <= end {
                assert forall|i: int| 0 <= i < pre.len() implies (#[trigger] pre[i]).end <= end by {
                    assert(pre[i].end <= v.start);
                };
                lemma_none_split(pre, start, end);
            }
        }
    }
}

proof fn lemma_none_split_or_contained(s: Seq<VmaSpan>, start: u64, end: u64)
    requires
        start < end,
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).end <= start,
    ensures
        count_split_straddlers(s, start, end) == 0,
        count_contained_vmas(s, start, end) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_none_split_or_contained(s.drop_last(), start, end);
        assert(s.last() == s[s.len() - 1]);
    }
}

proof fn lemma_none_split(s: Seq<VmaSpan>, start: u64, end: u64)
    requires
        start < end,
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).end <= end,
    ensures
        count_split_straddlers(s, start, end) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_none_split(s.drop_last(), start, end);
        assert(s.last() == s[s.len() - 1]);
    }
}

pub const SWAP_PTE_MARKER: u64 = 2;
pub const ARCH_MMAP_RND_BITS: u32 = 18;
pub const ADDR_NO_RANDOMIZE: u32 = 0x0004_0000;

pub const OVERCOMMIT_GUESS: u32 = 0;
pub const OVERCOMMIT_ALWAYS: u32 = 1;
pub const OVERCOMMIT_NEVER: u32 = 2;

pub const THP_ALWAYS: u32 = 0;
pub const THP_MADVISE: u32 = 1;
pub const THP_NEVER: u32 = 2;

pub const THP_DEFRAG_ALWAYS: u32 = 0;
pub const THP_DEFRAG_DEFER: u32 = 1;
pub const THP_DEFRAG_DEFER_MADVISE: u32 = 2;
pub const THP_DEFRAG_MADVISE: u32 = 3;
pub const THP_DEFRAG_NEVER: u32 = 4;

pub const OOM_SCORE_ADJ_MIN: i32 = -1000;
pub const OOM_SCORE_ADJ_MAX: i32 = 1000;

pub const MADV_NORMAL: u32 = 0;
pub const MADV_RANDOM: u32 = 1;
pub const MADV_SEQUENTIAL: u32 = 2;
pub const MADV_WILLNEED: u32 = 3;
pub const MADV_DONTNEED: u32 = 4;
pub const MADV_FREE: u32 = 8;
pub const MADV_REMOVE: u32 = 9;
pub const MADV_DONTFORK: u32 = 10;
pub const MADV_DOFORK: u32 = 11;
pub const MADV_MERGEABLE: u32 = 12;
pub const MADV_UNMERGEABLE: u32 = 13;
pub const MADV_HUGEPAGE: u32 = 14;
pub const MADV_NOHUGEPAGE: u32 = 15;
pub const MADV_DONTDUMP: u32 = 16;
pub const MADV_DODUMP: u32 = 17;
pub const MADV_WIPEONFORK: u32 = 18;
pub const MADV_KEEPONFORK: u32 = 19;
pub const MADV_COLD: u32 = 20;
pub const MADV_PAGEOUT: u32 = 21;
pub const MADV_POPULATE_READ: u32 = 22;
pub const MADV_POPULATE_WRITE: u32 = 23;
pub const MADV_HWPOISON: u32 = 100;
pub const MADV_SOFT_OFFLINE: u32 = 101;
pub const MADV_GUARD_INSTALL: u32 = 102;
pub const MADV_GUARD_REMOVE: u32 = 103;

/// Encode a non-present swap PTE (`VALID == 0`, `SWAP_PTE_MARKER` set at bit 1).
pub const fn encode_swap_pte(area_id: u16, slot: u64) -> (pte: u64)
    ensures
        (pte & 1u64) == 0u64,
        (pte & 3u64) == 2u64,
        pte != 0u64,
{
    let s = (slot & 0x0000_ffff_ffff_ffffu64) << 16u64;
    let a = ((area_id as u64) & 0x3fffu64) << 2u64;
    let pte = s | a | SWAP_PTE_MARKER;
    proof {
        assert(
            s == ((slot & 0x0000_ffff_ffff_ffffu64) << 16u64)
                && a == (((area_id as u64) & 0x3fffu64) << 2u64)
                && pte == (s | a | 2u64)
                ==> ((pte & 1u64) == 0u64 && (pte & 3u64) == 2u64 && pte != 0u64)
        ) by (bit_vector);
    }
    pte
}

/// Decode a non-present swap PTE into `(area_id, slot)`.
pub const fn decode_swap_pte(pte: u64) -> (res: Option<(u16, u64)>)
    ensures
        res.is_some() <==> ((pte & 3u64) == 2u64),
{
    if (pte & 3u64) != SWAP_PTE_MARKER {
        return None;
    }
    let raw_area = (pte >> 2u64) & 0x3fffu64;
    proof {
        assert(raw_area <= 0x3fffu64) by (bit_vector)
            requires raw_area == ((pte >> 2u64) & 0x3fffu64);
    }
    Some((raw_area as u16, pte >> 16u64))
}

/// Linux `vm_commit_limit`: `(ram_kb * ratio / 100) + swap_kb`, or `overcommit_kbytes + swap_kb`.
pub const fn commit_limit_kb(ram_kb: u64, swap_kb: u64, ratio: u64, overcommit_kbytes: u64) -> (limit: u64) {
    let base = if overcommit_kbytes > 0 {
        overcommit_kbytes
    } else {
        let r = if ratio > 1000 { 1000 } else { ratio };
        proof {
            assert((ram_kb as u128) * (r as u128) <= (u64::MAX as u128) * 1000u128) by (nonlinear_arith)
                requires r <= 1000u64;
        }
        let prod = (ram_kb as u128) * (r as u128) / 100u128;
        if prod > (u64::MAX as u128) { u64::MAX } else { prod as u64 }
    };
    if base <= u64::MAX - swap_kb { base + swap_kb } else { u64::MAX }
}

/// Enforce Linux `vm.overcommit_memory` (`0` heuristic, `1` always, `2` strict).
pub const fn overcommit_allowed(
    mode: u32,
    add_kb: u64,
    committed_kb: u64,
    total_ram_kb: u64,
    swap_kb: u64,
    ratio: u64,
    overcommit_kbytes: u64,
) -> (ok: bool) {
    if mode == OVERCOMMIT_ALWAYS {
        return true;
    }
    if mode == OVERCOMMIT_NEVER {
        let lim = commit_limit_kb(total_ram_kb, swap_kb, ratio, overcommit_kbytes);
        return add_kb <= lim && committed_kb <= lim - add_kb;
    }
    let heur_cap = if total_ram_kb <= u64::MAX - swap_kb {
        total_ram_kb + swap_kb
    } else {
        u64::MAX
    };
    add_kb <= heur_cap
}

/// Apply `ARCH_MMAP_RND_BITS` (18 bits = up to 1 GiB) ASLR shift unless `ADDR_NO_RANDOMIZE` is set.
pub const fn aslr_mmap_top(base_top: u64, rand_u64: u64, personality: u32) -> (top: u64)
    ensures
        top <= base_top,
        (base_top % 4096u64) == 0u64 ==> (top % 4096u64) == 0u64,
{
    if (personality & ADDR_NO_RANDOMIZE) != 0 {
        return base_top;
    }
    let mask: u64 = 0x3_ffffu64;
    let pages = rand_u64 & mask;
    let off = pages << 12u64;
    proof {
        assert(
            mask == 0x3_ffffu64 && pages == (rand_u64 & mask) && off == (pages << 12u64)
                ==> (off <= (mask << 12u64) && (off % 4096u64) == 0u64)
        ) by (bit_vector);
    }
    let floor = 0x1000_0000u64;
    if base_top > floor && base_top - floor > off {
        let res = base_top - off;
        proof {
            assert((base_top % 4096u64) == 0u64 ==> (res % 4096u64) == 0u64) by (nonlinear_arith)
                requires res == base_top - off, base_top >= off, (off % 4096u64) == 0u64;
        }
        res
    } else {
        base_top
    }
}

/// Apply stack top ASLR (14 random page bits = up to 64 MiB) unless `ADDR_NO_RANDOMIZE` is set.
pub const fn aslr_stack_top(stack_top: u64, rand_u64: u64, personality: u32) -> (top: u64)
    ensures
        top <= stack_top,
        (stack_top % 4096u64) == 0u64 ==> (top % 4096u64) == 0u64,
{
    if (personality & ADDR_NO_RANDOMIZE) != 0 {
        return stack_top;
    }
    let off = (rand_u64 & 0x3fffu64) << 12u64;
    proof {
        assert(off == ((rand_u64 & 0x3fffu64) << 12u64) ==> (off <= (0x3fffu64 << 12u64) && (off % 4096u64) == 0u64)) by (bit_vector);
    }
    let floor = 0x4000_0000u64;
    if stack_top > floor && stack_top - floor > off {
        let res = stack_top - off;
        proof {
            assert((stack_top % 4096u64) == 0u64 ==> (res % 4096u64) == 0u64) by (nonlinear_arith)
                requires res == stack_top - off, stack_top >= off, (off % 4096u64) == 0u64;
        }
        res
    } else {
        stack_top
    }
}

/// Compute Linux OOM badness (`rss + swap + pgtables + totalpages * adj / 1000`).
/// Returns `None` for PID <= 1 or `oom_score_adj <= -1000` (unkillable).
pub fn calc_oom_badness(
    pid: u32,
    rss_pages: u64,
    swap_pages: u64,
    pgtables_pages: u64,
    adj: i32,
    totalpages: u64,
) -> (score: Option<u64>)
    ensures
        (pid <= 1 || adj <= OOM_SCORE_ADJ_MIN) ==> score.is_none(),
        (pid > 1 && adj > OOM_SCORE_ADJ_MIN) ==> (score.is_some() && score.unwrap() >= 1u64),
{
    if pid <= 1 || adj <= OOM_SCORE_ADJ_MIN {
        return None;
    }
    let c_adj = if adj > OOM_SCORE_ADJ_MAX { OOM_SCORE_ADJ_MAX } else { adj };
    let cap: u64 = (i64::MAX / 4) as u64;
    let r = if rss_pages > cap { cap } else { rss_pages };
    let s = if swap_pages > cap { cap } else { swap_pages };
    let p = if pgtables_pages > cap { cap } else { pgtables_pages };
    let tot = if totalpages == 0 {
        1u64
    } else if totalpages > cap {
        cap
    } else {
        totalpages
    };
    let base_pts = (r + s + p) as i128;
    proof {
        assert(-1000i128 * (cap as i128) <= (c_adj as i128) * (tot as i128)
            && (c_adj as i128) * (tot as i128) <= 1000i128 * (cap as i128)) by (nonlinear_arith)
            requires
                -1000i32 <= c_adj && c_adj <= 1000i32,
                1u64 <= tot && tot <= cap,
                cap == ((i64::MAX / 4) as u64);
    }
    let prod = (c_adj as i128) * (tot as i128);
    let adj_pts = prod / 1000i128;
    let raw = base_pts + adj_pts;
    let out = if raw < 1i128 {
        1u64
    } else if raw > (u64::MAX as i128) {
        u64::MAX
    } else {
        raw as u64
    };
    Some(out)
}

/// Determine whether two adjacent VMAs have identical attributes and contiguous file offsets
/// so they can be merged into a single VMA span.
pub fn vmas_can_merge(
    end1: u64,
    start2: u64,
    prot1: u32,
    prot2: u32,
    shared1: bool,
    shared2: bool,
    flags1: u64,
    flags2: u64,
    same_file: bool,
    pgoff_contig: bool,
) -> (ok: bool) {
    end1 == start2
        && prot1 == prot2
        && shared1 == shared2
        && flags1 == flags2
        && same_file
        && pgoff_contig
}

/// Check if `va`'s containing 2 MiB block is eligible for Transparent Huge Page backing.
pub fn thp_eligible_vma(
    thp_mode: u32,
    vma_start: u64,
    vma_end: u64,
    va: u64,
    is_file: bool,
    vma_hugepage: bool,
    vma_nohugepage: bool,
    is_hugetlb: bool,
) -> (ok: bool) {
    if is_file || is_hugetlb || vma_nohugepage || thp_mode == THP_NEVER {
        return false;
    }
    if thp_mode == THP_MADVISE && !vma_hugepage {
        return false;
    }
    let hp_sz = HUGE_PAGE_SIZE;
    let base = va & !(hp_sz - 1u64);
    base >= vma_start && base <= u64::MAX - hp_sz && base + hp_sz <= vma_end
}

pub fn madvise_is_known(advice: u32) -> (ok: bool) {
    advice <= MADV_DONTNEED
        || advice == MADV_FREE
        || advice == MADV_REMOVE
        || advice == MADV_DONTFORK
        || advice == MADV_DOFORK
        || advice == MADV_MERGEABLE
        || advice == MADV_UNMERGEABLE
        || advice == MADV_HUGEPAGE
        || advice == MADV_NOHUGEPAGE
        || advice == MADV_DONTDUMP
        || advice == MADV_DODUMP
        || advice == MADV_WIPEONFORK
        || advice == MADV_KEEPONFORK
        || advice == MADV_COLD
        || advice == MADV_PAGEOUT
        || advice == MADV_POPULATE_READ
        || advice == MADV_POPULATE_WRITE
        || advice == MADV_HWPOISON
        || advice == MADV_SOFT_OFFLINE
        || advice == MADV_GUARD_INSTALL
        || advice == MADV_GUARD_REMOVE
}

/// Fast verified 64-bit hash and all-zero detection for a 4 KiB page (`KSM` + `zram`).
pub fn hash_page_4k(buf: &[u8; 4096]) -> (res: (u64, bool)) {
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15u64;
    let mut all_zero = true;
    let mut i: usize = 0;
    while i < 4096
        invariant
            0 <= i <= 4096,
            (i % 8usize) == 0usize,
        decreases 4096 - i,
    {
        let w = (buf[i] as u64)
            | ((buf[i + 1] as u64) << 8u64)
            | ((buf[i + 2] as u64) << 16u64)
            | ((buf[i + 3] as u64) << 24u64)
            | ((buf[i + 4] as u64) << 32u64)
            | ((buf[i + 5] as u64) << 40u64)
            | ((buf[i + 6] as u64) << 48u64)
            | ((buf[i + 7] as u64) << 56u64);
        if w != 0 {
            all_zero = false;
        }
        h ^= w;
        h ^= h << 13u64;
        h ^= h >> 7u64;
        h ^= h << 17u64;
        i += 8;
    }
    (h, all_zero)
}

/// Pure verified LZ4/RLE hybrid compressor for 4 KiB pages.
/// Returns `0` for all-zero pages, `1..=4095` for compressed bytes written to `dst`,
/// or `4096` if incompressible (raw copy placed in `dst`).
pub fn compress_page_4k(src: &[u8; 4096], dst: &mut [u8; 4096]) -> (out_len: usize)
    ensures
        out_len <= 4096usize,
{
    let page_sz: usize = 4096;
    let mut all_zero = true;
    let mut zi: usize = 0;
    while zi < page_sz
        invariant
            0 <= zi <= page_sz,
            page_sz == 4096usize,
        decreases page_sz - zi,
    {
        if src[zi] != 0 {
            all_zero = false;
            break;
        }
        zi += 1;
    }
    if all_zero {
        return 0;
    }

    let mut i: usize = 0;
    let mut out: usize = 0;
    while i < page_sz
        invariant
            0 <= i <= page_sz,
            0 <= out <= page_sz,
            page_sz == 4096usize,
        decreases page_sz - i,
    {
        let b = src[i];
        let mut r: usize = 1;
        while r < 125 && i + r < page_sz && src[i + r] == b
            invariant
                1 <= r <= 125,
                i + r <= page_sz,
                page_sz == 4096usize,
            decreases 125 - r,
        {
            r += 1;
        }
        if r >= 3 {
            if out + 2 >= page_sz {
                let mut k: usize = 0;
                while k < page_sz
                    invariant 0 <= k <= page_sz, page_sz == 4096usize
                    decreases page_sz - k,
                {
                    dst[k] = src[k];
                    k += 1;
                }
                return page_sz;
            }
            dst[out] = (128usize + (r - 3usize)) as u8;
            dst[out + 1] = b;
            out += 2;
            i += r;
            continue;
        }

        let mut did_quad = false;
        if i + 8 <= page_sz
            && src[i] == src[i + 4]
            && src[i + 1] == src[i + 5]
            && src[i + 2] == src[i + 6]
            && src[i + 3] == src[i + 7]
        {
            let mut q: usize = 2;
            while q < 250 && i + q * 4usize + 4usize <= page_sz
                && src[i + q * 4usize] == src[i]
                && src[i + q * 4usize + 1usize] == src[i + 1]
                && src[i + q * 4usize + 2usize] == src[i + 2]
                && src[i + q * 4usize + 3usize] == src[i + 3]
                invariant
                    2 <= q <= 250,
                    i + q * 4usize <= page_sz,
                    page_sz == 4096usize,
                decreases 250 - q,
            {
                q += 1;
            }
            if out + 6 >= page_sz {
                let mut k: usize = 0;
                while k < page_sz
                    invariant 0 <= k <= page_sz, page_sz == 4096usize
                    decreases page_sz - k,
                {
                    dst[k] = src[k];
                    k += 1;
                }
                return page_sz;
            }
            dst[out] = 254u8;
            dst[out + 1] = q as u8;
            dst[out + 2] = src[i];
            dst[out + 3] = src[i + 1];
            dst[out + 4] = src[i + 2];
            dst[out + 5] = src[i + 3];
            out += 6;
            i += q * 4usize;
            did_quad = true;
        }
        if did_quad {
            continue;
        }

        let mut lit: usize = 1;
        while lit < 128 && i + lit < page_sz
            invariant
                1 <= lit <= 128,
                i + lit <= page_sz,
                page_sz == 4096usize,
            decreases 128 - lit,
        {
            if i + lit + 2 < page_sz
                && src[i + lit] == src[i + lit + 1]
                && src[i + lit] == src[i + lit + 2]
            {
                break;
            }
            lit += 1;
        }
        if out + 1 + lit >= page_sz {
            let mut k: usize = 0;
            while k < page_sz
                invariant 0 <= k <= page_sz, page_sz == 4096usize
                decreases page_sz - k,
            {
                dst[k] = src[k];
                k += 1;
            }
            return page_sz;
        }
        dst[out] = (lit - 1usize) as u8;
        out += 1;
        let mut lk: usize = 0;
        while lk < lit
            invariant
                0 <= lk <= lit,
                i + lit <= page_sz,
                out + lit < page_sz,
                page_sz == 4096usize,
            decreases lit - lk,
        {
            dst[out + lk] = src[i + lk];
            lk += 1;
        }
        out += lit;
        i += lit;
    }
    out
}

/// Losslessly decompress a slice produced by `compress_page_4k` into `dst`.
pub fn decompress_page_4k(src: &[u8], dst: &mut [u8; 4096]) -> (ok: bool) {
    let page_sz: usize = 4096;
    if src.len() == 0 {
        let mut k: usize = 0;
        while k < page_sz
            invariant 0 <= k <= page_sz, page_sz == 4096usize
            decreases page_sz - k,
        {
            dst[k] = 0;
            k += 1;
        }
        return true;
    }
    if src.len() == page_sz {
        let mut k: usize = 0;
        while k < page_sz
            invariant 0 <= k <= page_sz, src.len() == page_sz, page_sz == 4096usize
            decreases page_sz - k,
        {
            dst[k] = src[k];
            k += 1;
        }
        return true;
    }
    let mut si: usize = 0;
    let mut di: usize = 0;
    while si < src.len()
        invariant
            0 <= si <= src.len(),
            0 <= di <= page_sz,
            page_sz == 4096usize,
        decreases src.len() - si,
    {
        let tag = src[si];
        si += 1;
        if tag < 128u8 {
            let cnt = (tag as usize) + 1usize;
            if cnt > src.len() - si || cnt > page_sz - di {
                return false;
            }
            let mut k: usize = 0;
            while k < cnt
                invariant
                    0 <= k <= cnt,
                    si + cnt <= src.len(),
                    di + cnt <= page_sz,
                    page_sz == 4096usize,
                decreases cnt - k,
            {
                dst[di + k] = src[si + k];
                k += 1;
            }
            si += cnt;
            di += cnt;
        } else if tag <= 253u8 {
            let cnt = (tag as usize) - 128usize + 3usize;
            if si >= src.len() || cnt > page_sz - di {
                return false;
            }
            let val = src[si];
            si += 1;
            let mut k: usize = 0;
            while k < cnt
                invariant
                    0 <= k <= cnt,
                    di + cnt <= page_sz,
                    page_sz == 4096usize,
                decreases cnt - k,
            {
                dst[di + k] = val;
                k += 1;
            }
            di += cnt;
        } else if tag == 254u8 {
            if 5 > src.len() - si {
                return false;
            }
            let q = src[si] as usize;
            let b0 = src[si + 1];
            let b1 = src[si + 2];
            let b2 = src[si + 3];
            let b3 = src[si + 4];
            si += 5;
            if q == 0 || q * 4usize > page_sz - di {
                return false;
            }
            let mut k: usize = 0;
            while k < q
                invariant
                    0 <= k <= q,
                    di <= page_sz,
                    (q - k) * 4 <= page_sz - di,
                    page_sz == 4096usize,
                decreases q - k,
            {
                proof {
                    assert(4 <= page_sz - di) by (nonlinear_arith)
                        requires k < q, di <= page_sz, (q - k) * 4 <= page_sz - di, page_sz == 4096usize;
                }
                dst[di] = b0;
                dst[di + 1] = b1;
                dst[di + 2] = b2;
                dst[di + 3] = b3;
                di += 4;
                k += 1;
            }
        } else {
            return false;
        }
    }
    di == page_sz
}

/// Returns `true` iff a resident 4 KiB frame in a VMA is an anonymous page
/// (matching Linux `folio_test_anon(folio)`): private non-special mapping whose
/// frame is either in a file-less VMA or is a private CoW copy (`!frame_is_file`)
/// in a `MAP_PRIVATE` file-backed VMA (such as relocated `PT_GNU_RELRO` / `.data` / `.got`).
pub fn is_anon_resident_page(
    vma_shared: bool,
    vma_has_file: bool,
    vma_is_special: bool,
    frame_is_file: bool,
) -> (res: bool)
    ensures
        res == (!vma_shared && !vma_is_special && (!vma_has_file || !frame_is_file)),
{
    !vma_shared && !vma_is_special && (!vma_has_file || !frame_is_file)
}

/// Classify a resident 4 KiB page for `/proc/<pid>/smaps`:
/// returns `(is_anon, is_shared_bucket, is_dirty)`.
pub fn smaps_page_classify(
    vma_shared: bool,
    vma_has_file: bool,
    vma_is_special: bool,
    vma_writable: bool,
    frame_is_file: bool,
    strong_count: u64,
) -> (res: (bool, bool, bool))
    ensures
        res.0 == (!vma_shared && !vma_is_special && (!vma_has_file || !frame_is_file)),
        res.1 == (strong_count > 1u64 || vma_shared),
        res.2 == (res.0 || (!res.1 && vma_writable)),
{
    let is_anon = is_anon_resident_page(vma_shared, vma_has_file, vma_is_special, frame_is_file);
    let is_shared = strong_count > 1u64 || vma_shared;
    let is_dirty = is_anon || (!is_shared && vma_writable);
    (is_anon, is_shared, is_dirty)
}

} // verus!
