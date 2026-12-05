// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Boot-time memory accounting, before there is a page allocator.
//!
//! Fixed-capacity tables of regions -- no allocation to describe memory,
//! obviously -- of what the firmware gave us and what is already in use.
//! `alloc` carves from the top of the highest free gap, which is where the C
//! `memblock` takes from too (top-down keeps low memory, which devices with
//! narrow DMA masks can reach, for last). Everything handed out here is
//! handed to the buddy as "reserved" when the page allocator is built, so
//! nothing is counted twice.
use crate::{Pfn, PAGE_SHIFT, PAGE_SIZE};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_REGIONS: usize = 32;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Region {
    pub base: u64,
    pub size: u64,
}

pub open spec fn spec_max_int(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

pub open spec fn spec_max_u64(a: u64, b: u64) -> u64 {
    if a >= b { a } else { b }
}

pub open spec fn spec_end(r: Region) -> int {
    (r.base as int) + (r.size as int)
}

pub open spec fn spec_valid_region(r: Region) -> bool {
    r.size > 0 && spec_end(r) <= u64::MAX as int
}

pub open spec fn spec_contains_addr(r: Region, addr: int) -> bool {
    (r.base as int) <= addr && addr < spec_end(r)
}

#[verifier::opaque]
pub open spec fn spec_covers(s: Seq<Region>, addr: int) -> bool {
    exists|i: int| 0 <= i < s.len() && spec_contains_addr(s[i], addr)
}

#[verifier::opaque]
pub open spec fn spec_same_coverage(s1: Seq<Region>, s2: Seq<Region>) -> bool {
    forall|a: int| spec_covers(s1, a) <==> spec_covers(s2, a)
}

#[verifier::opaque]
pub open spec fn spec_coverage_add(new_s: Seq<Region>, old_s: Seq<Region>, base: int, size: int) -> bool {
    forall|a: int| spec_covers(new_s, a)
        <==> (spec_covers(old_s, a) || (base <= a && a < base + size))
}

#[verifier::opaque]
pub open spec fn spec_coverage_remove(new_s: Seq<Region>, old_s: Seq<Region>, base: int, size: int) -> bool {
    forall|a: int| spec_covers(new_s, a)
        <==> (spec_covers(old_s, a) && !(base <= a && a < base + size))
}

#[verifier::opaque]
closed spec fn spec_removed_upto(old_s: Seq<Region>, s: Seq<Region>, i: int, base: int, end: int) -> bool {
    forall|a: int| spec_covers(s, a)
        <==> (spec_covers(old_s, a)
            && !((base <= a && a < end) && (i == s.len() || a < s[i].base)))
}

pub open spec fn spec_covers_range(s: Seq<Region>, base: int, size: int) -> bool {
    forall|a: int| base <= a && a < base + size ==> spec_covers(s, a)
}

pub open spec fn spec_disjoint_from(s: Seq<Region>, base: int, size: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> spec_end(#[trigger] s[i]) <= base || base + size <= s[i].base as int
}

pub open spec fn spec_total_seq(s: Seq<Region>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_total_seq(s.drop_last()) + (s.last().size as int)
    }
}

pub open spec fn spec_sorted_valid(s: Seq<Region>) -> bool {
    (forall|i: int| 0 <= i < s.len() ==> spec_valid_region(#[trigger] s[i]))
        && (forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).base <= (#[trigger] s[j]).base)
}

pub open spec fn spec_non_overlapping(s: Seq<Region>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> spec_end(#[trigger] s[i]) <= (#[trigger] s[j]).base
}

pub open spec fn spec_strict_disjoint(s: Seq<Region>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> spec_end(#[trigger] s[i]) < (#[trigger] s[j]).base
}

pub open spec fn spec_is_pow2(align: u64) -> bool {
    align > 0 && (align & ((align - 1) as u64)) == 0
}

pub proof fn lemma_page_size()
    ensures
        PAGE_SIZE == 4096usize,
        spec_is_pow2(PAGE_SIZE as u64),
{
    assert(PAGE_SIZE == 4096usize) by (bit_vector);
    assert(spec_is_pow2(4096u64)) by (bit_vector);
}

pub proof fn lemma_wf_total_bounded(s: Seq<Region>)
    requires
        spec_sorted_valid(s),
        spec_non_overlapping(s),
    ensures
        spec_total_seq(s) >= 0,
        s.len() == 0 ==> spec_total_seq(s) == 0,
        s.len() > 0 ==> spec_total_seq(s) <= spec_end(s.last()) - (s[0].base as int),
        spec_total_seq(s) <= u64::MAX as int,
    decreases s.len(),
{
    if s.len() > 0 {
        let pre = s.drop_last();
        lemma_wf_total_bounded(pre);
        if pre.len() > 0 {
            assert(pre.last() == s[s.len() - 2]);
            assert(spec_end(pre.last()) <= s.last().base);
        }
    }
}

pub proof fn lemma_total_seq_update(s: Seq<Region>, i: int, r: Region)
    requires
        0 <= i < s.len(),
    ensures
        spec_total_seq(s.update(i, r)) == spec_total_seq(s) - (s[i].size as int) + (r.size as int),
    decreases s.len(),
{
    if s.len() > 0 {
        if i == s.len() - 1 {
            assert(s.update(i, r).drop_last() =~= s.drop_last());
            assert(s.update(i, r).last() == r);
        } else {
            assert(s.update(i, r).drop_last() =~= s.drop_last().update(i, r));
            assert(s.update(i, r).last() == s.last());
            lemma_total_seq_update(s.drop_last(), i, r);
        }
    }
}

pub proof fn lemma_total_seq_insert(s: Seq<Region>, i: int, r: Region)
    requires
        0 <= i <= s.len(),
    ensures
        spec_total_seq(s.insert(i, r)) == spec_total_seq(s) + (r.size as int),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.insert(i, r).drop_last() =~= s);
        assert(s.insert(i, r).last() == r);
    } else {
        assert(s.insert(i, r).drop_last() =~= s.drop_last().insert(i, r));
        assert(s.insert(i, r).last() == s.last());
        lemma_total_seq_insert(s.drop_last(), i, r);
    }
}

pub proof fn lemma_total_seq_remove(s: Seq<Region>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        spec_total_seq(s.remove(i)) == spec_total_seq(s) - (s[i].size as int),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.remove(i) =~= s.drop_last());
    } else {
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        assert(s.remove(i).last() == s.last());
        lemma_total_seq_remove(s.drop_last(), i);
    }
}

proof fn lemma_same_coverage_refl(s: Seq<Region>)
    ensures
        spec_same_coverage(s, s),
{
    reveal(spec_same_coverage);
}

proof fn lemma_same_coverage_trans(s1: Seq<Region>, s2: Seq<Region>, s3: Seq<Region>)
    requires
        spec_same_coverage(s1, s2),
        spec_same_coverage(s2, s3),
    ensures
        spec_same_coverage(s1, s3),
{
    reveal(spec_same_coverage);
}

proof fn lemma_coverage_add_compose(s_final: Seq<Region>, s_mid: Seq<Region>, old_s: Seq<Region>, base: int, size: int)
    requires
        spec_same_coverage(s_final, s_mid),
        spec_coverage_add(s_mid, old_s, base, size),
    ensures
        spec_coverage_add(s_final, old_s, base, size),
{
    reveal(spec_same_coverage);
    reveal(spec_coverage_add);
}

proof fn lemma_coverage_add_covers_range(new_s: Seq<Region>, old_s: Seq<Region>, base: int, size: int)
    requires
        spec_coverage_add(new_s, old_s, base, size),
    ensures
        spec_covers_range(new_s, base, size),
{
    reveal(spec_coverage_add);
}

proof fn lemma_insert_coverage_add(old_s: Seq<Region>, new_s: Seq<Region>, idx: int, r: Region)
    requires
        0 <= idx <= old_s.len(),
        new_s == old_s.insert(idx, r),
    ensures
        spec_coverage_add(new_s, old_s, r.base as int, r.size as int),
{
    reveal(spec_covers);
    reveal(spec_coverage_add);
    assert forall|a: int| spec_covers(new_s, a)
        <==> (spec_covers(old_s, a) || (r.base as int <= a && a < spec_end(r)))
    by {
        if spec_covers(new_s, a) {
            let k = choose|k: int| 0 <= k < new_s.len() && spec_contains_addr(new_s[k], a);
            if k < idx {
                assert(spec_contains_addr(old_s[k], a));
            } else if k > idx {
                assert(spec_contains_addr(old_s[k - 1], a));
            }
        }
        if spec_covers(old_s, a) {
            let k = choose|k: int| 0 <= k < old_s.len() && spec_contains_addr(old_s[k], a);
            if k < idx {
                assert(spec_contains_addr(new_s[k], a));
            } else {
                assert(spec_contains_addr(new_s[k + 1], a));
            }
        }
        if spec_contains_addr(r, a) {
            assert(spec_contains_addr(new_s[idx], a));
        }
    };
}

proof fn lemma_merge_step_same_coverage(pre_s: Seq<Region>, post_s: Seq<Region>, i: int, merged: Region)
    requires
        0 <= i && i + 1 < pre_s.len(),
        pre_s[i].base <= pre_s[i + 1].base,
        pre_s[i + 1].base <= spec_end(pre_s[i]),
        merged.base == pre_s[i].base,
        spec_end(merged) == spec_max_int(spec_end(pre_s[i]), spec_end(pre_s[i + 1])),
        post_s == pre_s.update(i, merged).remove(i + 1),
    ensures
        spec_same_coverage(post_s, pre_s),
{
    reveal(spec_covers);
    reveal(spec_same_coverage);
    assert forall|a: int| spec_covers(post_s, a) <==> spec_covers(pre_s, a) by {
        if spec_covers(post_s, a) {
            let k = choose|k: int| 0 <= k < post_s.len() && spec_contains_addr(post_s[k], a);
            if k < i {
                assert(spec_contains_addr(pre_s[k], a));
            } else if k == i {
                if a < spec_end(pre_s[i]) {
                    assert(spec_contains_addr(pre_s[i], a));
                } else {
                    assert(spec_contains_addr(pre_s[i + 1], a));
                }
            } else {
                assert(spec_contains_addr(pre_s[k + 1], a));
            }
        }
        if spec_covers(pre_s, a) {
            let k = choose|k: int| 0 <= k < pre_s.len() && spec_contains_addr(pre_s[k], a);
            if k < i {
                assert(spec_contains_addr(post_s[k], a));
            } else if k == i || k == i + 1 {
                assert(spec_contains_addr(post_s[i], a));
            } else {
                assert(spec_contains_addr(post_s[k - 1], a));
            }
        }
    };
}

proof fn lemma_cover_singleton_in_range(s: Seq<Region>, idx: int, base: int, size: int)
    requires
        0 <= idx < s.len(),
        base >= s[idx].base,
        base + size <= spec_end(s[idx]),
    ensures
        spec_covers_range(s, base, size),
{
    reveal(spec_covers);
    assert forall|a: int| base <= a && a < base + size implies spec_covers(s, a) by {
        assert(spec_contains_addr(s[idx], a));
    };
}

proof fn lemma_disjoint_subinterval(s: Seq<Region>, g_base: int, g_size: int, b: int, sz: int)
    requires
        spec_disjoint_from(s, g_base, g_size),
        g_base <= b,
        b + sz <= g_base + g_size,
    ensures
        spec_disjoint_from(s, b, sz),
{
}

impl Region {
    pub fn end(&self) -> (e: u64)
        requires
            spec_end(*self) <= u64::MAX as int,
        ensures
            e as int == spec_end(*self),
    {
        self.base + self.size
    }

    pub fn checked_end(&self) -> (e: Option<u64>)
        ensures
            e.is_some() <==> spec_end(*self) <= u64::MAX as int,
            e.is_some() ==> e.unwrap() as int == spec_end(*self),
    {
        self.base.checked_add(self.size)
    }

    pub fn is_valid(&self) -> (ok: bool)
        ensures
            ok == spec_valid_region(*self),
    {
        self.size > 0 && self.base.checked_add(self.size).is_some()
    }
}

/// Check whether `align` is a power of two (`align > 0` and single set bit).
pub const fn is_pow2(align: u64) -> (ok: bool)
    ensures
        ok == spec_is_pow2(align),
{
    align > 0 && (align & (align - 1)) == 0
}

/// Align `addr` down to a multiple of power-of-two `align`.
pub const fn align_down(addr: u64, align: u64) -> (r: u64)
    requires
        spec_is_pow2(align),
    ensures
        r <= addr,
        (r as int) % (align as int) == 0,
        addr - r < align,
        (r & ((align - 1) as u64)) == 0,
{
    let mask = align - 1;
    let r = addr & !mask;
    proof {
        assert(r <= addr) by (bit_vector)
            requires r == (addr & !mask);
        assert((r & mask) == 0u64) by (bit_vector)
            requires r == (addr & !mask);
        assert(addr - r < align) by (bit_vector)
            requires align > 0u64, mask == ((align - 1u64) as u64), r == (addr & !mask);
        assert((r % align) == 0u64) by (bit_vector)
            requires align > 0u64, mask == ((align - 1u64) as u64), (align & mask) == 0u64, (r & mask) == 0u64;
    }
    r
}

/// Checked align `addr` up to a multiple of power-of-two `align`.
pub fn checked_align_up(addr: u64, align: u64) -> (r: Option<u64>)
    requires
        spec_is_pow2(align),
    ensures
        r.is_some() <==> (addr as int) + (align as int) - 1 <= u64::MAX as int,
        r.is_some() ==> {
            let v = r.unwrap();
            v >= addr
                && (v as int) % (align as int) == 0
                && v - addr < align
                && (v & ((align - 1) as u64)) == 0
        },
{
    let mask = align - 1;
    let sum = match addr.checked_add(mask) {
        Some(v) => v,
        None => return None,
    };
    let r = sum & !mask;
    proof {
        assert(r >= addr) by (bit_vector)
            requires
                align > 0u64,
                mask == ((align - 1u64) as u64),
                addr <= u64::MAX - mask,
                sum == ((addr + mask) as u64),
                r == (sum & !mask);
        assert(r - addr < align) by (bit_vector)
            requires
                align > 0u64,
                mask == ((align - 1u64) as u64),
                addr <= u64::MAX - mask,
                sum == ((addr + mask) as u64),
                r == (sum & !mask);
        assert((r & mask) == 0u64) by (bit_vector)
            requires r == (sum & !mask);
        assert((r % align) == 0u64) by (bit_vector)
            requires align > 0u64, mask == ((align - 1u64) as u64), (align & mask) == 0u64, (r & mask) == 0u64;
    }
    Some(r)
}

/// Align `addr` up to a multiple of power-of-two `align` without overflow.
pub fn align_up(addr: u64, align: u64) -> (r: u64)
    requires
        spec_is_pow2(align),
        (addr as int) + (align as int) - 1 <= u64::MAX as int,
    ensures
        r >= addr,
        (r as int) % (align as int) == 0,
        r - addr < align,
        (r & ((align - 1) as u64)) == 0,
{
    checked_align_up(addr, align).unwrap()
}

#[derive(Debug)]
pub struct Table {
    regions: [Region; MAX_REGIONS],
    count: usize,
}

impl Table {
    pub closed spec fn spec_count(&self) -> usize {
        self.count
    }

    pub closed spec fn spec_regions(&self) -> Seq<Region> {
        self.regions@.subrange(0, self.count as int)
    }

    pub open spec fn spec_wf(&self) -> bool {
        self.spec_count() <= MAX_REGIONS
            && spec_sorted_valid(self.spec_regions())
            && spec_strict_disjoint(self.spec_regions())
    }

    pub open spec fn spec_total(&self) -> int {
        spec_total_seq(self.spec_regions())
    }

    pub const fn new() -> (t: Self)
        ensures
            t.spec_wf(),
            t.spec_count() == 0,
            t.spec_total() == 0,
    {
        Table { regions: [Region { base: 0, size: 0 }; MAX_REGIONS], count: 0 }
    }

    pub fn region_count(&self) -> (c: usize)
        ensures
            c == self.spec_count(),
    {
        self.count
    }

    pub fn region_at(&self, i: usize) -> (r: Region)
        requires
            i < self.spec_count(),
            self.spec_wf(),
        ensures
            r == self.spec_regions()[i as int],
            spec_valid_region(r),
    {
        assert(self.spec_regions()[i as int] == self.regions[i as int]);
        self.regions[i]
    }

    fn shift_insert(&mut self, i: usize, r: Region)
        requires
            old(self).spec_count() < MAX_REGIONS,
            i <= old(self).spec_count(),
        ensures
            final(self).spec_count() == old(self).spec_count() + 1,
            final(self).spec_regions() == old(self).spec_regions().insert(i as int, r),
    {
        let mut j = self.count;
        while j > i
            invariant
                i <= j <= self.count,
                self.count < MAX_REGIONS,
                forall|k: int| 0 <= k < j ==> self.regions[k] == old(self).spec_regions()[k],
                forall|k: int| j <= k < self.count ==> self.regions[k + 1] == old(self).spec_regions()[k],
            decreases j - i,
        {
            self.regions[j] = self.regions[j - 1];
            j -= 1;
        }
        self.regions[i] = r;
        self.count += 1;
        proof {
            assert(self.spec_regions() =~= old(self).spec_regions().insert(i as int, r));
        }
    }

    fn shift_remove(&mut self, i: usize)
        requires
            i < old(self).spec_count(),
            old(self).spec_count() <= MAX_REGIONS,
        ensures
            final(self).spec_count() == old(self).spec_count() - 1,
            final(self).spec_regions() == old(self).spec_regions().remove(i as int),
    {
        let mut j = i;
        while j + 1 < self.count
            invariant
                i <= j < self.count <= MAX_REGIONS,
                forall|k: int| 0 <= k < i ==> self.regions[k] == old(self).spec_regions()[k],
                forall|k: int| i <= k < j ==> self.regions[k] == old(self).spec_regions()[k + 1],
                forall|k: int| j <= k < self.count ==> self.regions[k] == old(self).spec_regions()[k],
            decreases self.count - 1 - j,
        {
            self.regions[j] = self.regions[j + 1];
            j += 1;
        }
        self.count -= 1;
        proof {
            assert(self.spec_regions() =~= old(self).spec_regions().remove(i as int));
        }
    }

    fn merge_pair(&mut self, i: usize, merged: Region)
        requires
            i + 1 < old(self).spec_count(),
            old(self).spec_count() <= MAX_REGIONS,
        ensures
            final(self).spec_count() == old(self).spec_count() - 1,
            final(self).spec_regions() == old(self).spec_regions().update(i as int, merged).remove((i + 1) as int),
    {
        self.regions[i] = merged;
        let mut j = i + 1;
        while j + 1 < self.count
            invariant
                i + 1 <= j < self.count <= MAX_REGIONS,
                self.regions[i as int] == merged,
                forall|k: int| 0 <= k < i ==> self.regions[k] == old(self).spec_regions()[k],
                forall|k: int| i + 1 <= k < j ==> self.regions[k] == old(self).spec_regions()[k + 1],
                forall|k: int| j <= k < self.count ==> self.regions[k] == old(self).spec_regions()[k],
            decreases self.count - 1 - j,
        {
            self.regions[j] = self.regions[j + 1];
            j += 1;
        }
        self.count -= 1;
        proof {
            assert(self.spec_regions() =~= old(self).spec_regions().update(i as int, merged).remove((i + 1) as int));
        }
    }

    fn split_at(&mut self, i: usize, left: Region, right: Region)
        requires
            i < old(self).spec_count(),
            old(self).spec_count() < MAX_REGIONS,
        ensures
            final(self).spec_count() == old(self).spec_count() + 1,
            final(self).spec_regions() == old(self).spec_regions().update(i as int, left).insert((i + 1) as int, right),
    {
        let mut j = self.count;
        while j > i + 1
            invariant
                i + 1 <= j <= self.count < MAX_REGIONS,
                forall|p: int| 0 <= p < j ==> self.regions[p] == old(self).spec_regions()[p],
                forall|p: int| j <= p < self.count ==> self.regions[p + 1] == old(self).spec_regions()[p],
            decreases j - (i + 1),
        {
            self.regions[j] = self.regions[j - 1];
            j -= 1;
        }
        self.regions[i] = left;
        self.regions[i + 1] = right;
        self.count += 1;
        proof {
            assert(self.spec_regions() =~= old(self).spec_regions().update(i as int, left).insert((i + 1) as int, right));
        }
    }

    /// Insert keeping the table sorted by base and merged where adjacent.
    /// Returns false when the table is full or `base + size` overflows `u64`.
    pub fn add(&mut self, base: u64, size: u64) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            !ok ==> final(self).spec_regions() == old(self).spec_regions(),
            ok && size == 0 ==> final(self).spec_regions() == old(self).spec_regions(),
            ok && size > 0 ==> (base as int) + (size as int) <= u64::MAX as int,
            ok && size > 0 ==> spec_coverage_add(final(self).spec_regions(), old(self).spec_regions(), base as int, size as int),
            ok ==> final(self).spec_total() <= old(self).spec_total() + (size as int),
            ok && spec_disjoint_from(old(self).spec_regions(), base as int, size as int)
                ==> final(self).spec_total() == old(self).spec_total() + (size as int),
    {
        if size == 0 {
            return true;
        }
        if base.checked_add(size).is_none() {
            return false;
        }
        if self.count == MAX_REGIONS {
            return false;
        }
        let mut i: usize = 0;
        while i < self.count && self.regions[i].base < base
            invariant
                0 <= i <= self.count,
                self.count < MAX_REGIONS,
                self.spec_wf(),
                self.spec_regions() == old(self).spec_regions(),
                forall|k: int| 0 <= k < i ==> old(self).spec_regions()[k].base < base,
            decreases self.count - i,
        {
            assert(self.spec_regions()[i as int] == self.regions[i as int]);
            i += 1;
        }
        proof {
            if i < self.count {
                assert(self.spec_regions()[i as int] == self.regions[i as int]);
                assert(old(self).spec_regions()[i as int].base >= base);
            }
        }

        let new_r = Region { base, size };
        self.shift_insert(i, new_r);

        proof {
            let old_s = old(self).spec_regions();
            let s_ins = self.spec_regions();
            let was_disjoint = spec_disjoint_from(old_s, base as int, size as int);
            lemma_total_seq_insert(old_s, i as int, new_r);
            lemma_insert_coverage_add(old_s, s_ins, i as int, new_r);
            lemma_insert_wf(old_s, s_ins, i as int, new_r, was_disjoint);
        }

        self.merge();
        proof {
            lemma_coverage_add_compose(
                self.spec_regions(),
                old(self).spec_regions().insert(i as int, new_r),
                old(self).spec_regions(),
                base as int,
                size as int,
            );
        }
        true
    }

    fn merge_pair_verified(&mut self, i: usize, merged: Region)
        requires
            i + 1 < old(self).spec_count(),
            old(self).spec_count() <= MAX_REGIONS,
            spec_sorted_valid(old(self).spec_regions()),
            forall|a: int, b: int| 0 <= a < b < old(self).spec_count() && a < i ==> spec_end(#[trigger] old(self).spec_regions()[a]) < (#[trigger] old(self).spec_regions()[b]).base,
            old(self).spec_regions()[(i + 1) as int].base <= spec_end(old(self).spec_regions()[i as int]),
            merged.base == old(self).spec_regions()[i as int].base,
            spec_end(merged) == spec_max_int(spec_end(old(self).spec_regions()[i as int]), spec_end(old(self).spec_regions()[(i + 1) as int])),
        ensures
            final(self).spec_count() == old(self).spec_count() - 1,
            spec_sorted_valid(final(self).spec_regions()),
            forall|k: int, l: int| 0 <= k < l < final(self).spec_count() && k < i ==> spec_end(#[trigger] final(self).spec_regions()[k]) < (#[trigger] final(self).spec_regions()[l]).base,
            spec_same_coverage(final(self).spec_regions(), old(self).spec_regions()),
            forall|init_s: Seq<Region>| #[trigger] spec_same_coverage(old(self).spec_regions(), init_s)
                ==> spec_same_coverage(final(self).spec_regions(), init_s),
            final(self).spec_total() <= old(self).spec_total(),
            spec_non_overlapping(old(self).spec_regions()) ==> spec_non_overlapping(final(self).spec_regions()),
            spec_non_overlapping(old(self).spec_regions()) ==> final(self).spec_total() == old(self).spec_total(),
    {
        self.merge_pair(i, merged);
        proof {
            let pre_s = old(self).spec_regions();
            let post_s = self.spec_regions();
            let a = pre_s[i as int];
            let b = pre_s[(i + 1) as int];
            lemma_total_seq_update(pre_s, i as int, merged);
            lemma_total_seq_remove(pre_s.update(i as int, merged), (i + 1) as int);
            lemma_merge_step_same_coverage(pre_s, post_s, i as int, merged);
            lemma_merge_step_wf(pre_s, post_s, i as int, merged, spec_non_overlapping(pre_s));
            assert(merged.size as int <= (a.size as int) + (b.size as int));
            assert forall|init_s: Seq<Region>| #[trigger] spec_same_coverage(pre_s, init_s)
                implies spec_same_coverage(post_s, init_s)
            by {
                lemma_same_coverage_trans(post_s, pre_s, init_s);
            };
        }
    }

    fn merge(&mut self)
        requires
            old(self).spec_count() <= MAX_REGIONS,
            spec_sorted_valid(old(self).spec_regions()),
        ensures
            final(self).spec_wf(),
            spec_same_coverage(final(self).spec_regions(), old(self).spec_regions()),
            final(self).spec_total() <= old(self).spec_total(),
            spec_non_overlapping(old(self).spec_regions()) ==> final(self).spec_total() == old(self).spec_total(),
    {
        proof {
            lemma_same_coverage_refl(old(self).spec_regions());
        }
        let mut i: usize = 0;
        while i + 1 < self.count
            invariant
                self.count <= MAX_REGIONS,
                0 <= i <= self.count,
                spec_sorted_valid(self.spec_regions()),
                forall|a: int, b: int| 0 <= a < b < self.count && a < i ==> spec_end(#[trigger] self.spec_regions()[a]) < (#[trigger] self.spec_regions()[b]).base,
                spec_same_coverage(self.spec_regions(), old(self).spec_regions()),
                self.spec_total() <= old(self).spec_total(),
                spec_non_overlapping(old(self).spec_regions()) ==> spec_non_overlapping(self.spec_regions()),
                spec_non_overlapping(old(self).spec_regions()) ==> self.spec_total() == old(self).spec_total(),
            decreases self.count - i,
        {
            proof {
                assert(self.spec_regions()[i as int] == self.regions[i as int]);
                assert(self.spec_regions()[(i + 1) as int] == self.regions[(i + 1) as int]);
            }
            let a = self.regions[i];
            let b = self.regions[i + 1];
            if b.base <= a.end() {
                let end = if a.end() >= b.end() { a.end() } else { b.end() };
                let merged = Region { base: a.base, size: end - a.base };
                self.merge_pair_verified(i, merged);
            } else {
                proof {
                    lemma_merge_advance_wf(self.spec_regions(), i as int);
                }
                i += 1;
            }
        }
    }

    fn remove_delete_verified(&mut self, i: usize, _base: u64, _end: u64)
        requires
            i < old(self).spec_count(),
            old(self).spec_wf(),
            forall|p: int| 0 <= p < i ==> spec_end(#[trigger] old(self).spec_regions()[p]) <= _base,
            _base <= old(self).spec_regions()[i as int].base,
            spec_end(old(self).spec_regions()[i as int]) <= _end,
        ensures
            final(self).spec_wf(),
            final(self).spec_count() == old(self).spec_count() - 1,
            forall|p: int| 0 <= p < i ==> spec_end(#[trigger] final(self).spec_regions()[p]) <= _base,
            final(self).spec_total() <= old(self).spec_total(),
            forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, old(self).spec_regions(), i as int, _base as int, _end as int)
                ==> spec_removed_upto(orig, final(self).spec_regions(), i as int, _base as int, _end as int),
            final(self).spec_count() == MAX_REGIONS ==> forall|p: int| i <= p < final(self).spec_count()
                ==> !(final(self).spec_regions()[p].base < _base && _end < spec_end(final(self).spec_regions()[p])),
    {
        self.shift_remove(i);
        proof {
            let pre_s = old(self).spec_regions();
            let post_s = self.spec_regions();
            lemma_total_seq_remove(pre_s, i as int);
            assert forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, pre_s, i as int, _base as int, _end as int)
                implies spec_removed_upto(orig, post_s, i as int, _base as int, _end as int)
            by {
                lemma_remove_delete_step(orig, pre_s, post_s, i as int, _base as int, _end as int);
            };
            // Establish wf even without orig:
            assert(spec_sorted_valid(post_s)) by {
                assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
                    let pk = if k < i as int { k } else { k + 1 };
                    let pl = if l < i as int { l } else { l + 1 };
                    assert(pre_s[pk].base <= pre_s[pl].base);
                };
            };
            assert(spec_strict_disjoint(post_s)) by {
                assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
                    let pk = if k < i as int { k } else { k + 1 };
                    let pl = if l < i as int { l } else { l + 1 };
                    assert(spec_end(pre_s[pk]) < pre_s[pl].base);
                };
            };
        }
    }

    fn remove_split_verified(&mut self, i: usize, left: Region, right: Region, _base: u64, _end: u64)
        requires
            i < old(self).spec_count(),
            old(self).spec_count() < MAX_REGIONS,
            old(self).spec_wf(),
            forall|p: int| 0 <= p < i ==> spec_end(#[trigger] old(self).spec_regions()[p]) <= _base,
            old(self).spec_regions()[i as int].base < _base,
            _end < spec_end(old(self).spec_regions()[i as int]),
            _base < _end,
            left.base == old(self).spec_regions()[i as int].base,
            spec_end(left) == _base,
            right.base == _end,
            spec_end(right) == spec_end(old(self).spec_regions()[i as int]),
        ensures
            final(self).spec_wf(),
            final(self).spec_total() <= old(self).spec_total(),
            forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, old(self).spec_regions(), i as int, _base as int, _end as int)
                ==> spec_coverage_remove(final(self).spec_regions(), orig, _base as int, (_end - _base) as int),
    {
        self.split_at(i, left, right);
        proof {
            let pre_s = old(self).spec_regions();
            let post_s = self.spec_regions();
            lemma_total_seq_update(pre_s, i as int, left);
            lemma_total_seq_insert(pre_s.update(i as int, left), (i + 1) as int, right);
            lemma_remove_split_wf(pre_s, post_s, i as int, left, right, _base as int, _end as int);
            assert forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, pre_s, i as int, _base as int, _end as int)
                implies spec_coverage_remove(post_s, orig, _base as int, (_end - _base) as int)
            by {
                lemma_remove_split_cov(orig, pre_s, post_s, i as int, left, right, _base as int, _end as int);
            };
        }
    }

    fn remove_trim_right_verified(&mut self, i: usize, left: Region, _base: u64, _end: u64)
        requires
            i < old(self).spec_count(),
            old(self).spec_wf(),
            forall|p: int| 0 <= p < i ==> spec_end(#[trigger] old(self).spec_regions()[p]) <= _base,
            old(self).spec_regions()[i as int].base < _base,
            _base < spec_end(old(self).spec_regions()[i as int]),
            spec_end(old(self).spec_regions()[i as int]) <= _end,
            left.base == old(self).spec_regions()[i as int].base,
            spec_end(left) == _base,
        ensures
            final(self).spec_wf(),
            final(self).spec_count() == old(self).spec_count(),
            forall|p: int| 0 <= p < i + 1 ==> spec_end(#[trigger] final(self).spec_regions()[p]) <= _base,
            final(self).spec_total() <= old(self).spec_total(),
            forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, old(self).spec_regions(), i as int, _base as int, _end as int)
                ==> spec_removed_upto(orig, final(self).spec_regions(), (i + 1) as int, _base as int, _end as int),
            final(self).spec_count() == MAX_REGIONS ==> forall|p: int| i + 1 <= p < final(self).spec_count()
                ==> !(final(self).spec_regions()[p].base < _base && _end < spec_end(final(self).spec_regions()[p])),
    {
        self.regions[i] = left;
        proof {
            let pre_s = old(self).spec_regions();
            let post_s = self.spec_regions();
            assert(post_s =~= pre_s.update(i as int, left));
            lemma_total_seq_update(pre_s, i as int, left);
            assert(spec_sorted_valid(post_s)) by {
                assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
                    assert(pre_s[k].base <= pre_s[l].base);
                };
            };
            assert(spec_strict_disjoint(post_s)) by {
                assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
                    assert(spec_end(pre_s[k]) < pre_s[l].base);
                };
            };
            assert forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, pre_s, i as int, _base as int, _end as int)
                implies spec_removed_upto(orig, post_s, (i + 1) as int, _base as int, _end as int)
            by {
                lemma_remove_trim_right(orig, pre_s, post_s, i as int, left, _base as int, _end as int);
            };
        }
    }

    fn remove_trim_left_verified(&mut self, i: usize, right: Region, _base: u64, _end: u64)
        requires
            i < old(self).spec_count(),
            old(self).spec_wf(),
            forall|p: int| 0 <= p < i ==> spec_end(#[trigger] old(self).spec_regions()[p]) <= _base,
            _base <= old(self).spec_regions()[i as int].base,
            old(self).spec_regions()[i as int].base < _end,
            _end < spec_end(old(self).spec_regions()[i as int]),
            right.base == _end,
            spec_end(right) == spec_end(old(self).spec_regions()[i as int]),
        ensures
            final(self).spec_wf(),
            final(self).spec_total() <= old(self).spec_total(),
            forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, old(self).spec_regions(), i as int, _base as int, _end as int)
                ==> spec_coverage_remove(final(self).spec_regions(), orig, _base as int, (_end - _base) as int),
    {
        self.regions[i] = right;
        proof {
            let pre_s = old(self).spec_regions();
            let post_s = self.spec_regions();
            assert(post_s =~= pre_s.update(i as int, right));
            lemma_total_seq_update(pre_s, i as int, right);
            assert(spec_sorted_valid(post_s)) by {
                assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
                    assert(pre_s[k].base <= pre_s[l].base);
                };
            };
            assert(spec_strict_disjoint(post_s)) by {
                assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
                    assert(spec_end(pre_s[k]) < pre_s[l].base);
                };
            };
            assert forall|orig: Seq<Region>| #[trigger] spec_removed_upto(orig, pre_s, i as int, _base as int, _end as int)
                implies spec_coverage_remove(post_s, orig, _base as int, (_end - _base) as int)
            by {
                lemma_remove_trim_left(orig, pre_s, post_s, i as int, right, _base as int, _end as int);
            };
        }
    }

    /// Remove `[base, base + size)` from the table, splitting or clipping regions as needed.
    /// Returns false if `base + size` overflows `u64` or splitting would exceed `MAX_REGIONS`.
    pub fn remove(&mut self, base: u64, size: u64) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            !ok ==> final(self).spec_regions() == old(self).spec_regions(),
            ok && size == 0 ==> final(self).spec_regions() == old(self).spec_regions(),
            ok && size > 0 ==> spec_coverage_remove(final(self).spec_regions(), old(self).spec_regions(), base as int, size as int),
            ok ==> final(self).spec_total() <= old(self).spec_total(),
    {
        if size == 0 {
            return true;
        }
        let end = match base.checked_add(size) {
            Some(e) => e,
            None => return false,
        };
        assert(base < end);
        // Check first if an interior split is needed when the table is full.
        let mut k: usize = 0;
        let mut needs_split = false;
        while k < self.count
            invariant_except_break
                !needs_split,
            invariant
                0 <= k <= self.count <= MAX_REGIONS,
                self.spec_wf(),
                self.spec_regions() == old(self).spec_regions(),
                !needs_split ==> forall|p: int| 0 <= p < k ==> !(old(self).spec_regions()[p].base < base && end < spec_end(old(self).spec_regions()[p])),
            ensures
                !needs_split ==> k == self.count,
            decreases self.count - k,
        {
            let r = self.region_at(k);
            if r.base < base && end < r.end() {
                needs_split = true;
                break;
            }
            k += 1;
        }
        if needs_split && self.count == MAX_REGIONS {
            return false;
        }
        proof {
            if self.count == MAX_REGIONS {
                assert(!needs_split);
            }
            lemma_remove_init(old(self).spec_regions(), base as int, end as int);
        }

        let mut i: usize = 0;
        let mut _done = false;
        while i < self.count
            invariant_except_break
                !_done,
                0 <= i <= self.count,
                forall|p: int| 0 <= p < i ==> spec_end(#[trigger] self.spec_regions()[p]) <= base,
                self.count == MAX_REGIONS ==> forall|p: int| i <= p < self.count ==> !(self.spec_regions()[p].base < base && end < spec_end(self.spec_regions()[p])),
                spec_removed_upto(old(self).spec_regions(), self.spec_regions(), i as int, base as int, end as int),
            invariant
                self.count <= MAX_REGIONS,
                base < end,
                end == base + size,
                size > 0,
                self.spec_wf(),
                self.spec_total() <= old(self).spec_total(),
            ensures
                _done ==> spec_coverage_remove(self.spec_regions(), old(self).spec_regions(), base as int, size as int),
                !_done ==> spec_removed_upto(old(self).spec_regions(), self.spec_regions(), self.count as int, base as int, end as int),
            decreases self.count - i,
        {
            let r = self.region_at(i);
            let r_end = r.end();
            if r_end <= base {
                proof {
                    lemma_remove_advance_disjoint_left(old(self).spec_regions(), self.spec_regions(), i as int, base as int, end as int);
                }
                i += 1;
            } else if end <= r.base {
                proof {
                    lemma_remove_done_disjoint_right(old(self).spec_regions(), self.spec_regions(), i as int, base as int, end as int);
                }
                _done = true;
                break;
            } else if base <= r.base && r_end <= end {
                // Entire region covered: remove it.
                self.remove_delete_verified(i, base, end);
            } else if r.base < base && end < r_end {
                // Strict interior split into [r.base, base) and [end, r_end).
                assert(self.count < MAX_REGIONS);
                let left = Region { base: r.base, size: base - r.base };
                let right = Region { base: end, size: r_end - end };
                self.remove_split_verified(i, left, right, base, end);
                _done = true;
                break;
            } else if r.base < base {
                // Trim right tail [base, r_end).
                let left = Region { base: r.base, size: base - r.base };
                self.remove_trim_right_verified(i, left, base, end);
                i += 1;
            } else {
                // Trim left head [r.base, end).
                let right = Region { base: end, size: r_end - end };
                self.remove_trim_left_verified(i, right, base, end);
                _done = true;
                break;
            }
        }
        proof {
            if !_done {
                lemma_remove_end_loop(old(self).spec_regions(), self.spec_regions(), base as int, end as int);
            }
        }
        true
    }

    pub fn total(&self) -> (t: u64)
        requires
            self.spec_wf(),
        ensures
            t as int == self.spec_total(),
    {
        proof {
            lemma_wf_total_bounded(self.spec_regions());
        }
        let mut sum: u64 = 0;
        let mut i: usize = 0;
        while i < self.count
            invariant
                0 <= i <= self.count,
                self.spec_wf(),
                sum as int == spec_total_seq(self.spec_regions().subrange(0, i as int)),
                sum as int <= u64::MAX as int,
            decreases self.count - i,
        {
            let r = self.region_at(i);
            proof {
                let prefix = self.spec_regions().subrange(0, (i + 1) as int);
                assert(prefix.drop_last() =~= self.spec_regions().subrange(0, i as int));
                assert(prefix.last() == r);
                lemma_wf_total_bounded(prefix);
            }
            sum += r.size;
            i += 1;
        }
        proof {
            assert(self.spec_regions().subrange(0, self.count as int) =~= self.spec_regions());
        }
        sum
    }
}

#[verifier::spinoff_prover]
proof fn lemma_insert_wf(old_s: Seq<Region>, s_ins: Seq<Region>, i: int, new_r: Region, was_disjoint: bool)
    requires
        0 <= i <= old_s.len(),
        spec_sorted_valid(old_s),
        spec_strict_disjoint(old_s),
        spec_valid_region(new_r),
        forall|k: int| 0 <= k < i ==> old_s[k].base < new_r.base,
        i < old_s.len() ==> old_s[i].base >= new_r.base,
        s_ins == old_s.insert(i, new_r),
        was_disjoint ==> spec_disjoint_from(old_s, new_r.base as int, new_r.size as int),
    ensures
        spec_sorted_valid(s_ins),
        was_disjoint ==> spec_non_overlapping(s_ins),
{
    assert(spec_sorted_valid(s_ins)) by {
        assert forall|k: int| 0 <= k < s_ins.len() implies spec_valid_region(#[trigger] s_ins[k]) by {
            if k < i {
                assert(s_ins[k] == old_s[k]);
            } else if k == i {
                assert(s_ins[i] == new_r);
            } else {
                assert(s_ins[k] == old_s[k - 1]);
            }
        };
        assert forall|a: int, b: int| 0 <= a < b < s_ins.len() implies (#[trigger] s_ins[a]).base <= (#[trigger] s_ins[b]).base by {
            if b < i {
                assert(s_ins[a] == old_s[a] && s_ins[b] == old_s[b]);
            } else if b == i {
                assert(s_ins[a] == old_s[a] && s_ins[b] == new_r);
            } else if a < i {
                assert(s_ins[a] == old_s[a] && s_ins[b] == old_s[b - 1]);
            } else if a == i {
                assert(s_ins[a] == new_r && s_ins[b] == old_s[b - 1]);
            } else {
                assert(s_ins[a] == old_s[a - 1] && s_ins[b] == old_s[b - 1]);
            }
        };
    };
    if was_disjoint {
        assert(spec_non_overlapping(s_ins)) by {
            assert forall|a: int, b: int| 0 <= a < b < s_ins.len() implies spec_end(#[trigger] s_ins[a]) <= (#[trigger] s_ins[b]).base by {
                if b < i {
                    assert(s_ins[a] == old_s[a] && s_ins[b] == old_s[b]);
                    assert(spec_end(old_s[a]) < old_s[b].base);
                } else if b == i {
                    assert(s_ins[a] == old_s[a] && s_ins[b] == new_r);
                    assert(old_s[a].base < new_r.base);
                    assert(spec_end(old_s[a]) <= new_r.base || spec_end(new_r) <= old_s[a].base);
                } else if a < i {
                    assert(s_ins[a] == old_s[a] && s_ins[b] == old_s[b - 1]);
                    assert(spec_end(old_s[a]) < old_s[b - 1].base);
                } else if a == i {
                    assert(s_ins[a] == new_r && s_ins[b] == old_s[b - 1]);
                    assert(old_s[b - 1].base >= new_r.base);
                    assert(spec_end(old_s[b - 1]) <= new_r.base || spec_end(new_r) <= old_s[b - 1].base);
                    if spec_end(old_s[b - 1]) <= new_r.base {
                        assert(old_s[b - 1].base < spec_end(old_s[b - 1]));
                    }
                } else {
                    assert(s_ins[a] == old_s[a - 1] && s_ins[b] == old_s[b - 1]);
                    assert(spec_end(old_s[a - 1]) < old_s[b - 1].base);
                }
            };
        };
    }
}

proof fn lemma_merge_step_wf(pre_s: Seq<Region>, post_s: Seq<Region>, i: int, merged: Region, non_overlapping: bool)
    requires
        0 <= i && i + 1 < pre_s.len(),
        spec_sorted_valid(pre_s),
        forall|a: int, b: int| 0 <= a < b < pre_s.len() && a < i ==> spec_end(#[trigger] pre_s[a]) < (#[trigger] pre_s[b]).base,
        pre_s[i + 1].base <= spec_end(pre_s[i]),
        merged.base == pre_s[i].base,
        spec_end(merged) == spec_max_int(spec_end(pre_s[i]), spec_end(pre_s[i + 1])),
        post_s == pre_s.update(i, merged).remove(i + 1),
        non_overlapping ==> spec_non_overlapping(pre_s),
    ensures
        spec_sorted_valid(post_s),
        forall|k: int, l: int| 0 <= k < l < post_s.len() && k < i ==> spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base,
        merged.size as int <= (pre_s[i].size as int) + (pre_s[i + 1].size as int),
        non_overlapping ==> spec_non_overlapping(post_s),
        non_overlapping ==> merged.size as int == (pre_s[i].size as int) + (pre_s[i + 1].size as int),
{
    if non_overlapping {
        assert(spec_end(pre_s[i]) <= pre_s[i + 1].base);
        assert(pre_s[i + 1].base == spec_end(pre_s[i]));
        assert(spec_end(merged) == spec_end(pre_s[i + 1]));
        assert(merged.size as int == (pre_s[i].size as int) + (pre_s[i + 1].size as int));
        assert(spec_non_overlapping(post_s)) by {
            assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) <= (#[trigger] post_s[l]).base by {
                let pk = if k < i { k } else if k == i { i + 1 } else { k + 1 };
                let pl = if l <= i { l } else { l + 1 };
                assert(spec_end(pre_s[pk]) <= pre_s[pl].base);
            };
        };
    }
    assert(spec_sorted_valid(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
            let pk = if k <= i { k } else { k + 1 };
            let pl = if l <= i { l } else { l + 1 };
            assert(pre_s[pk].base <= pre_s[pl].base);
        };
    };
    assert forall|k: int, l: int| 0 <= k < l < post_s.len() && k < i implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
        let pl = if l <= i { l } else { l + 1 };
        assert(spec_end(pre_s[k]) < pre_s[pl].base);
    };
}

proof fn lemma_merge_advance_wf(pre_s: Seq<Region>, i: int)
    requires
        0 <= i && i + 1 < pre_s.len(),
        spec_sorted_valid(pre_s),
        forall|a: int, b: int| 0 <= a < b < pre_s.len() && a < i ==> spec_end(#[trigger] pre_s[a]) < (#[trigger] pre_s[b]).base,
        spec_end(pre_s[i]) < pre_s[i + 1].base,
    ensures
        forall|k: int, l: int| 0 <= k < l < pre_s.len() && k < i + 1 ==> spec_end(#[trigger] pre_s[k]) < (#[trigger] pre_s[l]).base,
{
    assert forall|k: int, l: int| 0 <= k < l < pre_s.len() && k < i + 1 implies spec_end(#[trigger] pre_s[k]) < (#[trigger] pre_s[l]).base by {
        if k == i {
            assert(pre_s[i + 1].base <= pre_s[l].base);
        }
    };
}

proof fn lemma_removed_upto_point(old_s: Seq<Region>, s: Seq<Region>, i: int, base: int, end: int, a: int)
    requires
        spec_removed_upto(old_s, s, i, base, end),
    ensures
        spec_covers(s, a) <==> (spec_covers(old_s, a) && !((base <= a && a < end) && (i == s.len() || a < s[i].base))),
{
    reveal(spec_removed_upto);
}

proof fn lemma_covers_region_at(s: Seq<Region>, k: int, a: int)
    requires
        0 <= k < s.len(),
        spec_contains_addr(s[k], a),
    ensures
        spec_covers(s, a),
{
    reveal(spec_covers);
}

proof fn lemma_covers_witness(s: Seq<Region>, a: int) -> (k: int)
    requires
        spec_covers(s, a),
    ensures
        0 <= k < s.len(),
        spec_contains_addr(s[k], a),
{
    reveal(spec_covers);
    choose|k: int| 0 <= k < s.len() && spec_contains_addr(s[k], a)
}

proof fn lemma_remove_init(s: Seq<Region>, base: int, end: int)
    requires
        spec_sorted_valid(s),
    ensures
        spec_removed_upto(s, s, 0, base, end),
{
    reveal(spec_covers);
    reveal(spec_removed_upto);
    assert forall|a: int| spec_covers(s, a)
        <==> (spec_covers(s, a) && !((base <= a && a < end) && (0 == s.len() || a < s[0].base)))
    by {
        if spec_covers(s, a) && 0 < s.len() {
            let k = lemma_covers_witness(s, a);
            if k > 0 {
                assert(s[0].base <= s[k].base);
            }
        }
    };
}

proof fn lemma_remove_end_loop(old_s: Seq<Region>, s: Seq<Region>, base: int, end: int)
    requires
        spec_removed_upto(old_s, s, s.len() as int, base, end),
    ensures
        spec_coverage_remove(s, old_s, base, end - base),
{
    reveal(spec_removed_upto);
    reveal(spec_coverage_remove);
}

proof fn lemma_remove_advance_disjoint_left(old_s: Seq<Region>, s: Seq<Region>, i: int, base: int, end: int)
    requires
        0 <= i < s.len(),
        spec_sorted_valid(s),
        spec_strict_disjoint(s),
        spec_end(s[i]) <= base,
        spec_removed_upto(old_s, s, i, base, end),
    ensures
        spec_removed_upto(old_s, s, i + 1, base, end),
{
    assert forall|a: int| spec_covers(s, a)
        <==> (spec_covers(old_s, a) && !((base <= a && a < end) && (i + 1 == s.len() || a < s[i + 1].base)))
    by {
        lemma_removed_upto_point(old_s, s, i, base, end, a);
        if base <= a && a < end && (i + 1 == s.len() || a < s[i + 1].base) {
            if a >= s[i].base {
                assert(a >= spec_end(s[i]));
                if spec_covers(s, a) {
                    let idx = lemma_covers_witness(s, a);
                    if idx <= i {
                        assert(spec_end(s[idx]) <= spec_end(s[i]));
                    } else {
                        assert(s[idx].base >= s[i + 1].base);
                    }
                }
            }
        }
    };
    reveal(spec_removed_upto);
}

proof fn lemma_remove_done_disjoint_right(old_s: Seq<Region>, s: Seq<Region>, i: int, base: int, end: int)
    requires
        0 <= i < s.len(),
        spec_sorted_valid(s),
        spec_strict_disjoint(s),
        end <= s[i].base,
        spec_removed_upto(old_s, s, i, base, end),
    ensures
        spec_coverage_remove(s, old_s, base, end - base),
{
    reveal(spec_removed_upto);
    reveal(spec_coverage_remove);
}

proof fn lemma_remove_delete_step(old_s: Seq<Region>, pre_s: Seq<Region>, post_s: Seq<Region>, i: int, base: int, end: int)
    requires
        0 <= i < pre_s.len(),
        spec_sorted_valid(pre_s),
        spec_strict_disjoint(pre_s),
        forall|p: int| 0 <= p < i ==> spec_end(#[trigger] pre_s[p]) <= base,
        base <= pre_s[i].base,
        spec_end(pre_s[i]) <= end,
        post_s == pre_s.remove(i),
        spec_removed_upto(old_s, pre_s, i, base, end),
    ensures
        spec_sorted_valid(post_s),
        spec_strict_disjoint(post_s),
        forall|p: int| 0 <= p < i ==> spec_end(#[trigger] post_s[p]) <= base,
        spec_removed_upto(old_s, post_s, i, base, end),
{
    assert(spec_sorted_valid(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
            let pk = if k < i { k } else { k + 1 };
            let pl = if l < i { l } else { l + 1 };
            assert(pre_s[pk].base <= pre_s[pl].base);
        };
    };
    assert(spec_strict_disjoint(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
            let pk = if k < i { k } else { k + 1 };
            let pl = if l < i { l } else { l + 1 };
            assert(spec_end(pre_s[pk]) < pre_s[pl].base);
        };
    };
    assert forall|a: int| spec_covers(post_s, a)
        <==> (spec_covers(old_s, a) && !((base <= a && a < end) && (i == post_s.len() || a < post_s[i].base)))
    by {
        lemma_removed_upto_point(old_s, pre_s, i, base, end, a);
        if spec_covers(post_s, a) {
            let k = lemma_covers_witness(post_s, a);
            if k < i {
                lemma_covers_region_at(pre_s, k, a);
                assert(spec_end(pre_s[k]) <= base);
            } else {
                lemma_covers_region_at(pre_s, k + 1, a);
                assert(a >= pre_s[k + 1].base >= post_s[i].base);
            }
        }
        if spec_covers(old_s, a) && !((base <= a && a < end) && (i == post_s.len() || a < post_s[i].base)) {
            if !(base <= a && a < end) || a < pre_s[i].base {
                let k = lemma_covers_witness(pre_s, a);
                if k < i {
                    lemma_covers_region_at(post_s, k, a);
                } else if k == i {
                    assert(false);
                } else {
                    lemma_covers_region_at(post_s, k - 1, a);
                }
            } else {
                assert(i < post_s.len() && a >= post_s[i].base);
                assert(a >= pre_s[i + 1].base >= pre_s[i].base);
                let k = lemma_covers_witness(pre_s, a);
                if k < i {
                    assert(spec_end(pre_s[k]) < pre_s[i].base);
                } else if k == i {
                    assert(spec_end(pre_s[i]) < pre_s[i + 1].base);
                } else {
                    lemma_covers_region_at(post_s, k - 1, a);
                }
            }
        }
    };
    reveal(spec_removed_upto);
}

proof fn lemma_remove_split_wf(pre_s: Seq<Region>, post_s: Seq<Region>, i: int, left: Region, right: Region, base: int, end: int)
    requires
        0 <= i < pre_s.len(),
        spec_sorted_valid(pre_s),
        spec_strict_disjoint(pre_s),
        pre_s[i].base < base,
        end < spec_end(pre_s[i]),
        base < end,
        left.base == pre_s[i].base,
        spec_end(left) == base,
        right.base == end,
        spec_end(right) == spec_end(pre_s[i]),
        post_s == pre_s.update(i, left).insert(i + 1, right),
    ensures
        spec_sorted_valid(post_s),
        spec_strict_disjoint(post_s),
{
    assert(spec_sorted_valid(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
            let pk = if k <= i { k } else { k - 1 };
            let pl = if l <= i { l } else { l - 1 };
            if pk < pl {
                assert(pre_s[pk].base <= pre_s[pl].base);
            }
        };
    };
    assert(spec_strict_disjoint(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
            let pk = if k <= i { k } else { k - 1 };
            let pl = if l <= i { l } else { l - 1 };
            if pk < pl {
                assert(spec_end(pre_s[pk]) < pre_s[pl].base);
            }
        };
    };
}

proof fn lemma_remove_split_cov(old_s: Seq<Region>, pre_s: Seq<Region>, post_s: Seq<Region>, i: int, left: Region, right: Region, base: int, end: int)
    requires
        0 <= i < pre_s.len(),
        spec_strict_disjoint(pre_s),
        forall|p: int| 0 <= p < i ==> spec_end(#[trigger] pre_s[p]) <= base,
        pre_s[i].base < base,
        end < spec_end(pre_s[i]),
        base < end,
        left.base == pre_s[i].base,
        spec_end(left) == base,
        right.base == end,
        spec_end(right) == spec_end(pre_s[i]),
        post_s == pre_s.update(i, left).insert(i + 1, right),
        spec_removed_upto(old_s, pre_s, i, base, end),
    ensures
        spec_coverage_remove(post_s, old_s, base, end - base),
{
    assert forall|a: int| spec_covers(post_s, a) <==> (spec_covers(old_s, a) && !(base <= a && a < end)) by {
        lemma_removed_upto_point(old_s, pre_s, i, base, end, a);
        if spec_covers(post_s, a) {
            let k = lemma_covers_witness(post_s, a);
            if k < i {
                lemma_covers_region_at(pre_s, k, a);
                assert(spec_end(pre_s[k]) < pre_s[i].base);
            } else if k == i || k == i + 1 {
                lemma_covers_region_at(pre_s, i, a);
            } else {
                lemma_covers_region_at(pre_s, k - 1, a);
                assert(spec_end(pre_s[i]) < pre_s[k - 1].base);
            }
        }
        if spec_covers(old_s, a) && !(base <= a && a < end) {
            let k = lemma_covers_witness(pre_s, a);
            if k < i {
                lemma_covers_region_at(post_s, k, a);
            } else if k == i {
                if a < base {
                    lemma_covers_region_at(post_s, i, a);
                } else {
                    lemma_covers_region_at(post_s, i + 1, a);
                }
            } else {
                lemma_covers_region_at(post_s, k + 1, a);
            }
        }
    };
    reveal(spec_coverage_remove);
}

proof fn lemma_remove_split_step(old_s: Seq<Region>, pre_s: Seq<Region>, post_s: Seq<Region>, i: int, left: Region, right: Region, base: int, end: int)
    requires
        0 <= i < pre_s.len(),
        spec_sorted_valid(pre_s),
        spec_strict_disjoint(pre_s),
        forall|p: int| 0 <= p < i ==> spec_end(#[trigger] pre_s[p]) <= base,
        pre_s[i].base < base,
        end < spec_end(pre_s[i]),
        base < end,
        left.base == pre_s[i].base,
        spec_end(left) == base,
        right.base == end,
        spec_end(right) == spec_end(pre_s[i]),
        post_s == pre_s.update(i, left).insert(i + 1, right),
        spec_removed_upto(old_s, pre_s, i, base, end),
    ensures
        spec_sorted_valid(post_s),
        spec_strict_disjoint(post_s),
        spec_coverage_remove(post_s, old_s, base, end - base),
{
    lemma_remove_split_wf(pre_s, post_s, i, left, right, base, end);
    lemma_remove_split_cov(old_s, pre_s, post_s, i, left, right, base, end);
}

proof fn lemma_remove_trim_right(old_s: Seq<Region>, pre_s: Seq<Region>, post_s: Seq<Region>, i: int, left: Region, base: int, end: int)
    requires
        0 <= i < pre_s.len(),
        spec_sorted_valid(pre_s),
        spec_strict_disjoint(pre_s),
        forall|p: int| 0 <= p < i ==> spec_end(#[trigger] pre_s[p]) <= base,
        pre_s[i].base < base,
        base < spec_end(pre_s[i]),
        spec_end(pre_s[i]) <= end,
        left.base == pre_s[i].base,
        spec_end(left) == base,
        post_s == pre_s.update(i, left),
        spec_removed_upto(old_s, pre_s, i, base, end),
    ensures
        spec_sorted_valid(post_s),
        spec_strict_disjoint(post_s),
        forall|p: int| 0 <= p < i + 1 ==> spec_end(#[trigger] post_s[p]) <= base,
        spec_removed_upto(old_s, post_s, i + 1, base, end),
{
    assert(spec_sorted_valid(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
            assert(pre_s[k].base <= pre_s[l].base);
        };
    };
    assert(spec_strict_disjoint(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
            assert(spec_end(pre_s[k]) < pre_s[l].base);
        };
    };
    assert forall|a: int| spec_covers(post_s, a)
        <==> (spec_covers(old_s, a) && !((base <= a && a < end) && (i + 1 == post_s.len() || a < post_s[i + 1].base)))
    by {
        lemma_removed_upto_point(old_s, pre_s, i, base, end, a);
        if spec_covers(post_s, a) {
            let k = lemma_covers_witness(post_s, a);
            lemma_covers_region_at(pre_s, k, a);
            if k <= i {
                assert(a < base);
            } else {
                assert(a >= pre_s[i + 1].base);
            }
        }
        if spec_covers(old_s, a) && !((base <= a && a < end) && (i + 1 == post_s.len() || a < post_s[i + 1].base)) {
            if !(base <= a && a < end) || a < pre_s[i].base {
                let k = lemma_covers_witness(pre_s, a);
                lemma_covers_region_at(post_s, k, a);
            } else {
                assert(i + 1 < post_s.len() && a >= pre_s[i + 1].base > spec_end(pre_s[i]));
                let k = lemma_covers_witness(pre_s, a);
                assert(k > i);
                lemma_covers_region_at(post_s, k, a);
            }
        }
    };
    reveal(spec_removed_upto);
}

proof fn lemma_remove_trim_left(old_s: Seq<Region>, pre_s: Seq<Region>, post_s: Seq<Region>, i: int, right: Region, base: int, end: int)
    requires
        0 <= i < pre_s.len(),
        spec_sorted_valid(pre_s),
        spec_strict_disjoint(pre_s),
        forall|p: int| 0 <= p < i ==> spec_end(#[trigger] pre_s[p]) <= base,
        base <= pre_s[i].base,
        pre_s[i].base < end,
        end < spec_end(pre_s[i]),
        right.base == end,
        spec_end(right) == spec_end(pre_s[i]),
        post_s == pre_s.update(i, right),
        spec_removed_upto(old_s, pre_s, i, base, end),
    ensures
        spec_sorted_valid(post_s),
        spec_strict_disjoint(post_s),
        spec_coverage_remove(post_s, old_s, base, end - base),
{
    assert(spec_sorted_valid(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies (#[trigger] post_s[k]).base <= (#[trigger] post_s[l]).base by {
            assert(pre_s[k].base <= pre_s[l].base);
        };
    };
    assert(spec_strict_disjoint(post_s)) by {
        assert forall|k: int, l: int| 0 <= k < l < post_s.len() implies spec_end(#[trigger] post_s[k]) < (#[trigger] post_s[l]).base by {
            assert(spec_end(pre_s[k]) < pre_s[l].base);
        };
    };
    assert forall|a: int| spec_covers(post_s, a) <==> (spec_covers(old_s, a) && !(base <= a && a < end)) by {
        lemma_removed_upto_point(old_s, pre_s, i, base, end, a);
        if spec_covers(post_s, a) {
            let k = lemma_covers_witness(post_s, a);
            lemma_covers_region_at(pre_s, k, a);
            if k < i {
                assert(spec_end(pre_s[k]) <= base);
            }
        }
        if spec_covers(old_s, a) && !(base <= a && a < end) {
            let k = lemma_covers_witness(pre_s, a);
            lemma_covers_region_at(post_s, k, a);
        }
    };
    reveal(spec_coverage_remove);
}

/// What exists and what is spoken for.
#[derive(Debug)]
pub struct Memblock {
    pub memory: Table,
    pub reserved: Table,
}

impl Memblock {
    pub open spec fn spec_wf(&self) -> bool {
        self.memory.spec_wf() && self.reserved.spec_wf()
    }

    pub const fn new() -> (mb: Self)
        ensures
            mb.spec_wf(),
            mb.memory.spec_total() == 0,
            mb.reserved.spec_total() == 0,
    {
        Memblock { memory: Table::new(), reserved: Table::new() }
    }

    pub fn add_memory(&mut self, base: u64, size: u64) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).reserved.spec_regions() == old(self).reserved.spec_regions(),
            !ok ==> final(self).memory.spec_regions() == old(self).memory.spec_regions(),
            ok ==> final(self).memory.spec_total() <= old(self).memory.spec_total() + (size as int),
    {
        self.memory.add(base, size)
    }

    pub fn reserve(&mut self, base: u64, size: u64) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).memory.spec_regions() == old(self).memory.spec_regions(),
            !ok ==> final(self).reserved.spec_regions() == old(self).reserved.spec_regions(),
            ok ==> final(self).reserved.spec_total() <= old(self).reserved.spec_total() + (size as int),
    {
        self.reserved.add(base, size)
    }

    pub fn remove_memory(&mut self, base: u64, size: u64) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).reserved.spec_regions() == old(self).reserved.spec_regions(),
            !ok ==> final(self).memory.spec_regions() == old(self).memory.spec_regions(),
            ok ==> final(self).memory.spec_total() <= old(self).memory.spec_total(),
    {
        self.memory.remove(base, size)
    }

    /// Advance `(mi, cursor)` to yield the next page-aligned free gap inside
    /// `memory` that is disjoint from `reserved`.
    pub fn next_free_gap(&self, mi: &mut usize, cursor: &mut u64) -> (gap: Option<Region>)
        requires
            self.spec_wf(),
        ensures
            *final(mi) <= self.memory.spec_count(),
            gap.is_none() ==> *final(mi) == self.memory.spec_count(),
            gap.is_some() ==> ({
                let g = gap.unwrap();
                spec_valid_region(g)
                    && (g.base as int) % (PAGE_SIZE as int) == 0
                    && (g.size as int) % (PAGE_SIZE as int) == 0
                    && spec_covers_range(self.memory.spec_regions(), g.base as int, g.size as int)
                    && spec_disjoint_from(self.reserved.spec_regions(), g.base as int, g.size as int)
                    && (*final(mi) > *old(mi) || (*final(mi) == *old(mi) && *final(cursor) > *old(cursor)))
                    && *final(mi) >= *old(mi)
                    && (*final(mi) == *old(mi) ==> g.base >= *old(cursor))
                    && (*final(mi) > *old(mi) ==> *old(mi) < self.memory.spec_count()
                        && spec_end(self.memory.spec_regions()[*old(mi) as int]) < g.base as int)
                    && *final(mi) < self.memory.spec_count()
                    && spec_end(g) <= spec_end(self.memory.spec_regions()[*final(mi) as int])
                    && *final(cursor) >= spec_end(g)
            }),
    {
        proof {
            lemma_page_size();
        }
        let m_count = self.memory.region_count();
        let r_count = self.reserved.region_count();
        if *mi >= m_count {
            *mi = m_count;
            return None;
        }
        loop
            invariant
                self.spec_wf(),
                spec_is_pow2(PAGE_SIZE as u64),
                PAGE_SIZE == 4096usize,
                m_count == self.memory.spec_count(),
                r_count == self.reserved.spec_count(),
                *old(mi) <= *mi < m_count,
                *mi == *old(mi) ==> *cursor >= *old(cursor),
                *mi > *old(mi) ==> *old(mi) < m_count
                    && spec_end(self.memory.spec_regions()[*old(mi) as int]) < self.memory.spec_regions()[*mi as int].base,
            decreases m_count - *mi, u64::MAX - *cursor,
        {
            let mem = self.memory.region_at(*mi);
            let mem_end = mem.end();
            let start = if *cursor > mem.base { *cursor } else { mem.base };
            if start >= mem_end {
                *mi += 1;
                *cursor = 0;
                if *mi >= m_count {
                    return None;
                }
                proof {
                    assert(spec_end(self.memory.spec_regions()[(*mi - 1) as int]) < self.memory.spec_regions()[*mi as int].base);
                }
                continue;
            }
            // the next reserved region that overlaps [start, mem.end())
            let mut gap_end = mem_end;
            let mut next_cursor = mem_end;
            let mut ri: usize = 0;
            while ri < r_count
                invariant_except_break
                    gap_end == mem_end,
                    next_cursor == mem_end,
                invariant
                    self.spec_wf(),
                    r_count == self.reserved.spec_count(),
                    0 <= ri <= r_count,
                    start < mem_end,
                    start <= gap_end <= mem_end,
                    next_cursor > start,
                    forall|k: int| 0 <= k < ri ==> spec_end(#[trigger] self.reserved.spec_regions()[k]) <= start as int,
                ensures
                    ri == r_count ==> (gap_end == mem_end && next_cursor == mem_end),
                    ri < r_count ==> spec_end(self.reserved.spec_regions()[ri as int]) > start as int,
                    ri < r_count ==> (
                        self.reserved.spec_regions()[ri as int].base < mem_end ==>
                            (gap_end == spec_max_u64(self.reserved.spec_regions()[ri as int].base, start)
                                && next_cursor == spec_end(self.reserved.spec_regions()[ri as int]))
                    ),
                    ri < r_count && self.reserved.spec_regions()[ri as int].base >= mem_end ==>
                        (gap_end == mem_end && next_cursor == mem_end),
                decreases r_count - ri,
            {
                let r = self.reserved.region_at(ri);
                let r_end = r.end();
                if r_end <= start {
                    ri += 1;
                    continue;
                }
                if r.base < gap_end {
                    gap_end = if r.base > start { r.base } else { start };
                    next_cursor = r_end;
                }
                break;
            }
            *cursor = next_cursor;
            if gap_end > start {
                // whole pages only
                if let Some(b) = checked_align_up(start, PAGE_SIZE as u64) {
                    let e = align_down(gap_end, PAGE_SIZE as u64);
                    if e > b {
                        proof {
                            assert forall|k: int| 0 <= k < r_count as int implies
                                spec_end(#[trigger] self.reserved.spec_regions()[k]) <= start as int
                                    || gap_end as int <= self.reserved.spec_regions()[k].base as int
                            by {
                                if k >= ri as int && ri < r_count {
                                    let rk = self.reserved.spec_regions()[ri as int];
                                    if k == ri as int {
                                        if rk.base < mem_end {
                                            assert(gap_end > start);
                                            assert(rk.base > start);
                                            assert(gap_end == rk.base);
                                        }
                                    } else {
                                        assert(spec_end(rk) < self.reserved.spec_regions()[k].base);
                                    }
                                }
                            };
                            assert(mem.base <= start <= b < e <= gap_end <= mem_end);
                            assert(e <= next_cursor) by {
                                if ri == r_count {
                                    assert(next_cursor == mem_end);
                                } else if self.reserved.spec_regions()[ri as int].base >= mem_end {
                                    assert(next_cursor == mem_end);
                                } else {
                                    let rk = self.reserved.spec_regions()[ri as int];
                                    assert(spec_valid_region(rk));
                                    assert(gap_end == rk.base);
                                    assert(next_cursor == spec_end(rk));
                                    assert(rk.base < spec_end(rk));
                                }
                            };
                            lemma_cover_singleton_in_range(self.memory.spec_regions(), *mi as int, b as int, (e - b) as int);
                            assert((b as int) % 4096 == 0);
                            assert((e as int) % 4096 == 0);
                            assert(((e - b) as int) % 4096 == 0) by (nonlinear_arith)
                                requires
                                    (b as int) % 4096 == 0,
                                    (e as int) % 4096 == 0,
                                    e > b;
                        }
                        return Some(Region { base: b, size: e - b });
                    }
                }
            }
            if *cursor >= mem_end {
                *mi += 1;
                *cursor = 0;
                if *mi >= m_count {
                    return None;
                }
                proof {
                    assert(spec_end(self.memory.spec_regions()[(*mi - 1) as int]) < self.memory.spec_regions()[*mi as int].base);
                }
            }
        }
    }

    /// Reserve `size` bytes aligned to `align` from the top of the highest
    /// gap that fits. Returns the physical base.
    pub fn alloc(&mut self, size: u64, align: u64) -> (res: Option<u64>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).memory.spec_regions() == old(self).memory.spec_regions(),
            res.is_none() ==> final(self).reserved.spec_regions() == old(self).reserved.spec_regions(),
            res.is_some() ==> ({
                let base = res.unwrap();
                let eff_align = if align == 0 { 1u64 } else { align };
                spec_is_pow2(eff_align)
                    && (base as int) % (eff_align as int) == 0
                    && (base as int) + (size as int) <= u64::MAX as int
                    && spec_covers_range(final(self).memory.spec_regions(), base as int, size as int)
                    && spec_disjoint_from(old(self).reserved.spec_regions(), base as int, size as int)
                    && (size > 0 ==> spec_covers_range(final(self).reserved.spec_regions(), base as int, size as int))
                    && final(self).reserved.spec_total() == old(self).reserved.spec_total() + (size as int)
            }),
    {
        let align = if align > 1 { align } else { 1 };
        if !is_pow2(align) {
            return None;
        }
        let mut best: Option<u64> = None;
        let mut mi: usize = 0;
        let mut cursor: u64 = 0;
        while let Some(gap) = self.next_free_gap(&mut mi, &mut cursor)
            invariant
                self.spec_wf(),
                mi <= self.memory.spec_count(),
                spec_is_pow2(align),
                best.is_some() ==> ({
                    let b = best.unwrap();
                    (b as int) % (align as int) == 0
                        && (b as int) + (size as int) <= u64::MAX as int
                        && spec_covers_range(self.memory.spec_regions(), b as int, size as int)
                        && spec_disjoint_from(self.reserved.spec_regions(), b as int, size as int)
                }),
            decreases self.memory.spec_count() - mi, u64::MAX - cursor,
        {
            if gap.size < size {
                continue;
            }
            let top = gap.end() - size;
            let base = align_down(top, align);
            if base >= gap.base && base + size <= gap.end() {
                proof {
                    reveal(spec_covers);
                    assert forall|a: int| base as int <= a && a < (base as int) + (size as int) implies
                        spec_covers(self.memory.spec_regions(), a)
                    by {
                        assert(spec_covers(self.memory.spec_regions(), a));
                    };
                    lemma_disjoint_subinterval(
                        self.reserved.spec_regions(),
                        gap.base as int,
                        gap.size as int,
                        base as int,
                        size as int,
                    );
                }
                let cand = match best {
                    Some(b) => if b > base { b } else { base },
                    None => base,
                };
                best = Some(cand);
            }
        }
        let base = best?;
        if self.reserved.add(base, size) {
            proof {
                if size > 0 {
                    lemma_coverage_add_covers_range(
                        self.reserved.spec_regions(),
                        old(self).reserved.spec_regions(),
                        base as int,
                        size as int,
                    );
                }
            }
            Some(base)
        } else {
            None
        }
    }

    /// Bytes not reserved, rounded to whole pages.
    pub fn free_pages(&self) -> (pages: usize)
        requires
            self.spec_wf(),
        ensures
            (pages as int) * (PAGE_SIZE as int) <= u64::MAX as int,
    {
        proof {
            lemma_page_size();
        }
        let mut total_pages: usize = 0;
        let mut mi: usize = 0;
        let mut cursor: u64 = 0;
        while let Some(gap) = self.next_free_gap(&mut mi, &mut cursor)
            invariant
                self.spec_wf(),
                PAGE_SIZE == 4096usize,
                mi <= self.memory.spec_count(),
                (total_pages as int) * 4096 <= u64::MAX as int,
                mi < self.memory.spec_count() ==> (total_pages as int) * 4096 <= cursor as int
                    && (total_pages as int) * 4096 <= spec_end(self.memory.spec_regions()[mi as int]),
            decreases self.memory.spec_count() - mi, u64::MAX - cursor,
        {
            let gp = (gap.size / (PAGE_SIZE as u64)) as usize;
            proof {
                assert((total_pages as int) * 4096 <= gap.base as int);
                assert((gap.size as int) % 4096 == 0);
                assert((gp as int) * 4096 == gap.size as int) by (nonlinear_arith)
                    requires
                        (gap.size as int) % 4096 == 0,
                        gp == (gap.size / 4096u64) as usize,
                        gap.size <= u64::MAX;
                assert((total_pages as int + gp as int) * 4096 <= spec_end(gap) <= u64::MAX as int);
            }
            total_pages += gp;
        }
        total_pages
    }
}

/// A page frame number for a physical address.
pub fn pfn_of(pa: u64) -> (pfn: Pfn)
    ensures
        pfn == (pa >> PAGE_SHIFT) as Pfn,
{
    (pa >> PAGE_SHIFT) as Pfn
}

pub struct FreeIter<'a> {
    mb: &'a Memblock,
    mi: usize,
    cursor: u64,
}

impl Memblock {
    pub closed spec fn spec_memory_count(&self) -> usize {
        self.memory.spec_count()
    }

    /// Free gaps: memory minus reserved, as (base, size) pairs in address
    /// order. This is what the buddy is built from.
    pub fn free_regions(&self) -> (it: FreeIter<'_>)
        ensures
            it.spec_mb() == self,
            it.spec_mi() == 0usize,
            it.spec_cursor() == 0u64,
            self.spec_wf() ==> it.spec_wf(),
    {
        FreeIter { mb: self, mi: 0, cursor: 0 }
    }
}

impl<'a> FreeIter<'a> {
    pub closed spec fn spec_mb(&self) -> &'a Memblock {
        self.mb
    }

    pub closed spec fn spec_mi(&self) -> usize {
        self.mi
    }

    pub closed spec fn spec_cursor(&self) -> u64 {
        self.cursor
    }

    pub closed spec fn spec_wf(&self) -> bool {
        self.mb.spec_wf()
    }

    pub fn next_region(&mut self) -> (gap: Option<Region>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_mb() == old(self).spec_mb(),
            final(self).spec_wf(),
            final(self).spec_mi() <= old(self).spec_mb().spec_memory_count(),
            gap.is_some() ==> (
                (final(self).spec_mi() > old(self).spec_mi()
                    || (final(self).spec_mi() == old(self).spec_mi() && final(self).spec_cursor() > old(self).spec_cursor()))
                && final(self).spec_mi() >= old(self).spec_mi()
                && final(self).spec_mi() < old(self).spec_mb().spec_memory_count()
            ),
            gap.is_none() ==> final(self).spec_mi() == old(self).spec_mb().spec_memory_count(),
    {
        self.mb.next_free_gap(&mut self.mi, &mut self.cursor)
    }
}

} // verus!
