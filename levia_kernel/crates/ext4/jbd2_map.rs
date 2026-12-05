// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified open-addressed hash map (`VMap`) and hash set (`VSet`) for JBD2 and ext4 caches.

use alloc::sync::Arc;
use alloc::vec::Vec;
use crate::raw::{GOOD_OLD_INODE_SIZE, I_CTIME, I_CTIME_EXTRA, I_MTIME, I_MTIME_EXTRA};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub(crate) const VMAP_BUCKETS: usize = 1024;
const VMAP_SMALL_CAP: usize = 8;

pub(crate) trait VKey: Copy + Eq {
    spec fn spec_bucket(self) -> int;
    proof fn lemma_bucket_bounds(self)
        ensures 0 <= self.spec_bucket() < VMAP_BUCKETS as int;
    fn bucket(&self) -> (b: usize)
        ensures b as int == self.spec_bucket() && b < VMAP_BUCKETS;
    fn eq_key(&self, other: &Self) -> (eq: bool)
        ensures eq == (*self == *other);
}

impl VKey for u64 {
    open spec fn spec_bucket(self) -> int { ((self ^ (self >> 10u64) ^ (self >> 20u64)) & 1023u64) as int }
    proof fn lemma_bucket_bounds(self) {
        assert(((self ^ (self >> 10u64) ^ (self >> 20u64)) & 1023u64) < 1024u64) by (bit_vector);
    }
    fn bucket(&self) -> (b: usize) {
        let h = (*self ^ (*self >> 10u64) ^ (*self >> 20u64)) & 1023u64;
        proof { assert(h < 1024u64) by (bit_vector) requires h == ((*self ^ (*self >> 10u64) ^ (*self >> 20u64)) & 1023u64); }
        h as usize
    }
    fn eq_key(&self, other: &Self) -> (eq: bool) { *self == *other }
}

impl VKey for u32 {
    open spec fn spec_bucket(self) -> int { ((self ^ (self >> 10u32) ^ (self >> 20u32)) & 1023u32) as int }
    proof fn lemma_bucket_bounds(self) {
        assert(((self ^ (self >> 10u32) ^ (self >> 20u32)) & 1023u32) < 1024u32) by (bit_vector);
    }
    fn bucket(&self) -> (b: usize) {
        let h = (*self ^ (*self >> 10u32) ^ (*self >> 20u32)) & 1023u32;
        proof { assert(h < 1024u32) by (bit_vector) requires h == ((*self ^ (*self >> 10u32) ^ (*self >> 20u32)) & 1023u32); }
        h as usize
    }
    fn eq_key(&self, other: &Self) -> (eq: bool) { *self == *other }
}

pub(crate) open spec fn spec_bucket_unique<K, V>(s: Seq<(K, V)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).0 != (#[trigger] s[j]).0
}

pub(crate) open spec fn spec_bucket_in_slot<K: VKey, V>(s: Seq<(K, V)>, bi: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0.spec_bucket() == bi
}

pub(crate) open spec fn spec_bucket_map<K, V>(s: Seq<(K, V)>, n: int) -> Map<K, V>
    decreases n,
{
    if n <= 0 { Map::empty() } else { spec_bucket_map(s, n - 1).insert(s[n - 1].0, s[n - 1].1) }
}

pub(crate) open spec fn spec_buckets_map<K: VKey, V>(bs: Seq<Vec<(K, V)>>, n: int) -> Map<K, V>
    decreases n,
{
    if n <= 0 {
        Map::empty()
    } else {
        spec_buckets_map(bs, n - 1).union_prefer_right(
            spec_bucket_map(bs[n - 1]@, bs[n - 1]@.len() as int)
        )
    }
}

proof fn lemma_bucket_map_has_idx<K, V>(s: Seq<(K, V)>, n: int, idx: int)
    requires 0 <= idx < n <= s.len(), spec_bucket_unique(s),
    ensures
        spec_bucket_map(s, n).contains_key(s[idx].0),
        spec_bucket_map(s, n)[s[idx].0] == s[idx].1,
    decreases n,
{
    if n - 1 != idx {
        lemma_bucket_map_has_idx(s, n - 1, idx);
        assert(s[idx].0 != s[n - 1].0);
    }
}

proof fn lemma_bucket_map_only_in_slot<K: VKey, V>(s: Seq<(K, V)>, n: int, bi: int, k: K)
    requires 0 <= n <= s.len(), spec_bucket_in_slot(s, bi), k.spec_bucket() != bi,
    ensures !spec_bucket_map(s, n).contains_key(k),
    decreases n,
{
    if n > 0 {
        lemma_bucket_map_only_in_slot(s, n - 1, bi, k);
        assert(s[n - 1].0.spec_bucket() == bi);
    }
}

proof fn lemma_bucket_map_not_in<K, V>(s: Seq<(K, V)>, n: int, k: K)
    requires 0 <= n <= s.len(), forall|i: int| 0 <= i < n ==> (#[trigger] s[i]).0 != k,
    ensures !spec_bucket_map(s, n).contains_key(k),
    decreases n,
{
    if n > 0 { lemma_bucket_map_not_in(s, n - 1, k); }
}

proof fn lemma_bucket_map_eq<K, V>(s: Seq<(K, V)>, n: int, k: K)
    requires 0 <= n <= s.len(), spec_bucket_unique(s),
    ensures
        spec_bucket_map(s, n).contains_key(k) <==> (exists|i: int| 0 <= i < n && (#[trigger] s[i]).0 == k),
    decreases n,
{
    if n > 0 {
        lemma_bucket_map_eq(s, n - 1, k);
        if s[n - 1].0 == k {
            assert(0 <= n - 1 < n && s[n - 1].0 == k);
        }
    }
}

proof fn lemma_buckets_map_at<K: VKey, V>(bs: Seq<Vec<(K, V)>>, n: int, k: K)
    requires
        0 <= n <= bs.len(),
        forall|bi: int| 0 <= bi < n ==>
            spec_bucket_unique((#[trigger] bs[bi])@) && spec_bucket_in_slot(bs[bi]@, bi),
    ensures
        0 <= k.spec_bucket() < n ==> (
            spec_buckets_map(bs, n).contains_key(k) == spec_bucket_map(bs[k.spec_bucket()]@, bs[k.spec_bucket()]@.len() as int).contains_key(k)
            && (spec_buckets_map(bs, n).contains_key(k) ==> spec_buckets_map(bs, n)[k] == spec_bucket_map(bs[k.spec_bucket()]@, bs[k.spec_bucket()]@.len() as int)[k])
        ),
        !(0 <= k.spec_bucket() < n) ==> !spec_buckets_map(bs, n).contains_key(k),
    decreases n,
{
    if n > 0 {
        lemma_buckets_map_at(bs, n - 1, k);
        if k.spec_bucket() != n - 1 {
            lemma_bucket_map_only_in_slot(bs[n - 1]@, bs[n - 1]@.len() as int, n - 1, k);
        }
    }
}

proof fn lemma_map_eq<K, V>(a: Map<K, V>, b: Map<K, V>)
    requires
        forall|x: K| #[trigger] a.contains_key(x) ==> b.contains_key(x) && a[x] == b[x],
        forall|x: K| #[trigger] b.contains_key(x) ==> a.contains_key(x),
    ensures a == b,
{
    assert(a =~= b);
}

spec fn spec_buckets_len<K, V>(bs: Seq<Vec<(K, V)>>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0nat
    } else {
        spec_buckets_len(bs, n - 1) + bs[n - 1]@.len()
    }
}

proof fn lemma_buckets_len_zero<K, V>(bs: Seq<Vec<(K, V)>>, n: int)
    requires
        0 <= n <= bs.len(),
        spec_buckets_len(bs, n) == 0nat,
    ensures
        forall|bi: int| 0 <= bi < n ==> (#[trigger] bs[bi])@.len() == 0,
    decreases n,
{
    if n > 0 {
        lemma_buckets_len_zero(bs, n - 1);
    }
}

proof fn lemma_all_empty_buckets_len<K, V>(bs: Seq<Vec<(K, V)>>, n: int)
    requires
        0 <= n <= bs.len(),
        forall|j: int| 0 <= j < n ==> (#[trigger] bs[j])@.len() == 0,
    ensures
        spec_buckets_len(bs, n) == 0nat,
    decreases n,
{
    if n > 0 {
        lemma_all_empty_buckets_len(bs, n - 1);
    }
}

proof fn lemma_buckets_len_ge_slot<K, V>(bs: Seq<Vec<(K, V)>>, n: int, bi: int)
    requires
        0 <= bi < n <= bs.len(),
    ensures
        bs[bi]@.len() <= spec_buckets_len(bs, n),
    decreases n,
{
    if n - 1 != bi {
        lemma_buckets_len_ge_slot(bs, n - 1, bi);
    }
}

proof fn lemma_buckets_len_all_eq<K, V>(
    bs0: Seq<Vec<(K, V)>>,
    bs1: Seq<Vec<(K, V)>>,
    n: int,
)
    requires
        0 <= n <= bs0.len(),
        n <= bs1.len(),
        forall|j: int| 0 <= j < n ==> (#[trigger] bs1[j])@ == bs0[j]@,
    ensures
        spec_buckets_len(bs1, n) == spec_buckets_len(bs0, n),
    decreases n,
{
    if n > 0 {
        assert(bs1[n - 1]@ == bs0[n - 1]@);
        lemma_buckets_len_all_eq(bs0, bs1, n - 1);
    }
}

proof fn lemma_buckets_len_update<K, V>(
    bs0: Seq<Vec<(K, V)>>,
    bs1: Seq<Vec<(K, V)>>,
    n: int,
    bi: int,
)
    requires
        0 <= bi < n <= bs0.len(),
        bs0.len() == bs1.len(),
        forall|j: int| 0 <= j < n && j != bi ==> (#[trigger] bs1[j])@ == bs0[j]@,
    ensures
        spec_buckets_len(bs1, n) + bs0[bi]@.len() == spec_buckets_len(bs0, n) + bs1[bi]@.len(),
    decreases n,
{
    if n > 0 {
        if n - 1 == bi {
            assert forall|j: int| 0 <= j < n - 1 implies (#[trigger] bs1[j])@ == bs0[j]@ by {};
            lemma_buckets_len_all_eq(bs0, bs1, n - 1);
        } else {
            assert(bs1[n - 1]@ == bs0[n - 1]@);
            lemma_buckets_len_update(bs0, bs1, n - 1, bi);
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct VMap<K: VKey, V> {
    pub(crate) small: Vec<(K, V)>,
    pub(crate) buckets: Vec<Vec<(K, V)>>,
    pub(crate) len: usize,
}

impl<K: VKey, V> VMap<K, V> {
    pub(crate) closed spec fn wf(&self) -> bool {
        (self.buckets@.len() == 0 ==> (
            self.small@.len() <= VMAP_SMALL_CAP
            && spec_bucket_unique(self.small@)
            && self.len == self.small@.len()
        ))
        && (self.buckets@.len() > 0 ==> (
            self.buckets@.len() == VMAP_BUCKETS
            && self.small@.len() == 0
            && (
                (self.len < usize::MAX && (self.len as nat) == spec_buckets_len(self.buckets@, VMAP_BUCKETS as int))
                || (self.len == usize::MAX && spec_buckets_len(self.buckets@, VMAP_BUCKETS as int) >= usize::MAX as nat)
            )
            && forall|bi: int| 0 <= bi < self.buckets@.len() ==>
                spec_bucket_unique((#[trigger] self.buckets@[bi])@)
                && spec_bucket_in_slot(self.buckets@[bi]@, bi)
        ))
    }

    pub(crate) closed spec fn view(&self) -> Map<K, V> {
        if self.buckets@.len() == 0 {
            spec_bucket_map(self.small@, self.small@.len() as int)
        } else {
            spec_buckets_map(self.buckets@, self.buckets@.len() as int)
        }
    }

    pub(crate) fn new() -> (r: Self)
        ensures r.wf(), r@ == Map::<K, V>::empty(), r.len == 0,
    {
        VMap { small: Vec::new(), buckets: Vec::new(), len: 0 }
    }

    pub(crate) fn len(&self) -> (n: usize)
        ensures n == self.len,
    {
        self.len
    }

    pub(crate) fn is_empty(&self) -> (e: bool)
        requires self.wf(),
        ensures
            e ==> (self.len == 0 && self@ == Map::<K, V>::empty()),
            (!e && self.len > 0) || self.len == 0,
    {
        if self.len == 0 {
            proof {
                if self.buckets@.len() == 0 {
                    assert(self.small@.len() == 0);
                } else {
                    lemma_buckets_len_zero(self.buckets@, VMAP_BUCKETS as int);
                    assert forall|k: K| #[trigger] self@.contains_key(k) implies false by {
                        k.lemma_bucket_bounds();
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, k);
                        assert(self.buckets@[k.spec_bucket()]@.len() == 0);
                        lemma_bucket_map_not_in(self.buckets@[k.spec_bucket()]@, 0, k);
                    };
                    assert(self@ =~= Map::<K, V>::empty());
                }
            }
            true
        } else {
            false
        }
    }

    pub(crate) fn clear(&mut self)
        requires old(self).wf(),
        ensures final(self).wf(), final(self)@ == Map::<K, V>::empty(), final(self).len == 0,
    {
        self.small.clear();
        self.buckets.clear();
        self.len = 0;
    }

    pub(crate) fn get(&self, k: &K) -> (res: Option<&V>)
        requires self.wf(),
        ensures
            res matches Some(v) ==> (self@.contains_key(*k) && *v == self@[*k]),
            res is None ==> !self@.contains_key(*k),
    {
        if self.len == 0 {
            proof {
                if self.buckets@.len() == 0 {
                    lemma_bucket_map_not_in(self.small@, 0, *k);
                } else {
                    lemma_buckets_len_zero(self.buckets@, VMAP_BUCKETS as int);
                    k.lemma_bucket_bounds();
                    lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, *k);
                    lemma_bucket_map_not_in(self.buckets@[k.spec_bucket()]@, 0, *k);
                }
            }
            return None;
        }
        if self.buckets.len() == 0 {
            let b = &self.small;
            let mut i: usize = 0;
            while i < b.len()
                invariant
                    0 <= i <= b@.len(),
                    self.wf(),
                    self.buckets@.len() == 0,
                    b@ == self.small@,
                    self@ == spec_bucket_map(b@, b@.len() as int),
                    forall|p: int| 0 <= p < i ==> (#[trigger] b@[p]).0 != *k,
                decreases b@.len() - i,
            {
                if b[i].0.eq_key(k) {
                    proof {
                        lemma_bucket_map_has_idx(b@, b@.len() as int, i as int);
                    }
                    return Some(&b[i].1);
                }
                i += 1;
            }
            proof {
                lemma_bucket_map_not_in(b@, b@.len() as int, *k);
            }
            return None;
        }
        let bi = k.bucket();
        let b = &self.buckets[bi];
        proof {
            lemma_buckets_map_at(self.buckets@, self.buckets@.len() as int, *k);
        }
        let mut i: usize = 0;
        while i < b.len()
            invariant
                0 <= i <= b@.len(),
                self.wf(),
                self.buckets@.len() == VMAP_BUCKETS,
                bi < self.buckets@.len(),
                bi == k.spec_bucket(),
                b@ == self.buckets@[bi as int]@,
                self@.contains_key(*k) == spec_bucket_map(b@, b@.len() as int).contains_key(*k),
                self@.contains_key(*k) ==> self@[*k] == spec_bucket_map(b@, b@.len() as int)[*k],
                forall|p: int| 0 <= p < i ==> (#[trigger] b@[p]).0 != *k,
            decreases b@.len() - i,
        {
            if b[i].0.eq_key(k) {
                proof {
                    lemma_bucket_map_has_idx(b@, b@.len() as int, i as int);
                }
                return Some(&b[i].1);
            }
            i += 1;
        }
        proof {
            lemma_bucket_map_not_in(b@, b@.len() as int, *k);
        }
        None
    }

    pub(crate) fn contains_key(&self, k: &K) -> (found: bool)
        requires self.wf(),
        ensures found == self@.contains_key(*k),
    {
        self.get(k).is_some()
    }

    fn recompute_buckets_len(&self) -> (res: usize)
        requires
            self.buckets@.len() == VMAP_BUCKETS,
        ensures
            (res < usize::MAX && (res as nat) == spec_buckets_len(self.buckets@, VMAP_BUCKETS as int))
            || (res == usize::MAX && spec_buckets_len(self.buckets@, VMAP_BUCKETS as int) >= usize::MAX as nat),
    {
        let mut tot: usize = 0;
        let mut bi: usize = 0;
        while bi < VMAP_BUCKETS
            invariant
                0 <= bi <= VMAP_BUCKETS,
                self.buckets@.len() == VMAP_BUCKETS,
                (tot < usize::MAX && (tot as nat) == spec_buckets_len(self.buckets@, bi as int))
                || (tot == usize::MAX && spec_buckets_len(self.buckets@, bi as int) >= usize::MAX as nat),
            decreases VMAP_BUCKETS - bi,
        {
            let cnt = self.buckets[bi].len();
            if tot >= usize::MAX - cnt {
                tot = usize::MAX;
            } else {
                tot = tot + cnt;
            }
            bi += 1;
        }
        tot
    }

    fn insert_into_buckets(&mut self, k: K, v: V) -> (is_new: bool)
        requires
            old(self).wf(),
            old(self).buckets@.len() == VMAP_BUCKETS,
        ensures
            final(self).wf(),
            final(self).buckets@.len() == VMAP_BUCKETS,
            final(self)@ == old(self)@.insert(k, v),
            is_new == !old(self)@.contains_key(k),
    {
        let ghost pre_map = self@;
        let ghost pre_bs = self.buckets@;
        let ghost pre_len = self.len;
        let bi = k.bucket();
        let mut bucket: Vec<(K, V)> = Vec::new();
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        let mut i: usize = 0;
        let ghost orig_b = bucket@;
        while i < bucket.len()
            invariant
                0 <= i <= bucket@.len(),
                bi < VMAP_BUCKETS,
                bi == k.spec_bucket(),
                bucket@ == orig_b,
                orig_b == pre_bs[bi as int]@,
                pre_bs.len() == VMAP_BUCKETS,
                pre_map == spec_buckets_map(pre_bs, VMAP_BUCKETS as int),
                pre_map == old(self)@,
                self.buckets@.len() == VMAP_BUCKETS,
                self.small@.len() == 0,
                self.len == pre_len,
                (pre_len < usize::MAX && (pre_len as nat) == spec_buckets_len(pre_bs, VMAP_BUCKETS as int))
                || (pre_len == usize::MAX && spec_buckets_len(pre_bs, VMAP_BUCKETS as int) >= usize::MAX as nat),
                spec_bucket_unique(bucket@),
                spec_bucket_in_slot(bucket@, bi as int),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS ==>
                    spec_bucket_unique((#[trigger] pre_bs[bj])@)
                    && spec_bucket_in_slot(pre_bs[bj]@, bj),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS && bj != bi as int ==> (
                    self.buckets@[bj]@ == pre_bs[bj]@
                    && spec_bucket_unique((#[trigger] self.buckets@[bj])@)
                    && spec_bucket_in_slot(self.buckets@[bj]@, bj)
                ),
                forall|p: int| 0 <= p < i ==> (#[trigger] bucket@[p]).0 != k,
            decreases bucket@.len() - i,
        {
            if bucket[i].0.eq_key(&k) {
                bucket[i] = (k, v);
                core::mem::swap(&mut bucket, &mut self.buckets[bi]);
                proof {
                    lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
                    let ghost res_map = pre_map.insert(k, v);
                    assert(pre_map.contains_key(k)) by {
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, k);
                        lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, i as int);
                    };
                    assert forall|x: K| #[trigger] self@.contains_key(x) implies res_map.contains_key(x) && self@[x] == res_map[x] by {
                        x.lemma_bucket_bounds();
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                        if x.spec_bucket() == bi as int {
                            let nb = self.buckets@[bi as int]@;
                            if x == k {
                                lemma_bucket_map_has_idx(nb, nb.len() as int, i as int);
                            } else {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                    let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                    lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, p);
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        }
                    };
                    assert forall|x: K| #[trigger] res_map.contains_key(x) implies self@.contains_key(x) by {
                        x.lemma_bucket_bounds();
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                        if x.spec_bucket() == bi as int {
                            let nb = self.buckets@[bi as int]@;
                            if x == k {
                                lemma_bucket_map_has_idx(nb, nb.len() as int, i as int);
                            } else {
                                lemma_bucket_map_eq(orig_b, orig_b.len() as int, x);
                                if exists|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x {
                                    let p = choose|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x;
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        }
                    };
                    lemma_map_eq(self@, res_map);
                }
                return false;
            }
            i += 1;
        }
        bucket.push((k, v));
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        if self.len < usize::MAX {
            self.len += 1;
        }
        proof {
            lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
            let ghost res_map = pre_map.insert(k, v);
            assert(!pre_map.contains_key(k)) by {
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, k);
                lemma_bucket_map_not_in(orig_b, orig_b.len() as int, k);
            };
            assert forall|x: K| #[trigger] self@.contains_key(x) implies res_map.contains_key(x) && self@[x] == res_map[x] by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                if x.spec_bucket() == bi as int {
                    let nb = self.buckets@[bi as int]@;
                    if x == k {
                        lemma_bucket_map_has_idx(nb, nb.len() as int, orig_b.len() as int);
                    } else {
                        lemma_bucket_map_eq(nb, nb.len() as int, x);
                        if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                            let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                            lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, p);
                            lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                        }
                    }
                }
            };
            assert forall|x: K| #[trigger] res_map.contains_key(x) implies self@.contains_key(x) by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                if x.spec_bucket() == bi as int {
                    let nb = self.buckets@[bi as int]@;
                    if x == k {
                        lemma_bucket_map_has_idx(nb, nb.len() as int, orig_b.len() as int);
                    } else {
                        lemma_bucket_map_eq(orig_b, orig_b.len() as int, x);
                        if exists|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x {
                            let p = choose|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x;
                            lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                        }
                    }
                }
            };
            lemma_map_eq(self@, res_map);
        }
        true
    }

    fn promote_small_to_buckets(&mut self)
        requires
            old(self).wf(),
            old(self).buckets@.len() == 0,
        ensures
            final(self).wf(),
            final(self).buckets@.len() == VMAP_BUCKETS,
            final(self)@ == old(self)@,
    {
        let mut src: Vec<(K, V)> = Vec::new();
        core::mem::swap(&mut src, &mut self.small);
        let ghost orig_s = src@;
        let ghost orig_map = spec_bucket_map(orig_s, orig_s.len() as int);
        let mut bs: Vec<Vec<(K, V)>> = Vec::with_capacity(VMAP_BUCKETS);
        let mut bi: usize = 0;
        while bi < VMAP_BUCKETS
            invariant
                0 <= bi <= VMAP_BUCKETS,
                bs@.len() == bi,
                forall|j: int| 0 <= j < bi ==> (#[trigger] bs@[j])@.len() == 0,
            decreases VMAP_BUCKETS - bi,
        {
            bs.push(Vec::new());
            bi += 1;
        }
        self.buckets = bs;
        self.len = 0;
        proof {
            lemma_all_empty_buckets_len(self.buckets@, VMAP_BUCKETS as int);
            assert forall|x: K| !self@.contains_key(x) by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                lemma_bucket_map_not_in(self.buckets@[x.spec_bucket()]@, 0, x);
            };
            lemma_map_eq(self@, Map::empty());
        }
        while src.len() > 0
            invariant
                self.wf(),
                self.buckets@.len() == VMAP_BUCKETS,
                src@.len() <= orig_s.len(),
                src@ == orig_s.subrange(0, src@.len() as int),
                spec_bucket_unique(orig_s),
                orig_map == spec_bucket_map(orig_s, orig_s.len() as int),
                forall|x: K| #[trigger] self@.contains_key(x) <==>
                    (exists|j: int| src@.len() <= j < orig_s.len() && orig_s[j].0 == x),
                forall|j: int| src@.len() <= j < orig_s.len() ==>
                    self@[orig_s[j].0] == (#[trigger] orig_s[j]).1,
            decreases src@.len(),
        {
            let ghost n0 = src@.len();
            if let Some((ek, ev)) = src.pop() {
                proof {
                    assert(src@.len() == n0 - 1);
                    assert(src@ =~= orig_s.subrange(0, src@.len() as int));
                    assert(ek == orig_s[n0 - 1].0 && ev == orig_s[n0 - 1].1);
                }
                let _ = self.insert_into_buckets(ek, ev);
                proof {
                    let ghost n1 = src@.len();
                    assert forall|j: int| n1 <= j < orig_s.len() implies self@[orig_s[j].0] == (#[trigger] orig_s[j]).1 by {
                        if j == n1 {
                        } else {
                            assert(orig_s[j].0 != ek);
                        }
                    };
                }
            }
        }
        proof {
            assert forall|x: K| #[trigger] self@.contains_key(x) implies orig_map.contains_key(x) && self@[x] == orig_map[x] by {
                let j = choose|j: int| 0 <= j < orig_s.len() && orig_s[j].0 == x;
                lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, j);
            };
            assert forall|x: K| #[trigger] orig_map.contains_key(x) implies self@.contains_key(x) by {
                lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                let j = choose|j: int| 0 <= j < orig_s.len() && orig_s[j].0 == x;
                assert(0 <= j < orig_s.len() && orig_s[j].0 == x);
            };
            lemma_map_eq(self@, orig_map);
        }
    }

    pub(crate) fn insert(&mut self, k: K, v: V) -> (is_new: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(k, v),
            is_new == !old(self)@.contains_key(k),
    {
        if self.buckets.len() == 0 {
            let ghost orig_s = self.small@;
            let ghost pre_map = self@;
            let mut i: usize = 0;
            while i < self.small.len()
                invariant
                    0 <= i <= self.small@.len(),
                    self.small@ == orig_s,
                    self.wf(),
                    self.buckets@.len() == 0,
                    pre_map == spec_bucket_map(orig_s, orig_s.len() as int),
                    pre_map == old(self)@,
                    forall|p: int| 0 <= p < i ==> (#[trigger] self.small@[p]).0 != k,
                decreases self.small@.len() - i,
            {
                if self.small[i].0.eq_key(&k) {
                    let mut tmp = (k, v);
                    core::mem::swap(&mut self.small[i], &mut tmp);
                    proof {
                        let nb = self.small@;
                        let ghost res_map = pre_map.insert(k, v);
                        assert(pre_map.contains_key(k)) by {
                            lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, i as int);
                        };
                        assert forall|x: K| #[trigger] self@.contains_key(x) implies res_map.contains_key(x) && self@[x] == res_map[x] by {
                            if x == k {
                                lemma_bucket_map_has_idx(nb, nb.len() as int, i as int);
                            } else {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                    let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                    lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        };
                        assert forall|x: K| #[trigger] res_map.contains_key(x) implies self@.contains_key(x) by {
                            if x == k {
                                lemma_bucket_map_has_idx(nb, nb.len() as int, i as int);
                            } else {
                                lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                                if exists|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x {
                                    let p = choose|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x;
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        };
                        lemma_map_eq(self@, res_map);
                    }
                    return false;
                }
                i += 1;
            }
            if self.small.len() < VMAP_SMALL_CAP {
                self.small.push((k, v));
                self.len = self.small.len();
                proof {
                    let nb = self.small@;
                    let ghost res_map = pre_map.insert(k, v);
                    assert(!pre_map.contains_key(k)) by {
                        lemma_bucket_map_not_in(orig_s, orig_s.len() as int, k);
                    };
                    assert forall|x: K| #[trigger] self@.contains_key(x) implies res_map.contains_key(x) && self@[x] == res_map[x] by {
                        if x == k {
                            lemma_bucket_map_has_idx(nb, nb.len() as int, orig_s.len() as int);
                        } else {
                            lemma_bucket_map_eq(nb, nb.len() as int, x);
                            if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            }
                        }
                    };
                    assert forall|x: K| #[trigger] res_map.contains_key(x) implies self@.contains_key(x) by {
                        if x == k {
                            lemma_bucket_map_has_idx(nb, nb.len() as int, orig_s.len() as int);
                        } else {
                            lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                            if exists|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x {
                                let p = choose|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            }
                        }
                    };
                    lemma_map_eq(self@, res_map);
                }
                return true;
            }
            self.promote_small_to_buckets();
        }
        self.insert_into_buckets(k, v)
    }

    pub(crate) fn remove(&mut self, k: &K) -> (removed: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.remove(*k),
            removed == old(self)@.contains_key(*k),
    {
        if self.len == 0 {
            proof {
                if self.buckets@.len() == 0 {
                    lemma_bucket_map_not_in(self.small@, 0, *k);
                } else {
                    lemma_buckets_len_zero(self.buckets@, VMAP_BUCKETS as int);
                    k.lemma_bucket_bounds();
                    lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, *k);
                    lemma_bucket_map_not_in(self.buckets@[k.spec_bucket()]@, 0, *k);
                }
                let ghost r = old(self)@.remove(*k);
                assert forall|x: K| #[trigger] self@.contains_key(x) implies r.contains_key(x) && self@[x] == r[x] by {};
                assert forall|x: K| #[trigger] r.contains_key(x) implies self@.contains_key(x) by {};
                lemma_map_eq(self@, r);
            }
            return false;
        }
        if self.buckets.len() == 0 {
            let ghost orig_s = self.small@;
            let ghost pre_map = self@;
            let mut i: usize = 0;
            while i < self.small.len()
                invariant
                    0 <= i <= self.small@.len(),
                    self.small@ == orig_s,
                    self.wf(),
                    self.buckets@.len() == 0,
                    pre_map == spec_bucket_map(orig_s, orig_s.len() as int),
                    pre_map == old(self)@,
                    forall|p: int| 0 <= p < i ==> (#[trigger] self.small@[p]).0 != *k,
                decreases self.small@.len() - i,
            {
                if self.small[i].0.eq_key(k) {
                    let _ = self.small.swap_remove(i);
                    self.len = self.small.len();
                    proof {
                        let nb = self.small@;
                        let ghost res_map = pre_map.remove(*k);
                        assert(pre_map.contains_key(*k)) by {
                            lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, i as int);
                        };
                        assert forall|x: K| #[trigger] self@.contains_key(x) implies res_map.contains_key(x) && self@[x] == res_map[x] by {
                            if x == *k {
                                lemma_bucket_map_not_in(nb, nb.len() as int, x);
                            } else {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                    let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                    if p == i as int {
                                        lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, orig_s.len() - 1);
                                    } else {
                                        lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                                    }
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        };
                        assert forall|x: K| #[trigger] res_map.contains_key(x) implies self@.contains_key(x) by {
                            lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                            if exists|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x {
                                let p = choose|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x;
                                if p == orig_s.len() - 1 {
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, i as int);
                                } else {
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        };
                        lemma_map_eq(self@, res_map);
                    }
                    return true;
                }
                i += 1;
            }
            proof {
                let ghost res_map = pre_map.remove(*k);
                assert(!pre_map.contains_key(*k)) by {
                    lemma_bucket_map_not_in(orig_s, orig_s.len() as int, *k);
                };
                lemma_map_eq(self@, res_map);
            }
            return false;
        }
        let ghost pre_map = self@;
        let ghost pre_bs = self.buckets@;
        let ghost pre_len = self.len;
        let bi = k.bucket();
        let mut bucket: Vec<(K, V)> = Vec::new();
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        let mut i: usize = 0;
        let ghost orig_b = bucket@;
        while i < bucket.len()
            invariant
                0 <= i <= bucket@.len(),
                bi < VMAP_BUCKETS,
                bi == k.spec_bucket(),
                bucket@ == orig_b,
                orig_b == pre_bs[bi as int]@,
                pre_bs.len() == VMAP_BUCKETS,
                pre_map == spec_buckets_map(pre_bs, VMAP_BUCKETS as int),
                pre_map == old(self)@,
                self.buckets@.len() == VMAP_BUCKETS,
                self.small@.len() == 0,
                self.len == pre_len,
                (pre_len < usize::MAX && (pre_len as nat) == spec_buckets_len(pre_bs, VMAP_BUCKETS as int))
                || (pre_len == usize::MAX && spec_buckets_len(pre_bs, VMAP_BUCKETS as int) >= usize::MAX as nat),
                spec_bucket_unique(bucket@),
                spec_bucket_in_slot(bucket@, bi as int),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS ==>
                    spec_bucket_unique((#[trigger] pre_bs[bj])@)
                    && spec_bucket_in_slot(pre_bs[bj]@, bj),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS && bj != bi as int ==> (
                    self.buckets@[bj]@ == pre_bs[bj]@
                    && spec_bucket_unique((#[trigger] self.buckets@[bj])@)
                    && spec_bucket_in_slot(self.buckets@[bj]@, bj)
                ),
                forall|p: int| 0 <= p < i ==> (#[trigger] bucket@[p]).0 != *k,
            decreases bucket@.len() - i,
        {
            if bucket[i].0.eq_key(k) {
                let _ = bucket.swap_remove(i);
                core::mem::swap(&mut bucket, &mut self.buckets[bi]);
                if self.len < usize::MAX {
                    proof {
                        lemma_buckets_len_ge_slot(pre_bs, VMAP_BUCKETS as int, bi as int);
                        lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
                    }
                    self.len -= 1;
                } else {
                    self.len = self.recompute_buckets_len();
                }
                proof {
                    let ghost res_map = pre_map.remove(*k);
                    assert(pre_map.contains_key(*k)) by {
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, *k);
                        lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, i as int);
                    };
                    assert forall|x: K| #[trigger] self@.contains_key(x) implies res_map.contains_key(x) && self@[x] == res_map[x] by {
                        x.lemma_bucket_bounds();
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                        if x.spec_bucket() == bi as int {
                            let nb = self.buckets@[bi as int]@;
                            if x == *k {
                                lemma_bucket_map_not_in(nb, nb.len() as int, x);
                            } else {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                    let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                    if p == i as int {
                                        lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, orig_b.len() - 1);
                                    } else {
                                        lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, p);
                                    }
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        }
                    };
                    assert forall|x: K| #[trigger] res_map.contains_key(x) implies self@.contains_key(x) by {
                        x.lemma_bucket_bounds();
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                        if x.spec_bucket() == bi as int {
                            let nb = self.buckets@[bi as int]@;
                            lemma_bucket_map_eq(orig_b, orig_b.len() as int, x);
                            if exists|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x {
                                let p = choose|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x;
                                if p == orig_b.len() - 1 {
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, i as int);
                                } else {
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        }
                    };
                    lemma_map_eq(self@, res_map);
                }
                if self.len == 0 {
                    proof {
                        lemma_buckets_len_zero(self.buckets@, VMAP_BUCKETS as int);
                        assert forall|x: K| #[trigger] self@.contains_key(x) implies false by {
                            x.lemma_bucket_bounds();
                            lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                            lemma_bucket_map_not_in(self.buckets@[x.spec_bucket()]@, 0, x);
                        };
                    }
                    self.buckets.clear();
                    proof {
                        assert(self@ =~= Map::<K, V>::empty());
                        assert(self@ =~= pre_map.remove(*k));
                    }
                }
                return true;
            }
            i += 1;
        }
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        proof {
            lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
            let ghost res_map = pre_map.remove(*k);
            assert(!pre_map.contains_key(*k)) by {
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, *k);
                lemma_bucket_map_not_in(orig_b, orig_b.len() as int, *k);
            };
            assert forall|x: K| #[trigger] self@.contains_key(x) implies res_map.contains_key(x) && self@[x] == res_map[x] by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
            };
            assert forall|x: K| #[trigger] res_map.contains_key(x) implies self@.contains_key(x) by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
            };
            lemma_map_eq(self@, res_map);
        }
        false
    }

    pub(crate) fn keys(&self) -> (out: Vec<K>)
        requires self.wf(),
        ensures
            forall|i: int| 0 <= i < out@.len() ==> self@.contains_key(#[trigger] out@[i]),
            forall|k: K| #[trigger] self@.contains_key(k) ==> exists|i: int| 0 <= i < out@.len() && out@[i] == k,
    {
        if self.len == 0 {
            proof {
                if self.buckets@.len() > 0 {
                    lemma_buckets_len_zero(self.buckets@, VMAP_BUCKETS as int);
                }
                assert forall|k: K| #[trigger] self@.contains_key(k) implies false by {
                    k.lemma_bucket_bounds();
                    if self.buckets@.len() > 0 {
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, k);
                        lemma_bucket_map_not_in(self.buckets@[k.spec_bucket()]@, 0, k);
                    }
                };
            }
            return Vec::new();
        }
        if self.buckets.len() == 0 {
            let mut out: Vec<K> = Vec::with_capacity(self.small.len());
            let mut j: usize = 0;
            while j < self.small.len()
                invariant
                    0 <= j <= self.small@.len(),
                    self.wf(),
                    self.buckets@.len() == 0,
                    out@.len() == j,
                    forall|p: int| 0 <= p < j ==> out@[p] == (#[trigger] self.small@[p]).0,
                    forall|p: int| 0 <= p < out@.len() ==> self@.contains_key(#[trigger] out@[p]),
                decreases self.small@.len() - j,
            {
                let k = self.small[j].0;
                proof {
                    lemma_bucket_map_has_idx(self.small@, self.small@.len() as int, j as int);
                }
                out.push(k);
                j += 1;
            }
            proof {
                assert forall|k: K| #[trigger] self@.contains_key(k) implies
                    exists|i: int| 0 <= i < out@.len() && out@[i] == k
                by {
                    lemma_bucket_map_eq(self.small@, self.small@.len() as int, k);
                    let q = choose|q: int| 0 <= q < self.small@.len() && self.small@[q].0 == k;
                    assert(out@[q] == k);
                };
            }
            return out;
        }
        let mut out: Vec<K> = Vec::with_capacity(self.len);
        let mut bi: usize = 0;
        proof {
            assert forall|k: K| #[trigger] self@.contains_key(k) && k.spec_bucket() < 0 implies
                exists|p: int| 0 <= p < out@.len() && out@[p] == k
            by {
                k.lemma_bucket_bounds();
            };
        }
        while bi < self.buckets.len()
            invariant
                0 <= bi <= self.buckets@.len(),
                self.wf(),
                self.buckets@.len() == VMAP_BUCKETS,
                forall|p: int| 0 <= p < out@.len() ==> self@.contains_key(#[trigger] out@[p]),
                forall|k: K| #[trigger] self@.contains_key(k) && k.spec_bucket() < bi as int ==>
                    exists|p: int| 0 <= p < out@.len() && out@[p] == k,
            decreases self.buckets@.len() - bi,
        {
            let b = &self.buckets[bi];
            let mut j: usize = 0;
            while j < b.len()
                invariant
                    0 <= j <= b@.len(),
                    bi < self.buckets@.len(),
                    self.buckets@.len() == VMAP_BUCKETS,
                    b@ == self.buckets@[bi as int]@,
                    self.wf(),
                    forall|p: int| 0 <= p < out@.len() ==> self@.contains_key(#[trigger] out@[p]),
                    forall|k: K| #[trigger] self@.contains_key(k) && k.spec_bucket() < bi as int ==>
                        exists|p: int| 0 <= p < out@.len() && out@[p] == k,
                    forall|q: int| 0 <= q < j as int ==> exists|p: int| 0 <= p < out@.len() && out@[p] == (#[trigger] b@[q]).0,
                decreases b@.len() - j,
            {
                let k = b[j].0;
                let ghost old_out = out@;
                proof {
                    k.lemma_bucket_bounds();
                    lemma_buckets_map_at(self.buckets@, self.buckets@.len() as int, k);
                    lemma_bucket_map_has_idx(b@, b@.len() as int, j as int);
                }
                out.push(k);
                proof {
                    assert forall|kk: K| #[trigger] self@.contains_key(kk) && kk.spec_bucket() < bi as int implies
                        exists|p: int| 0 <= p < out@.len() && out@[p] == kk
                    by {
                        let p = choose|p: int| 0 <= p < old_out.len() && old_out[p] == kk;
                        assert(out@[p] == old_out[p]);
                    };
                    assert forall|q: int| 0 <= q <= j as int implies
                        exists|p: int| 0 <= p < out@.len() && out@[p] == (#[trigger] b@[q]).0
                    by {
                        if q < j as int {
                            let p = choose|p: int| 0 <= p < old_out.len() && old_out[p] == b@[q].0;
                            assert(out@[p] == old_out[p]);
                        } else {
                            let p = (out@.len() - 1) as int;
                            assert(out@[p] == k);
                        }
                    };
                }
                j += 1;
            }
            proof {
                assert forall|k: K| #[trigger] self@.contains_key(k) && k.spec_bucket() == bi as int implies
                    exists|p: int| 0 <= p < out@.len() && out@[p] == k
                by {
                    k.lemma_bucket_bounds();
                    lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, k);
                    lemma_bucket_map_eq(b@, b@.len() as int, k);
                    let q = choose|q: int| 0 <= q < b@.len() && b@[q].0 == k;
                    assert(exists|p: int| 0 <= p < out@.len() && out@[p] == b@[q].0);
                };
            }
            bi += 1;
        }
        proof {
            assert forall|k: K| #[trigger] self@.contains_key(k) implies
                exists|i: int| 0 <= i < out@.len() && out@[i] == k
            by {
                k.lemma_bucket_bounds();
                assert(k.spec_bucket() < self.buckets@.len());
            };
        }
        out
    }

    pub(crate) fn entries_copy(&self) -> (out: Vec<(K, V)>) where V: Copy
        requires self.wf(),
        ensures forall|i: int| 0 <= i < out@.len() ==>
            self@.contains_key((#[trigger] out@[i]).0) && out@[i].1 == self@[out@[i].0],
    {
        if self.len == 0 {
            return Vec::new();
        }
        if self.buckets.len() == 0 {
            let mut out: Vec<(K, V)> = Vec::with_capacity(self.small.len());
            let mut j: usize = 0;
            while j < self.small.len()
                invariant
                    0 <= j <= self.small@.len(),
                    self.wf(),
                    self.buckets@.len() == 0,
                    forall|p: int| 0 <= p < out@.len() ==>
                        self@.contains_key((#[trigger] out@[p]).0) && out@[p].1 == self@[out@[p].0],
                decreases self.small@.len() - j,
            {
                let k = self.small[j].0;
                let v = self.small[j].1;
                proof {
                    lemma_bucket_map_has_idx(self.small@, self.small@.len() as int, j as int);
                }
                out.push((k, v));
                j += 1;
            }
            return out;
        }
        let mut out: Vec<(K, V)> = Vec::with_capacity(self.len);
        let mut bi: usize = 0;
        while bi < self.buckets.len()
            invariant
                0 <= bi <= self.buckets@.len(),
                self.wf(),
                self.buckets@.len() == VMAP_BUCKETS,
                forall|p: int| 0 <= p < out@.len() ==>
                    self@.contains_key((#[trigger] out@[p]).0) && out@[p].1 == self@[out@[p].0],
            decreases self.buckets@.len() - bi,
        {
            let b = &self.buckets[bi];
            let mut j: usize = 0;
            while j < b.len()
                invariant
                    0 <= j <= b@.len(),
                    bi < self.buckets@.len(),
                    self.buckets@.len() == VMAP_BUCKETS,
                    b@ == self.buckets@[bi as int]@,
                    self.wf(),
                    forall|p: int| 0 <= p < out@.len() ==>
                        self@.contains_key((#[trigger] out@[p]).0) && out@[p].1 == self@[out@[p].0],
                decreases b@.len() - j,
            {
                let k = b[j].0;
                let v = b[j].1;
                proof {
                    k.lemma_bucket_bounds();
                    lemma_buckets_map_at(self.buckets@, self.buckets@.len() as int, k);
                    lemma_bucket_map_has_idx(b@, b@.len() as int, j as int);
                }
                out.push((k, v));
                j += 1;
            }
            bi += 1;
        }
        out
    }

    pub(crate) fn take_entries(&mut self) -> (out: Vec<(K, V)>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == Map::<K, V>::empty(),
            final(self).len == 0,
            forall|i: int| 0 <= i < out@.len() ==>
                old(self)@.contains_key((#[trigger] out@[i]).0) && out@[i].1 == old(self)@[out@[i].0],
    {
        if self.len == 0 {
            self.small.clear();
            self.buckets.clear();
            self.len = 0;
            return Vec::new();
        }
        if self.buckets.len() == 0 {
            let mut out: Vec<(K, V)> = Vec::new();
            core::mem::swap(&mut out, &mut self.small);
            self.len = 0;
            proof {
                assert forall|i: int| 0 <= i < out@.len() implies
                    old(self)@.contains_key((#[trigger] out@[i]).0) && out@[i].1 == old(self)@[out@[i].0]
                by {
                    lemma_bucket_map_has_idx(out@, out@.len() as int, i);
                };
            }
            return out;
        }
        let ghost pre_bs = self.buckets@;
        let ghost pre_map = self@;
        let mut out: Vec<(K, V)> = Vec::with_capacity(self.len);
        let mut bs: Vec<Vec<(K, V)>> = Vec::new();
        core::mem::swap(&mut bs, &mut self.buckets);
        self.len = 0;
        let mut bi: usize = 0;
        while bi < bs.len()
            invariant
                0 <= bi <= bs@.len(),
                bs@.len() == VMAP_BUCKETS,
                pre_bs.len() == VMAP_BUCKETS,
                forall|bj: int| bi as int <= bj < VMAP_BUCKETS ==> (#[trigger] bs@[bj])@ == pre_bs[bj]@,
                pre_map == spec_buckets_map(pre_bs, VMAP_BUCKETS as int),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS ==>
                    spec_bucket_unique((#[trigger] pre_bs[bj])@)
                    && spec_bucket_in_slot(pre_bs[bj]@, bj),
                forall|p: int| 0 <= p < out@.len() ==>
                    pre_map.contains_key((#[trigger] out@[p]).0) && out@[p].1 == pre_map[out@[p].0],
            decreases bs@.len() - bi,
        {
            let mut b: Vec<(K, V)> = Vec::new();
            core::mem::swap(&mut b, &mut bs[bi]);
            let ghost orig_b = pre_bs[bi as int]@;
            while b.len() > 0
                invariant
                    0 <= b@.len() <= orig_b.len(),
                    b@ == orig_b.subrange(0, b@.len() as int),
                    orig_b == pre_bs[bi as int]@,
                    bi < VMAP_BUCKETS,
                    pre_bs.len() == VMAP_BUCKETS,
                    pre_map == spec_buckets_map(pre_bs, VMAP_BUCKETS as int),
                    spec_bucket_unique(orig_b),
                    spec_bucket_in_slot(orig_b, bi as int),
                    forall|bj: int| 0 <= bj < VMAP_BUCKETS ==>
                        spec_bucket_unique((#[trigger] pre_bs[bj])@)
                        && spec_bucket_in_slot(pre_bs[bj]@, bj),
                    forall|p: int| 0 <= p < out@.len() ==>
                        pre_map.contains_key((#[trigger] out@[p]).0) && out@[p].1 == pre_map[out@[p].0],
                decreases b@.len(),
            {
                let ghost idx = b@.len() - 1;
                if let Some(pair) = b.pop() {
                    proof {
                        assert(b@ =~= orig_b.subrange(0, idx));
                        assert(pair == orig_b[idx]);
                        pair.0.lemma_bucket_bounds();
                        assert(pair.0.spec_bucket() == bi as int);
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, pair.0);
                        lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, idx);
                    }
                    out.push(pair);
                }
            }
            bi += 1;
        }
        out
    }
}

impl<K: VKey> VMap<K, Vec<u8>> {
    /// Update `src` bytes at `off` in-place when `k` is in the small inline vector (zero allocation).
    pub(crate) fn copy_in_existing(&mut self, k: &K, off: usize, src: &[u8]) -> (updated: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.dom() == old(self)@.dom(),
            forall|x: K| #[trigger] final(self)@.contains_key(x) ==>
                old(self)@.contains_key(x)
                    && final(self)@[x]@.len() == old(self)@[x]@.len()
                    && (x != *k ==> final(self)@[x] == old(self)@[x]),
    {
        if self.len == 0 || self.buckets.len() != 0 {
            return false;
        }
        let ghost orig_s = self.small@;
        let ghost pre_map = self@;
        let mut i: usize = 0;
        while i < self.small.len()
            invariant
                0 <= i <= self.small@.len(),
                self.small@ == orig_s,
                self.wf(),
                self.buckets@.len() == 0,
                pre_map == spec_bucket_map(orig_s, orig_s.len() as int),
                pre_map == old(self)@,
            decreases self.small@.len() - i,
        {
            if self.small[i].0.eq_key(k) {
                let vlen = self.small[i].1.len();
                if off <= vlen && src.len() <= vlen - off {
                    let mut tmp: (K, Vec<u8>) = (*k, Vec::new());
                    core::mem::swap(&mut self.small[i], &mut tmp);
                    crate::copy_bytes_at(tmp.1.as_mut_slice(), off, src);
                    core::mem::swap(&mut self.small[i], &mut tmp);
                    proof {
                        let nb = self.small@;
                        assert forall|x: K| #[trigger] self@.contains_key(x) implies
                            pre_map.contains_key(x)
                            && self@[x]@.len() == pre_map[x]@.len()
                            && (x != *k ==> self@[x] == pre_map[x]) by {
                            lemma_bucket_map_eq(nb, nb.len() as int, x);
                            let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                            lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                            if x != *k {
                                assert(p != (i as int));
                                assert(nb[p] == orig_s[p]);
                            }
                        };
                        assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                            lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                            let p = choose|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x;
                            lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                        };
                        assert(self@.dom() =~= pre_map.dom());
                    }
                    return true;
                }
                return false;
            }
            i += 1;
        }
        false
    }

    /// Set bits `[bit, bit + got)` in-place when `k` is already present in `self` (zero allocation).
    pub(crate) fn set_bitmap_range_existing(&mut self, k: &K, bit: usize, got: usize) -> (updated: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.dom() == old(self)@.dom(),
            forall|x: K| #[trigger] final(self)@.contains_key(x) ==>
                old(self)@.contains_key(x) && final(self)@[x]@.len() == old(self)@[x]@.len(),
    {
        if self.len == 0 {
            return false;
        }
        let ghost pre_map = self@;
        if self.buckets.len() == 0 {
            let ghost orig_s = self.small@;
            let mut i: usize = 0;
            while i < self.small.len()
                invariant
                    0 <= i <= self.small@.len(),
                    self.small@ == orig_s,
                    self.wf(),
                    self.buckets@.len() == 0,
                    pre_map == spec_bucket_map(orig_s, orig_s.len() as int),
                    pre_map == old(self)@,
                decreases self.small@.len() - i,
            {
                if self.small[i].0.eq_key(k) {
                    let vlen = self.small[i].1.len();
                    if vlen <= 0x1000_0000usize && bit <= vlen * 8usize && got <= vlen * 8usize - bit {
                        let mut tmp: (K, Vec<u8>) = (*k, Vec::new());
                        core::mem::swap(&mut self.small[i], &mut tmp);
                        crate::bitmap::bitmap_set_range(tmp.1.as_mut_slice(), bit, got);
                        core::mem::swap(&mut self.small[i], &mut tmp);
                        proof {
                            let nb = self.small@;
                            assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x]@.len() == pre_map[x]@.len() by {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                            };
                            assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                                lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                                let p = choose|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            };
                            assert(self@.dom() =~= pre_map.dom());
                        }
                        return true;
                    }
                    return false;
                }
                i += 1;
            }
            return false;
        }
        let b = k.bucket();
        let ghost orig_bs = self.buckets@;
        let ghost orig_b = orig_bs[b as int]@;
        let mut bkt: Vec<(K, Vec<u8>)> = Vec::new();
        core::mem::swap(&mut self.buckets[b], &mut bkt);
        let mut updated = false;
        let mut i: usize = 0;
        while i < bkt.len()
            invariant
                0 <= i <= bkt@.len(),
                !updated ==> bkt@ == orig_b,
                b < VMAP_BUCKETS,
                orig_bs.len() == VMAP_BUCKETS,
                spec_bucket_unique(bkt@),
                spec_bucket_in_slot(bkt@, b as int),
                bkt@.len() == orig_b.len(),
                forall|p: int| 0 <= p < bkt@.len() ==> (#[trigger] bkt@[p]).0 == orig_b[p].0 && bkt@[p].1@.len() == orig_b[p].1@.len(),
            decreases bkt@.len() - i,
        {
            if bkt[i].0.eq_key(k) {
                let vlen = bkt[i].1.len();
                if vlen <= 0x1000_0000usize && bit <= vlen * 8usize && got <= vlen * 8usize - bit {
                    let mut tmp: (K, Vec<u8>) = (*k, Vec::new());
                    core::mem::swap(&mut bkt[i], &mut tmp);
                    crate::bitmap::bitmap_set_range(tmp.1.as_mut_slice(), bit, got);
                    core::mem::swap(&mut bkt[i], &mut tmp);
                    updated = true;
                }
                break;
            }
            i += 1;
        }
        core::mem::swap(&mut self.buckets[b], &mut bkt);
        proof {
            let new_bs = self.buckets@;
            assert(new_bs.len() == VMAP_BUCKETS);
            assert forall|bi: int| 0 <= bi < VMAP_BUCKETS implies
                spec_bucket_unique((#[trigger] new_bs[bi])@) && spec_bucket_in_slot(new_bs[bi]@, bi)
                && new_bs[bi]@.len() == orig_bs[bi]@.len() by {};
            assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x]@.len() == pre_map[x]@.len() by {
                x.lemma_bucket_bounds();
                let xb = x.spec_bucket();
                lemma_buckets_map_at(new_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(orig_bs, VMAP_BUCKETS as int, x);
                let nb = new_bs[xb]@;
                let ob = orig_bs[xb]@;
                lemma_bucket_map_eq(nb, nb.len() as int, x);
                let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                lemma_bucket_map_has_idx(ob, ob.len() as int, p);
            };
            assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                x.lemma_bucket_bounds();
                let xb = x.spec_bucket();
                lemma_buckets_map_at(new_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(orig_bs, VMAP_BUCKETS as int, x);
                let nb = new_bs[xb]@;
                let ob = orig_bs[xb]@;
                lemma_bucket_map_eq(ob, ob.len() as int, x);
                let p = choose|p: int| 0 <= p < ob.len() && ob[p].0 == x;
                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
            };
            assert(self@.dom() =~= pre_map.dom());
            lemma_buckets_len_update(orig_bs, new_bs, VMAP_BUCKETS as int, b as int);
        }
        updated
    }
}

impl<K: VKey> VMap<K, crate::inode::Inode> {
    /// Update mtime/ctime in-place when `k` is already present in `self` (zero allocation/clone).
    pub(crate) fn touch_xtimes_existing(
        &mut self,
        k: &K,
        inode_size: usize,
        sec: i64,
        nsec: u32,
    ) -> (updated: bool)
        requires
            old(self).wf(),
            inode_size >= GOOD_OLD_INODE_SIZE,
            forall|x: K| #[trigger] old(self)@.contains_key(x) ==>
                old(self)@[x].raw@.len() == inode_size && old(self)@[x].valid(),
        ensures
            final(self).wf(),
            final(self)@.dom() == old(self)@.dom(),
            forall|x: K| #[trigger] final(self)@.contains_key(x) ==>
                old(self)@.contains_key(x)
                && final(self)@[x].raw@.len() == old(self)@[x].raw@.len()
                && final(self)@[x].valid(),
    {
        if self.len == 0 {
            return false;
        }
        let ghost pre_map = self@;
        if self.buckets.len() == 0 {
            let ghost orig_s = self.small@;
            proof {
                assert forall|p: int| 0 <= p < orig_s.len() implies
                    orig_s[p].1.raw@.len() == inode_size && orig_s[p].1.valid() by {
                    lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                };
            }
            let mut i: usize = 0;
            while i < self.small.len()
                invariant
                    0 <= i <= self.small@.len(),
                    self.small@ == orig_s,
                    self.wf(),
                    self.buckets@.len() == 0,
                    self@ == pre_map,
                    pre_map == spec_bucket_map(orig_s, orig_s.len() as int),
                    pre_map == old(self)@,
                    forall|p: int| 0 <= p < orig_s.len() ==>
                        orig_s[p].1.raw@.len() == inode_size && orig_s[p].1.valid(),
                    forall|x: K| #[trigger] pre_map.contains_key(x) ==>
                        pre_map[x].raw@.len() == inode_size && pre_map[x].valid(),
                decreases self.small@.len() - i,
            {
                if self.small[i].0.eq_key(k) {
                    if self.small[i].1.raw.len() == inode_size && inode_size >= GOOD_OLD_INODE_SIZE {
                        let mut tmp: (K, crate::inode::Inode) = (*k, crate::inode::Inode { ino: 0, raw: Vec::new() });
                        core::mem::swap(&mut self.small[i], &mut tmp);
                        tmp.1.set_xtime_ns(inode_size, I_MTIME, I_MTIME_EXTRA, sec, nsec);
                        tmp.1.set_xtime_ns(inode_size, I_CTIME, I_CTIME_EXTRA, sec, nsec);
                        core::mem::swap(&mut self.small[i], &mut tmp);
                        proof {
                            let nb = self.small@;
                            assert(nb.len() == orig_s.len());
                            assert forall|p: int| 0 <= p < nb.len() implies
                                (#[trigger] nb[p]).0 == orig_s[p].0
                                && nb[p].1.raw@.len() == orig_s[p].1.raw@.len()
                                && nb[p].1.valid() by {
                                if p != i as int {
                                    assert(nb[p] == orig_s[p]);
                                }
                            };
                            assert(spec_bucket_unique(nb));
                            assert forall|x: K| #[trigger] self@.contains_key(x) implies
                                pre_map.contains_key(x)
                                && self@[x].raw@.len() == pre_map[x].raw@.len()
                                && self@[x].valid() by {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                            };
                            assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                                lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                                let p = choose|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            };
                            assert(self@.dom() =~= pre_map.dom());
                        }
                        return true;
                    }
                    return false;
                }
                i += 1;
            }
            return false;
        }
        let b = k.bucket();
        let ghost orig_bs = self.buckets@;
        let ghost orig_b = orig_bs[b as int]@;
        let ghost pre_len = self.len;
        proof {
            assert forall|p: int| 0 <= p < orig_b.len() implies
                orig_b[p].1.raw@.len() == inode_size && orig_b[p].1.valid() by {
                lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, p);
                lemma_buckets_map_at(orig_bs, VMAP_BUCKETS as int, orig_b[p].0);
            };
        }
        let mut bkt: Vec<(K, crate::inode::Inode)> = Vec::new();
        core::mem::swap(&mut self.buckets[b], &mut bkt);
        let mut updated = false;
        let mut i: usize = 0;
        while i < bkt.len()
            invariant
                0 <= i <= bkt@.len(),
                !updated ==> bkt@ == orig_b,
                b < VMAP_BUCKETS,
                b == k.spec_bucket(),
                orig_bs.len() == VMAP_BUCKETS,
                pre_map == spec_buckets_map(orig_bs, VMAP_BUCKETS as int),
                pre_map == old(self)@,
                self.buckets@.len() == VMAP_BUCKETS,
                self.small@.len() == 0,
                self.len == pre_len,
                (pre_len < usize::MAX && (pre_len as nat) == spec_buckets_len(orig_bs, VMAP_BUCKETS as int))
                || (pre_len == usize::MAX && spec_buckets_len(orig_bs, VMAP_BUCKETS as int) >= usize::MAX as nat),
                spec_bucket_unique(bkt@),
                spec_bucket_in_slot(bkt@, b as int),
                bkt@.len() == orig_b.len(),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS ==>
                    spec_bucket_unique((#[trigger] orig_bs[bj])@)
                    && spec_bucket_in_slot(orig_bs[bj]@, bj),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS && bj != b as int ==>
                    self.buckets@[bj]@ == orig_bs[bj]@
                    && spec_bucket_unique((#[trigger] self.buckets@[bj])@)
                    && spec_bucket_in_slot(self.buckets@[bj]@, bj),
                forall|x: K| #[trigger] pre_map.contains_key(x) ==>
                    pre_map[x].raw@.len() == inode_size && pre_map[x].valid(),
                forall|p: int| 0 <= p < bkt@.len() ==>
                    (#[trigger] bkt@[p]).0 == orig_b[p].0
                    && bkt@[p].1.raw@.len() == orig_b[p].1.raw@.len()
                    && bkt@[p].1.valid(),
            decreases bkt@.len() - i,
        {
            if bkt[i].0.eq_key(k) {
                if bkt[i].1.raw.len() == inode_size && inode_size >= GOOD_OLD_INODE_SIZE {
                    let mut tmp: (K, crate::inode::Inode) = (*k, crate::inode::Inode { ino: 0, raw: Vec::new() });
                    core::mem::swap(&mut bkt[i], &mut tmp);
                    tmp.1.set_xtime_ns(inode_size, I_MTIME, I_MTIME_EXTRA, sec, nsec);
                    tmp.1.set_xtime_ns(inode_size, I_CTIME, I_CTIME_EXTRA, sec, nsec);
                    core::mem::swap(&mut bkt[i], &mut tmp);
                    updated = true;
                }
                break;
            }
            i += 1;
        }
        core::mem::swap(&mut self.buckets[b], &mut bkt);
        proof {
            let new_bs = self.buckets@;
            assert(new_bs.len() == VMAP_BUCKETS);
            assert forall|bi: int| 0 <= bi < VMAP_BUCKETS implies
                spec_bucket_unique((#[trigger] new_bs[bi])@) && spec_bucket_in_slot(new_bs[bi]@, bi)
                && new_bs[bi]@.len() == orig_bs[bi]@.len() by {};
            lemma_buckets_len_update(orig_bs, new_bs, VMAP_BUCKETS as int, b as int);
            assert forall|x: K| #[trigger] self@.contains_key(x) implies
                pre_map.contains_key(x)
                && self@[x].raw@.len() == pre_map[x].raw@.len()
                && self@[x].valid() by {
                x.lemma_bucket_bounds();
                let xb = x.spec_bucket();
                lemma_buckets_map_at(new_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(orig_bs, VMAP_BUCKETS as int, x);
                let nb = new_bs[xb]@;
                let ob = orig_bs[xb]@;
                if xb == b as int {
                    lemma_bucket_map_eq(nb, nb.len() as int, x);
                    let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                    lemma_bucket_map_has_idx(ob, ob.len() as int, p);
                } else {
                    assert(nb == ob);
                }
            };
            assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                x.lemma_bucket_bounds();
                let xb = x.spec_bucket();
                lemma_buckets_map_at(new_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(orig_bs, VMAP_BUCKETS as int, x);
                let nb = new_bs[xb]@;
                let ob = orig_bs[xb]@;
                if xb == b as int {
                    lemma_bucket_map_eq(ob, ob.len() as int, x);
                    let p = choose|p: int| 0 <= p < ob.len() && ob[p].0 == x;
                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                } else {
                    assert(nb == ob);
                }
            };
            assert(self@.dom() =~= pre_map.dom());
        }
        updated
    }
}

impl<K: VKey> VMap<K, Arc<Vec<u8>>> {
    pub(crate) fn clone_arc_vec_entries(&self) -> (out: Vec<(K, Vec<u8>)>)
        requires self.wf(),
        ensures forall|i: int| 0 <= i < out@.len() ==>
            self@.contains_key((#[trigger] out@[i]).0) && out@[i].1@ == (*self@[out@[i].0])@,
    {
        if self.len == 0 {
            return Vec::new();
        }
        if self.buckets.len() == 0 {
            let mut out: Vec<(K, Vec<u8>)> = Vec::with_capacity(self.small.len());
            let mut j: usize = 0;
            while j < self.small.len()
                invariant
                    0 <= j <= self.small@.len(),
                    self.wf(),
                    self.buckets@.len() == 0,
                    forall|p: int| 0 <= p < out@.len() ==>
                        self@.contains_key((#[trigger] out@[p]).0) && out@[p].1@ == (*self@[out@[p].0])@,
                decreases self.small@.len() - j,
            {
                let k = self.small[j].0;
                let v = crate::slice_to_vec(self.small[j].1.as_slice());
                proof {
                    lemma_bucket_map_has_idx(self.small@, self.small@.len() as int, j as int);
                }
                out.push((k, v));
                j += 1;
            }
            return out;
        }
        let mut out: Vec<(K, Vec<u8>)> = Vec::with_capacity(self.len);
        let mut bi: usize = 0;
        while bi < self.buckets.len()
            invariant
                0 <= bi <= self.buckets@.len(),
                self.wf(),
                self.buckets@.len() == VMAP_BUCKETS,
                forall|p: int| 0 <= p < out@.len() ==>
                    self@.contains_key((#[trigger] out@[p]).0) && out@[p].1@ == (*self@[out@[p].0])@,
            decreases self.buckets@.len() - bi,
        {
            let b = &self.buckets[bi];
            let mut j: usize = 0;
            while j < b.len()
                invariant
                    0 <= j <= b@.len(),
                    bi < self.buckets@.len(),
                    self.buckets@.len() == VMAP_BUCKETS,
                    b@ == self.buckets@[bi as int]@,
                    self.wf(),
                    forall|p: int| 0 <= p < out@.len() ==>
                        self@.contains_key((#[trigger] out@[p]).0) && out@[p].1@ == (*self@[out@[p].0])@,
                decreases b@.len() - j,
            {
                let k = b[j].0;
                let v = crate::slice_to_vec(b[j].1.as_slice());
                proof {
                    k.lemma_bucket_bounds();
                    lemma_buckets_map_at(self.buckets@, self.buckets@.len() as int, k);
                    lemma_bucket_map_has_idx(b@, b@.len() as int, j as int);
                }
                out.push((k, v));
                j += 1;
            }
            bi += 1;
        }
        out
    }
}

impl<K: VKey> VMap<K, (Option<Arc<Vec<u8>>>, bool)> {
    pub(crate) fn set_flag_pair(&mut self, k: &K, flag: bool) -> (found: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.dom() == old(self)@.dom(),
            forall|x: K| #[trigger] final(self)@.contains_key(x) ==> old(self)@.contains_key(x) && final(self)@[x].0 == old(self)@[x].0,
    {
        if self.len == 0 {
            return false;
        }
        if self.buckets.len() == 0 {
            let ghost orig_s = self.small@;
            let ghost pre_map = self@;
            let mut i: usize = 0;
            while i < self.small.len()
                invariant
                    0 <= i <= self.small@.len(),
                    self.small@ == orig_s,
                    self.wf(),
                    self.buckets@.len() == 0,
                    pre_map == spec_bucket_map(orig_s, orig_s.len() as int),
                    pre_map == old(self)@,
                decreases self.small@.len() - i,
            {
                if self.small[i].0.eq_key(k) {
                    let mut tmp: (K, (Option<Arc<Vec<u8>>>, bool)) = (*k, (None, false));
                    core::mem::swap(&mut self.small[i], &mut tmp);
                    let val_vec = tmp.1.0;
                    let mut updated = (*k, (val_vec, flag));
                    core::mem::swap(&mut self.small[i], &mut updated);
                    proof {
                        let nb = self.small@;
                        assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                            lemma_bucket_map_eq(nb, nb.len() as int, x);
                            let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                            lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                        };
                        assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                            lemma_bucket_map_eq(orig_s, orig_s.len() as int, x);
                            let p = choose|p: int| 0 <= p < orig_s.len() && orig_s[p].0 == x;
                            lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                        };
                        assert(self@.dom() =~= pre_map.dom());
                    }
                    return true;
                }
                i += 1;
            }
            return false;
        }
        let ghost pre_map = self@;
        let ghost pre_bs = self.buckets@;
        let ghost pre_len = self.len;
        let bi = k.bucket();
        let mut bucket: Vec<(K, (Option<Arc<Vec<u8>>>, bool))> = Vec::new();
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        let mut i: usize = 0;
        let ghost orig_b = bucket@;
        while i < bucket.len()
            invariant
                0 <= i <= bucket@.len(),
                bi < VMAP_BUCKETS,
                bi == k.spec_bucket(),
                bucket@ == orig_b,
                orig_b == pre_bs[bi as int]@,
                pre_bs.len() == VMAP_BUCKETS,
                pre_map == spec_buckets_map(pre_bs, VMAP_BUCKETS as int),
                pre_map == old(self)@,
                self.buckets@.len() == VMAP_BUCKETS,
                self.small@.len() == 0,
                self.len == pre_len,
                (pre_len < usize::MAX && (pre_len as nat) == spec_buckets_len(pre_bs, VMAP_BUCKETS as int))
                || (pre_len == usize::MAX && spec_buckets_len(pre_bs, VMAP_BUCKETS as int) >= usize::MAX as nat),
                spec_bucket_unique(bucket@),
                spec_bucket_in_slot(bucket@, bi as int),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS ==>
                    spec_bucket_unique((#[trigger] pre_bs[bj])@)
                    && spec_bucket_in_slot(pre_bs[bj]@, bj),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS && bj != bi as int ==> (
                    self.buckets@[bj]@ == pre_bs[bj]@
                    && spec_bucket_unique((#[trigger] self.buckets@[bj])@)
                    && spec_bucket_in_slot(self.buckets@[bj]@, bj)
                ),
            decreases bucket@.len() - i,
        {
            if bucket[i].0.eq_key(k) {
                let mut tmp: (K, (Option<Arc<Vec<u8>>>, bool)) = (*k, (None, false));
                core::mem::swap(&mut bucket[i], &mut tmp);
                let val_vec = tmp.1.0;
                let mut updated = (*k, (val_vec, flag));
                core::mem::swap(&mut bucket[i], &mut updated);
                core::mem::swap(&mut bucket, &mut self.buckets[bi]);
                proof {
                    lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
                    assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                        x.lemma_bucket_bounds();
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                        if x.spec_bucket() == bi as int {
                            let nb = self.buckets@[bi as int]@;
                            lemma_bucket_map_eq(nb, nb.len() as int, x);
                            if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, p);
                            }
                        }
                    };
                    assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                        x.lemma_bucket_bounds();
                        lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                        lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                        if x.spec_bucket() == bi as int {
                            let nb = self.buckets@[bi as int]@;
                            lemma_bucket_map_eq(orig_b, orig_b.len() as int, x);
                            if exists|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x {
                                let p = choose|p: int| 0 <= p < orig_b.len() && orig_b[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            }
                        }
                    };
                    assert(self@.dom() =~= pre_map.dom());
                }
                return true;
            }
            i += 1;
        }
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        proof {
            lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
            assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
            };
            assert forall|x: K| #[trigger] pre_map.contains_key(x) implies self@.contains_key(x) by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
            };
            assert(self@.dom() =~= pre_map.dom());
        }
        false
    }

    pub(crate) fn second_chance_step(&mut self, k: &K) -> (res: u8)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            forall|x: K| #[trigger] final(self)@.contains_key(x) ==> old(self)@.contains_key(x) && final(self)@[x].0 == old(self)@[x].0,
    {
        if self.len == 0 {
            return 0u8;
        }
        if self.buckets.len() == 0 {
            let ghost orig_s = self.small@;
            let ghost pre_map = self@;
            let mut i: usize = 0;
            while i < self.small.len()
                invariant
                    0 <= i <= self.small@.len(),
                    self.small@ == orig_s,
                    self.wf(),
                    self.buckets@.len() == 0,
                    pre_map == spec_bucket_map(orig_s, orig_s.len() as int),
                    pre_map == old(self)@,
                decreases self.small@.len() - i,
            {
                if self.small[i].0.eq_key(k) {
                    if self.small[i].1.1 {
                        let mut tmp: (K, (Option<Arc<Vec<u8>>>, bool)) = (*k, (None, false));
                        core::mem::swap(&mut self.small[i], &mut tmp);
                        let val_vec = tmp.1.0;
                        let mut updated = (*k, (val_vec, false));
                        core::mem::swap(&mut self.small[i], &mut updated);
                        proof {
                            let nb = self.small@;
                            assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                            };
                        }
                        return 1u8;
                    } else {
                        let _ = self.small.swap_remove(i);
                        self.len = self.small.len();
                        proof {
                            let nb = self.small@;
                            assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                if p == i as int {
                                    lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, orig_s.len() - 1);
                                } else {
                                    lemma_bucket_map_has_idx(orig_s, orig_s.len() as int, p);
                                }
                                lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                            };
                        }
                        return 2u8;
                    }
                }
                i += 1;
            }
            return 0u8;
        }
        let ghost pre_map = self@;
        let ghost pre_bs = self.buckets@;
        let ghost pre_len = self.len;
        let bi = k.bucket();
        let mut bucket: Vec<(K, (Option<Arc<Vec<u8>>>, bool))> = Vec::new();
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        let mut i: usize = 0;
        let ghost orig_b = bucket@;
        while i < bucket.len()
            invariant
                0 <= i <= bucket@.len(),
                bi < VMAP_BUCKETS,
                bi == k.spec_bucket(),
                bucket@ == orig_b,
                orig_b == pre_bs[bi as int]@,
                pre_bs.len() == VMAP_BUCKETS,
                pre_map == spec_buckets_map(pre_bs, VMAP_BUCKETS as int),
                pre_map == old(self)@,
                self.buckets@.len() == VMAP_BUCKETS,
                self.small@.len() == 0,
                self.len == pre_len,
                (pre_len < usize::MAX && (pre_len as nat) == spec_buckets_len(pre_bs, VMAP_BUCKETS as int))
                || (pre_len == usize::MAX && spec_buckets_len(pre_bs, VMAP_BUCKETS as int) >= usize::MAX as nat),
                spec_bucket_unique(bucket@),
                spec_bucket_in_slot(bucket@, bi as int),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS ==>
                    spec_bucket_unique((#[trigger] pre_bs[bj])@)
                    && spec_bucket_in_slot(pre_bs[bj]@, bj),
                forall|bj: int| 0 <= bj < VMAP_BUCKETS && bj != bi as int ==> (
                    self.buckets@[bj]@ == pre_bs[bj]@
                    && spec_bucket_unique((#[trigger] self.buckets@[bj])@)
                    && spec_bucket_in_slot(self.buckets@[bj]@, bj)
                ),
            decreases bucket@.len() - i,
        {
            if bucket[i].0.eq_key(k) {
                if bucket[i].1.1 {
                    let mut tmp: (K, (Option<Arc<Vec<u8>>>, bool)) = (*k, (None, false));
                    core::mem::swap(&mut bucket[i], &mut tmp);
                    let val_vec = tmp.1.0;
                    let mut updated = (*k, (val_vec, false));
                    core::mem::swap(&mut bucket[i], &mut updated);
                    core::mem::swap(&mut bucket, &mut self.buckets[bi]);
                    proof {
                        lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
                        assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                            x.lemma_bucket_bounds();
                            lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                            lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                            if x.spec_bucket() == bi as int {
                                let nb = self.buckets@[bi as int]@;
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                    let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                    lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, p);
                                }
                            }
                        };
                    }
                    return 1u8;
                } else {
                    let _ = bucket.swap_remove(i);
                    core::mem::swap(&mut bucket, &mut self.buckets[bi]);
                    if self.len < usize::MAX {
                        proof {
                            lemma_buckets_len_ge_slot(pre_bs, VMAP_BUCKETS as int, bi as int);
                            lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
                        }
                        self.len -= 1;
                    } else {
                        self.len = self.recompute_buckets_len();
                    }
                    proof {
                        assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                            x.lemma_bucket_bounds();
                            lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                            lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
                            if x.spec_bucket() == bi as int {
                                let nb = self.buckets@[bi as int]@;
                                lemma_bucket_map_eq(nb, nb.len() as int, x);
                                if exists|p: int| 0 <= p < nb.len() && nb[p].0 == x {
                                    let p = choose|p: int| 0 <= p < nb.len() && nb[p].0 == x;
                                    if p == i as int {
                                        lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, orig_b.len() - 1);
                                    } else {
                                        lemma_bucket_map_has_idx(orig_b, orig_b.len() as int, p);
                                    }
                                    lemma_bucket_map_has_idx(nb, nb.len() as int, p);
                                }
                            }
                        };
                    }
                    if self.len == 0 {
                        self.buckets.clear();
                    }
                    return 2u8;
                }
            }
            i += 1;
        }
        core::mem::swap(&mut bucket, &mut self.buckets[bi]);
        proof {
            lemma_buckets_len_update(pre_bs, self.buckets@, VMAP_BUCKETS as int, bi as int);
            assert forall|x: K| #[trigger] self@.contains_key(x) implies pre_map.contains_key(x) && self@[x].0 == pre_map[x].0 by {
                x.lemma_bucket_bounds();
                lemma_buckets_map_at(pre_bs, VMAP_BUCKETS as int, x);
                lemma_buckets_map_at(self.buckets@, VMAP_BUCKETS as int, x);
            };
        }
        0u8
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct VSet<K: VKey> {
    pub(crate) m: VMap<K, ()>,
}

impl<K: VKey> VSet<K> {
    pub(crate) closed spec fn wf(&self) -> bool { self.m.wf() }
    pub(crate) closed spec fn view(&self) -> Set<K> { self.m@.dom() }

    pub(crate) fn new() -> (r: Self)
        ensures r.wf(), r@ == Set::<K>::empty(),
    {
        VSet { m: VMap::new() }
    }

    pub(crate) fn len(&self) -> (n: usize)
        ensures n == self.m.len,
    {
        self.m.len()
    }

    pub(crate) fn is_empty(&self) -> (e: bool)
        requires self.wf(),
        ensures e ==> (self.m.len == 0 && self@ == Set::<K>::empty()),
    {
        self.m.is_empty()
    }

    pub(crate) fn contains(&self, k: &K) -> (found: bool)
        requires self.wf(),
        ensures found == self@.contains(*k),
    {
        self.m.contains_key(k)
    }

    pub(crate) fn insert(&mut self, k: K) -> (is_new: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(k),
            is_new == !old(self)@.contains(k),
    {
        self.m.insert(k, ())
    }

    pub(crate) fn remove(&mut self, k: &K) -> (removed: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.remove(*k),
            removed == old(self)@.contains(*k),
    {
        self.m.remove(k)
    }

    pub(crate) fn elems(&self) -> (out: Vec<K>)
        requires self.wf(),
        ensures
            forall|i: int| 0 <= i < out@.len() ==> self@.contains(#[trigger] out@[i]),
            forall|k: K| #[trigger] self@.contains(k) ==> exists|i: int| 0 <= i < out@.len() && out@[i] == k,
    {
        self.m.keys()
    }
}

} // verus!
