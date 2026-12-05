// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Sorted, binary-searched key-value map with verified key uniqueness, sortedness,
//! lookup-after-insert/remove functional correctness, and length conservation.
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub trait VerifiedKey: Copy + Eq {
    spec fn spec_cmp_lt(self, other: Self) -> bool;

    proof fn lemma_total_order(a: Self, b: Self, c: Self)
        ensures
            !a.spec_cmp_lt(a),
            (a.spec_cmp_lt(b) && b.spec_cmp_lt(c)) ==> a.spec_cmp_lt(c),
            (a.spec_cmp_lt(b) || b.spec_cmp_lt(a) || a == b);

    fn cmp_lt(&self, other: &Self) -> (lt: bool)
        ensures
            lt == self.spec_cmp_lt(*other);

    fn eq_key(&self, other: &Self) -> (eq: bool)
        ensures
            eq == (*self == *other);
}

impl VerifiedKey for u64 {
    open spec fn spec_cmp_lt(self, other: Self) -> bool { self < other }
    proof fn lemma_total_order(a: Self, b: Self, c: Self) {}
    fn cmp_lt(&self, other: &Self) -> (lt: bool) { *self < *other }
    fn eq_key(&self, other: &Self) -> (eq: bool) { *self == *other }
}

impl VerifiedKey for u32 {
    open spec fn spec_cmp_lt(self, other: Self) -> bool { self < other }
    proof fn lemma_total_order(a: Self, b: Self, c: Self) {}
    fn cmp_lt(&self, other: &Self) -> (lt: bool) { *self < *other }
    fn eq_key(&self, other: &Self) -> (eq: bool) { *self == *other }
}

impl VerifiedKey for usize {
    open spec fn spec_cmp_lt(self, other: Self) -> bool { self < other }
    proof fn lemma_total_order(a: Self, b: Self, c: Self) {}
    fn cmp_lt(&self, other: &Self) -> (lt: bool) { *self < *other }
    fn eq_key(&self, other: &Self) -> (eq: bool) { *self == *other }
}

impl VerifiedKey for i64 {
    open spec fn spec_cmp_lt(self, other: Self) -> bool { self < other }
    proof fn lemma_total_order(a: Self, b: Self, c: Self) {}
    fn cmp_lt(&self, other: &Self) -> (lt: bool) { *self < *other }
    fn eq_key(&self, other: &Self) -> (eq: bool) { *self == *other }
}

pub struct VerifiedMap<K: VerifiedKey, V> {
    entries: Vec<(K, V)>,
}

pub type VerifiedU64Map<V> = VerifiedMap<u64, V>;

impl<K: VerifiedKey, V> VerifiedMap<K, V> {
    pub closed spec fn spec_sorted(s: Seq<(K, V)>) -> bool {
        forall|i: int, j: int|
            0 <= i < j < s.len() ==> (#[trigger] s[i]).0.spec_cmp_lt((#[trigger] s[j]).0)
    }

    closed spec fn spec_entries_map(s: Seq<(K, V)>, n: int) -> Map<K, V>
        decreases n,
    {
        if n <= 0 {
            Map::empty()
        } else {
            Self::spec_entries_map(s, n - 1).insert(s[n - 1].0, s[n - 1].1)
        }
    }

    pub closed spec fn wf(&self) -> bool {
        Self::spec_sorted(self.entries@)
    }

    pub closed spec fn view(&self) -> Map<K, V> {
        Self::spec_entries_map(self.entries@, self.entries@.len() as int)
    }

    proof fn lemma_sorted_unique(s: Seq<(K, V)>)
        requires
            Self::spec_sorted(s),
        ensures
            forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j
                ==> (#[trigger] s[i]).0 != (#[trigger] s[j]).0,
    {
        assert forall|i: int, j: int|
            0 <= i < s.len() && 0 <= j < s.len() && i != j
            implies (#[trigger] s[i]).0 != (#[trigger] s[j]).0 by {
            if i < j {
                K::lemma_total_order(s[i].0, s[j].0, s[j].0);
            } else {
                K::lemma_total_order(s[j].0, s[i].0, s[i].0);
            }
        };
    }

    proof fn lemma_entries_map_lookup(s: Seq<(K, V)>, n: int, k: K)
        requires
            0 <= n <= s.len(),
            Self::spec_sorted(s),
        ensures
            Self::spec_entries_map(s, n).contains_key(k)
                <==> exists|i: int| 0 <= i < n && (#[trigger] s[i]).0 == k,
            forall|i: int| 0 <= i < n && (#[trigger] s[i]).0 == k
                ==> Self::spec_entries_map(s, n)[k] == s[i].1,
        decreases n,
    {
        Self::lemma_sorted_unique(s);
        if n > 0 {
            Self::lemma_entries_map_lookup(s, n - 1, k);
            let m_prev = Self::spec_entries_map(s, n - 1);
            let m_cur = Self::spec_entries_map(s, n);
            assert(m_cur == m_prev.insert(s[n - 1].0, s[n - 1].1));
            assert(m_cur.contains_key(k) <==> exists|i: int| 0 <= i < n && (#[trigger] s[i]).0 == k) by {
                if m_cur.contains_key(k) {
                    if k == s[n - 1].0 {
                        assert(0 <= n - 1 < n && s[n - 1].0 == k);
                    } else {
                        let i = choose|i: int| 0 <= i < n - 1 && s[i].0 == k;
                        assert(0 <= i < n && s[i].0 == k);
                    }
                }
                if exists|i: int| 0 <= i < n && (#[trigger] s[i]).0 == k {
                    let i = choose|i: int| 0 <= i < n && s[i].0 == k;
                    if i < n - 1 {
                        assert(m_prev.contains_key(k));
                    }
                }
            };
        }
    }

    proof fn lemma_entries_map_len(s: Seq<(K, V)>, n: int)
        requires
            0 <= n <= s.len(),
            Self::spec_sorted(s),
        ensures
            Self::spec_entries_map(s, n).dom().len() == n,
        decreases n,
    {
        if n > 0 {
            Self::lemma_entries_map_len(s, n - 1);
            Self::lemma_entries_map_lookup(s, n - 1, s[n - 1].0);
            Self::lemma_sorted_unique(s);
            let prev = Self::spec_entries_map(s, n - 1);
            assert(!prev.contains_key(s[n - 1].0));
            assert(Self::spec_entries_map(s, n).dom() =~= prev.dom().insert(s[n - 1].0));
        }
    }

    proof fn lemma_entries_map_update_val(s: Seq<(K, V)>, n: int, idx: int, v: V)
        requires
            0 <= n <= s.len(),
            0 <= idx < n,
            Self::spec_sorted(s),
        ensures
            Self::spec_sorted(s.update(idx, (s[idx].0, v))),
            Self::spec_entries_map(s.update(idx, (s[idx].0, v)), n)
                =~= Self::spec_entries_map(s, n).insert(s[idx].0, v),
            Self::spec_entries_map(s.update(idx, (s[idx].0, v)), n).dom().len()
                == Self::spec_entries_map(s, n).dom().len(),
    {
        let upd = s.update(idx, (s[idx].0, v));
        assert(upd.len() == s.len());
        assert forall|i: int, j: int|
            0 <= i < j < upd.len()
            implies (#[trigger] upd[i]).0.spec_cmp_lt((#[trigger] upd[j]).0) by {
            assert(upd[i].0 == s[i].0);
            assert(upd[j].0 == s[j].0);
        };
        assert forall|k: K|
            Self::spec_entries_map(upd, n).contains_key(k)
                <==> Self::spec_entries_map(s, n).insert(s[idx].0, v).contains_key(k) by {
            Self::lemma_entries_map_lookup(upd, n, k);
            Self::lemma_entries_map_lookup(s, n, k);
            if k == s[idx].0 {
                assert(upd[idx].0 == k);
            } else {
                if Self::spec_entries_map(s, n).contains_key(k) {
                    let p = choose|p: int| 0 <= p < n && s[p].0 == k;
                    assert(upd[p].0 == k);
                }
                if Self::spec_entries_map(upd, n).contains_key(k) {
                    let p = choose|p: int| 0 <= p < n && upd[p].0 == k;
                    assert(s[p].0 == k);
                }
            }
        };
        assert forall|k: K|
            Self::spec_entries_map(upd, n).contains_key(k)
            implies Self::spec_entries_map(upd, n)[k] == Self::spec_entries_map(s, n).insert(s[idx].0, v)[k] by {
            Self::lemma_entries_map_lookup(upd, n, k);
            Self::lemma_entries_map_lookup(s, n, k);
            if k != s[idx].0 {
                let p = choose|p: int| 0 <= p < n && upd[p].0 == k;
                assert(p != idx);
                assert(s[p].0 == k);
            } else {
                assert(upd[idx].0 == k);
                assert(upd[idx].1 == v);
            }
        };
        Self::lemma_entries_map_len(upd, n);
        Self::lemma_entries_map_len(s, n);
    }

    pub const fn new() -> (m: Self)
        ensures
            m.wf(),
            m@ == Map::<K, V>::empty(),
            m@.dom().len() == 0,
    {
        let m = VerifiedMap { entries: Vec::new() };
        proof {
            assert(m@ =~= Map::<K, V>::empty());
            assert(m@.dom().len() == 0);
        }
        m
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self@.dom().len(),
    {
        proof {
            Self::lemma_entries_map_len(self.entries@, self.entries@.len() as int);
        }
        self.entries.len()
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty <==> self@.dom().len() == 0,
    {
        self.len() == 0
    }

    fn bsearch(&self, key: &K) -> (res: Result<usize, usize>)
        requires
            self.wf(),
        ensures
            match res {
                Ok(idx) => idx < self.entries@.len()
                    && self.entries@[idx as int].0 == *key
                    && self@.contains_key(*key)
                    && self@[*key] == self.entries@[idx as int].1,
                Err(idx) => idx <= self.entries@.len()
                    && !self@.contains_key(*key)
                    && (forall|j: int| 0 <= j < idx ==> (#[trigger] self.entries@[j]).0.spec_cmp_lt(*key))
                    && (forall|j: int| idx <= j < self.entries@.len() ==> key.spec_cmp_lt((#[trigger] self.entries@[j]).0)),
            },
    {
        let mut lo: usize = 0;
        let mut hi: usize = self.entries.len();
        while lo < hi
            invariant
                self.wf(),
                lo <= hi,
                hi <= self.entries@.len(),
                forall|j: int| 0 <= j < lo ==> (#[trigger] self.entries@[j]).0.spec_cmp_lt(*key),
                forall|j: int| hi <= j < self.entries@.len() ==> key.spec_cmp_lt((#[trigger] self.entries@[j]).0),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let k = &self.entries[mid].0;
            if k.eq_key(key) {
                proof {
                    Self::lemma_entries_map_lookup(self.entries@, self.entries@.len() as int, *key);
                }
                return Ok(mid);
            } else if k.cmp_lt(key) {
                proof {
                    assert forall|j: int| 0 <= j < mid + 1 implies (#[trigger] self.entries@[j]).0.spec_cmp_lt(*key) by {
                        if j < mid as int {
                            K::lemma_total_order(self.entries@[j].0, self.entries@[mid as int].0, *key);
                        }
                    };
                }
                lo = mid + 1;
            } else {
                proof {
                    K::lemma_total_order(*k, *key, *key);
                    assert(key.spec_cmp_lt(*k));
                    assert forall|j: int| mid <= j < self.entries@.len() implies key.spec_cmp_lt((#[trigger] self.entries@[j]).0) by {
                        if j > mid as int {
                            K::lemma_total_order(*key, self.entries@[mid as int].0, self.entries@[j].0);
                        }
                    };
                }
                hi = mid;
            }
        }
        proof {
            Self::lemma_entries_map_lookup(self.entries@, self.entries@.len() as int, *key);
            assert(!self@.contains_key(*key)) by {
                if self@.contains_key(*key) {
                    let i = choose|i: int| 0 <= i < self.entries@.len() && self.entries@[i].0 == *key;
                    K::lemma_total_order(*key, *key, *key);
                }
            };
        }
        Err(lo)
    }

    pub fn contains_key(&self, key: &K) -> (found: bool)
        requires
            self.wf(),
        ensures
            found <==> self@.contains_key(*key),
    {
        self.bsearch(key).is_ok()
    }

    pub fn get(&self, key: &K) -> (res: Option<&V>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> self@.contains_key(*key),
            res.is_some() ==> *res.unwrap() == self@[*key],
    {
        match self.bsearch(key) {
            Ok(idx) => Some(&self.entries[idx].1),
            Err(_) => None,
        }
    }

    pub fn get_mut(&mut self, key: &K) -> (res: Option<&mut V>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_some() <==> old(self)@.contains_key(*key),
            res.is_some() ==> (
                *res.unwrap() == old(self)@[*key]
                && final(self)@ == old(self)@.insert(*key, *final(res.unwrap()))
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
            res.is_none() ==> (
                final(self)@ == old(self)@
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
    {
        match self.bsearch(key) {
            Ok(idx) => {
                proof {
                    Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, *key);
                    assert forall|v: V| ({
                        let s1 = #[trigger] old(self).entries@.update(idx as int, (*key, v));
                        Self::spec_sorted(s1)
                            && Self::spec_entries_map(s1, s1.len() as int) == old(self)@.insert(*key, v)
                            && Self::spec_entries_map(s1, s1.len() as int).dom().len() == old(self)@.dom().len()
                    }) by {
                        Self::lemma_entries_map_update_val(
                            old(self).entries@,
                            old(self).entries@.len() as int,
                            idx as int,
                            v,
                        );
                        let s1 = old(self).entries@.update(idx as int, (*key, v));
                        assert(Self::spec_entries_map(s1, s1.len() as int) =~= old(self)@.insert(*key, v));
                    };
                }
                let r = &mut self.entries[idx].1;
                Some(r)
            }
            Err(_) => {
                proof {
                    Self::lemma_entries_map_len(old(self).entries@, old(self).entries@.len() as int);
                }
                None
            }
        }
    }

    pub fn insert(&mut self, key: K, val: V) -> (prev: Option<V>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(key, val),
            prev.is_some() <==> old(self)@.contains_key(key),
            prev.is_some() ==> (
                prev.unwrap() == old(self)@[key]
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
            prev.is_none() ==> final(self)@.dom().len() == old(self)@.dom().len() + 1,
    {
        match self.bsearch(&key) {
            Ok(idx) => {
                let mut pair = (key, val);
                let slice = self.entries.as_mut_slice();
                core::mem::swap(&mut slice[idx], &mut pair);
                proof {
                    assert forall|i: int, j: int|
                        0 <= i < j < final(self).entries@.len()
                        implies (#[trigger] final(self).entries@[i]).0.spec_cmp_lt((#[trigger] final(self).entries@[j]).0) by {
                        assert(final(self).entries@[i].0 == old(self).entries@[i].0);
                        assert(final(self).entries@[j].0 == old(self).entries@[j].0);
                    };
                    assert(final(self)@ =~= old(self)@.insert(key, val)) by {
                        assert forall|k: K| final(self)@.contains_key(k) <==> old(self)@.insert(key, val).contains_key(k) by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            if k == key {
                                assert(final(self).entries@[idx as int].0 == k);
                            } else if old(self)@.contains_key(k) {
                                let p = choose|p: int| 0 <= p < old(self).entries@.len() && old(self).entries@[p].0 == k;
                                assert(final(self).entries@[p].0 == k);
                            }
                        };
                        assert forall|k: K| final(self)@.contains_key(k) implies final(self)@[k] == old(self)@.insert(key, val)[k] by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            if k != key {
                                let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                                assert(p != idx as int);
                                assert(old(self).entries@[p].0 == k);
                            } else {
                                assert(final(self).entries@[idx as int].0 == key);
                                assert(final(self).entries@[idx as int].1 == val);
                            }
                        };
                    };
                    Self::lemma_entries_map_len(final(self).entries@, final(self).entries@.len() as int);
                    Self::lemma_entries_map_len(old(self).entries@, old(self).entries@.len() as int);
                }
                Some(pair.1)
            }
            Err(idx) => {
                self.entries.insert(idx, (key, val));
                proof {
                    assert forall|i: int, j: int|
                        0 <= i < j < final(self).entries@.len()
                        implies (#[trigger] final(self).entries@[i]).0.spec_cmp_lt((#[trigger] final(self).entries@[j]).0) by {
                        if j < idx as int {
                            assert(final(self).entries@[i] == old(self).entries@[i]);
                            assert(final(self).entries@[j] == old(self).entries@[j]);
                        } else if j == idx as int {
                            assert(final(self).entries@[i] == old(self).entries@[i]);
                            assert(final(self).entries@[j].0 == key);
                        } else if i == idx as int {
                            assert(final(self).entries@[i].0 == key);
                            assert(final(self).entries@[j] == old(self).entries@[j - 1]);
                        } else if i > idx as int {
                            assert(final(self).entries@[i] == old(self).entries@[i - 1]);
                            assert(final(self).entries@[j] == old(self).entries@[j - 1]);
                        } else {
                            assert(final(self).entries@[i] == old(self).entries@[i]);
                            assert(final(self).entries@[j] == old(self).entries@[j - 1]);
                        }
                    };
                    assert(final(self)@ =~= old(self)@.insert(key, val)) by {
                        assert forall|k: K| final(self)@.contains_key(k) <==> old(self)@.insert(key, val).contains_key(k) by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            if k == key {
                                assert(final(self).entries@[idx as int].0 == k);
                            } else {
                                if final(self)@.contains_key(k) {
                                    let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                                    if p < idx as int {
                                        assert(old(self).entries@[p].0 == k);
                                    } else {
                                        assert(old(self).entries@[p - 1].0 == k);
                                    }
                                }
                                if old(self)@.contains_key(k) {
                                    let p = choose|p: int| 0 <= p < old(self).entries@.len() && old(self).entries@[p].0 == k;
                                    if p < idx as int {
                                        assert(final(self).entries@[p].0 == k);
                                    } else {
                                        assert(final(self).entries@[p + 1].0 == k);
                                    }
                                }
                            }
                        };
                        assert forall|k: K| final(self)@.contains_key(k) implies final(self)@[k] == old(self)@.insert(key, val)[k] by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            if k != key {
                                let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                                if p < idx as int {
                                    assert(old(self).entries@[p].0 == k);
                                } else {
                                    assert(old(self).entries@[p - 1].0 == k);
                                }
                            }
                        };
                    };
                    Self::lemma_entries_map_len(final(self).entries@, final(self).entries@.len() as int);
                    Self::lemma_entries_map_len(old(self).entries@, old(self).entries@.len() as int);
                }
                None
            }
        }
    }

    pub fn remove(&mut self, key: &K) -> (prev: Option<V>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.remove(*key),
            prev.is_some() <==> old(self)@.contains_key(*key),
            prev.is_some() ==> (
                prev.unwrap() == old(self)@[*key]
                && final(self)@.dom().len() == old(self)@.dom().len() - 1
            ),
            prev.is_none() ==> (
                final(self)@ == old(self)@
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
    {
        match self.bsearch(key) {
            Ok(idx) => {
                let (_, val) = self.entries.remove(idx);
                proof {
                    assert forall|i: int, j: int|
                        0 <= i < j < final(self).entries@.len()
                        implies (#[trigger] final(self).entries@[i]).0.spec_cmp_lt((#[trigger] final(self).entries@[j]).0) by {
                        let oi = if i < idx as int { i } else { i + 1 };
                        let oj = if j < idx as int { j } else { j + 1 };
                        assert(final(self).entries@[i] == old(self).entries@[oi]);
                        assert(final(self).entries@[j] == old(self).entries@[oj]);
                    };
                    assert(final(self)@ =~= old(self)@.remove(*key)) by {
                        assert forall|k: K| final(self)@.contains_key(k) <==> old(self)@.remove(*key).contains_key(k) by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            Self::lemma_sorted_unique(old(self).entries@);
                            if final(self)@.contains_key(k) {
                                let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                                let op = if p < idx as int { p } else { p + 1 };
                                assert(old(self).entries@[op].0 == k);
                                assert(op != idx as int);
                                assert(old(self).entries@[idx as int].0 == *key);
                            }
                            if old(self)@.remove(*key).contains_key(k) {
                                let op = choose|op: int| 0 <= op < old(self).entries@.len() && old(self).entries@[op].0 == k;
                                assert(op != idx as int);
                                if op < idx as int {
                                    assert(final(self).entries@[op].0 == k);
                                } else {
                                    assert(final(self).entries@[op - 1].0 == k);
                                }
                            }
                        };
                        assert forall|k: K| final(self)@.contains_key(k) implies final(self)@[k] == old(self)@.remove(*key)[k] by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                            let op = if p < idx as int { p } else { p + 1 };
                            assert(old(self).entries@[op].0 == k);
                        };
                    };
                    Self::lemma_entries_map_len(final(self).entries@, final(self).entries@.len() as int);
                    Self::lemma_entries_map_len(old(self).entries@, old(self).entries@.len() as int);
                }
                Some(val)
            }
            Err(_) => {
                proof {
                    Self::lemma_entries_map_len(old(self).entries@, old(self).entries@.len() as int);
                }
                None
            }
        }
    }
}

} // verus!
