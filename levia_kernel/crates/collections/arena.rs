// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Bounded-capacity slot arena with verified slot disjointness, no double-alloc,
//! and exact map-view functional correctness.
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub struct VerifiedArena<T> {
    slots: Vec<Option<T>>,
    free_list: Vec<usize>,
    cap: usize,
    used: usize,
}

impl<T> VerifiedArena<T> {
    closed spec fn spec_slots_map(slots: Seq<Option<T>>, n: int) -> Map<usize, T>
        decreases n,
    {
        if n <= 0 {
            Map::empty()
        } else {
            let prev = Self::spec_slots_map(slots, n - 1);
            match slots[n - 1] {
                Some(v) => prev.insert((n - 1) as usize, v),
                None => prev,
            }
        }
    }

    proof fn lemma_slots_map_lookup(slots: Seq<Option<T>>, n: int, k: usize)
        requires
            0 <= n <= slots.len(),
            slots.len() <= usize::MAX,
        ensures
            Self::spec_slots_map(slots, n).contains_key(k) <==> ((k as int) < n && slots[k as int].is_some()),
            Self::spec_slots_map(slots, n).contains_key(k)
                ==> ((k as int) < n && slots[k as int].is_some()
                    && Self::spec_slots_map(slots, n)[k] == slots[k as int].unwrap()),
        decreases n,
    {
        if n > 0 {
            Self::lemma_slots_map_lookup(slots, n - 1, k);
            assert(((n - 1) as usize as int) == n - 1);
        }
    }

    proof fn lemma_slots_map_update(slots: Seq<Option<T>>, n: int, idx: usize, val: Option<T>)
        requires
            0 <= n <= slots.len(),
            slots.len() <= usize::MAX,
            (idx as int) < n,
        ensures
            val.is_some() ==> Self::spec_slots_map(slots.update(idx as int, val), n)
                =~= Self::spec_slots_map(slots, n).insert(idx, val.unwrap()),
            val.is_none() ==> Self::spec_slots_map(slots.update(idx as int, val), n)
                =~= Self::spec_slots_map(slots, n).remove(idx),
    {
        let upd = slots.update(idx as int, val);
        assert forall|k: usize|
            Self::spec_slots_map(upd, n).contains_key(k)
                <==> (if val.is_some() {
                    Self::spec_slots_map(slots, n).insert(idx, val.unwrap()).contains_key(k)
                } else {
                    Self::spec_slots_map(slots, n).remove(idx).contains_key(k)
                }) by {
            Self::lemma_slots_map_lookup(upd, n, k);
            Self::lemma_slots_map_lookup(slots, n, k);
        };
        assert forall|k: usize|
            Self::spec_slots_map(upd, n).contains_key(k) implies
                Self::spec_slots_map(upd, n)[k] == (if val.is_some() {
                    Self::spec_slots_map(slots, n).insert(idx, val.unwrap())[k]
                } else {
                    Self::spec_slots_map(slots, n).remove(idx)[k]
                }) by {
            Self::lemma_slots_map_lookup(upd, n, k);
            Self::lemma_slots_map_lookup(slots, n, k);
        };
    }

    pub closed spec fn view(&self) -> Map<usize, T> {
        Self::spec_slots_map(self.slots@, self.slots@.len() as int)
    }

    pub closed spec fn spec_capacity(&self) -> usize {
        self.cap
    }

    pub closed spec fn wf(&self) -> bool {
        self.slots@.len() == self.cap
            && self.used + self.free_list@.len() == self.cap
            && self@.dom().len() == self.used
            && self.free_list@.no_duplicates()
            && (forall|k: int| 0 <= k < self.free_list@.len() ==> (
                (#[trigger] self.free_list@[k]) < self.cap
                    && self.slots@[self.free_list@[k] as int].is_none()
            ))
    }

    pub fn new(cap: usize) -> (a: Self)
        ensures
            a.wf(),
            a.spec_capacity() == cap,
            a@ == Map::<usize, T>::empty(),
            a@.dom().len() == 0,
    {
        let mut slots: Vec<Option<T>> = Vec::with_capacity(cap);
        let mut free_list: Vec<usize> = Vec::with_capacity(cap);
        let mut i: usize = cap;
        while i > 0
            invariant
                i <= cap,
                slots@.len() == cap - i,
                free_list@.len() == cap - i,
                forall|j: int| 0 <= j < slots@.len() ==> (#[trigger] slots@[j]).is_none(),
                forall|j: int| 0 <= j < free_list@.len() ==> (#[trigger] free_list@[j]) == (cap - 1 - j) as usize,
                free_list@.no_duplicates(),
            decreases i,
        {
            i -= 1;
            slots.push(None);
            free_list.push(i);
            proof {
                let n = free_list@.len() - 1;
                assert forall|j: int| 0 <= j < n implies free_list@[j] != i by {
                    assert(free_list@[j] == (cap - 1 - j) as usize);
                };
            }
        }
        let a = VerifiedArena {
            slots,
            free_list,
            cap,
            used: 0,
        };
        proof {
            assert forall|k: usize| !a@.contains_key(k) by {
                Self::lemma_slots_map_lookup(a.slots@, a.slots@.len() as int, k);
            };
            assert(a@ =~= Map::<usize, T>::empty());
            assert(a@.dom() =~= Set::<usize>::empty());
            assert(a@.dom().len() == 0);
        }
        a
    }

    pub fn capacity(&self) -> (c: usize)
        requires
            self.wf(),
        ensures
            c == self.spec_capacity(),
    {
        self.cap
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self@.dom().len(),
            n <= self.spec_capacity(),
    {
        self.used
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty <==> self@.dom().len() == 0,
    {
        self.used == 0
    }

    pub fn contains(&self, idx: usize) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok <==> self@.contains_key(idx),
    {
        proof {
            Self::lemma_slots_map_lookup(self.slots@, self.slots@.len() as int, idx);
        }
        idx < self.slots.len() && self.slots[idx].is_some()
    }

    pub fn alloc(&mut self, val: T) -> (res: Option<usize>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_capacity() == old(self).spec_capacity(),
            res.is_some() <==> old(self)@.dom().len() < old(self).spec_capacity(),
            res.is_some() ==> ({
                let idx = res.unwrap();
                idx < old(self).spec_capacity()
                    && !old(self)@.contains_key(idx)
                    && final(self)@ == old(self)@.insert(idx, val)
                    && final(self)@.dom().len() == old(self)@.dom().len() + 1
            }),
            res.is_none() ==> (
                final(self)@ == old(self)@
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
    {
        let idx = match self.free_list.pop() {
            Some(i) => i,
            None => return None,
        };
        proof {
            let old_fl = old(self).free_list@;
            assert(idx == old_fl.last());
            assert(idx < self.cap);
            assert(self.slots@[idx as int].is_none());
            Self::lemma_slots_map_lookup(old(self).slots@, old(self).slots@.len() as int, idx);
            assert(!old(self)@.contains_key(idx));
            assert(self.free_list@ =~= old_fl.drop_last());
            assert forall|k: int| 0 <= k < self.free_list@.len() implies self.free_list@[k] != idx by {
                assert(old_fl[k] != old_fl[old_fl.len() - 1]);
            };
        }
        self.slots[idx] = Some(val);
        self.used += 1;
        proof {
            Self::lemma_slots_map_update(old(self).slots@, old(self).slots@.len() as int, idx, Some(val));
            assert(final(self)@ =~= old(self)@.insert(idx, val));
            assert(final(self)@.dom() =~= old(self)@.dom().insert(idx));
            assert(final(self)@.dom().len() == old(self)@.dom().len() + 1);
        }
        Some(idx)
    }

    pub fn free(&mut self, idx: usize) -> (res: Option<T>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_capacity() == old(self).spec_capacity(),
            res.is_some() <==> old(self)@.contains_key(idx),
            res.is_some() ==> (
                res.unwrap() == old(self)@[idx]
                && final(self)@ == old(self)@.remove(idx)
                && final(self)@.dom().len() == old(self)@.dom().len() - 1
            ),
            res.is_none() ==> (
                final(self)@ == old(self)@
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
    {
        proof {
            Self::lemma_slots_map_lookup(old(self).slots@, old(self).slots@.len() as int, idx);
        }
        if idx >= self.slots.len() || self.slots[idx].is_none() {
            return None;
        }
        let mut taken: Option<T> = None;
        let s = self.slots.as_mut_slice();
        core::mem::swap(&mut s[idx], &mut taken);
        proof {
            assert(old(self)@.contains_key(idx));
            assert(old(self)@.dom().contains(idx));
            assert(old(self)@.dom().remove(idx).insert(idx) =~= old(self)@.dom());
            assert(old(self)@.dom().len() == old(self)@.dom().remove(idx).len() + 1);
            assert(self.used >= 1);
            assert forall|k: int| 0 <= k < self.free_list@.len() implies self.free_list@[k] != idx by {
                assert(old(self).slots@[self.free_list@[k] as int].is_none());
                assert(old(self).slots@[idx as int].is_some());
            };
        }
        self.free_list.push(idx);
        self.used -= 1;
        proof {
            Self::lemma_slots_map_update(old(self).slots@, old(self).slots@.len() as int, idx, None);
            assert(final(self)@ =~= old(self)@.remove(idx));
            assert(final(self)@.dom() =~= old(self)@.dom().remove(idx));
            assert(final(self)@.dom().len() == old(self)@.dom().len() - 1);
        }
        taken
    }

    pub fn get(&self, idx: usize) -> (res: Option<&T>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> self@.contains_key(idx),
            res.is_some() ==> *res.unwrap() == self@[idx],
    {
        proof {
            Self::lemma_slots_map_lookup(self.slots@, self.slots@.len() as int, idx);
        }
        if idx < self.slots.len() {
            self.slots[idx].as_ref()
        } else {
            None
        }
    }

    pub fn get_mut(&mut self, idx: usize) -> (res: Option<&mut T>)
        requires
            old(self).wf(),
        ensures
            res.is_some() <==> old(self)@.contains_key(idx),
            res.is_some() ==> *res.unwrap() == old(self)@[idx],
            final(self).wf(),
            final(self).spec_capacity() == old(self).spec_capacity(),
            res.is_some() ==> (
                final(self)@ == old(self)@.insert(idx, *final(res.unwrap()))
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
            res.is_none() ==> (
                final(self)@ == old(self)@
                && final(self)@.dom().len() == old(self)@.dom().len()
            ),
    {
        if idx < self.slots.len() && self.slots[idx].is_some() {
            proof {
                Self::lemma_slots_map_lookup(old(self).slots@, old(self).slots@.len() as int, idx);
                assert(old(self)@.dom().insert(idx) =~= old(self)@.dom());
                assert forall|v: T| ({
                    let s1 = #[trigger] old(self).slots@.update(idx as int, Some(v));
                    s1.len() == self.cap
                        && Self::spec_slots_map(s1, s1.len() as int) == old(self)@.insert(idx, v)
                        && Self::spec_slots_map(s1, s1.len() as int).dom().len() == old(self)@.dom().len()
                        && (forall|k: int| 0 <= k < self.free_list@.len() ==> (
                            (#[trigger] self.free_list@[k]) < self.cap
                                && s1[self.free_list@[k] as int].is_none()
                        ))
                }) by {
                    let s1 = old(self).slots@.update(idx as int, Some(v));
                    Self::lemma_slots_map_update(old(self).slots@, old(self).slots@.len() as int, idx, Some(v));
                    assert(Self::spec_slots_map(s1, s1.len() as int) =~= old(self)@.insert(idx, v));
                    assert(Self::spec_slots_map(s1, s1.len() as int).dom() =~= old(self)@.dom());
                };
            }
            self.slots[idx].as_mut()
        } else {
            proof {
                Self::lemma_slots_map_lookup(old(self).slots@, old(self).slots@.len() as int, idx);
            }
            None
        }
    }
}

} // verus!
