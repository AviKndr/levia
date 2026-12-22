// SPDX-License-Identifier: Apache-2.0
//! GEM metadata, the per-file handle table and the per-device flink table, over any object type.
extern crate alloc;
use image_io::drm::*;
use alloc::vec::Vec;
use sync::mutex::LockInv;
use sync::shared::{Shared, WeakShared};
use vfs::errno::*;

use super::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub struct GemMeta {
    pub obj_id: u64,
    pub res_id: u32,
    pub size: u64,
    pub mmap_offset: u64,
    pub npages: usize,
}

impl GemMeta {
    pub open spec fn wf(self) -> bool {
        self.obj_id >= 1u64
            && self.res_id >= 1u32
            && (self.mmap_offset % DRM_PAGE) == 0u64
            && self.mmap_offset >= MMAP_OFF_BASE
            && (self.size % DRM_PAGE) == 0u64
            && DRM_PAGE <= self.size
            && self.size <= MAX_GEM_SIZE
            && 1usize <= self.npages
            && self.npages <= MAX_GEM_PAGES
            && (self.npages as u64) * DRM_PAGE == self.size
    }

    pub fn check_wf(&self) -> (ok: bool)
        ensures
            ok <==> self.wf(),
    {
        if self.obj_id == 0 || self.res_id == 0 {
            return false;
        }
        let mo = self.mmap_offset;
        let sz = self.size;
        if (mo & 4095) != 0 {
            proof {
                assert((mo % 4096u64) != 0u64) by (bit_vector)
                    requires (mo & 4095u64) != 0u64;
            }
            return false;
        }
        if mo < MMAP_OFF_BASE {
            return false;
        }
        if (sz & 4095) != 0 {
            proof {
                assert((sz % 4096u64) != 0u64) by (bit_vector)
                    requires (sz & 4095u64) != 0u64;
            }
            return false;
        }
        if sz < DRM_PAGE || sz > MAX_GEM_SIZE {
            return false;
        }
        if self.npages == 0 || self.npages > MAX_GEM_PAGES || (self.npages as u64) * DRM_PAGE != sz {
            return false;
        }
        proof {
            assert((mo % 4096u64) == 0u64) by (bit_vector)
                requires (mo & 4095u64) == 0u64;
            assert((sz % 4096u64) == 0u64) by (bit_vector)
                requires (sz & 4095u64) == 0u64;
        }
        true
    }
}

pub struct GemMmapAllocInv;

impl LockInv<GemMmapAlloc> for GemMmapAllocInv {
    open spec fn inv(a: &GemMmapAlloc) -> bool {
        a.wf()
    }
}

pub struct GemHandleEntry<G> {
    pub handle: u32,
    pub meta: GemMeta,
    pub gem: Shared<G>,
}

pub struct GemHandleTable<G> {
    pub entries: Vec<GemHandleEntry<G>>,
    pub next_handle: u32,
}

pub struct GemHandleInv;

impl<G> LockInv<GemHandleTable<G>> for GemHandleInv {
    open spec fn inv(t: &GemHandleTable<G>) -> bool {
        t.wf()
    }
}

impl<G> GemHandleTable<G> {
    pub open spec fn wf(&self) -> bool {
        self.next_handle >= 1u32
            && (forall|i: int| 0 <= i < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).handle >= 1u32
                && self.entries@[i].meta.wf())
            && (forall|i: int, j: int| 0 <= i < j < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).handle != (#[trigger] self.entries@[j]).handle)
    }

    pub open spec fn spec_has_handle(&self, h: u32) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].handle == h
    }

    pub open spec fn spec_has_obj(&self, obj_id: u64) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].meta.obj_id == obj_id
    }

    pub open spec fn spec_obj_count_seq(s: Seq<GemHandleEntry<G>>, obj_id: u64) -> nat
        decreases s.len(),
    {
        if s.len() == 0 {
            0nat
        } else {
            let last_inc = if s.last().meta.obj_id == obj_id { 1nat } else { 0nat };
            last_inc + Self::spec_obj_count_seq(s.drop_last(), obj_id)
        }
    }

    pub proof fn lemma_obj_count_push(s: Seq<GemHandleEntry<G>>, e: GemHandleEntry<G>, obj_id: u64)
        ensures
            Self::spec_obj_count_seq(s.push(e), obj_id)
                == Self::spec_obj_count_seq(s, obj_id) + (if e.meta.obj_id == obj_id { 1nat } else { 0nat }),
    {
        let p = s.push(e);
        assert(p.drop_last() =~= s);
        assert(p.last() == e);
    }

    pub proof fn lemma_obj_count_remove(s: Seq<GemHandleEntry<G>>, idx: int, obj_id: u64)
        requires
            0 <= idx < s.len(),
        ensures
            Self::spec_obj_count_seq(s.remove(idx), obj_id)
                + (if s[idx].meta.obj_id == obj_id { 1nat } else { 0nat })
                == Self::spec_obj_count_seq(s, obj_id),
        decreases s.len(),
    {
        if idx == s.len() - 1 {
            assert(s.remove(idx) =~= s.drop_last());
            assert(s[idx] == s.last());
        } else {
            let r = s.remove(idx);
            let dl = s.drop_last();
            assert(r.drop_last() =~= dl.remove(idx));
            assert(r.last() == s.last());
            Self::lemma_obj_count_remove(dl, idx, obj_id);
        }
    }

    pub proof fn lemma_obj_present_has_pos_count(s: Seq<GemHandleEntry<G>>, idx: int, obj_id: u64)
        requires
            0 <= idx < s.len(),
            s[idx].meta.obj_id == obj_id,
        ensures
            Self::spec_obj_count_seq(s, obj_id) >= 1nat,
        decreases s.len(),
    {
        if idx < s.len() - 1 {
            Self::lemma_obj_present_has_pos_count(s.drop_last(), idx, obj_id);
        } else {
            assert(s.last() == s[idx]);
        }
    }

    /// This table's handles, for the client `cid` that owns the table:
    /// (cid, handle) -> object id.
    pub open spec fn seq_handle_map(s: Seq<GemHandleEntry<G>>, cid: u32) -> Map<(u32, u32), u64>
        decreases s.len(),
    {
        if s.len() == 0 {
            Map::empty()
        } else {
            Self::seq_handle_map(s.drop_last(), cid).insert((cid, s.last().handle), s.last().meta.obj_id)
        }
    }

    pub proof fn lemma_handle_map_dom(s: Seq<GemHandleEntry<G>>, cid: u32, k: (u32, u32))
        ensures
            Self::seq_handle_map(s, cid).contains_key(k)
                <==> (k.0 == cid && exists|i: int| 0 <= i < s.len() && s[i].handle == k.1),
        decreases s.len(),
    {
        if s.len() > 0 {
            let d = s.drop_last();
            Self::lemma_handle_map_dom(d, cid, k);
            assert(s[s.len() - 1] == s.last());
            if k.0 == cid && (exists|i: int| 0 <= i < s.len() && s[i].handle == k.1) {
                let i = choose|i: int| 0 <= i < s.len() && s[i].handle == k.1;
                if i < s.len() - 1 {
                    assert(d[i] == s[i]);
                    assert(d[i].handle == k.1);
                }
            }
            if exists|i: int| 0 <= i < d.len() && d[i].handle == k.1 {
                let j = choose|i: int| 0 <= i < d.len() && d[i].handle == k.1;
                assert(s[j] == d[j]);
                assert(s[j].handle == k.1);
            }
        }
    }

    pub proof fn lemma_handle_map_val(s: Seq<GemHandleEntry<G>>, cid: u32, i: int)
        requires
            0 <= i < s.len(),
            forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).handle != (#[trigger] s[b]).handle,
        ensures
            Self::seq_handle_map(s, cid).contains_key((cid, s[i].handle)),
            Self::seq_handle_map(s, cid)[(cid, s[i].handle)] == s[i].meta.obj_id,
        decreases s.len(),
    {
        assert(s[s.len() - 1] == s.last());
        if i < s.len() - 1 {
            let d = s.drop_last();
            assert(d[i] == s[i]);
            assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).handle != (#[trigger] d[b]).handle by {
                assert(d[a] == s[a]);
                assert(d[b] == s[b]);
            };
            Self::lemma_handle_map_val(d, cid, i);
            assert(s[i].handle != s[s.len() - 1].handle);
        }
    }

    pub proof fn lemma_handle_map_remove(s: Seq<GemHandleEntry<G>>, idx: int, cid: u32)
        requires
            0 <= idx < s.len(),
            forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).handle != (#[trigger] s[b]).handle,
        ensures
            Self::seq_handle_map(s.remove(idx), cid) == Self::seq_handle_map(s, cid).remove((cid, s[idx].handle)),
        decreases s.len(),
    {
        let d = s.drop_last();
        assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).handle != (#[trigger] d[b]).handle by {
            assert(d[a] == s[a]);
            assert(d[b] == s[b]);
        };
        assert(s[s.len() - 1] == s.last());
        if idx == s.len() - 1 {
            assert(s.remove(idx) =~= d);
            Self::lemma_handle_map_dom(d, cid, (cid, s[idx].handle));
            if exists|i: int| 0 <= i < d.len() && d[i].handle == s[idx].handle {
                let i = choose|i: int| 0 <= i < d.len() && d[i].handle == s[idx].handle;
                assert(d[i] == s[i]);
                assert(s[i].handle != s[idx].handle);
            }
            assert(!Self::seq_handle_map(d, cid).contains_key((cid, s[idx].handle)));
            assert(Self::seq_handle_map(s, cid).remove((cid, s[idx].handle)) =~= Self::seq_handle_map(d, cid));
        } else {
            let r = s.remove(idx);
            assert(r.len() == s.len() - 1);
            assert(r.drop_last() =~= d.remove(idx));
            assert(r.last() == s.last());
            assert(d[idx] == s[idx]);
            Self::lemma_handle_map_remove(d, idx, cid);
            assert(s[idx].handle != s[s.len() - 1].handle);
            assert(Self::seq_handle_map(r, cid) =~= Self::seq_handle_map(s, cid).remove((cid, s[idx].handle)));
        }
    }

    pub const fn new() -> (t: Self)
        ensures
            t.wf(),
            t.entries@.len() == 0,
    {
        GemHandleTable { entries: Vec::new(), next_handle: 1 }
    }

    fn find_idx(&self, h: u32) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (h != 0u32 && self.spec_has_handle(h)),
            res.is_some() ==> (
                (res.unwrap() as int) < self.entries@.len()
                && self.entries@[res.unwrap() as int].handle == h
            ),
    {
        if h == 0 {
            return None;
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].handle != h,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].handle == h {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn has_handle(&self, h: u32) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok <==> (h != 0u32 && self.spec_has_handle(h)),
    {
        self.find_idx(h).is_some()
    }

    pub fn lookup(&self, h: u32) -> (res: Option<(GemMeta, Shared<G>)>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (h != 0u32 && self.spec_has_handle(h)),
            res.is_some() ==> res.unwrap().0.wf(),
    {
        let idx = match self.find_idx(h) {
            Some(i) => i,
            None => return None,
        };
        let e = &self.entries[idx];
        Some((e.meta, e.gem.clone()))
    }

    pub fn find_by_obj(&self, obj_id: u64) -> (res: Option<u32>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> self.spec_has_obj(obj_id),
            res.is_some() ==> (res.unwrap() >= 1u32 && self.spec_has_handle(res.unwrap())),
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].meta.obj_id != obj_id,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].meta.obj_id == obj_id {
                return Some(self.entries[i].handle);
            }
            i += 1;
        }
        None
    }

    pub fn insert_new(&mut self, meta: GemMeta, gem: &Shared<G>) -> (res: Result<u32, i32>)
        requires
            old(self).wf(),
            meta.wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> ({
                let h = res.unwrap();
                h >= 1u32
                    && !old(self).spec_has_handle(h)
                    && final(self).spec_has_handle(h)
                    && final(self).entries@.len() == old(self).entries@.len() + 1
                    && Self::spec_obj_count_seq(final(self).entries@, meta.obj_id)
                        == Self::spec_obj_count_seq(old(self).entries@, meta.obj_id) + 1nat
            }),
            res.is_ok() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).insert((cid, res.unwrap()), meta.obj_id),
            res.is_err() ==> final(self).entries@ == old(self).entries@,
    {
        let n = self.entries.len();
        let max_tries = if n < usize::MAX { n + 1 } else { usize::MAX };
        let mut h = self.next_handle;
        let mut step: usize = 0;
        let mut chosen: u32 = 0;
        let mut found = false;
        while step < max_tries
            invariant
                0usize <= step <= max_tries,
                self.wf(),
                self.entries@ == old(self).entries@,
                h >= 1u32,
                found ==> (chosen >= 1u32 && !self.spec_has_handle(chosen)),
                !found ==> true,
            decreases max_tries - step,
        {
            if !self.has_handle(h) {
                chosen = h;
                found = true;
                break;
            }
            h = next_nonzero_id(h, 1);
            step += 1;
        }
        if !found {
            return Err(ENOMEM);
        }
        self.next_handle = next_nonzero_id(chosen, 1);
        let entry = GemHandleEntry { handle: chosen, meta, gem: gem.clone() };
        proof {
            Self::lemma_obj_count_push(self.entries@, entry, meta.obj_id);
        }
        self.entries.push(entry);
        proof {
            let len = self.entries@.len();
            assert(self.entries@[len - 1].handle == chosen);
            assert(forall|i: int| 0 <= i < len - 1 ==> old(self).entries@[i] == self.entries@[i]);
            assert(!old(self).spec_has_handle(chosen));
            assert(forall|i: int, j: int| 0 <= i < j < len ==> self.entries@[i].handle != self.entries@[j].handle);
            assert(self.entries@.drop_last() =~= old(self).entries@);
            assert(self.entries@.last().handle == chosen && self.entries@.last().meta == meta);
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).insert((cid, chosen), meta.obj_id) by {};
        }
        Ok(chosen)
    }

    pub fn remove_handle(&mut self, h: u32) -> (res: Option<(GemMeta, Shared<G>)>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_some() <==> (h != 0u32 && old(self).spec_has_handle(h)),
            !final(self).spec_has_handle(h),
            res.is_some() ==> ({
                let m = res.unwrap().0;
                m.wf()
                    && final(self).entries@.len() == old(self).entries@.len() - 1
                    && Self::spec_obj_count_seq(old(self).entries@, m.obj_id) >= 1nat
                    && Self::spec_obj_count_seq(final(self).entries@, m.obj_id)
                        == Self::spec_obj_count_seq(old(self).entries@, m.obj_id) - 1nat
            }),
            res.is_some() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).remove((cid, h)),
            res.is_some() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(old(self).entries@, cid).contains_key((cid, h))
                && Self::seq_handle_map(old(self).entries@, cid)[(cid, h)] == res.unwrap().0.obj_id,
            res.is_none() ==> final(self).entries@ == old(self).entries@,
    {
        let idx = match self.find_idx(h) {
            Some(i) => i,
            None => return None,
        };
        let ghost old_entries = self.entries@;
        let ghost obj_id = old_entries[idx as int].meta.obj_id;
        let removed = self.entries.remove(idx);
        proof {
            Self::lemma_obj_present_has_pos_count(old_entries, idx as int, obj_id);
            Self::lemma_obj_count_remove(old_entries, idx as int, obj_id);
            assert(forall|i: int| 0 <= i < self.entries@.len() ==> (
                if i < (idx as int) { self.entries@[i] == old_entries[i] }
                else { self.entries@[i] == old_entries[i + 1] }
            ));
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len() implies
                (#[trigger] self.entries@[i]).handle != (#[trigger] self.entries@[j]).handle
            by {
                let oi = if i < (idx as int) { i } else { i + 1 };
                let oj = if j < (idx as int) { j } else { j + 1 };
                assert(0 <= oi < oj < old_entries.len());
                assert(self.entries@[i] == old_entries[oi]);
                assert(self.entries@[j] == old_entries[oj]);
            };
            assert(!self.spec_has_handle(h)) by {
                if self.spec_has_handle(h) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].handle == h;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    assert(ok != (idx as int) && old_entries[ok].handle == h);
                    if ok < (idx as int) {
                        assert(old_entries[ok].handle != old_entries[idx as int].handle);
                    } else {
                        assert(old_entries[idx as int].handle != old_entries[ok].handle);
                    }
                }
            };
            assert(self.entries@ == old_entries.remove(idx as int));
            assert(old_entries[idx as int].handle == h);
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                == Self::seq_handle_map(old_entries, cid).remove((cid, h)) by {
                Self::lemma_handle_map_remove(old_entries, idx as int, cid);
            };
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(old_entries, cid).contains_key((cid, h))
                && Self::seq_handle_map(old_entries, cid)[(cid, h)] == obj_id by {
                Self::lemma_handle_map_val(old_entries, cid, idx as int);
            };
        }
        Some((removed.meta, removed.gem))
    }

    pub fn change_handle(&mut self, old_h: u32, new_h: u32) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> (
                new_h != 0u32
                && old(self).spec_has_handle(old_h)
                && final(self).spec_has_handle(new_h)
                && final(self).entries@.len() == old(self).entries@.len()
                && (old_h != new_h ==> !final(self).spec_has_handle(old_h))
            ),
            res.is_ok() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).remove((cid, old_h))
                    .insert((cid, new_h), Self::seq_handle_map(old(self).entries@, cid)[(cid, old_h)]),
            res.is_err() ==> final(self).entries@ == old(self).entries@,
    {
        if new_h == 0 {
            return Err(EINVAL);
        }
        let idx = match self.find_idx(old_h) {
            Some(i) => i,
            None => return Err(ENOENT),
        };
        if old_h == new_h {
            proof {
                assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                    == Self::seq_handle_map(self.entries@, cid).remove((cid, old_h))
                        .insert((cid, new_h), Self::seq_handle_map(self.entries@, cid)[(cid, old_h)]) by {
                    let v = Self::seq_handle_map(self.entries@, cid);
                    Self::lemma_handle_map_val(self.entries@, cid, idx as int);
                    assert(v =~= v.remove((cid, old_h)).insert((cid, new_h), v[(cid, old_h)]));
                };
            }
            return Ok(());
        }
        if self.has_handle(new_h) {
            return Err(EEXIST);
        }
        let ghost old_entries = self.entries@;
        let e = self.entries.remove(idx);
        proof {
            assert(forall|i: int| 0 <= i < self.entries@.len() ==> (
                if i < (idx as int) { self.entries@[i] == old_entries[i] }
                else { self.entries@[i] == old_entries[i + 1] }
            ));
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len() implies
                (#[trigger] self.entries@[i]).handle != (#[trigger] self.entries@[j]).handle
            by {
                let oi = if i < (idx as int) { i } else { i + 1 };
                let oj = if j < (idx as int) { j } else { j + 1 };
                assert(0 <= oi < oj < old_entries.len());
                assert(self.entries@[i] == old_entries[oi]);
                assert(self.entries@[j] == old_entries[oj]);
            };
            assert(!self.spec_has_handle(old_h)) by {
                if self.spec_has_handle(old_h) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].handle == old_h;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    if ok < (idx as int) {
                        assert(old_entries[ok].handle != old_entries[idx as int].handle);
                    } else {
                        assert(old_entries[idx as int].handle != old_entries[ok].handle);
                    }
                }
            };
            assert(!self.spec_has_handle(new_h)) by {
                if self.spec_has_handle(new_h) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].handle == new_h;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    assert(old_entries[ok].handle == new_h);
                }
            };
        }
        let ghost mid_entries = self.entries@;
        self.entries.push(GemHandleEntry { handle: new_h, meta: e.meta, gem: e.gem });
        proof {
            let len = self.entries@.len();
            assert(self.entries@[len - 1].handle == new_h);
            assert(forall|i: int| 0 <= i < len - 1 ==> self.entries@[i] == mid_entries[i]);
            assert(forall|i: int, j: int| 0 <= i < j < len ==> self.entries@[i].handle != self.entries@[j].handle);
            assert(mid_entries == old_entries.remove(idx as int));
            assert(self.entries@.drop_last() =~= mid_entries);
            assert(old_entries[idx as int].handle == old_h);
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                == Self::seq_handle_map(old_entries, cid).remove((cid, old_h))
                    .insert((cid, new_h), Self::seq_handle_map(old_entries, cid)[(cid, old_h)]) by {
                Self::lemma_handle_map_val(old_entries, cid, idx as int);
                Self::lemma_handle_map_remove(old_entries, idx as int, cid);
            };
        }
        Ok(())
    }

    pub fn drain_all(&mut self) -> (out: Vec<Shared<G>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).entries@.len() == 0,
            out@.len() == old(self).entries@.len(),
            // each entry's object is handed out once, so its reference is dropped once
            forall|i: int| 0 <= i < out@.len() ==>
                #[trigger] out@[i] == old(self).entries@[out@.len() - 1 - i].gem,
            forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid) == Map::<(u32, u32), u64>::empty(),
    {
        let old_entries = vfs::vops::mem_replace(&mut self.entries, Vec::new());
        let mut out = Vec::with_capacity(old_entries.len());
        let mut rest = old_entries;
        while rest.len() > 0
            invariant
                out@.len() + rest@.len() == old(self).entries@.len(),
                rest@ == old(self).entries@.take(rest@.len() as int),
                forall|i: int| 0 <= i < out@.len() ==>
                    #[trigger] out@[i] == old(self).entries@[old(self).entries@.len() - 1 - i].gem,
            decreases rest@.len(),
        {
            if let Some(e) = rest.pop() {
                out.push(e.gem);
            }
        }
        out
    }
}

pub struct GemFlinkEntry<G> {
    pub flink: u32,
    pub obj_id: u64,
    pub meta: GemMeta,
    pub gem: WeakShared<G>,
}

pub struct DrmFlinkTable<G> {
    pub entries: Vec<GemFlinkEntry<G>>,
}

pub struct DrmFlinkInv;

impl<G> LockInv<DrmFlinkTable<G>> for DrmFlinkInv {
    open spec fn inv(t: &DrmFlinkTable<G>) -> bool {
        t.wf()
    }
}

impl<G> DrmFlinkTable<G> {
    pub open spec fn wf(&self) -> bool {
        (forall|i: int| 0 <= i < self.entries@.len() ==>
            (#[trigger] self.entries@[i]).flink >= 1u32
            && self.entries@[i].obj_id >= 1u64
            && self.entries@[i].meta.wf()
            && self.entries@[i].meta.obj_id == self.entries@[i].obj_id)
            && (forall|i: int, j: int| 0 <= i < j < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).flink != (#[trigger] self.entries@[j]).flink)
            && (forall|i: int, j: int| 0 <= i < j < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).obj_id != (#[trigger] self.entries@[j]).obj_id)
    }

    pub open spec fn spec_has_flink(&self, f: u32) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].flink == f
    }

    pub open spec fn spec_has_obj(&self, obj_id: u64) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].obj_id == obj_id
    }

    /// This table by flink name: flink -> object id.
    pub open spec fn seq_flink_map(s: Seq<GemFlinkEntry<G>>) -> Map<u32, u64>
        decreases s.len(),
    {
        if s.len() == 0 {
            Map::empty()
        } else {
            Self::seq_flink_map(s.drop_last()).insert(s.last().flink, s.last().obj_id)
        }
    }

    /// This table by object: object id -> flink.
    pub open spec fn seq_obj_flink_map(s: Seq<GemFlinkEntry<G>>) -> Map<u64, u32>
        decreases s.len(),
    {
        if s.len() == 0 {
            Map::empty()
        } else {
            Self::seq_obj_flink_map(s.drop_last()).insert(s.last().obj_id, s.last().flink)
        }
    }

    pub open spec fn seq_unique(s: Seq<GemFlinkEntry<G>>) -> bool {
        (forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).flink != (#[trigger] s[b]).flink)
            && (forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).obj_id != (#[trigger] s[b]).obj_id)
    }

    pub proof fn lemma_unique_drop_last(s: Seq<GemFlinkEntry<G>>)
        requires
            s.len() > 0,
            Self::seq_unique(s),
        ensures
            Self::seq_unique(s.drop_last()),
    {
        let d = s.drop_last();
        assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).flink != (#[trigger] d[b]).flink by {
            assert(d[a] == s[a]);
            assert(d[b] == s[b]);
        };
        assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).obj_id != (#[trigger] d[b]).obj_id by {
            assert(d[a] == s[a]);
            assert(d[b] == s[b]);
        };
    }

    pub proof fn lemma_obj_flink_dom(s: Seq<GemFlinkEntry<G>>, o: u64)
        ensures
            Self::seq_obj_flink_map(s).contains_key(o) <==> exists|i: int| 0 <= i < s.len() && s[i].obj_id == o,
        decreases s.len(),
    {
        if s.len() > 0 {
            let d = s.drop_last();
            Self::lemma_obj_flink_dom(d, o);
            assert(s[s.len() - 1] == s.last());
            if exists|i: int| 0 <= i < s.len() && s[i].obj_id == o {
                let i = choose|i: int| 0 <= i < s.len() && s[i].obj_id == o;
                if i < s.len() - 1 {
                    assert(d[i] == s[i]);
                    assert(d[i].obj_id == o);
                }
            }
            if exists|i: int| 0 <= i < d.len() && d[i].obj_id == o {
                let j = choose|i: int| 0 <= i < d.len() && d[i].obj_id == o;
                assert(s[j] == d[j]);
                assert(s[j].obj_id == o);
            }
        }
    }

    pub proof fn lemma_flink_maps_val(s: Seq<GemFlinkEntry<G>>, i: int)
        requires
            0 <= i < s.len(),
            Self::seq_unique(s),
        ensures
            Self::seq_flink_map(s).contains_key(s[i].flink),
            Self::seq_flink_map(s)[s[i].flink] == s[i].obj_id,
            Self::seq_obj_flink_map(s).contains_key(s[i].obj_id),
            Self::seq_obj_flink_map(s)[s[i].obj_id] == s[i].flink,
        decreases s.len(),
    {
        assert(s[s.len() - 1] == s.last());
        if i < s.len() - 1 {
            let d = s.drop_last();
            assert(d[i] == s[i]);
            Self::lemma_unique_drop_last(s);
            Self::lemma_flink_maps_val(d, i);
            assert(s[i].flink != s[s.len() - 1].flink);
            assert(s[i].obj_id != s[s.len() - 1].obj_id);
        }
    }

    pub proof fn lemma_flink_maps_remove(s: Seq<GemFlinkEntry<G>>, idx: int)
        requires
            0 <= idx < s.len(),
            Self::seq_unique(s),
        ensures
            Self::seq_flink_map(s.remove(idx)) == Self::seq_flink_map(s).remove(s[idx].flink),
            Self::seq_obj_flink_map(s.remove(idx)) == Self::seq_obj_flink_map(s).remove(s[idx].obj_id),
        decreases s.len(),
    {
        let d = s.drop_last();
        Self::lemma_unique_drop_last(s);
        assert(s[s.len() - 1] == s.last());
        if idx == s.len() - 1 {
            assert(s.remove(idx) =~= d);
            // no earlier entry shares either key with the last one
            assert(!Self::seq_flink_map(d).contains_key(s[idx].flink)) by {
                Self::lemma_flink_dom(d, s[idx].flink);
                if exists|i: int| 0 <= i < d.len() && d[i].flink == s[idx].flink {
                    let i = choose|i: int| 0 <= i < d.len() && d[i].flink == s[idx].flink;
                    assert(d[i] == s[i]);
                    assert(s[i].flink != s[idx].flink);
                }
            };
            assert(!Self::seq_obj_flink_map(d).contains_key(s[idx].obj_id)) by {
                Self::lemma_obj_flink_dom(d, s[idx].obj_id);
                if exists|i: int| 0 <= i < d.len() && d[i].obj_id == s[idx].obj_id {
                    let i = choose|i: int| 0 <= i < d.len() && d[i].obj_id == s[idx].obj_id;
                    assert(d[i] == s[i]);
                    assert(s[i].obj_id != s[idx].obj_id);
                }
            };
            assert(Self::seq_flink_map(s).remove(s[idx].flink) =~= Self::seq_flink_map(d));
            assert(Self::seq_obj_flink_map(s).remove(s[idx].obj_id) =~= Self::seq_obj_flink_map(d));
        } else {
            let r = s.remove(idx);
            assert(r.len() == s.len() - 1);
            assert(r.drop_last() =~= d.remove(idx));
            assert(r.last() == s.last());
            assert(d[idx] == s[idx]);
            Self::lemma_flink_maps_remove(d, idx);
            assert(s[idx].flink != s[s.len() - 1].flink);
            assert(s[idx].obj_id != s[s.len() - 1].obj_id);
            assert(Self::seq_flink_map(r) =~= Self::seq_flink_map(s).remove(s[idx].flink));
            assert(Self::seq_obj_flink_map(r) =~= Self::seq_obj_flink_map(s).remove(s[idx].obj_id));
        }
    }

    pub proof fn lemma_flink_dom(s: Seq<GemFlinkEntry<G>>, f: u32)
        ensures
            Self::seq_flink_map(s).contains_key(f) <==> exists|i: int| 0 <= i < s.len() && s[i].flink == f,
        decreases s.len(),
    {
        if s.len() > 0 {
            let d = s.drop_last();
            Self::lemma_flink_dom(d, f);
            assert(s[s.len() - 1] == s.last());
            if exists|i: int| 0 <= i < s.len() && s[i].flink == f {
                let i = choose|i: int| 0 <= i < s.len() && s[i].flink == f;
                if i < s.len() - 1 {
                    assert(d[i] == s[i]);
                    assert(d[i].flink == f);
                }
            }
            if exists|i: int| 0 <= i < d.len() && d[i].flink == f {
                let j = choose|i: int| 0 <= i < d.len() && d[i].flink == f;
                assert(s[j] == d[j]);
                assert(s[j].flink == f);
            }
        }
    }

    pub const fn new() -> (t: Self)
        ensures
            t.wf(),
            t.entries@.len() == 0,
    {
        DrmFlinkTable { entries: Vec::new() }
    }

    fn find_flink_idx(&self, f: u32) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (f != 0u32 && self.spec_has_flink(f)),
            res.is_some() ==> (
                (res.unwrap() as int) < self.entries@.len()
                && self.entries@[res.unwrap() as int].flink == f
            ),
    {
        if f == 0 {
            return None;
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].flink != f,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].flink == f {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn find_obj_idx(&self, obj_id: u64) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (obj_id != 0u64 && self.spec_has_obj(obj_id)),
            res.is_some() ==> (
                (res.unwrap() as int) < self.entries@.len()
                && self.entries@[res.unwrap() as int].obj_id == obj_id
            ),
    {
        if obj_id == 0 {
            return None;
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].obj_id != obj_id,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].obj_id == obj_id {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn remove_idx(&mut self, idx: usize)
        requires
            old(self).wf(),
            (idx as int) < old(self).entries@.len(),
        ensures
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len() - 1,
            !final(self).spec_has_flink(old(self).entries@[idx as int].flink),
            !final(self).spec_has_obj(old(self).entries@[idx as int].obj_id),
            Self::seq_flink_map(final(self).entries@)
                == Self::seq_flink_map(old(self).entries@).remove(old(self).entries@[idx as int].flink),
            Self::seq_obj_flink_map(final(self).entries@)
                == Self::seq_obj_flink_map(old(self).entries@).remove(old(self).entries@[idx as int].obj_id),
    {
        let ghost old_entries = self.entries@;
        let ghost rm_f = old_entries[idx as int].flink;
        let ghost rm_o = old_entries[idx as int].obj_id;
        let _ = self.entries.remove(idx);
        proof {
            assert(forall|i: int| 0 <= i < self.entries@.len() ==> (
                if i < (idx as int) { self.entries@[i] == old_entries[i] }
                else { self.entries@[i] == old_entries[i + 1] }
            ));
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len() implies
                (#[trigger] self.entries@[i]).flink != (#[trigger] self.entries@[j]).flink
                && self.entries@[i].obj_id != self.entries@[j].obj_id
            by {
                let oi = if i < (idx as int) { i } else { i + 1 };
                let oj = if j < (idx as int) { j } else { j + 1 };
                assert(0 <= oi < oj < old_entries.len());
                assert(self.entries@[i] == old_entries[oi]);
                assert(self.entries@[j] == old_entries[oj]);
            };
            assert(!self.spec_has_flink(rm_f)) by {
                if self.spec_has_flink(rm_f) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].flink == rm_f;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    if ok < (idx as int) {
                        assert(old_entries[ok].flink != old_entries[idx as int].flink);
                    } else {
                        assert(old_entries[idx as int].flink != old_entries[ok].flink);
                    }
                }
            };
            assert(!self.spec_has_obj(rm_o)) by {
                if self.spec_has_obj(rm_o) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].obj_id == rm_o;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    if ok < (idx as int) {
                        assert(old_entries[ok].obj_id != old_entries[idx as int].obj_id);
                    } else {
                        assert(old_entries[idx as int].obj_id != old_entries[ok].obj_id);
                    }
                }
            };
            assert(self.entries@ == old_entries.remove(idx as int));
            assert(Self::seq_unique(old_entries));
            Self::lemma_flink_maps_remove(old_entries, idx as int);
        }
    }

    pub fn remove_by_flink(&mut self, flink: u32)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            !final(self).spec_has_flink(flink),
            Self::seq_flink_map(old(self).entries@).contains_key(flink) ==> (
                Self::seq_flink_map(final(self).entries@) == Self::seq_flink_map(old(self).entries@).remove(flink)
                && Self::seq_obj_flink_map(final(self).entries@)
                    == Self::seq_obj_flink_map(old(self).entries@).remove(Self::seq_flink_map(old(self).entries@)[flink])
            ),
            !Self::seq_flink_map(old(self).entries@).contains_key(flink) ==> final(self).entries@ == old(self).entries@,
    {
        proof {
            Self::lemma_flink_dom(self.entries@, flink);
        }
        if let Some(idx) = self.find_flink_idx(flink) {
            proof {
                assert(Self::seq_unique(self.entries@));
                Self::lemma_flink_maps_val(self.entries@, idx as int);
            }
            self.remove_idx(idx);
        } else {
            proof {
                if flink == 0u32 && Self::seq_flink_map(self.entries@).contains_key(flink) {
                    let i = choose|i: int| 0 <= i < self.entries@.len() && self.entries@[i].flink == flink;
                    assert(self.entries@[i].flink >= 1u32);
                }
            }
        }
    }

    /// The object's flink name: the one it has, or a free one found from `first`
    /// on. The caller records it in the object under the same lock.
    pub fn assign_or_get(
        &mut self,
        meta: GemMeta,
        gem: &Shared<G>,
        first: u32,
    ) -> (res: Result<u32, i32>)
        requires
            old(self).wf(),
            meta.wf(),
            first >= 1u32,
        ensures
            final(self).wf(),
            res.is_ok() ==> (
                res.unwrap() >= 1u32
                && final(self).spec_has_flink(res.unwrap())
                && final(self).spec_has_obj(meta.obj_id)
            ),
            (res.is_ok() && Self::seq_obj_flink_map(old(self).entries@).contains_key(meta.obj_id)) ==> (
                final(self).entries@ == old(self).entries@
                && Self::seq_obj_flink_map(old(self).entries@)[meta.obj_id] == res.unwrap()
            ),
            (res.is_ok() && !Self::seq_obj_flink_map(old(self).entries@).contains_key(meta.obj_id)) ==> (
                Self::seq_flink_map(final(self).entries@)
                    == Self::seq_flink_map(old(self).entries@).insert(res.unwrap(), meta.obj_id)
                && Self::seq_obj_flink_map(final(self).entries@)
                    == Self::seq_obj_flink_map(old(self).entries@).insert(meta.obj_id, res.unwrap())
            ),
            res.is_err() ==> final(self).entries@ == old(self).entries@,
    {
        proof {
            Self::lemma_obj_flink_dom(self.entries@, meta.obj_id);
        }
        if let Some(idx) = self.find_obj_idx(meta.obj_id) {
            proof {
                assert(Self::seq_unique(self.entries@));
                Self::lemma_flink_maps_val(self.entries@, idx as int);
            }
            return Ok(self.entries[idx].flink);
        }
        let n = self.entries.len();
        let max_tries = if n < usize::MAX { n + 1 } else { usize::MAX };
        let mut cand = first;
        let mut step: usize = 0;
        let mut chosen: u32 = 0;
        let mut found = false;
        while step < max_tries
            invariant
                0usize <= step <= max_tries,
                self.wf(),
                self.entries@ == old(self).entries@,
                !self.spec_has_obj(meta.obj_id),
                cand >= 1u32,
                found ==> (chosen >= 1u32 && !self.spec_has_flink(chosen)),
                !found ==> true,
            decreases max_tries - step,
        {
            if self.find_flink_idx(cand).is_none() {
                chosen = cand;
                found = true;
                break;
            }
            cand = next_nonzero_id(cand, 1);
            step += 1;
        }
        if !found {
            return Err(ENOMEM);
        }
        let entry = GemFlinkEntry {
            flink: chosen,
            obj_id: meta.obj_id,
            meta,
            gem: Shared::downgrade(gem),
        };
        let ghost pre_entries = self.entries@;
        self.entries.push(entry);
        proof {
            let len = self.entries@.len();
            assert(self.entries@[len - 1].flink == chosen);
            assert(self.entries@[len - 1].obj_id == meta.obj_id);
            assert(forall|i: int| 0 <= i < len - 1 ==> self.entries@[i] == pre_entries[i]);
            assert(forall|i: int, j: int| 0 <= i < j < len ==>
                self.entries@[i].flink != self.entries@[j].flink
                && self.entries@[i].obj_id != self.entries@[j].obj_id);
            assert(self.entries@.drop_last() =~= pre_entries);
            assert(self.entries@.last().flink == chosen && self.entries@.last().obj_id == meta.obj_id);
            assert(pre_entries == old(self).entries@);
        }
        Ok(chosen)
    }

    pub fn lookup_open(&mut self, flink: u32) -> (res: Option<(GemMeta, Shared<G>)>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_some() ==> res.unwrap().0.wf(),
    {
        let idx = match self.find_flink_idx(flink) {
            Some(i) => i,
            None => return None,
        };
        let meta = self.entries[idx].meta;
        match self.entries[idx].gem.upgrade() {
            Some(g) => Some((meta, g)),
            None => {
                self.remove_idx(idx);
                None
            }
        }
    }
}

} // verus!
