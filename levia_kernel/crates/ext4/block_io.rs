// SPDX-License-Identifier: Apache-2.0
//! Block cache, disk block I/O, inode I/O, and stat/iflags operations.

use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use crate::crc32c::crc32c;
use crate::inode::Inode;
use crate::raw::*;
use crate::superblock::{gd_store_bitmap_csum_val, gd_u64, gd_update_csum, inode_group_and_index, inode_table_offset};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub(crate) closed spec fn spec_dirty_cache_wf(
    dirty_data: &crate::jbd2_map::DirtyDataMap,
    datasync_meta_dirty: &crate::jbd2::VSet<u32>,
    dirty_bb_csum: &crate::jbd2::VSet<u32>,
    dirty_ib_csum: &crate::jbd2::VSet<u32>,
    dirty_gd_csum: &crate::jbd2::VSet<u32>,
    bs: usize,
    first_data_block: u64,
    blocks_count: u64,
) -> bool {
    dirty_data.wf()
        && datasync_meta_dirty.wf()
        && dirty_bb_csum.wf()
        && dirty_ib_csum.wf()
        && dirty_gd_csum.wf()
        && (forall|b: u64| dirty_data@.contains_key(b) ==>
            (*#[trigger] dirty_data@[b])@.len() == bs
            && b >= first_data_block
            && b < blocks_count)
}

pub(crate) proof fn lemma_dirty_cache_empty_wf(
    dirty_data: &crate::jbd2_map::DirtyDataMap,
    datasync_meta_dirty: &crate::jbd2::VSet<u32>,
    dirty_bb_csum: &crate::jbd2::VSet<u32>,
    dirty_ib_csum: &crate::jbd2::VSet<u32>,
    dirty_gd_csum: &crate::jbd2::VSet<u32>,
    bs: usize,
    first_data_block: u64,
    blocks_count: u64,
)
    requires
        dirty_data.wf(),
        dirty_data@ == Map::<u64, Arc<Vec<u8>>>::empty(),
        datasync_meta_dirty.wf(),
        dirty_bb_csum.wf(),
        dirty_ib_csum.wf(),
        dirty_gd_csum.wf(),
    ensures
        spec_dirty_cache_wf(dirty_data, datasync_meta_dirty, dirty_bb_csum, dirty_ib_csum, dirty_gd_csum, bs, first_data_block, blocks_count),
{}

fn sort_dirty_sift_down(a: &mut Vec<(u64, usize)>, start: usize, end: usize, _bound: usize)
    requires
        start < end,
        end <= old(a)@.len(),
        forall|k: int| 0 <= k < old(a)@.len() ==> (#[trigger] old(a)@[k]).1 < _bound,
    ensures
        final(a)@.len() == old(a)@.len(),
        forall|k: int| 0 <= k < final(a)@.len() ==> (#[trigger] final(a)@[k]).1 < _bound,
{
    let mut root = start;
    while root < end
        invariant
            root < end,
            end <= a@.len(),
            a@.len() == old(a)@.len(),
            forall|k: int| 0 <= k < a@.len() ==> (#[trigger] a@[k]).1 < _bound,
        decreases end - root,
    {
        if root > (usize::MAX - 1) / 2 {
            break;
        }
        let left = 2 * root + 1;
        if left >= end {
            break;
        }
        let mut best = root;
        if a[left].0 > a[best].0 {
            best = left;
        }
        if left + 1 < end && a[left + 1].0 > a[best].0 {
            best = left + 1;
        }
        if best != root {
            let tmp = a[root];
            let bv = a[best];
            let sl = a.as_mut_slice();
            sl[root] = bv;
            sl[best] = tmp;
            root = best;
        } else {
            break;
        }
    }
}

fn sort_dirty_order(a: &mut Vec<(u64, usize)>, bound: usize)
    requires
        forall|k: int| 0 <= k < old(a)@.len() ==> (#[trigger] old(a)@[k]).1 < bound,
    ensures
        final(a)@.len() == old(a)@.len(),
        forall|k: int| 0 <= k < final(a)@.len() ==> (#[trigger] final(a)@[k]).1 < bound,
{
    let n = a.len();
    if n <= 1 {
        return;
    }
    let mut start = n / 2;
    while start > 0
        invariant
            0 <= start <= n / 2,
            n == a@.len(),
            n == old(a)@.len(),
            forall|k: int| 0 <= k < a@.len() ==> (#[trigger] a@[k]).1 < bound,
        decreases start,
    {
        start -= 1;
        sort_dirty_sift_down(a, start, n, bound);
    }
    let mut end = n;
    while end > 1
        invariant
            1 <= end <= n,
            n == a@.len(),
            n == old(a)@.len(),
            forall|k: int| 0 <= k < a@.len() ==> (#[trigger] a@[k]).1 < bound,
        decreases end,
    {
        end -= 1;
        let top = a[0];
        let last = a[end];
        let sl = a.as_mut_slice();
        sl[0] = last;
        sl[end] = top;
        sort_dirty_sift_down(a, 0, end, bound);
    }
}

impl<D: Disk> Ext4<D> {
    // ---- blocks -----------------------------------------------------------------

    pub(crate) fn dirty_data_has(&self, b: u64) -> (found: bool)
        requires self.wf(),
    {
        self.dirty_data.contains_key(&b)
    }

    pub(crate) fn dirty_data_get(&self, b: u64) -> (res: Option<&[u8]>)
        requires self.wf(),
        ensures res matches Some(sl) ==> sl@.len() == self.bs,
    {
        match self.dirty_data.get(&b) {
            Some(v) => Some(v.as_slice()),
            None => None,
        }
    }

    pub(crate) fn dirty_data_get_arc(&self, b: u64) -> (res: Option<Arc<Vec<u8>>>)
        requires self.wf(),
        ensures res matches Some(a) ==> (*a)@.len() == self.bs,
    {
        match self.dirty_data.get(&b) {
            Some(v) => Some(Arc::clone(v)),
            None => None,
        }
    }

    pub(crate) fn dirty_data_len(&self) -> (n: usize)
        requires self.wf(),
    {
        self.dirty_data.len()
    }

    pub(crate) fn dirty_data_put(&mut self, b: u64, v: Vec<u8>)
        requires
            old(self).wf(),
            v@.len() == old(self).bs,
            b >= old(self).first_data_block,
            b < old(self).blocks_count,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if self.cache.contains_key(&b) {
            self.cache.remove(&b);
        }
        self.dirty_data.insert(b, Arc::new(v));
    }

    pub(crate) fn dirty_data_put_arc(&mut self, b: u64, v: Arc<Vec<u8>>) -> (prev: Option<Arc<Vec<u8>>>)
        requires
            old(self).wf(),
            (*v)@.len() == old(self).bs,
            b >= old(self).first_data_block,
            b < old(self).blocks_count,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if self.cache.contains_key(&b) {
            if let Some((Some(prev_arc), _)) = self.cache.remove_take(&b) {
                Self::recycle_blk_arc_pool(&mut self.blk_pool, self.bs, prev_arc);
            }
        }
        self.dirty_data.insert_take(b, v)
    }

    pub(crate) fn dirty_data_put_arc_no_cache_evict(&mut self, b: u64, v: Arc<Vec<u8>>) -> (prev: Option<Arc<Vec<u8>>>)
        requires
            old(self).wf(),
            (*v)@.len() == old(self).bs,
            b >= old(self).first_data_block,
            b < old(self).blocks_count,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.dirty_data.insert_take(b, v)
    }

    pub(crate) fn dirty_data_patch_inplace(&mut self, b: u64, off: usize, src: &[u8]) -> (ok: bool)
        requires
            old(self).wf(),
            off + src@.len() <= old(self).bs,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if self.opts.data_mode == JournalDataMode::Journal {
            return false;
        }
        self.dirty_data.patch_arc_slice(&b, off, src)
    }

    pub(crate) fn recycle_blk_arc_pool(pool: &mut Vec<Vec<u8>>, bs: usize, a: Arc<Vec<u8>>)
        requires
            forall|k: int| 0 <= k < old(pool)@.len() ==> (#[trigger] old(pool)@[k])@.len() == bs,
        ensures
            forall|k: int| 0 <= k < final(pool)@.len() ==> (#[trigger] final(pool)@[k])@.len() == bs,
    {
        #[cfg(not(verus_keep_ghost))]
        {
            if pool.len() < 16 {
                if let Ok(v) = Arc::try_unwrap(a) {
                    if v.len() == bs {
                        pool.push(v);
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            let _ = (bs, a);
        }
    }

    pub(crate) fn mark_dirty_inode(&mut self, ino: u32)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if self.last_dirty_ino != ino {
            self.dirty_inodes.insert(ino);
            self.last_dirty_ino = ino;
        }
    }

    pub(crate) fn mark_datasync_meta_dirty(&mut self, ino: u32)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if self.last_datasync_ino != ino {
            self.datasync_meta_dirty.insert(ino);
            self.last_datasync_ino = ino;
        }
    }

    pub(crate) fn clear_datasync_meta_dirty(&mut self)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.datasync_meta_dirty = crate::jbd2::VSet::new();
        self.last_datasync_ino = 0;
    }

    #[verifier::spinoff_prover]
    pub(crate) fn clear_datasync_meta_dirty_ino(&mut self, ino: u32)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.datasync_meta_dirty.remove(&ino);
        if self.last_datasync_ino == ino {
            self.last_datasync_ino = 0;
        }
        proof {
            assert(self.datasync_meta_dirty.wf());
            assert(forall|b: u64| self.dirty_data@.contains_key(b) ==>
                (*#[trigger] self.dirty_data@[b])@.len() == self.bs
                && b >= self.first_data_block
                && b < self.blocks_count) by {
                assert forall|b: u64| self.dirty_data@.contains_key(b) implies
                    (*#[trigger] self.dirty_data@[b])@.len() == self.bs
                    && b >= self.first_data_block
                    && b < self.blocks_count by {
                    assert(old(self).dirty_data@.contains_key(b));
                    assert(old(self).dirty_data@[b] == self.dirty_data@[b]);
                };
            };
            assert(spec_dirty_cache_wf(
                &self.dirty_data,
                &self.datasync_meta_dirty,
                &self.dirty_bb_csum,
                &self.dirty_ib_csum,
                &self.dirty_gd_csum,
                self.bs,
                self.first_data_block,
                self.blocks_count,
            ));
        }
    }

    pub(crate) fn is_datasync_meta_dirty(&self, ino: u32) -> (dirty: bool)
        requires self.wf(),
    {
        self.datasync_meta_dirty.contains(&ino)
    }

    pub(crate) fn mark_bb_csum_dirty(&mut self, g: u32)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.dirty_bb_csum.insert(g);
        self.dirty_gd_csum.insert(g);
    }

    pub(crate) fn mark_ib_csum_dirty(&mut self, g: u32)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.dirty_ib_csum.insert(g);
        self.dirty_gd_csum.insert(g);
    }

    /// Recompute deferred block/inode bitmap checksums and group descriptor checksums
    /// right before the GDT is staged to the journal or flushed to disk.
    pub(crate) fn sync_dirty_gd_csums(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal == old(self).journal,
    {
        if !self.csum
            || (self.dirty_bb_csum.is_empty()
                && self.dirty_ib_csum.is_empty()
                && self.dirty_gd_csum.is_empty())
        {
            self.dirty_bb_csum = crate::jbd2::VSet::new();
            self.dirty_ib_csum = crate::jbd2::VSet::new();
            self.dirty_gd_csum = crate::jbd2::VSet::new();
            return Ok(());
        }
        let bb_gs = self.dirty_bb_csum.elems();
        self.dirty_bb_csum = crate::jbd2::VSet::new();
        let mut bi: usize = 0;
        while bi < bb_gs.len()
            invariant
                0 <= bi <= bb_gs@.len(),
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal == old(self).journal,
            decreases bb_gs@.len() - bi,
        {
            let g32 = bb_gs[bi];
            let g = g32 as usize;
            if g < self.groups {
                let bb = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_BLOCK_BITMAP_LO, GD_BLOCK_BITMAP_HI);
                let n = (self.bpg as usize) / 8usize;
                let seed = self.csum_seed;
                let c = {
                    let bm = match self.read_block_ref(bb) {
                        Ok(s) => s,
                        Err(e) => return Err(e),
                    };
                    crc32c(seed, &bm[..n])
                };
                gd_store_bitmap_csum_val(self.gdt.as_mut_slice(), self.csum, g, self.groups, self.desc_size, c, true);
                self.dirty_gd_csum.insert(g32);
            }
            bi += 1;
        }
        let ib_gs = self.dirty_ib_csum.elems();
        self.dirty_ib_csum = crate::jbd2::VSet::new();
        let mut ii: usize = 0;
        while ii < ib_gs.len()
            invariant
                0 <= ii <= ib_gs@.len(),
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal == old(self).journal,
            decreases ib_gs@.len() - ii,
        {
            let g32 = ib_gs[ii];
            let g = g32 as usize;
            if g < self.groups {
                let ib = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_INODE_BITMAP_LO, GD_INODE_BITMAP_HI);
                let n = (self.ipg as usize) / 8usize;
                let seed = self.csum_seed;
                let c = {
                    let bm = match self.read_block_ref(ib) {
                        Ok(s) => s,
                        Err(e) => return Err(e),
                    };
                    crc32c(seed, &bm[..n])
                };
                gd_store_bitmap_csum_val(self.gdt.as_mut_slice(), self.csum, g, self.groups, self.desc_size, c, false);
                self.dirty_gd_csum.insert(g32);
            }
            ii += 1;
        }
        let gd_gs = self.dirty_gd_csum.elems();
        self.dirty_gd_csum = crate::jbd2::VSet::new();
        let mut gi: usize = 0;
        while gi < gd_gs.len()
            invariant
                0 <= gi <= gd_gs@.len(),
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal == old(self).journal,
            decreases gd_gs@.len() - gi,
        {
            let g = gd_gs[gi] as usize;
            if g < self.groups {
                gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
            }
            gi += 1;
        }
        Ok(())
    }

    pub(crate) fn cache_clear(&mut self)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.cache.clear();
        self.cache_order.clear();
        self.dirty_data.clear();
        self.dirty_dir_csum.clear();
        self.dirty_inodes = crate::jbd2::VSet::new();
        self.last_dirty_ino = 0;
        self.inode_cache.clear();
        #[cfg(not(verus_keep_ghost))]
        { self.read_fast_ino = 0u32; }
        self.dir_sort_cache.clear();
        proof { Self::lemma_dir_sort_cache_empty_wf(self.dir_sort_cache@, self.bs); }
    }

    pub(crate) fn cache_remove(&mut self, b: u64)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.dirty_data.remove(&b);
        if self.dir_sort_cache.contains_key(&b) {
            let ghost pre_ds = self.dir_sort_cache@;
            self.dir_sort_cache.remove(&b);
            proof { Self::lemma_dir_sort_cache_remove_wf(pre_ds, self.dir_sort_cache@, b, self.bs); }
        }
        if let Some((Some(prev_arc), _)) = self.cache.remove_take(&b) {
            Self::recycle_blk_arc_pool(&mut self.blk_pool, self.bs, prev_arc);
        }
        proof {
            assert(self.dirty_data@.dom() =~= old(self).dirty_data@.dom().remove(b));
            assert(forall|k: u64| self.dirty_data@.contains_key(k) ==>
                (*#[trigger] self.dirty_data@[k])@.len() == self.bs
                && k >= self.first_data_block
                && k < self.blocks_count) by {
                assert forall|k: u64| self.dirty_data@.contains_key(k) implies
                    (*#[trigger] self.dirty_data@[k])@.len() == self.bs
                    && k >= self.first_data_block
                    && k < self.blocks_count by {
                    assert(old(self).dirty_data@.contains_key(k));
                    assert(old(self).dirty_data@[k] == self.dirty_data@[k]);
                };
            };
            assert(forall|k: u64| self.cache@.contains_key(k) ==> match (#[trigger] self.cache@[k]).0 {
                Some(a) => (*a)@.len() == self.bs,
                None => false,
            }) by {
                assert forall|k: u64| self.cache@.contains_key(k) implies match (#[trigger] self.cache@[k]).0 {
                    Some(a) => (*a)@.len() == self.bs,
                    None => false,
                } by {
                    assert(old(self).cache@.contains_key(k));
                    assert(old(self).cache@[k] == self.cache@[k]);
                };
            };
            assert(self.cache_max_blocks >= CACHE_BLOCKS_MIN);
        }
        if self.cache_order.len() > self.cache_max_blocks.saturating_mul(2) {
            let n = self.cache_order.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    self.wf(),
                    self.spec_same_layout(old(self)),
                decreases n - i,
            {
                if let Some(k) = self.cache_order.pop_front() {
                    if self.cache.contains_key(&k) {
                        self.cache_order.push_back(k);
                    }
                }
                i += 1;
            }
        }
    }

    pub(crate) fn cache_put_arc(&mut self, b: u64, v: Arc<Vec<u8>>)
        requires
            old(self).wf(),
            (*v)@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).cache@.contains_key(b),
            final(self).spec_same_layout(old(self)),
    {
        if self.dir_sort_cache.contains_key(&b) {
            let ghost pre_ds = self.dir_sort_cache@;
            self.dir_sort_cache.remove(&b);
            proof { Self::lemma_dir_sort_cache_remove_wf(pre_ds, self.dir_sort_cache@, b, self.bs); }
        }
        if self.cache.contains_key(&b) {
            if let Some((Some(prev_arc), _)) = self.cache.insert_take(b, (Some(v), true)) {
                Self::recycle_blk_arc_pool(&mut self.blk_pool, self.bs, prev_arc);
            }
            return;
        }
        let mut steps = self.cache_order.len();
        while self.cache.len() >= self.cache_max_blocks && steps > 0
            invariant
                self.wf(),
                self.spec_same_layout(old(self)),
                (*v)@.len() == self.bs,
            decreases steps,
        {
            steps -= 1;
            let k = match self.cache_order.pop_front() {
                Some(k) => k,
                None => break,
            };
            let (second_chance, evicted) = self.cache.second_chance_step_take(&k);
            if let Some(ev_arc) = evicted {
                Self::recycle_blk_arc_pool(&mut self.blk_pool, self.bs, ev_arc);
            }
            if second_chance == 1u8 {
                self.cache_order.push_back(k);
            } else if second_chance == 2u8 {
                break;
            }
        }
        let _ = self.cache.insert_take(b, (Some(v), true));
        self.cache_order.push_back(b);
    }

    pub(crate) fn cache_put(&mut self, b: u64, v: Vec<u8>)
        requires
            old(self).wf(),
            v@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).cache@.contains_key(b),
            final(self).spec_same_layout(old(self)),
    {
        self.cache_put_arc(b, Arc::new(v));
    }

    /// Flush all buffered dirty file-data blocks to disk in coalesced contiguous runs
    /// (up to 64 blocks per disk write), preserving clean read cache entries.
    pub(crate) fn flush_dirty_data(&mut self) -> (res: Result<()>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if self.dirty_data.is_empty() {
            return Ok(());
        }
        let bs = self.bs;
        let mut entries = self.dirty_data.take_entries();
        let n = entries.len();
        if n == 0 {
            return Ok(());
        }
        if n == 1 {
            let (b, blk) = match entries.pop() {
                Some(x) => x,
                None => return Ok(()),
            };
            proof {
                assert(old(self).dirty_data@.contains_key(b) && blk == old(self).dirty_data@[b]);
                assert((b as int) * (bs as int) <= (self.blocks_count as int) * (self.bs as int))
                    by (nonlinear_arith)
                    requires b < self.blocks_count, bs == self.bs, bs > 0;
            }
            match self.disk.write_at(b * (bs as u64), blk.as_slice()) {
                Ok(()) => {}
                Err(e) => {
                    self.dirty_data.insert(b, blk);
                    return Err(e);
                }
            }
            self.cache_put_arc(b, blk);
            return Ok(());
        }

        let mut order: Vec<(u64, usize)> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == entries@.len(),
                order@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] order@[k]).1 < n,
            decreases n - i,
        {
            order.push((entries[i].0, i));
            i += 1;
        }
        sort_dirty_order(&mut order, n);

        let max_run: usize = 64usize;
        let mut pos: usize = 0;
        while pos < n
            invariant
                0 <= pos <= n,
                n == entries@.len(),
                n == order@.len(),
                max_run == 64usize,
                bs == self.bs,
                self.wf(),
                self.spec_same_layout(old(self)),
                forall|k: int| 0 <= k < n ==> (#[trigger] order@[k]).1 < n,
                forall|k: int| 0 <= k < n ==> (*entries@[k].1)@.len() == bs && entries@[k].0 >= self.first_data_block && entries@[k].0 < self.blocks_count,
            decreases n - pos,
        {
            let idx0 = order[pos].1;
            let b0 = entries[idx0].0;
            let mut run: usize = 1;
            while pos + run < n && run < max_run
                invariant
                    1 <= run <= max_run,
                    max_run == 64usize,
                    pos + run <= n,
                    n == entries@.len(),
                    n == order@.len(),
                    forall|k: int| 0 <= k < n ==> (#[trigger] order@[k]).1 < n,
                decreases max_run - run,
            {
                let next_idx = order[pos + run].1;
                let next_b = entries[next_idx].0;
                if b0 <= u64::MAX - (run as u64) && next_b == b0 + (run as u64) {
                    run += 1;
                } else {
                    break;
                }
            }
            proof {
                assert((b0 as int) * (bs as int) <= (self.blocks_count as int) * (self.bs as int))
                    by (nonlinear_arith)
                    requires b0 < self.blocks_count, bs == self.bs, bs > 0;
            }
            if run == 1 {
                let r = self.disk.write_at(b0 * (bs as u64), entries[idx0].1.as_slice());
                match r {
                    Ok(()) => {}
                    Err(e) => {
                        let mut ri = pos;
                        while ri < n
                            invariant
                                pos <= ri <= n,
                                n == entries@.len(),
                                n == order@.len(),
                                bs == self.bs,
                                self.wf(),
                                self.spec_same_layout(old(self)),
                                forall|k: int| 0 <= k < n ==> (#[trigger] order@[k]).1 < n,
                                forall|k: int| 0 <= k < n ==> (*entries@[k].1)@.len() == bs && entries@[k].0 >= self.first_data_block && entries@[k].0 < self.blocks_count,
                            decreases n - ri,
                        {
                            let ridx = order[ri].1;
                            self.dirty_data.insert(entries[ridx].0, Arc::clone(&entries[ridx].1));
                            ri += 1;
                        }
                        return Err(e);
                    }
                }
            } else {
                proof {
                    assert((run as int) * (bs as int) <= 64 * 65536)
                        by (nonlinear_arith)
                        requires run <= 64, bs <= 65536;
                }
                let mut packed = vec![0u8; run * bs];
                let mut k: usize = 0;
                while k < run
                    invariant
                        0 <= k <= run <= max_run,
                        max_run == 64usize,
                        pos + run <= n,
                        n == entries@.len(),
                        n == order@.len(),
                        packed@.len() == run * bs,
                        bs == self.bs,
                        1024 <= bs && bs <= 65536,
                        forall|j: int| 0 <= j < n ==> (#[trigger] order@[j]).1 < n,
                        forall|j: int| 0 <= j < n ==> (*entries@[j].1)@.len() == bs,
                    decreases run - k,
                {
                    let idx = order[pos + k].1;
                    proof {
                        assert(
                            (k as int) * (bs as int) <= 64 * 65536
                            && (k as int) * (bs as int) + (bs as int) <= (run as int) * (bs as int)
                        )
                            by (nonlinear_arith)
                            requires 0 <= k < run, run <= 64, 1024 <= bs <= 65536;
                    }
                    copy_bytes_at(packed.as_mut_slice(), k * bs, entries[idx].1.as_slice());
                    k += 1;
                }
                match self.disk.write_at(b0 * (bs as u64), packed.as_slice()) {
                    Ok(()) => {}
                    Err(e) => {
                        let mut ri = pos;
                        while ri < n
                            invariant
                                pos <= ri <= n,
                                n == entries@.len(),
                                n == order@.len(),
                                bs == self.bs,
                                self.wf(),
                                self.spec_same_layout(old(self)),
                                forall|j: int| 0 <= j < n ==> (#[trigger] order@[j]).1 < n,
                                forall|j: int| 0 <= j < n ==> (*entries@[j].1)@.len() == bs && entries@[j].0 >= self.first_data_block && entries@[j].0 < self.blocks_count,
                            decreases n - ri,
                        {
                            let ridx = order[ri].1;
                            self.dirty_data.insert(entries[ridx].0, Arc::clone(&entries[ridx].1));
                            ri += 1;
                        }
                        return Err(e);
                    }
                }
            }
            pos += run;
        }
        // Populate read cache from flushed blocks (ownership moved without cloning).
        while entries.len() > 0
            invariant
                bs == self.bs,
                self.wf(),
                self.spec_same_layout(old(self)),
                forall|j: int| 0 <= j < entries@.len() ==> (*entries@[j].1)@.len() == bs,
            decreases entries@.len(),
        {
            if let Some((b, blk)) = entries.pop() {
                self.cache_put_arc(b, blk);
            }
        }
        Ok(())
    }

    pub(crate) fn read_block_ref(&mut self, b: u64) -> (res: Result<&[u8]>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res matches Ok(sl) ==> sl@.len() == final(self).bs,
            final(self).spec_same_layout(old(self)),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).journal == old(self).journal,
    {
        let in_active = match &self.active_txn {
            Some(txn) => txn.meta_blocks.contains_key(&b),
            None => false,
        };
        if in_active {
            match &self.active_txn {
                Some(txn) => match txn.meta_blocks.get(&b) {
                    Some(v) => Ok(v.as_slice()),
                    None => Err(Error::Io),
                },
                None => Err(Error::Io),
            }
        } else if self.dirty_data.contains_key(&b) {
            match self.dirty_data.get(&b) {
                Some(v) => Ok(v.as_slice()),
                None => Err(Error::Io),
            }
        } else {
            if !self.cache.contains_key(&b) {
                if b >= self.blocks_count {
                    return Err(Error::Corrupt("block number beyond the filesystem"));
                }
                let mut found_arc: Option<Arc<Vec<u8>>> = None;
                let mut found: Option<Vec<u8>> = None;
                if let Some(ref jw) = self.journal {
                    if let Some(v) = jw.pending.meta_blocks.get(&b) {
                        if v.len() == self.bs {
                            found_arc = Some(Arc::clone(v));
                        }
                    } else {
                        let mut ci = jw.committed.len();
                        while ci > 0
                            invariant
                                0 <= ci <= jw.committed@.len(),
                                Self::spec_journal_wf(jw),
                                found matches Some(fv) ==> fv@.len() == self.bs,
                            decreases ci,
                        {
                            ci -= 1;
                            if let Some(v) = jw.committed[ci].home_blocks.get(&b) {
                                if v.len() == self.bs {
                                    found = Some(slice_to_vec(v.as_slice()));
                                    break;
                                }
                            }
                        }
                    }
                }
                if let Some(a) = found_arc {
                    self.cache_put_arc(b, a);
                } else if let Some(v) = found {
                    self.cache_put(b, v);
                } else {
                    let mut v = match self.blk_pool.pop() {
                        Some(p) => p,
                        None => vec![0u8; self.bs],
                    };
                    proof {
                        assert((b as int) * (self.bs as int) <= (self.blocks_count as int) * (self.bs as int))
                            by (nonlinear_arith)
                            requires b < self.blocks_count, self.bs > 0;
                    }
                    match self.disk.read_at(b * (self.bs as u64), &mut v) {
                        Ok(()) => {}
                        Err(e) => {
                            if self.blk_pool.len() < 16 {
                                self.blk_pool.push(v);
                            }
                            return Err(e);
                        }
                    }
                    self.cache_put(b, v);
                }
            }
            self.cache.set_flag_pair(&b, true);
            match self.cache.get(&b) {
                Some((Some(v), _)) => Ok(v.as_slice()),
                _ => Err(Error::Io),
            }
        }
    }

    pub(crate) fn read_block(&mut self, b: u64) -> (res: Result<Vec<u8>>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            res matches Ok(v) ==> v@.len() == final(self).bs,
            final(self).spec_same_layout(old(self)),
            final(self).journal == old(self).journal,
    {
        if let Some(mut v) = self.blk_pool.pop() {
            let sl = match self.read_block_ref(b) {
                Ok(s) => s,
                Err(e) => {
                    if self.blk_pool.len() < 16 {
                        self.blk_pool.push(v);
                    }
                    return Err(e);
                }
            };
            copy_bytes_at(v.as_mut_slice(), 0, sl);
            return Ok(v);
        }
        let sl = match self.read_block_ref(b) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        Ok(slice_to_vec(sl))
    }

    pub(crate) fn write_block(&mut self, b: u64, data: &[u8]) -> (res: Result<()>)
        requires
            old(self).wf(),
            data@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if b >= self.blocks_count || b < self.first_data_block {
            return Err(Error::Corrupt("write outside the filesystem"));
        }
        if self.active_txn.is_some() {
            if self.dir_sort_cache.contains_key(&b) {
                let ghost pre_ds = self.dir_sort_cache@;
                self.dir_sort_cache.remove(&b);
                proof { Self::lemma_dir_sort_cache_remove_wf(pre_ds, self.dir_sort_cache@, b, self.bs); }
            }
            if let Some(ref mut txn) = self.active_txn {
                if let Some(existing) = txn.meta_blocks.get(&b) {
                    if slice_eq_bytes(existing.as_slice(), data) {
                        return Ok(());
                    }
                }
                txn.meta_blocks.insert(b, slice_to_vec(data));
                return Ok(());
            }
        }
        if let Some((Some(cached), _)) = self.cache.get(&b) {
            if slice_eq_bytes(cached.as_slice(), data) {
                return Ok(());
            }
        }
        proof {
            assert((b as int) * (self.bs as int) <= (self.blocks_count as int) * (self.bs as int))
                by (nonlinear_arith)
                requires b < self.blocks_count, self.bs > 0;
        }
        match self.disk.write_at(b * (self.bs as u64), data) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        self.cache_put(b, slice_to_vec(data));
        Ok(())
    }

    /// Move an owned `bs`-byte block buffer into the active transaction or cache without a second copy.
    pub(crate) fn write_block_owned(&mut self, b: u64, data: Vec<u8>) -> (res: Result<()>)
        requires
            old(self).wf(),
            data@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if b >= self.blocks_count || b < self.first_data_block {
            return Err(Error::Corrupt("write outside the filesystem"));
        }
        if self.active_txn.is_some() {
            if self.dir_sort_cache.contains_key(&b) {
                let ghost pre_ds = self.dir_sort_cache@;
                self.dir_sort_cache.remove(&b);
                proof { Self::lemma_dir_sort_cache_remove_wf(pre_ds, self.dir_sort_cache@, b, self.bs); }
            }
            if let Some(ref mut txn) = self.active_txn {
                txn.meta_blocks.insert(b, data);
                return Ok(());
            }
        }
        if let Some((Some(cached), _)) = self.cache.get(&b) {
            if slice_eq_bytes(cached.as_slice(), data.as_slice()) {
                return Ok(());
            }
        }
        proof {
            assert((b as int) * (self.bs as int) <= (self.blocks_count as int) * (self.bs as int))
                by (nonlinear_arith)
                requires b < self.blocks_count, self.bs > 0;
        }
        match self.disk.write_at(b * (self.bs as u64), data.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        self.cache_put(b, data);
        Ok(())
    }

    // ---- inodes -----------------------------------------------------------------------

    pub(crate) fn evict_clean_inodes(&mut self)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
            final(self).dirty_inodes == old(self).dirty_inodes,
    {
        if self.dirty_inodes.is_empty() {
            self.inode_cache.clear();
        #[cfg(not(verus_keep_ghost))]
        { self.read_fast_ino = 0u32; }
            return;
        }
        let d_inos = self.dirty_inodes.elems();
        let mut kept: crate::jbd2::VMap<u32, Inode> = crate::jbd2::VMap::new();
        let mut di: usize = 0;
        while di < d_inos.len()
            invariant
                0 <= di <= d_inos@.len(),
                self.wf(),
                self.spec_same_layout(old(self)),
                self.dirty_inodes == old(self).dirty_inodes,
                kept.wf(),
                forall|k: u32| kept@.contains_key(k) ==> (#[trigger] kept@[k]).raw@.len() == self.inode_size && kept@[k].valid(),
            decreases d_inos@.len() - di,
        {
            let k_ino = d_inos[di];
            if let Some(cached) = self.inode_cache.get(&k_ino) {
                kept.insert(k_ino, cached.clone_inode());
            }
            di += 1;
        }
        self.inode_cache = kept;
        #[cfg(not(verus_keep_ghost))]
        { self.read_fast_ino = 0u32; }
    }

    pub(crate) fn read_inode(&mut self, ino: u32) -> (res: Result<Inode>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
            res matches Ok(ind) ==> ind.valid() && ind.raw@.len() == final(self).inode_size,
    {
        if let Some(ind) = self.inode_cache.get(&ino) {
            return Ok(ind.clone_inode());
        }
        let (g, idx) = match inode_group_and_index(ino, self.inodes_count, self.ipg, self.groups) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let (blk_off, o) = inode_table_offset(idx, self.ipg, self.inode_size, self.bs);
        let b_base = gd_u64(&self.gdt, g, self.groups, self.desc_size, GD_INODE_TABLE_LO, GD_INODE_TABLE_HI);
        let b = match b_base.checked_add(blk_off) {
            Some(x) => x,
            None => return Err(Error::Corrupt("inode table offset overflow")),
        };
        let isz = self.inode_size;
        let blk_sl = match self.read_block_ref(b) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        let raw = slice_to_vec(&blk_sl[o..o + isz]);
        let ind = Inode { ino, raw };
        if self.csum && ind.links() != 0 && ind.compute_csum(self.csum_seed, self.inode_size) != ind.csum_stored(self.inode_size) {
            return Err(Error::Corrupt("inode checksum"));
        }
            if self.inode_cache.len() >= INODE_CACHE_MAX {
                self.evict_clean_inodes();
            }
            if self.inode_cache.len() < INODE_CACHE_MAX {
                self.inode_cache.insert(ino, ind.clone_inode());
                #[cfg(not(verus_keep_ghost))]
                {
                    if self.read_fast_ino == ino {
                        self.read_fast_ino = 0u32;
                    }
                }
            }
        Ok(ind)
    }

    pub(crate) fn write_inode(&mut self, ind: &mut Inode) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
    {
        if self.csum {
            let c = ind.compute_csum(self.csum_seed, self.inode_size);
            set16(&mut ind.raw, I_CHECKSUM_LO, c as u16);
            if ind.has_csum_hi(self.inode_size) {
                set16(&mut ind.raw, I_CHECKSUM_HI, (c >> 16) as u16);
            }
        }
        let (g, idx) = match inode_group_and_index(ind.ino, self.inodes_count, self.ipg, self.groups) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let (blk_off, o) = inode_table_offset(idx, self.ipg, self.inode_size, self.bs);
        let b_base = gd_u64(&self.gdt, g, self.groups, self.desc_size, GD_INODE_TABLE_LO, GD_INODE_TABLE_HI);
        let b = match b_base.checked_add(blk_off) {
            Some(x) => x,
            None => return Err(Error::Corrupt("inode table offset overflow")),
        };
        let updated_in_txn = match &mut self.active_txn {
            Some(txn) => txn.meta_blocks.copy_in_existing(&b, o, ind.raw.as_slice()),
            None => false,
        };
        if !updated_in_txn {
            let mut blk = match self.read_block(b) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            copy_bytes_at(blk.as_mut_slice(), o, ind.raw.as_slice());
            match self.write_block_owned(b, blk) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        self.dirty_inodes.remove(&ind.ino);
        if self.last_dirty_ino == ind.ino {
            self.last_dirty_ino = 0;
        }
        if self.inode_cache.len() < INODE_CACHE_MAX || self.inode_cache.contains_key(&ind.ino) {
            self.inode_cache.insert(ind.ino, ind.clone_inode());
            #[cfg(not(verus_keep_ghost))]
            {
                if self.read_fast_ino == ind.ino {
                    self.read_fast_ino = 0u32;
                }
            }
        }
        Ok(())
    }

    /// Defer inode table writeback + CRC32C into `inode_cache` + `dirty_inodes` when
    /// running with deferred journal commits (`mark_inode_dirty()` semantics), falling
    /// back to immediate `write_inode` when unjournaled, synchronous, or cache full.
    pub(crate) fn write_inode_deferred(&mut self, ind: &mut Inode) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
    {
        if self.opts.defer_commit && self.journal.is_some() {
            if self.inode_cache.len() >= INODE_CACHE_MAX && !self.inode_cache.contains_key(&ind.ino) {
                self.evict_clean_inodes();
            }
            if self.inode_cache.len() < INODE_CACHE_MAX || self.inode_cache.contains_key(&ind.ino) {
                self.inode_cache.insert(ind.ino, ind.clone_inode());
                #[cfg(not(verus_keep_ghost))]
                {
                    if self.read_fast_ino == ind.ino {
                        self.read_fast_ino = 0u32;
                    }
                }
                self.mark_dirty_inode(ind.ino);
                return Ok(());
            }
        }
        self.write_inode(ind)
    }

    pub(crate) fn inode_to_stat(&self, ino: u32, i: &Inode) -> (res: Stat)
        requires
            self.wf(),
            i.valid(),
            i.raw@.len() >= self.inode_size,
    {
        let bs = self.bs;
        let blks512 = if self.huge_file && (i.flags() & IFLAG_HUGE_FILE) != 0 {
            let b512 = i.blocks512();
            let spb = (bs as u64) / 512u64;
            proof {
                assert((b512 as int) * (spb as int) <= u64::MAX as int) by (nonlinear_arith)
                    requires b512 <= 0xffff_ffff_ffffu64, spb <= 128u64;
            }
            b512 * spb
        } else {
            i.blocks512()
        };
        let r = i.raw.as_slice();
        Stat {
            ino,
            mode: i.mode(),
            uid: (le16(r, I_UID) as u32) | ((le16(r, I_UID_HI) as u32) << 16u32),
            gid: (le16(r, I_GID) as u32) | ((le16(r, I_GID_HI) as u32) << 16u32),
            rdev: i.decode_rdev(),
            size: i.size(),
            links: i.links(),
            blocks512: blks512,
            atime: le32(r, I_ATIME),
            mtime: le32(r, I_MTIME),
            ctime: le32(r, I_CTIME),
        }
    }

    pub(crate) fn inode_to_stat_ext(&self, ino: u32, i: &Inode) -> (res: StatExt)
        requires
            self.wf(),
            i.valid(),
            i.raw@.len() >= self.inode_size,
    {
        let bs = self.bs;
        let isz = self.inode_size;
        let blks512 = if self.huge_file && (i.flags() & IFLAG_HUGE_FILE) != 0 {
            let b512 = i.blocks512();
            let spb = (bs as u64) / 512u64;
            proof {
                assert((b512 as int) * (spb as int) <= u64::MAX as int) by (nonlinear_arith)
                    requires b512 <= 0xffff_ffff_ffffu64, spb <= 128u64;
            }
            b512 * spb
        } else {
            i.blocks512()
        };
        let (atime_sec, atime_nsec) = i.get_xtime_ns(isz, I_ATIME, I_ATIME_EXTRA);
        let (mtime_sec, mtime_nsec) = i.get_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA);
        let (ctime_sec, ctime_nsec) = i.get_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA);
        let (btime_sec, btime_nsec) = i.btime_ns(isz);
        let fs64 = (le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0u32;
        let ex = i.extra_isize(isz);
        let r = i.raw.as_slice();
        let ib_zero = match crate::xattr::xattr_ibody_range(isz, ex) {
            Some(h) => le32(r, h) == 0u32,
            None => true,
        };
        let has_xattrs = !(ib_zero && i.file_acl(fs64) == 0u64);
        StatExt {
            ino,
            mode: i.mode(),
            uid: (le16(r, I_UID) as u32) | ((le16(r, I_UID_HI) as u32) << 16u32),
            gid: (le16(r, I_GID) as u32) | ((le16(r, I_GID_HI) as u32) << 16u32),
            rdev: i.decode_rdev(),
            size: i.size(),
            links: i.links(),
            blocks512: blks512,
            atime_sec,
            atime_nsec,
            mtime_sec,
            mtime_nsec,
            ctime_sec,
            ctime_nsec,
            btime_sec,
            btime_nsec,
            flags: i.flags(),
            generation: i.generation(),
            has_xattrs,
        }
    }

    pub fn set_cache_max_blocks(&mut self, max: usize)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let lo = if max > CACHE_BLOCKS_MIN { max } else { CACHE_BLOCKS_MIN };
        self.cache_max_blocks = if lo < 262_144usize { lo } else { 262_144usize };
    }

    /// Evict up to `target_blocks` clean entries from `self.cache` in FIFO/second-chance order.
    pub fn shrink_cache(&mut self, target_blocks: usize) -> (evicted: usize)
        requires old(self).wf(),
        ensures
            final(self).wf(),
    {
        let pool_n = self.blk_pool.len();
        if pool_n > 0 {
            self.blk_pool.clear();
        }
        let mut steps = self.cache_order.len();
        let mut evicted: usize = pool_n;
        while evicted < target_blocks && steps > 0
            invariant
                self.wf(),
                self.spec_same_layout(old(self)),
            decreases steps,
        {
            steps -= 1;
            let Some(k) = self.cache_order.pop_front() else {
                break;
            };
            if self.dirty_data.contains_key(&k) {
                self.cache_order.push_back(k);
            } else {
                let ghost pre_cache = self.cache@;
                let removed = self.cache.remove(&k);
                proof {
                    assert(forall|b0: u64| self.cache@.contains_key(b0) ==> match (#[trigger] self.cache@[b0]).0 {
                        Some(a) => (*a)@.len() == self.bs,
                        None => false,
                    }) by {
                        assert forall|b0: u64| self.cache@.contains_key(b0) implies match (#[trigger] self.cache@[b0]).0 {
                            Some(a) => (*a)@.len() == self.bs,
                            None => false,
                        } by {
                            assert(pre_cache.contains_key(b0));
                            assert(pre_cache[b0] == self.cache@[b0]);
                        };
                    };
                }
                if removed {
                    evicted = evicted.saturating_add(1);
                }
            }
        }
        evicted
    }

    pub(crate) fn stat_inner(&mut self, ino: u32) -> (res: Result<Stat>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if let Some(ind_ref) = self.inode_cache.get(&ino) {
            return Ok(self.inode_to_stat(ino, ind_ref));
        }
        let i = match self.read_inode(ino) {
            Ok(ind) => ind,
            Err(e) => return Err(e),
        };
        Ok(self.inode_to_stat(ino, &i))
    }

    pub fn stat(&mut self, ino: u32) -> (res: Result<Stat>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.stat_inner(ino);
        self.check_err(r)
    }

    pub(crate) fn stat_ext_inner(&mut self, ino: u32) -> (res: Result<StatExt>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if let Some(ind_ref) = self.inode_cache.get(&ino) {
            return Ok(self.inode_to_stat_ext(ino, ind_ref));
        }
        let i = match self.read_inode(ino) {
            Ok(ind) => ind,
            Err(e) => return Err(e),
        };
        Ok(self.inode_to_stat_ext(ino, &i))
    }

    pub fn max_bytes(&self) -> (max: u64)
        requires
            self.wf(),
    {
        ext4_max_bytes(self.bs)
    }

    pub fn stat_ext(&mut self, ino: u32) -> (res: Result<StatExt>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.stat_ext_inner(ino);
        self.check_err(r)
    }

    pub fn get_iflags(&mut self, ino: u32) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = match self.read_inode(ino) {
            Ok(i) => Ok(i.flags()),
            Err(e) => Err(e),
        };
        self.check_err(r)
    }

    pub(crate) fn set_iflags_inner(&mut self, ino: u32, flags: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let internal = ind.flags() & (IFLAG_EXTENTS | IFLAG_INDEX | IFLAG_HUGE_FILE);
        let user_flags = flags & !(IFLAG_EXTENTS | IFLAG_INDEX | IFLAG_HUGE_FILE);
        ind.set_iflags(internal | user_flags);
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(&mut ind)
    }

    pub fn set_iflags(&mut self, ino: u32, flags: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.set_iflags_inner(ino, flags);
        self.txn_finish(started, r)
    }

}

} // verus!
