// SPDX-License-Identifier: Apache-2.0 OR MIT
//! JBD2 transaction completion, deferred staging, and snapshot rollback.

use alloc::sync::Arc;
use alloc::vec::Vec;
use crate::jbd2;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    fn txn_rollback_snapshot(
        &mut self,
        sb_snap: Vec<u8>,
        gdt_snap: Vec<u8>,
        sb_dirty_snap: bool,
        gd_dirty_snap: bool,
        next_gen_snap: u32,
        meta_keys: Vec<u64>,
    )
        requires
            old(self).wf(),
            sb_snap@.len() == 1024,
            gdt_snap@.len() == old(self).gdt@.len(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        self.sb = sb_snap;
        self.gdt = gdt_snap;
        self.sb_dirty = sb_dirty_snap;
        self.gd_dirty = gd_dirty_snap;
        self.next_gen = next_gen_snap;
        let mut mi: usize = 0;
        while mi < meta_keys.len()
            invariant
                0 <= mi <= meta_keys@.len(),
                self.wf(),
                self.spec_same_geom(old(self)),
            decreases meta_keys@.len() - mi,
        {
            self.cache_remove(meta_keys[mi]);
            mi += 1;
        }
        if !self.dirty_inodes.is_empty() && self.journal.is_some() {
            let mut p = jbd2::PendingTxn::empty();
            if let Some(ref mut jw) = self.journal {
                core::mem::swap(&mut jw.pending, &mut p);
            }
            let _ = self.flush_dirty_inodes_to_txn(&mut p);
            if let Some(ref mut jw) = self.journal {
                jw.pending = p;
            }
        }
        self.dirty_inodes = jbd2::VSet::new();
        self.inode_cache.clear();
    }

    fn txn_stage_deferred_metas(&mut self, metas: &mut Vec<(u64, Vec<u8>)>, now_sec: i64)
        requires
            old(self).wf(),
            old(self).journal.is_some(),
            forall|k: int| 0 <= k < old(metas)@.len() ==> (#[trigger] old(metas)@[k]).1@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal.is_some(),
    {
        let _bs = self.bs;
        let mut mi: usize = 0;
        while mi < metas.len()
            invariant
                0 <= mi <= metas@.len(),
                _bs == self.bs,
                forall|k: int| mi <= k < metas@.len() ==> (#[trigger] metas@[k]).1@.len() == _bs,
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal.is_some(),
            decreases metas@.len() - mi,
        {
            let b = metas[mi].0;
            let mut data: Vec<u8> = Vec::new();
            core::mem::swap(&mut data, &mut metas[mi].1);
            let arc = Arc::new(data);
            if let Some(ref mut jw) = self.journal {
                let p = &mut jw.pending;
                if p.meta_blocks.is_empty()
                    && p.revokes.is_empty()
                    && p.freed_blocks.is_empty()
                    && p.alloced_blocks.is_empty()
                    && !p.ordered_data_dirty
                {
                    p.started_sec = now_sec;
                }
                p.revokes.remove(&b);
                p.meta_blocks.insert(b, Arc::clone(&arc));
            }
            self.cache_put_arc(b, arc);
            mi += 1;
        }
    }

    fn txn_stage_deferred_sets(
        &mut self,
        alloced_blocks: jbd2::VSet<u64>,
        freed_blocks: jbd2::VSet<u64>,
        revokes: jbd2::VSet<u64>,
        discard_ranges: Vec<(u64, u64)>,
        ordered_data_dirty: bool,
        now_sec: i64,
    ) -> (need_post_commit: bool)
        requires
            old(self).wf(),
            old(self).journal.is_some(),
            alloced_blocks.wf(),
            freed_blocks.wf(),
            revokes.wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        let bs = self.bs;
        if !alloced_blocks.is_empty() {
            let a_elems = alloced_blocks.elems();
            let mut ai: usize = 0;
            while ai < a_elems.len()
                invariant
                    0 <= ai <= a_elems@.len(),
                    bs == self.bs,
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.journal.is_some(),
                decreases a_elems@.len() - ai,
            {
                let b = a_elems[ai];
                if let Some(ref mut jw) = self.journal {
                    let p = &mut jw.pending;
                    if p.meta_blocks.is_empty()
                        && p.revokes.is_empty()
                        && p.freed_blocks.is_empty()
                        && p.alloced_blocks.is_empty()
                        && !p.ordered_data_dirty
                    {
                        p.started_sec = now_sec;
                    }
                    p.alloced_blocks.insert(b);
                }
                ai += 1;
            }
        }
        if !freed_blocks.is_empty() {
            let f_elems = freed_blocks.elems();
            let mut fi: usize = 0;
            while fi < f_elems.len()
                invariant
                    0 <= fi <= f_elems@.len(),
                    bs == self.bs,
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.journal.is_some(),
                    revokes.wf(),
                decreases f_elems@.len() - fi,
            {
                let b = f_elems[fi];
                let revoke_b = revokes.contains(&b);
                if let Some(ref mut jw) = self.journal {
                    let p = &mut jw.pending;
                    if p.meta_blocks.is_empty()
                        && p.revokes.is_empty()
                        && p.freed_blocks.is_empty()
                        && p.alloced_blocks.is_empty()
                        && !p.ordered_data_dirty
                    {
                        p.started_sec = now_sec;
                    }
                    p.meta_blocks.remove(&b);
                    if !p.alloced_blocks.remove(&b) {
                        p.freed_blocks.insert(b);
                        if revoke_b {
                            p.revokes.insert(b);
                        }
                    }
                }
                self.dirty_dir_csum.remove(&b);
                self.cache_remove(b);
                fi += 1;
            }
        }
        if let Some(ref mut jw) = self.journal {
            vec_append_pair_u64(&mut jw.pending.discard_ranges, &discard_ranges);
            if ordered_data_dirty {
                if jw.pending.meta_blocks.is_empty()
                    && jw.pending.revokes.is_empty()
                    && jw.pending.freed_blocks.is_empty()
                    && jw.pending.alloced_blocks.is_empty()
                    && !jw.pending.ordered_data_dirty
                {
                    jw.pending.started_sec = now_sec;
                }
                jw.pending.ordered_data_dirty = true;
            }
            let cap = jbd2::journal_ring_cap(jw.first, jw.maxlen) as usize;
            let cap4 = cap / 4;
            let c_min = if cap4 < 128 { cap4 } else { 128 };
            let limit = if c_min > 8 { c_min } else { 8 };
            let gdt_blks = if self.gd_dirty { (self.gdt.len() + bs - 1) / bs } else { 0 };
            let est_meta = jw.pending.meta_blocks.len().saturating_add(gdt_blks).saturating_add(if self.sb_dirty { 1 } else { 0 });
            let need = jbd2::journal_txn_blocks(est_meta, jw.pending.revokes.len(), bs, jw.incompat);
            let timed_out = self.opts.commit_secs > 0
                && now_sec >= jw.pending.started_sec
                && ((now_sec as i128) - (jw.pending.started_sec as i128)) >= (self.opts.commit_secs as i128);
            let freed_cap = jw.pending.freed_blocks.len() >= 512;
            need >= limit || timed_out || freed_cap
        } else {
            false
        }
    }

    pub(crate) fn txn_finish<T>(&mut self, started: bool, res: Result<T>) -> (out: Result<T>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            out matches Ok(ov) ==> (res matches Ok(rv) && ov == rv),
    {
        match res {
            Ok(v) => {
                if started {
                    if let Some(txn) = self.active_txn.take() {
                        if !self.opts.defer_commit {
                            let meta_keys = txn.meta_blocks.keys();
                            let jbd2::ActiveTxn {
                                mut meta_blocks,
                                revokes,
                                alloced_blocks,
                                freed_blocks,
                                discard_ranges,
                                ordered_data_dirty,
                                sb_snap,
                                gdt_snap,
                                sb_dirty_snap,
                                gd_dirty_snap,
                                next_gen_snap,
                            } = txn;
                            let mut arc_metas: jbd2::VMap<u64, Arc<Vec<u8>>> = jbd2::VMap::new();
                            let mut raw_metas = meta_blocks.take_entries();
                            let mut rmi: usize = 0;
                            while rmi < raw_metas.len()
                                invariant
                                    0 <= rmi <= raw_metas@.len(),
                                    arc_metas.wf(),
                                    forall|k: int| rmi <= k < raw_metas@.len() ==> (#[trigger] raw_metas@[k]).1@.len() == self.bs,
                                    Self::spec_arc_map_bs_ok(arc_metas@, self.bs),
                                decreases raw_metas@.len() - rmi,
                            {
                                let b = raw_metas[rmi].0;
                                let mut d: Vec<u8> = Vec::new();
                                core::mem::swap(&mut d, &mut raw_metas[rmi].1);
                                arc_metas.insert(b, Arc::new(d));
                                rmi += 1;
                            }
                            if let Some(ref mut jw) = self.journal {
                                jw.pending = jbd2::PendingTxn {
                                    meta_blocks: arc_metas,
                                    revokes,
                                    alloced_blocks,
                                    freed_blocks,
                                    discard_ranges,
                                    ordered_data_dirty,
                                    started_sec: 0,
                                };
                            }
                            if let Err(e) = self.commit_txn() {
                                if let Some(ref mut jw) = self.journal {
                                    jw.pending = jbd2::PendingTxn::empty();
                                }
                                self.txn_rollback_snapshot(
                                    sb_snap,
                                    gdt_snap,
                                    sb_dirty_snap,
                                    gd_dirty_snap,
                                    next_gen_snap,
                                    meta_keys,
                                );
                                return self.check_err(Err(e));
                            }
                        } else if self.journal.is_some() {
                            let now_sec = self.now_ns().0;
                            let jbd2::ActiveTxn {
                                mut meta_blocks,
                                revokes,
                                alloced_blocks,
                                freed_blocks,
                                discard_ranges,
                                ordered_data_dirty,
                                sb_snap,
                                gdt_snap,
                                ..
                            } = txn;
                            self.sb_snap_pool = sb_snap;
                            self.gdt_snap_pool = gdt_snap;
                            let mut metas = meta_blocks.take_entries();
                            self.txn_stage_deferred_metas(&mut metas, now_sec);
                            let need_post_commit = self.txn_stage_deferred_sets(
                                alloced_blocks,
                                freed_blocks,
                                revokes,
                                discard_ranges,
                                ordered_data_dirty,
                                now_sec,
                            );
                            if need_post_commit {
                                if let Err(e) = self.commit_txn() {
                                    return self.check_err(Err(e));
                                }
                            }
                        }
                    }
                }
                Ok(v)
            }
            Err(e) => {
                if started {
                    if let Some(txn) = self.active_txn.take() {
                        let mkeys = txn.meta_blocks.keys();
                        self.txn_rollback_snapshot(
                            txn.sb_snap,
                            txn.gdt_snap,
                            txn.sb_dirty_snap,
                            txn.gd_dirty_snap,
                            txn.next_gen_snap,
                            mkeys,
                        );
                    }
                }
                self.check_err(Err(e))
            }
        }
    }
}

} // verus!
