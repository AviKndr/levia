// SPDX-License-Identifier: Apache-2.0
//! Filesystem error handling and JBD2 transaction begin/commit/finish lifecycle.

use alloc::vec::Vec;
use crate::jbd2;
use crate::raw::*;
use crate::superblock::sb_update_csum;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- error handling & journaling --------------------------------------------

    pub(crate) fn on_fs_error(&mut self)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        if self.read_only {
            return;
        }
        if let Some(txn) = self.active_txn.take() {
            self.sb = txn.sb_snap;
            self.gdt = txn.gdt_snap;
            self.sb_dirty = txn.sb_dirty_snap;
            self.sb_other_dirty = true;
            self.gd_dirty = txn.gd_dirty_snap;
            self.next_gen = txn.next_gen_snap;
            let keys = txn.meta_blocks.keys();
            let mut i: usize = 0;
            while i < keys.len()
                invariant
                    0 <= i <= keys@.len(),
                    self.wf(),
                    self.spec_same_geom(old(self)),
                decreases keys@.len() - i,
            {
                self.cache_remove(keys[i]);
                i += 1;
            }
            self.dirty_inodes = jbd2::VSet::new();
            self.last_dirty_ino = 0;
            self.inode_cache.clear();
            #[cfg(not(verus_keep_ghost))]
            { self.read_fast_ino = 0u32; }
        }
        let st = le16(&self.sb, SB_STATE) | EXT4_ERROR_FS;
        set16(&mut self.sb, SB_STATE, st);
        sb_update_csum(&mut self.sb, self.csum);
        let _ = self.disk.write_at(1024, &self.sb);
        let _ = self.disk.flush();
        self.sb_dirty = false;
        self.sb_other_dirty = false;
        self.bm_committed = None;
        self.trunc_reuse = None;
        self.blk_rover = 0u64;
        match self.errors_behavior {
            ErrorsBehavior::Continue => {}
            ErrorsBehavior::RemountRo => {
                self.read_only = true;
            }
            ErrorsBehavior::Panic => {
                self.read_only = true;
                if let Some(ref e) = self.env {
                    e.on_fs_panic();
                }
            }
        }
    }

    pub(crate) fn check_err<T>(&mut self, r: Result<T>) -> (res: Result<T>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            res == r,
    {
        let is_corrupt = match &r {
            Err(Error::Corrupt(_)) => true,
            _ => false,
        };
        if is_corrupt && !self.read_only {
            self.on_fs_error();
        }
        r
    }


    /// Live journal commit theorem: commits pending journal metadata/revokes, proving monotonic
    /// sequence advancement (`next_seq` advances by `wrapping_add(1)`), valid descriptor/commit framing,
    /// and bounded ring usage. Returns `Ok(true)` when a transaction was committed to the journal.
    pub(crate) fn journal_commit(&mut self) -> (res: Result<bool>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            res matches Ok(true) ==> (
                old(self).journal.is_some()
                && final(self).journal.is_some()
                && final(self).journal.unwrap().next_seq == old(self).journal.unwrap().next_seq.wrapping_add(1u32)
                && final(self).journal.unwrap().committed@.len() > 0
                && final(self).journal.unwrap().committed@.last().seq == old(self).journal.unwrap().next_seq
                && final(self).journal.unwrap().used_blks <= (final(self).journal.unwrap().maxlen - final(self).journal.unwrap().first)
            ),
            res matches Ok(false) ==> match (old(self).journal, final(self).journal) {
                (Some(oj), Some(nj)) => nj.next_seq == oj.next_seq,
                (None, None) => true,
                _ => false,
            },
    {
        if self.journal.is_none() {
            return Ok(false);
        }
        self.trunc_reuse = None;
        match self.flush_dirty_data() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let ghost orig_seq = self.journal.unwrap().next_seq;
        let mut txn = jbd2::PendingTxn::empty();
        if let Some(ref mut jw) = self.journal {
            core::mem::swap(&mut jw.pending, &mut txn);
        }
        let bs = self.bs;
        if let Err(e) = self.journal_commit_stage_meta(&mut txn) {
            if let Some(ref mut jw) = self.journal {
                jw.pending = txn;
            }
            return Err(e);
        }
        if txn.meta_blocks.is_empty() && txn.revokes.is_empty() {
            if txn.ordered_data_dirty && self.opts.barrier {
                match self.disk.flush() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            return Ok(false);
        }
        let meta = txn.meta_blocks.clone_arc_vec_entries();
        let revokes = txn.revokes.elems();
        let (jincompat, cap) = match &self.journal {
            Some(jw) => (jw.incompat, jbd2::journal_ring_cap(jw.first, jw.maxlen) as usize),
            None => {
                proof { assert(false); }
                return Err(Error::Corrupt("missing journal"));
            }
        };
        let need = jbd2::journal_txn_blocks(meta.len(), revokes.len(), bs, jincompat);
        if need > cap {
            if let Some(ref mut jw) = self.journal {
                jw.pending = txn;
            }
            return Err(Error::NoSpace);
        }
        let (free, target_ckpts) = match &self.journal {
            Some(jw) => {
                let f = jbd2::journal_ring_free(jw.first, jw.maxlen, jw.used_blks) as usize;
                if f >= need {
                    (f, 0usize)
                } else {
                    let half = cap / 2;
                    let tmp = if need > half { need } else { half };
                    let want_free = if tmp < cap { tmp } else { cap };
                    let mut gained = 0usize;
                    let mut n = 0usize;
                    let mut ci: usize = 0;
                    while ci < jw.committed.len()
                        invariant
                            0 <= ci <= jw.committed@.len(),
                        decreases jw.committed@.len() - ci,
                    {
                        n = n.saturating_add(1);
                        gained = gained.saturating_add(jw.committed[ci].n_jblks as usize);
                        if f.saturating_add(gained) >= want_free {
                            break;
                        }
                        ci += 1;
                    }
                    (f, if n >= 1 { n } else { 1 })
                }
            }
            None => {
                proof { assert(false); }
                return Err(Error::Corrupt("missing journal"));
            }
        };
        if free < need {
            if let Err(e) = self.journal_checkpoint(target_ckpts) {
                if let Some(ref mut jw) = self.journal {
                    jw.pending = txn;
                }
                return Err(e);
            }
            let free_after = match &self.journal {
                Some(jw) => jbd2::journal_ring_free(jw.first, jw.maxlen, jw.used_blks) as usize,
                None => {
                    proof { assert(false); }
                    return Err(Error::Corrupt("missing journal"));
                }
            };
            if free_after < need {
                if let Some(ref mut jw) = self.journal {
                    jw.pending = txn;
                }
                return Err(Error::NoSpace);
            }
        }
        let mut jw = match self.journal.take() {
            Some(j) => j,
            None => {
                proof { assert(false); }
                return Err(Error::Corrupt("missing journal"));
            }
        };
        let free_avail = jbd2::journal_ring_free(jw.first, jw.maxlen, jw.used_blks);
        let seq = jw.next_seq;
        let start_jblk = jw.head;
        let was_empty = jw.committed.len() == 0usize;
        let ordered_dirty = txn.ordered_data_dirty;
        let write_res = self.journal_write_txn_blocks(
            &mut jw,
            meta,
            &revokes,
            ordered_dirty,
            seq,
            start_jblk,
            was_empty,
            free_avail,
        );
        match write_res {
            Ok((home_blocks, pos, written_jblks)) => {
                let res = self.journal_commit_finish(jw, txn, home_blocks, pos, written_jblks, seq, start_jblk);
                if matches!(res, Ok(true)) {
                    self.clear_datasync_meta_dirty();
                    self.blk_rover = 0u64;
                }
                res
            }
            Err(e) => {
                if was_empty {
                    jbd2::encode_journal_sb(&mut jw.jsb, jw.tail_seq, 0, jw.head, jw.incompat, jw.blocktype);
                    if let Some(o) = jw.map[0].checked_mul(bs as u64) {
                        let _ = self.disk.write_at(o, &jw.jsb);
                    }
                }
                jw.pending = txn;
                self.journal = Some(jw);
                Err(e)
            }
        }
    }

    pub(crate) fn journal_commit_finish(
        &mut self,
        mut jw: jbd2::JournalWriter,
        txn: jbd2::PendingTxn,
        home_blocks: jbd2::VMap<u64, Vec<u8>>,
        pos: u32,
        written_jblks: u32,
        seq: u32,
        start_jblk: u32,
    ) -> (res: Result<bool>)
        requires
            old(self).wf(),
            old(self).journal.is_none(),
            Self::spec_journal_wf(&jw),
            Self::spec_arc_map_bs_ok(jw.pending.meta_blocks@, old(self).bs),
            txn.revokes.wf(),
            home_blocks.wf(),
            Self::spec_map_bs_ok(home_blocks@, old(self).bs),
            pos < jw.maxlen,
            start_jblk < jw.maxlen,
            written_jblks <= (jw.maxlen - jw.first) - jw.used_blks,
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            res matches Ok(true) && (
                final(self).journal.is_some()
                && final(self).journal.unwrap().next_seq == seq.wrapping_add(1u32)
                && final(self).journal.unwrap().committed@.len() > 0
                && final(self).journal.unwrap().committed@.last().seq == seq
                && final(self).journal.unwrap().used_blks <= (final(self).journal.unwrap().maxlen - final(self).journal.unwrap().first)
            ),
    {
        let _bs = self.bs;
        jw.head = pos;
        jw.next_seq = seq.wrapping_add(1);
        jw.used_blks = jw.used_blks + written_jblks;
        if jw.committed.len() == 0usize {
            jw.tail = start_jblk;
            jw.tail_seq = seq;
        }
        let hkeys = home_blocks.keys();
        let rkeys = txn.revokes.elems();
        let mut oi: usize = 0;
        while oi < jw.committed.len()
            invariant
                0 <= oi <= jw.committed@.len(),
                Self::spec_journal_wf(&jw),
                Self::spec_arc_map_bs_ok(jw.pending.meta_blocks@, _bs),
                txn.revokes.wf(),
                home_blocks.wf(),
            decreases jw.committed@.len() - oi,
        {
            if !jw.committed[oi].home_blocks.is_empty() {
                vmap_retain_not_in(&mut jw.committed[oi].home_blocks, hkeys.as_slice(), rkeys.as_slice());
            }
            oi += 1;
        }
        let mut hi: usize = 0;
        while hi < hkeys.len()
            invariant
                0 <= hi <= hkeys@.len(),
                _bs == self.bs,
                home_blocks.wf(),
                Self::spec_map_bs_ok(home_blocks@, _bs),
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal.is_none(),
            decreases hkeys@.len() - hi,
        {
            let b = hkeys[hi];
            if let Some(data) = home_blocks.get(&b) {
                self.cache_put(b, slice_to_vec(data.as_slice()));
            }
            hi += 1;
        }
        let mut ri: usize = 0;
        while ri < rkeys.len()
            invariant
                0 <= ri <= rkeys@.len(),
                _bs == self.bs,
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal.is_none(),
            decreases rkeys@.len() - ri,
        {
            self.cache_remove(rkeys[ri]);
            ri += 1;
        }
        jw.committed.push_back(jbd2::CommittedTxn {
            seq,
            start_jblk,
            n_jblks: written_jblks,
            home_blocks,
            discard_ranges: txn.discard_ranges,
        });
        self.journal = Some(jw);
        Ok(true)
    }

    #[verifier::spinoff_prover]
    pub(crate) fn discard_prealloc(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        if let Some((_, p, r)) = self.prealloc.take() {
            if self.active_txn.is_none() && self.journal.is_some() {
                let mut sb_snap: Vec<u8> = Vec::new();
                core::mem::swap(&mut sb_snap, &mut self.sb_snap_pool);
                if sb_snap.len() == self.sb.len() {
                    copy_bytes(sb_snap.as_mut_slice(), self.sb.as_slice());
                } else {
                    sb_snap = slice_to_vec(self.sb.as_slice());
                }
                let mut gdt_snap: Vec<u8> = Vec::new();
                core::mem::swap(&mut gdt_snap, &mut self.gdt_snap_pool);
                if gdt_snap.len() == self.gdt.len() {
                    copy_bytes(gdt_snap.as_mut_slice(), self.gdt.as_slice());
                } else {
                    gdt_snap = slice_to_vec(self.gdt.as_slice());
                }
                self.active_txn = Some(jbd2::ActiveTxn {
                    meta_blocks: jbd2::VMap::new(),
                    revokes: jbd2::VSet::new(),
                    alloced_blocks: jbd2::VBlockSet::new(),
                    freed_blocks: jbd2::VSet::new(),
                    discard_ranges: Vec::new(),
                    ordered_data_dirty: false,
                    sb_snap,
                    gdt_snap,
                    sb_dirty_snap: self.sb_dirty,
                    gd_dirty_snap: self.gd_dirty,
                    next_gen_snap: self.next_gen,
                });
                let fr = self.free_blocks_run(p, r, false);
                if let Some(txn) = self.active_txn.take() {
                    match fr {
                        Ok(()) => {
                            let now_sec = self.now_ns().0;
                            let jbd2::ActiveTxn {
                                mut meta_blocks,
                                revokes,
                                alloced_blocks,
                                freed_blocks,
                                discard_ranges,
                                ordered_data_dirty,
                                sb_snap: ss,
                                gdt_snap: gs,
                                ..
                            } = txn;
                            self.sb_snap_pool = ss;
                            self.gdt_snap_pool = gs;
                            let mut metas = meta_blocks.take_entries();
                            self.txn_stage_deferred_metas(&mut metas, now_sec);
                            let _ = self.txn_stage_deferred_sets(
                                alloced_blocks,
                                freed_blocks,
                                revokes,
                                discard_ranges,
                                ordered_data_dirty,
                                now_sec,
                            );
                        }
                        Err(e) => {
                            let mkeys = txn.meta_blocks.keys();
                            self.txn_rollback_snapshot(
                                txn.sb_snap,
                                txn.gdt_snap,
                                txn.sb_dirty_snap,
                                txn.gd_dirty_snap,
                                txn.next_gen_snap,
                                mkeys,
                            );
                            return Err(e);
                        }
                    }
                }
                return Ok(());
            }
            return self.free_blocks_run(p, r, false);
        }
        Ok(())
    }

    pub(crate) fn commit_txn(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        if self.prealloc.is_some() {
            if let Err(e) = self.discard_prealloc() {
                return Err(e);
            }
        }
        match self.journal_commit() {
            Ok(_) => Ok(()),
            Err(e) => Err(e),
        }
    }

    pub(crate) fn txn_begin(&mut self) -> (res: Result<bool>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            res matches Ok(true) ==> final(self).active_txn.is_some(),
    {
        match self.check_writable_mut() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.active_txn.is_none() && self.prealloc.is_some() {
            if let Err(e) = self.discard_prealloc() {
                return Err(e);
            }
        }
        if self.opts.defer_commit && self.active_txn.is_none() {
            let need_pre_commit = if let Some(ref jw) = self.journal {
                let p = &jw.pending;
                let has_pending = !p.meta_blocks.is_empty()
                    || !p.revokes.is_empty()
                    || !p.freed_blocks.is_empty()
                    || p.ordered_data_dirty
                    || self.gd_dirty
                    || self.sb_dirty
                    || !self.dirty_inodes.is_empty();
                if has_pending {
                    let cap = jbd2::journal_ring_cap(jw.first, jw.maxlen) as usize;
                    let cap4 = cap / 4;
                    let c_min = if cap4 < 512 { cap4 } else { 512 };
                    let limit = if c_min > 8 { c_min } else { 8 };
                    let gdt_blks = if self.gd_dirty { (self.gdt.len() + self.bs - 1) / self.bs } else { 0 };
                    let est_meta = p.meta_blocks.len().saturating_add(gdt_blks).saturating_add(if self.sb_dirty { 1 } else { 0 });
                    let need = jbd2::journal_txn_blocks(est_meta, p.revokes.len(), self.bs, jw.incompat);
                    let low_free = !p.freed_blocks.is_empty()
                        && self.statfs().1 <= (p.freed_blocks.len() as u64).saturating_add(512);
                    need >= limit || low_free
                } else {
                    false
                }
            } else {
                false
            };
            if need_pre_commit {
                if let Err(e) = self.commit_txn() {
                    return self.check_err(Err(e));
                }
            }
        }
        let started = if self.journal.is_some() && self.active_txn.is_none() {
            let mut sb_snap: Vec<u8> = Vec::new();
            core::mem::swap(&mut sb_snap, &mut self.sb_snap_pool);
            if sb_snap.len() == self.sb.len() {
                copy_bytes(sb_snap.as_mut_slice(), self.sb.as_slice());
            } else {
                sb_snap = slice_to_vec(self.sb.as_slice());
            }
            let mut gdt_snap: Vec<u8> = Vec::new();
            core::mem::swap(&mut gdt_snap, &mut self.gdt_snap_pool);
            if gdt_snap.len() == self.gdt.len() {
                copy_bytes(gdt_snap.as_mut_slice(), self.gdt.as_slice());
            } else {
                gdt_snap = slice_to_vec(self.gdt.as_slice());
            }
            self.active_txn = Some(jbd2::ActiveTxn {
                meta_blocks: jbd2::VMap::new(),
                revokes: jbd2::VSet::new(),
                alloced_blocks: jbd2::VBlockSet::new(),
                freed_blocks: jbd2::VSet::new(),
                discard_ranges: Vec::new(),
                ordered_data_dirty: false,
                sb_snap,
                gdt_snap,
                sb_dirty_snap: self.sb_dirty,
                gd_dirty_snap: self.gd_dirty,
                next_gen_snap: self.next_gen,
            });
            true
        } else {
            false
        };
        Ok(started)
    }

}

} // verus!
