// SPDX-License-Identifier: Apache-2.0 OR MIT
//! File data writing, unwritten extent conversion, and contiguous block allocation steps.

use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use crate::extent::ExtentLookup;
use crate::extent_vec::{LeafExtent, LeafTransformOp};
use crate::inode::Inode;
use crate::jbd2;
use crate::raw::*;
use crate::superblock::gd_u64;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- writing file data -------------------------------------------------------

    pub(crate) fn goal_for_inode(&self, ind: &Inode) -> (g_blk: u64)
        requires self.wf(),
    {
        if ind.ino >= 1u32 && ind.ino <= self.inodes_count {
            let g = ((ind.ino - 1u32) / self.ipg) as usize;
            if g < self.groups {
                return gd_u64(
                    self.gdt.as_slice(), g, self.groups, self.desc_size,
                    GD_INODE_TABLE_LO, GD_INODE_TABLE_HI,
                );
            }
        }
        self.first_data_block
    }

    pub(crate) fn alloc_unwritten_extent(&mut self, ind: &mut Inode, lblk: u32, want: u32, goal: u64) -> (res: Result<(u64, u32)>)
        requires
            old(self).wf(),
            old(ind).valid(),
            want >= 1u32,
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(self).journal == old(self).journal,
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
            res matches Ok((p0, got)) ==> (got >= 1u32 && got <= want),
    {
        let (p0, got) = match self.alloc_blocks_contig(goal, want) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let ext = LeafExtent { start: lblk, len: got, pblk: p0, unwritten: true };
        match self.ext_mutate_leaf_at(ind, lblk, p0, LeafTransformOp::Insert(ext)) {
            Ok(()) => {}
            Err(e) => {
                if self.active_txn.is_none() {
                    let _ = self.free_blocks_run(p0, got, false);
                }
                return Err(e);
            }
        }
        self.add_blocks512(ind, got as i64);
        Ok((p0, got))
    }

    pub(crate) fn write_inner(&mut self, ino: u32, off: u64, data: &[u8]) -> (res: Result<usize>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        match self.check_writable_mut() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        let fl = ind.flags();
        if (fl & FS_IMMUTABLE_FL) != 0 {
            return Err(Error::Invalid);
        }
        if (fl & FS_APPEND_FL) != 0 && off < ind.size() {
            return Err(Error::Invalid);
        }
        let orig_size = ind.size();
        let orig_blocks = ind.blocks512();
        let orig_root = slice_to_vec(ind.root());
        let mut done: usize = 0;
        let single_txn = self.opts.defer_commit && self.opts.data_mode != JournalDataMode::Journal;
        let outer_started = if single_txn {
            match self.txn_begin() {
                Ok(s) => s,
                Err(e) => return Err(e),
            }
        } else {
            false
        };
        let wr = self.write_blocks(&mut ind, off, data, &mut done);
        if done > 0 || wr.is_ok() {
            let new_end = off.saturating_add(done as u64);
            let meta_changed = new_end > orig_size
                || ind.blocks512() != orig_blocks
                || !slice_eq_bytes(ind.root(), orig_root.as_slice());
            if meta_changed {
                self.mark_datasync_meta_dirty(ino);
            }
            if single_txn {
                let tr = self.write_finish_inode(&mut ind, off, done);
                match self.txn_finish(outer_started, tr) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            } else {
                let started = match self.txn_begin() {
                    Ok(s) => s,
                    Err(e) => return Err(e),
                };
                let tr = self.write_finish_inode(&mut ind, off, done);
                match self.txn_finish(started, tr) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        } else if single_txn {
            let _ = self.txn_finish(outer_started, Ok(()));
        }
        match wr {
            Err(e) => if done == 0 { Err(e) } else { Ok(done) },
            Ok(()) => Ok(done),
        }
    }

    pub(crate) fn write_finish_inode(&mut self, ind: &mut Inode, off: u64, done: usize) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
        ensures
            final(self).wf(),
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
    {
        let new_end = off.saturating_add(done as u64);
        if new_end > ind.size() {
            ind.set_size(new_end);
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode_deferred(ind)
    }

    /// Write `data` at `off`. Running out of space part way is a short write.
    pub fn write(&mut self, ino: u32, off: u64, data: &[u8]) -> (res: Result<usize>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.write_inner(ino, off, data);
        self.check_err(r)
    }

    pub(crate) fn write_page_arc_inner(
        &mut self,
        ino: u32,
        pg: usize,
        page: Arc<Vec<u8>>,
    ) -> (res: Result<Option<Option<Arc<Vec<u8>>>>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.bs != 4096usize
            || !self.opts.defer_commit
            || self.opts.data_mode == JournalDataMode::Journal
            || page.len() != 4096usize
            || pg > (u32::MAX as usize)
        {
            return Ok(None);
        }
        match self.check_writable_mut() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let lblk = pg as u32;
        let off = (pg as u64) * 4096u64;
        let new_end = match off.checked_add(4096u64) {
            Some(e) => e,
            None => return Err(Error::Invalid),
        };
        if self.active_txn.is_none() && self.journal.is_some() {
            let mut inplace_pblk: Option<u64> = None;
            if let Some(ind_ref) = self.inode_cache.get(&ino) {
                if ind_ref.is_dir() {
                    return Err(Error::IsDir);
                }
                let fl0 = ind_ref.flags();
                if (fl0 & FS_IMMUTABLE_FL) != 0 {
                    return Err(Error::Invalid);
                }
                if (fl0 & FS_APPEND_FL) != 0 && off < ind_ref.size() {
                    return Err(Error::Invalid);
                }
                if new_end <= ind_ref.size() && ind_ref.uses_extents() {
                    let r0 = ind_ref.root();
                    if let Ok(hdr0) = crate::extent::ExtentHeader::parse(r0) {
                        if hdr0.depth == 0 {
                            if let ExtentLookup::Mapped(p, _) = crate::extent::extent_leaf_lookup(r0, &hdr0, lblk) {
                                if p >= self.first_data_block && p < self.blocks_count {
                                    inplace_pblk = Some(p);
                                }
                            }
                        }
                    }
                }
            }
            if let Some(p) = inplace_pblk {
                let old_opt = self.dirty_data_put_arc(p, page);
                if self.opts.data_mode == JournalDataMode::Ordered {
                    if let Some(ref mut jw) = self.journal {
                        jw.pending.ordered_data_dirty = true;
                    }
                }
                let (sec, nsec) = self.now_ns();
                let isz = self.inode_size;
                if self.inode_cache.touch_xtimes_existing(&ino, isz, sec, nsec) {
                    self.dirty_inodes.insert(ino);
                }
                if self.dirty_data_len() >= DIRTY_DATA_MAX {
                    match self.flush_dirty_data() {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                }
                return Ok(Some(old_opt));
            }
        }
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() {
            return Err(Error::IsDir);
        }
        let fl = ind.flags();
        if (fl & FS_IMMUTABLE_FL) != 0 {
            return Err(Error::Invalid);
        }
        if (fl & FS_APPEND_FL) != 0 && off < ind.size() {
            return Err(Error::Invalid);
        }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        let mut meta_changed = new_end > ind.size();
        // Fast inline depth-0 sequential append check: avoids scanning extent tree twice
        // (once in map_extent(lblk) and again in map(lblk - 1)).
        let mut fast_append_goal: Option<u64> = None;
        {
            let r_sl = ind.root();
            let magic = le16(r_sl, 0usize);
            let entries = le16(r_sl, 2usize) as usize;
            let depth = le16(r_sl, 6usize);
            if magic == EXT_MAGIC && depth == 0u16 && entries <= 4usize {
                if entries == 0usize {
                    fast_append_goal = Some(self.goal_for_inode(&ind));
                } else {
                    let last_off = 12usize + (entries - 1usize) * 12usize;
                    let last_start = le32(r_sl, last_off);
                    let last_raw_len = le16(r_sl, last_off + 4usize);
                    let last_len = if last_raw_len > 32768u16 { (last_raw_len - 32768u16) as u32 } else { last_raw_len as u32 };
                    if last_len >= 1u32
                        && (last_start as u64) + (last_len as u64) <= (lblk as u64)
                    {
                        if (last_start as u64) + (last_len as u64) == (lblk as u64) {
                            let last_pblk = ((le16(r_sl, last_off + 6usize) as u64) << 32u64) | (le32(r_sl, last_off + 8usize) as u64);
                            fast_append_goal = Some(last_pblk.saturating_add(last_len as u64));
                        } else {
                            fast_append_goal = Some(self.goal_for_inode(&ind));
                        }
                    }
                }
            }
        }
        let ext_here = if fast_append_goal.is_some() {
            ExtentLookup::Hole
        } else {
            match self.map_extent(&ind, lblk) {
                Ok(x) => x,
                Err(e) => return self.txn_finish(started, Err(e)),
            }
        };
        let old_opt = match ext_here {
            ExtentLookup::Mapped(p, _) => {
                if p < self.first_data_block || p >= self.blocks_count {
                    return self.txn_finish(started, Err(Error::Corrupt("write outside the filesystem")));
                }
                self.dirty_data_put_arc(p, page)
            }
            ExtentLookup::Unwritten(p, _) => {
                if p < self.first_data_block || p >= self.blocks_count {
                    return self.txn_finish(started, Err(Error::Corrupt("write outside the filesystem")));
                }
                let old = self.dirty_data_put_arc(p, page);
                match self.ext_mutate_leaf_at(&mut ind, lblk, p, LeafTransformOp::ApplyWritten { start: lblk, len: 1u32 }) {
                    Ok(()) => {}
                    Err(e) => return self.txn_finish(started, Err(e)),
                }
                meta_changed = true;
                old
            }
            ExtentLookup::Hole => {
                let goal = match fast_append_goal {
                    Some(g) => g,
                    None => if lblk > 0u32 {
                        match self.map(&ind, lblk - 1u32) {
                            Ok(Some((prev_p, _))) => prev_p.saturating_add(1u64),
                            _ => self.goal_for_inode(&ind),
                        }
                    } else {
                        self.goal_for_inode(&ind)
                    },
                };
                let p = match self.alloc_block(goal) {
                    Ok(x) => x,
                    Err(e) => return self.txn_finish(started, Err(e)),
                };
                if p < self.first_data_block || p >= self.blocks_count {
                    return self.txn_finish(started, Err(Error::Corrupt("write outside the filesystem")));
                }
                let old = self.dirty_data_put_arc(p, page);
                let ins_ext = LeafExtent { start: lblk, len: 1u32, pblk: p, unwritten: false };
                match self.ext_mutate_leaf_at(&mut ind, lblk, p, LeafTransformOp::Insert(ins_ext)) {
                    Ok(()) => {}
                    Err(e) => return self.txn_finish(started, Err(e)),
                }
                self.add_blocks512(&mut ind, 1i64);
                meta_changed = true;
                old
            }
        };
        if self.opts.data_mode == JournalDataMode::Ordered && self.journal.is_some() {
            if let Some(ref mut txn) = self.active_txn {
                txn.ordered_data_dirty = true;
            }
        }
        if meta_changed {
            self.mark_datasync_meta_dirty(ino);
        }
        let tr = self.write_finish_inode(&mut ind, off, 4096usize);
        match self.txn_finish(started, tr) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.dirty_data_len() >= DIRTY_DATA_MAX {
            match self.flush_dirty_data() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(Some(old_opt))
    }

    /// Zero-copy 4 KiB page-aligned buffered write using a caller-owned `Arc<Vec<u8>>`.
    pub fn write_page_arc(
        &mut self,
        ino: u32,
        pg: usize,
        page: Arc<Vec<u8>>,
    ) -> (res: Result<Option<Option<Arc<Vec<u8>>>>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.write_page_arc_inner(ino, pg, page);
        self.check_err(r)
    }

    pub(crate) fn write_blocks_contig(&mut self, p: u64, data: &[u8]) -> (res: Result<()>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(self).csum == old(self).csum,
            final(self).csum_seed == old(self).csum_seed,
            final(self).huge_file == old(self).huge_file,
            final(self).sb@ == old(self).sb@,
            final(self).gdt@ == old(self).gdt@,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
            final(self).journal.is_some() == old(self).journal.is_some(),
    {
        let bs = self.bs;
        if bs == 0 || data.is_empty() || (data.len() % bs) != 0 {
            return Err(Error::Invalid);
        }
        let cnt = data.len() / bs;
        proof {
            assert(cnt >= 1usize) by (nonlinear_arith)
                requires
                    data@.len() > 0,
                    (data@.len() as int) % (bs as int) == 0,
                    cnt == (data@.len() as int) / (bs as int),
                    bs > 0;
        }
        let in_bounds = match p.checked_add(cnt as u64) {
            Some(end) => end <= self.blocks_count,
            None => false,
        };
        if p < self.first_data_block || !in_bounds {
            return Err(Error::Corrupt("write outside the filesystem"));
        }
        if self.journal.is_some() && self.opts.data_mode == JournalDataMode::Journal {
            let dlen = data.len();
            let _ = dlen;
            let mut i: usize = 0;
            while i < cnt
                invariant
                    0 <= i <= cnt,
                    dlen == data@.len(),
                    cnt == (dlen as int) / (bs as int),
                    ((dlen as int) % (bs as int)) == 0,
                    p + (cnt as u64) <= self.blocks_count <= u64::MAX,
                    self.wf(),
                    bs == self.bs,
                    self.bs == old(self).bs,
                    self.groups == old(self).groups,
                    self.bpg == old(self).bpg,
                    self.ipg == old(self).ipg,
                    self.inode_size == old(self).inode_size,
                    self.desc_size == old(self).desc_size,
                    self.first_data_block == old(self).first_data_block,
                    self.blocks_count == old(self).blocks_count,
                    self.inodes_count == old(self).inodes_count,
                    self.csum == old(self).csum,
                    self.csum_seed == old(self).csum_seed,
                    self.huge_file == old(self).huge_file,
                    self.sb@ == old(self).sb@,
                    self.gdt@ == old(self).gdt@,
                    self.active_txn.is_some() == old(self).active_txn.is_some(),
                    self.journal.is_some() == old(self).journal.is_some(),
                decreases cnt - i,
            {
                proof {
                    assert(
                        0 <= (i as int) * (bs as int)
                        && (i as int) * (bs as int) <= ((i + 1) as int) * (bs as int)
                        && ((i + 1) as int) * (bs as int) <= dlen as int
                        && ((i + 1) as int) * (bs as int) - (i as int) * (bs as int) == (bs as int)
                    ) by (nonlinear_arith)
                        requires
                            i < cnt,
                            cnt == (dlen as int) / (bs as int),
                            ((dlen as int) % (bs as int)) == 0,
                            bs > 0;
                }
                match self.write_block(p + (i as u64), &data[i * bs..(i + 1) * bs]) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                i += 1;
            }
            return Ok(());
        }
        if self.opts.defer_commit {
            let dlen = data.len();
            let _ = dlen;
            let mut i: usize = 0;
            while i < cnt
                invariant
                    0 <= i <= cnt,
                    dlen == data@.len(),
                    cnt == (dlen as int) / (bs as int),
                    ((dlen as int) % (bs as int)) == 0,
                    p >= self.first_data_block,
                    p + (cnt as u64) <= self.blocks_count <= u64::MAX,
                    self.wf(),
                    bs == self.bs,
                    self.bs == old(self).bs,
                    self.groups == old(self).groups,
                    self.bpg == old(self).bpg,
                    self.ipg == old(self).ipg,
                    self.inode_size == old(self).inode_size,
                    self.desc_size == old(self).desc_size,
                    self.first_data_block == old(self).first_data_block,
                    self.blocks_count == old(self).blocks_count,
                    self.inodes_count == old(self).inodes_count,
                    self.csum == old(self).csum,
                    self.csum_seed == old(self).csum_seed,
                    self.huge_file == old(self).huge_file,
                    self.sb@ == old(self).sb@,
                    self.gdt@ == old(self).gdt@,
                    self.active_txn.is_some() == old(self).active_txn.is_some(),
                    self.journal.is_some() == old(self).journal.is_some(),
                decreases cnt - i,
            {
                proof {
                    assert(
                        0 <= (i as int) * (bs as int)
                        && (i as int) * (bs as int) <= ((i + 1) as int) * (bs as int)
                        && ((i + 1) as int) * (bs as int) <= dlen as int
                        && ((i + 1) as int) * (bs as int) - (i as int) * (bs as int) == (bs as int)
                    ) by (nonlinear_arith)
                        requires
                            i < cnt,
                            cnt == (dlen as int) / (bs as int),
                            ((dlen as int) % (bs as int)) == 0,
                            bs > 0;
                }
                let blk = p + (i as u64);
                let bv = slice_to_vec(&data[i * bs..(i + 1) * bs]);
                self.dirty_data_put(blk, bv);
                i += 1;
            }
            if self.opts.data_mode == JournalDataMode::Ordered && self.journal.is_some() {
                if let Some(ref mut txn) = self.active_txn {
                    txn.ordered_data_dirty = true;
                } else {
                    let (now_sec, _) = self.now_ns();
                    if let Some(ref mut jw) = self.journal {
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
                }
            }
            if self.dirty_data_len() >= DIRTY_DATA_MAX {
                match self.flush_dirty_data() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            return Ok(());
        }
        proof {
            assert((p as int) * (bs as int) <= (self.blocks_count as int) * (self.bs as int))
                by (nonlinear_arith)
                requires p < self.blocks_count, bs == self.bs, bs > 0;
        }
        match self.disk.write_at(p * (bs as u64), data) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.opts.data_mode == JournalDataMode::Ordered && self.journal.is_some() {
            if let Some(ref mut txn) = self.active_txn {
                txn.ordered_data_dirty = true;
            } else {
                let (now_sec, _) = self.now_ns();
                if let Some(ref mut jw) = self.journal {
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
            }
        }
        if cnt >= 4usize {
            let mut i: usize = 0;
            while i < cnt
                invariant
                    0 <= i <= cnt,
                    p + (cnt as u64) <= u64::MAX,
                    self.wf(),
                    self.bs == old(self).bs,
                    self.groups == old(self).groups,
                    self.bpg == old(self).bpg,
                    self.ipg == old(self).ipg,
                    self.inode_size == old(self).inode_size,
                    self.desc_size == old(self).desc_size,
                    self.first_data_block == old(self).first_data_block,
                    self.blocks_count == old(self).blocks_count,
                    self.inodes_count == old(self).inodes_count,
                    self.csum == old(self).csum,
                    self.csum_seed == old(self).csum_seed,
                    self.huge_file == old(self).huge_file,
                    self.sb@ == old(self).sb@,
                    self.gdt@ == old(self).gdt@,
                    self.active_txn.is_some() == old(self).active_txn.is_some(),
                    self.journal.is_some() == old(self).journal.is_some(),
                decreases cnt - i,
            {
                let blk = p + (i as u64);
                if self.cache.contains_key(&blk) {
                    self.cache_remove(blk);
                }
                i += 1;
            }
        } else {
            let dlen = data.len();
            let _ = dlen;
            let mut i: usize = 0;
            while i < cnt
                invariant
                    0 <= i <= cnt,
                    dlen == data@.len(),
                    cnt == (dlen as int) / (bs as int),
                    ((dlen as int) % (bs as int)) == 0,
                    p + (cnt as u64) <= u64::MAX,
                    self.wf(),
                    bs == self.bs,
                    self.bs == old(self).bs,
                    self.groups == old(self).groups,
                    self.bpg == old(self).bpg,
                    self.ipg == old(self).ipg,
                    self.inode_size == old(self).inode_size,
                    self.desc_size == old(self).desc_size,
                    self.first_data_block == old(self).first_data_block,
                    self.blocks_count == old(self).blocks_count,
                    self.inodes_count == old(self).inodes_count,
                    self.csum == old(self).csum,
                    self.csum_seed == old(self).csum_seed,
                    self.huge_file == old(self).huge_file,
                    self.sb@ == old(self).sb@,
                    self.gdt@ == old(self).gdt@,
                    self.active_txn.is_some() == old(self).active_txn.is_some(),
                    self.journal.is_some() == old(self).journal.is_some(),
                decreases cnt - i,
            {
                proof {
                    assert(
                        0 <= (i as int) * (bs as int)
                        && (i as int) * (bs as int) <= ((i + 1) as int) * (bs as int)
                        && ((i + 1) as int) * (bs as int) <= dlen as int
                        && ((i + 1) as int) * (bs as int) - (i as int) * (bs as int) == (bs as int)
                    ) by (nonlinear_arith)
                        requires
                            i < cnt,
                            cnt == (dlen as int) / (bs as int),
                            ((dlen as int) % (bs as int)) == 0,
                            bs > 0;
                }
                let bv = slice_to_vec(&data[i * bs..(i + 1) * bs]);
                self.cache_put(p + (i as u64), bv);
                i += 1;
            }
        }
        Ok(())
    }

    pub(crate) fn write_blocks_unwritten_step(
        &mut self,
        ind: &mut Inode,
        lblk: u32,
        p: u64,
        cnt: usize,
        chunk: &[u8],
        new_end: u64,
    ) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == final(self).inode_size,
    {
        match self.write_blocks_contig(p, chunk) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        match self.ext_mutate_leaf_at(ind, lblk, p, LeafTransformOp::ApplyWritten { start: lblk, len: cnt as u32 }) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if new_end > ind.size() {
            ind.set_size(new_end);
        }
        self.write_inode(ind)
    }

    pub(crate) fn write_blocks_alloc_step(
        &mut self,
        ind: &mut Inode,
        lblk: u32,
        goal: u64,
        hole_cnt: u32,
        off: u64,
        data: &[u8],
        start_off: usize,
    ) -> (res: Result<(u64, u32)>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
            hole_cnt >= 1u32,
            start_off + (hole_cnt as usize) * old(self).bs <= data@.len(),
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == final(self).inode_size,
            res matches Ok((_, got)) ==> got >= 1u32 && got <= hole_cnt,
    {
        let bs = self.bs;
        let dlen = data.len();
        let _ = dlen;
        let (p0, got) = match self.alloc_blocks_contig(goal, hole_cnt) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        proof {
            assert((got as int) * (bs as int) <= (hole_cnt as int) * (bs as int)
                && (start_off as int) + (got as int) * (bs as int) <= dlen as int)
                by (nonlinear_arith)
                requires
                    got <= hole_cnt,
                    bs > 0,
                    dlen == data@.len(),
                    (start_off as int) + (hole_cnt as int) * (bs as int) <= dlen as int;
        }
        let bytes = (got as usize) * bs;
        match self.write_blocks_contig(p0, &data[start_off..start_off + bytes]) {
            Ok(()) => {}
            Err(e) => {
                if self.active_txn.is_none() {
                    let _ = self.free_blocks_run(p0, got, false);
                }
                return Err(e);
            }
        }
        let ins_ext = LeafExtent { start: lblk, len: got, pblk: p0, unwritten: false };
        match self.ext_mutate_leaf_at(ind, lblk, p0, LeafTransformOp::Insert(ins_ext)) {
            Ok(()) => {}
            Err(e) => {
                if self.active_txn.is_none() {
                    let _ = self.free_blocks_run(p0, got, false);
                }
                return Err(e);
            }
        }
        self.add_blocks512(ind, got as i64);
        let new_end = off.saturating_add((start_off + bytes) as u64);
        if new_end > ind.size() {
            ind.set_size(new_end);
        }
        if self.active_txn.is_some() {
            Ok((p0, got))
        } else {
            match self.write_inode(ind) {
                Ok(()) => Ok((p0, got)),
                Err(e) => Err(e),
            }
        }
    }

    /// Owned single-block data write: moves `blk` directly into the deferred dirty-data
    /// cache or journal without an extra `bs`-byte allocation and copy.
    pub(crate) fn write_block_data_owned(&mut self, p: u64, blk: Vec<u8>) -> (res: Result<()>)
        requires
            old(self).wf(),
            blk@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(self).csum == old(self).csum,
            final(self).csum_seed == old(self).csum_seed,
            final(self).huge_file == old(self).huge_file,
            final(self).sb@ == old(self).sb@,
            final(self).gdt@ == old(self).gdt@,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
            final(self).journal.is_some() == old(self).journal.is_some(),
    {
        if p < self.first_data_block || p >= self.blocks_count {
            return Err(Error::Corrupt("write outside the filesystem"));
        }
        if self.journal.is_some() && self.opts.data_mode == JournalDataMode::Journal {
            return self.write_block_owned(p, blk);
        }
        if self.opts.defer_commit {
            self.dirty_data_put(p, blk);
            if self.opts.data_mode == JournalDataMode::Ordered && self.journal.is_some() {
                if let Some(ref mut txn) = self.active_txn {
                    txn.ordered_data_dirty = true;
                } else {
                    let (now_sec, _) = self.now_ns();
                    if let Some(ref mut jw) = self.journal {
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
                }
            }
            if self.dirty_data_len() >= DIRTY_DATA_MAX {
                match self.flush_dirty_data() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            return Ok(());
        }
        let bs = self.bs;
        proof {
            assert((p as int) * (bs as int) <= (self.blocks_count as int) * (self.bs as int))
                by (nonlinear_arith)
                requires p < self.blocks_count, bs == self.bs, bs > 0;
        }
        match self.disk.write_at(p * (bs as u64), blk.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.opts.data_mode == JournalDataMode::Ordered && self.journal.is_some() {
            if let Some(ref mut txn) = self.active_txn {
                txn.ordered_data_dirty = true;
            } else {
                let (now_sec, _) = self.now_ns();
                if let Some(ref mut jw) = self.journal {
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
            }
        }
        self.cache_put(p, blk);
        Ok(())
    }

    pub(crate) fn write_blocks_partial_step(
        &mut self,
        ind: &mut Inode,
        ext_here: ExtentLookup,
        lblk: u32,
        in_blk: usize,
        take: usize,
        goal: u64,
        chunk: &[u8],
        new_end: u64,
    ) -> (res: Result<u64>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
            in_blk + take <= old(self).bs,
            chunk@.len() == take,
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == final(self).inode_size,
    {
        let bs = self.bs;
        match ext_here {
            ExtentLookup::Mapped(p, _) => {
                let mut blk = if take == bs {
                    vec![0u8; bs]
                } else {
                    match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    }
                };
                copy_bytes_at(blk.as_mut_slice(), in_blk, chunk);
                match self.write_block_data_owned(p, blk) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                if new_end > ind.size() {
                    ind.set_size(new_end);
                }
                if self.journal.is_some() && self.opts.data_mode == JournalDataMode::Journal {
                    match self.write_inode(ind) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(p)
            }
            ExtentLookup::Unwritten(p, _) => {
                let mut blk = vec![0u8; bs];
                copy_bytes_at(blk.as_mut_slice(), in_blk, chunk);
                match self.write_block_data_owned(p, blk) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                match self.ext_mutate_leaf_at(ind, lblk, p, LeafTransformOp::ApplyWritten { start: lblk, len: 1u32 }) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                if new_end > ind.size() {
                    ind.set_size(new_end);
                }
                if self.active_txn.is_some() {
                    Ok(p)
                } else {
                    match self.write_inode(ind) {
                        Ok(()) => Ok(p),
                        Err(e) => Err(e),
                    }
                }
            }
            ExtentLookup::Hole => {
                let p = match self.alloc_block(goal) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let mut blk = vec![0u8; bs];
                copy_bytes_at(blk.as_mut_slice(), in_blk, chunk);
                match self.write_block_data_owned(p, blk) {
                    Ok(()) => {}
                    Err(e) => {
                        if self.active_txn.is_none() {
                            let _ = self.free_block(p);
                        }
                        return Err(e);
                    }
                }
                let ins_ext = LeafExtent { start: lblk, len: 1u32, pblk: p, unwritten: false };
                match self.ext_mutate_leaf_at(ind, lblk, p, LeafTransformOp::Insert(ins_ext)) {
                    Ok(()) => {}
                    Err(e) => {
                        if self.active_txn.is_none() {
                            let _ = self.free_block(p);
                        }
                        return Err(e);
                    }
                }
                self.add_blocks512(ind, 1i64);
                if new_end > ind.size() {
                    ind.set_size(new_end);
                }
                if self.active_txn.is_some() {
                    Ok(p)
                } else {
                    match self.write_inode(ind) {
                        Ok(()) => Ok(p),
                        Err(e) => Err(e),
                    }
                }
            }
        }
    }

    pub(crate) fn write_blocks(&mut self, ind: &mut Inode, off: u64, data: &[u8], done: &mut usize) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
            *old(done) <= data@.len(),
        ensures
            final(self).wf(),
            final(self).inode_size == old(self).inode_size,
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == final(self).inode_size,
            *final(done) <= data@.len(),
    {
        let bs = self.bs;
        let max_b_def_raw = 65536usize / bs;
        let max_b_def = if max_b_def_raw > 1usize { max_b_def_raw } else { 1usize };
        let max_batch = if self.opts.data_mode == JournalDataMode::Journal {
            match &self.journal {
                Some(jw) => {
                    let q = (jbd2::journal_ring_cap(jw.first, jw.maxlen) as usize) / 4usize;
                    if q < 1usize { 1usize } else if q > max_b_def { max_b_def } else { q }
                }
                None => max_b_def,
            }
        } else if self.opts.defer_commit {
            let d = 262144usize / bs;
            if d > 1usize { d } else { 1usize }
        } else {
            max_b_def
        };
        let mut last_p: Option<u64> = None;
        while *done < data.len()
            invariant
                *done <= data@.len(),
                self.wf(),
                bs == self.bs,
                self.inode_size == old(self).inode_size,
                ind.valid(),
                ind.ino == old(ind).ino,
                ind.raw@.len() == self.inode_size,
                max_batch >= 1usize,
            decreases data@.len() - *done,
        {
            let (lblk, in_blk, take) = match block_chunk_bounds(off, *done, data.len(), bs) {
                Some(x) => x,
                None => return Err(Error::Corrupt("write offset overflow")),
            };
            let ext_here = match self.map_extent(ind, lblk) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            if in_blk == 0 && take == bs {
                let rem_w_blks = (data.len() - *done) / bs;
                proof {
                    assert(rem_w_blks >= 1usize) by (nonlinear_arith)
                        requires
                            rem_w_blks == ((data@.len() - (*done as int)) / (bs as int)),
                            bs >= 1024,
                            bs <= data@.len() - (*done as int);
                }
                let mut batch_lim = rem_w_blks;
                if max_batch < batch_lim { batch_lim = max_batch; }
                if batch_lim < 1usize { batch_lim = 1usize; }
                proof {
                    assert(1usize <= batch_lim && batch_lim <= rem_w_blks);
                }
                match ext_here {
                    ExtentLookup::Mapped(p, rem) => {
                        let mut cnt = rem as usize;
                        if batch_lim < cnt { cnt = batch_lim; }
                        if cnt < 1usize { cnt = 1usize; }
                        proof {
                            assert(rem_w_blks >= 1usize) by (nonlinear_arith)
                                requires
                                    rem_w_blks == ((data@.len() - (*done as int)) / (bs as int)),
                                    bs >= 1024,
                                    bs <= data@.len() - (*done as int);
                            assert((cnt as int) * (bs as int) <= (rem_w_blks as int) * (bs as int)
                                && (rem_w_blks as int) * (bs as int) <= data@.len() - (*done as int))
                                by (nonlinear_arith)
                                requires
                                    1 <= cnt <= rem_w_blks,
                                    rem_w_blks == ((data@.len() - (*done as int)) / (bs as int)),
                                    bs > 0,
                                    bs <= data@.len() - (*done as int);
                        }
                        let bytes = cnt * bs;
                        proof {
                            assert(bytes > 0) by (nonlinear_arith)
                                requires cnt >= 1, bs >= 1024, bytes == cnt * bs;
                        }
                        let start_off = *done;
                        let wr_res = if self.journal.is_some() && self.opts.data_mode == JournalDataMode::Journal {
                            let started = match self.txn_begin() {
                                Ok(s) => s,
                                Err(e) => return Err(e),
                            };
                            let r = self.write_blocks_contig(p, &data[start_off..start_off + bytes]);
                            self.txn_finish(started, r)
                        } else {
                            self.write_blocks_contig(p, &data[start_off..start_off + bytes])
                        };
                        match wr_res {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                        *done += bytes;
                        last_p = Some(p.saturating_add(cnt as u64 - 1u64));
                        continue;
                    }
                    ExtentLookup::Unwritten(p, rem) => {
                        let mut cnt = rem as usize;
                        if batch_lim < cnt { cnt = batch_lim; }
                        if 32767usize < cnt { cnt = 32767usize; }
                        if cnt < 1usize { cnt = 1usize; }
                        proof {
                            assert(rem_w_blks >= 1usize) by (nonlinear_arith)
                                requires
                                    rem_w_blks == ((data@.len() - (*done as int)) / (bs as int)),
                                    bs >= 1024,
                                    bs <= data@.len() - (*done as int);
                            assert((cnt as int) * (bs as int) <= data@.len() - (*done as int))
                                by (nonlinear_arith)
                                requires
                                    1 <= cnt <= rem_w_blks,
                                    rem_w_blks == ((data@.len() - (*done as int)) / (bs as int)),
                                    bs > 0,
                                    bs <= data@.len() - (*done as int);
                        }
                        let bytes = cnt * bs;
                        proof {
                            assert(bytes > 0) by (nonlinear_arith)
                                requires cnt >= 1, bs >= 1024, bytes == cnt * bs;
                        }
                        let start_off = *done;
                        let mut cur_ind = Inode::clone_inode(ind);
                        let new_end = off.saturating_add((start_off + bytes) as u64);
                        let started = match self.txn_begin() {
                            Ok(s) => s,
                            Err(e) => return Err(e),
                        };
                        let tr = self.write_blocks_unwritten_step(
                            &mut cur_ind, lblk, p, cnt, &data[start_off..start_off + bytes], new_end,
                        );
                        match self.txn_finish(started, tr) {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                        *ind = cur_ind;
                        *done += bytes;
                        last_p = Some(p.saturating_add(cnt as u64 - 1u64));
                        continue;
                    }
                    ExtentLookup::Hole => {
                        let next_gap = if lblk < u32::MAX {
                            let mut root_cp = vec![0u8; 60usize];
                            copy_bytes(root_cp.as_mut_slice(), ind.root());
                            match self.ext_next_extent_after(root_cp.as_slice(), lblk + 1u32) {
                                Ok(Some(next)) => {
                                    let d = if next > lblk { next - lblk } else { 1u32 };
                                    d as usize
                                }
                                Ok(None) => batch_lim,
                                Err(e) => return Err(e),
                            }
                        } else {
                            1usize
                        };
                        let mut hole_cnt = next_gap;
                        if batch_lim < hole_cnt { hole_cnt = batch_lim; }
                        if 32768usize < hole_cnt { hole_cnt = 32768usize; }
                        if hole_cnt < 1usize { hole_cnt = 1usize; }
                        let goal = match last_p {
                            Some(lp) => lp.saturating_add(1u64),
                            None => {
                                let prev = if lblk > 0 {
                                    match self.map(ind, lblk - 1u32) {
                                        Ok(x) => x,
                                        Err(e) => return Err(e),
                                    }
                                } else {
                                    None
                                };
                                match prev {
                                    Some((pp, _)) => pp.saturating_add(1u64),
                                    None => self.goal_for_inode(ind),
                                }
                            }
                        };
                        let start_off = *done;
                        let mut cur_ind = Inode::clone_inode(ind);
                        let started = match self.txn_begin() {
                            Ok(s) => s,
                            Err(e) => return Err(e),
                        };
                        proof {
                            assert((start_off as int) + (hole_cnt as int) * (bs as int) <= data@.len() as int)
                                by (nonlinear_arith)
                                requires
                                    hole_cnt <= rem_w_blks,
                                    rem_w_blks == ((data@.len() - (start_off as int)) / (bs as int)),
                                    bs > 0,
                                    start_off <= data@.len();
                        }
                        let tr = self.write_blocks_alloc_step(
                            &mut cur_ind, lblk, goal, hole_cnt as u32, off, data, start_off,
                        );
                        let (p0, got) = match self.txn_finish(started, tr) {
                            Ok(x) => x,
                            Err(e) => return Err(e),
                        };
                        *ind = cur_ind;
                        proof {
                            assert((got as int) * (bs as int) > 0 && start_off + (got as int) * (bs as int) <= data@.len() as int)
                                by (nonlinear_arith)
                                requires got >= 1, got <= hole_cnt, start_off + (hole_cnt as int) * (bs as int) <= data@.len(), bs >= 1024;
                        }
                        *done += (got as usize) * bs;
                        last_p = Some(p0.saturating_add((got as u64) - 1u64));
                        continue;
                    }
                }
            }

            // Partial-block path (Hole, Unwritten, or Mapped).
            let start_off = *done;
            let goal = match last_p {
                Some(lp) => lp.saturating_add(1u64),
                None => {
                    let prev = if lblk > 0 {
                        match self.map(ind, lblk - 1u32) {
                            Ok(x) => x,
                            Err(e) => return Err(e),
                        }
                    } else {
                        None
                    };
                    match prev {
                        Some((pp, _)) => pp.saturating_add(1u64),
                        None => self.goal_for_inode(ind),
                    }
                }
            };
            let mut cur_ind = Inode::clone_inode(ind);
            let new_end = off.saturating_add((start_off + take) as u64);
            let started = match self.txn_begin() {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            let tr = self.write_blocks_partial_step(
                &mut cur_ind, ext_here, lblk, in_blk, take, goal, &data[start_off..start_off + take], new_end,
            );
            let p_used = match self.txn_finish(started, tr) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            *ind = cur_ind;
            last_p = Some(p_used);
            *done += take;
        }
        Ok(())
    }

}

} // verus!
