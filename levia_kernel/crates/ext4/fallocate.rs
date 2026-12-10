// SPDX-License-Identifier: Apache-2.0
//! `fallocate` (preallocate, punch hole, zero range) and `truncate`.

use alloc::vec;
use crate::extent::ExtentLookup;
use crate::extent_vec::LeafTransformOp;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    pub(crate) fn fallocate_inner(&mut self, ino: u32, mode: u32, off: u64, len: u64) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if len == 0 {
            return Ok(());
        }
        let punch = (mode & FALLOC_FL_PUNCH_HOLE) != 0;
        let zero = (mode & FALLOC_FL_ZERO_RANGE) != 0;
        let keep_size = (mode & FALLOC_FL_KEEP_SIZE) != 0;
        let end_off = match off.checked_add(len) {
            Some(e) if e <= ext4_max_bytes(self.bs) => e,
            _ => return Err(Error::FileTooBig),
        };
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        if (ind.mode() & S_IFMT) != S_IFREG || !ind.uses_extents() {
            return Err(Error::Invalid);
        }
        let fl = ind.flags();
        if (fl & FS_IMMUTABLE_FL) != 0 || ((fl & FS_APPEND_FL) != 0 && (punch || zero)) {
            return Err(Error::Invalid);
        }
        let bs = self.bs as u64;
        if punch || zero {
            let first_blk64 = off / bs;
            let last_blk64 = (end_off - 1u64) / bs;
            if first_blk64 > (u32::MAX as u64) || last_blk64 > (u32::MAX as u64) {
                return Err(Error::FileTooBig);
            }
            let first_blk = first_blk64 as u32;
            let last_blk = last_blk64 as u32;
            let head_in = (off % bs) as usize;
            let tail_end_in = (((end_off - 1u64) % bs) as usize) + 1usize;
            if head_in != 0 || (first_blk == last_blk && tail_end_in < self.bs) {
                let end_here = if first_blk == last_blk { tail_end_in } else { self.bs };
                if end_here > head_in {
                    if let Some((p, _)) = match self.map(&ind, first_blk) {
                        Ok(x) => x,
                        Err(e) => return Err(e),
                    } {
                        let mut blk = match self.read_block(p) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        };
                        fill_bytes_at(blk.as_mut_slice(), head_in, end_here - head_in, 0u8);
                        match self.write_blocks_contig(p, blk.as_slice()) {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                    }
                }
            }
            if last_blk > first_blk && tail_end_in < self.bs {
                if let Some((p, _)) = match self.map(&ind, last_blk) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                } {
                    let mut blk = match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    fill_bytes_at(blk.as_mut_slice(), 0usize, tail_end_in, 0u8);
                    match self.write_blocks_contig(p, blk.as_slice()) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                }
            }
            let full_start64 = (off / bs) + (if (off % bs) != 0 { 1u64 } else { 0u64 });
            let full_end64 = end_off / bs;
            if full_end64 > full_start64 {
                if full_end64 > (u32::MAX as u64) {
                    return Err(Error::Invalid);
                }
                let full_start = full_start64 as u32;
                let full_end = full_end64 as u32;
                let mut cur = full_start;
                while cur < full_end
                    invariant
                        cur <= full_end,
                        self.wf(),
                        ind.valid(),
                        ind.raw@.len() == self.inode_size,
                    decreases full_end - cur,
                {
                    let ext_res = match self.map_extent(&ind, cur) {
                        Ok(x) => x,
                        Err(e) => return Err(e),
                    };
                    match ext_res {
                        ExtentLookup::Hole => {
                            let mut root_cp = vec![0u8; 60usize];
                            copy_bytes(root_cp.as_mut_slice(), ind.root());
                            let next_opt = match self.ext_next_extent_after(root_cp.as_slice(), cur) {
                                Ok(x) => x,
                                Err(e) => return Err(e),
                            };
                            match next_opt {
                                Some(next) => {
                                    if next > cur && next < full_end {
                                        if punch {
                                            cur = next;
                                            continue;
                                        }
                                        let gap = next - cur;
                                        let want = if gap < 32767u32 { gap } else { 32767u32 };
                                        let goal = self.goal_for_inode(&ind);
                                        let (_, got) = match self.alloc_unwritten_extent(&mut ind, cur, want, goal) {
                                            Ok(x) => x,
                                            Err(e) => return Err(e),
                                        };
                                        cur += got;
                                    } else if next <= cur {
                                        return Err(Error::Corrupt("extent search stalled"));
                                    } else {
                                        if punch {
                                            break;
                                        }
                                        let gap = full_end - cur;
                                        let want = if gap < 32767u32 { gap } else { 32767u32 };
                                        let goal = self.goal_for_inode(&ind);
                                        let (_, got) = match self.alloc_unwritten_extent(&mut ind, cur, want, goal) {
                                            Ok(x) => x,
                                            Err(e) => return Err(e),
                                        };
                                        cur += got;
                                    }
                                }
                                None => {
                                    if punch {
                                        break;
                                    }
                                    let gap = full_end - cur;
                                    let want = if gap < 32767u32 { gap } else { 32767u32 };
                                    let goal = self.goal_for_inode(&ind);
                                    let (_, got) = match self.alloc_unwritten_extent(&mut ind, cur, want, goal) {
                                        Ok(x) => x,
                                        Err(e) => return Err(e),
                                    };
                                    cur += got;
                                }
                            }
                        }
                        ExtentLookup::Mapped(p, rem) => {
                            let rem_end = full_end - cur;
                            let mut take = if rem < rem_end { rem } else { rem_end };
                            if 32767u32 < take { take = 32767u32; }
                            if take < 1u32 { take = 1u32; }
                            let op = if punch {
                                LeafTransformOp::ApplyPunch { start: cur, len: take }
                            } else {
                                LeafTransformOp::ApplyZero { start: cur, len: take }
                            };
                            match self.ext_mutate_leaf_at(&mut ind, cur, p, op) {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                            cur += take;
                        }
                        ExtentLookup::Unwritten(p, rem) => {
                            let rem_end = full_end - cur;
                            let mut take = if rem < rem_end { rem } else { rem_end };
                            if 32767u32 < take { take = 32767u32; }
                            if take < 1u32 { take = 1u32; }
                            if punch {
                                match self.ext_mutate_leaf_at(&mut ind, cur, p, LeafTransformOp::ApplyPunch { start: cur, len: take }) {
                                    Ok(()) => {}
                                    Err(e) => return Err(e),
                                }
                            }
                            cur += take;
                        }
                    }
                }
            }
            if zero && !keep_size && end_off > ind.size() {
                ind.set_size(end_off);
            }
        } else {
            let start_blk64 = off / bs;
            proof {
                assert((end_off as int) / (bs as int) + 1 <= (u64::MAX as int)) by (nonlinear_arith)
                    requires bs >= 1024;
            }
            let end_blk64 = (end_off / bs) + (if (end_off % bs) != 0 { 1u64 } else { 0u64 });
            if start_blk64 > (u32::MAX as u64) || end_blk64 > (u32::MAX as u64) {
                return Err(Error::FileTooBig);
            }
            let start_blk = start_blk64 as u32;
            let end_blk = end_blk64 as u32;
            if start_blk > end_blk {
                return Err(Error::Invalid);
            }
            let mut cur = start_blk;
            let mut last_goal = self.goal_for_inode(&ind);
            while cur < end_blk
                invariant
                    self.wf(),
                    ind.valid(),
                    ind.raw@.len() == self.inode_size,
                decreases (if end_blk > cur { end_blk - cur } else { 0 }),
            {
                let ext_res = match self.map_extent(&ind, cur) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                match ext_res {
                    ExtentLookup::Mapped(p, rem) | ExtentLookup::Unwritten(p, rem) => {
                        let step = if rem > 1u32 { rem } else { 1u32 };
                        last_goal = p.saturating_add(step as u64);
                        cur = cur.saturating_add(step);
                    }
                    ExtentLookup::Hole => {
                        let mut root_cp = vec![0u8; 60usize];
                        copy_bytes(root_cp.as_mut_slice(), ind.root());
                        let next_opt = match self.ext_next_extent_after(root_cp.as_slice(), cur) {
                            Ok(x) => x,
                            Err(e) => return Err(e),
                        };
                        let raw_lim = match next_opt {
                            Some(next) => if next > cur && next < end_blk { next - cur } else { end_blk - cur },
                            None => end_blk - cur,
                        };
                        let limit = if raw_lim < 32767u32 { raw_lim } else { 32767u32 };
                        let (p0, got) = match self.alloc_unwritten_extent(&mut ind, cur, limit, last_goal) {
                            Ok(x) => x,
                            Err(e) => return Err(e),
                        };
                        last_goal = p0.saturating_add(got as u64);
                        cur += got;
                    }
                }
            }
            if !keep_size && end_off > ind.size() {
                ind.set_size(end_off);
            }
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(&mut ind)
    }

    pub fn fallocate(&mut self, ino: u32, mode: u32, off: u64, len: u64) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let known = FALLOC_FL_KEEP_SIZE | FALLOC_FL_PUNCH_HOLE | FALLOC_FL_ZERO_RANGE;
        if (mode & !known) != 0 {
            return Err(Error::Unsupported("fallocate mode"));
        }
        let punch = (mode & FALLOC_FL_PUNCH_HOLE) != 0;
        let zero = (mode & FALLOC_FL_ZERO_RANGE) != 0;
        let keep_size = (mode & FALLOC_FL_KEEP_SIZE) != 0;
        if (punch && zero) || (punch && !keep_size) || len == 0 {
            return Err(Error::Invalid);
        }
        if off.checked_add(len).is_none() {
            return Err(Error::Invalid);
        }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.fallocate_inner(ino, mode, off, len);
        if r.is_ok() {
            self.mark_datasync_meta_dirty(ino);
        }
        self.txn_finish(started, r)
    }

    pub(crate) fn truncate_inner(&mut self, ino: u32, size: u64) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        let fl = ind.flags();
        if (fl & FS_IMMUTABLE_FL) != 0 || ((fl & FS_APPEND_FL) != 0 && size < ind.size()) {
            return Err(Error::Invalid);
        }
        if size > ext4_max_bytes(self.bs) {
            return Err(Error::FileTooBig);
        }
        let shrinking = size < ind.size();
        let mut reuse_cand: Option<(u32, u64, u64, u64)> = None;
        if size == 0u64
            && self.journal.is_some()
            && self.opts.defer_commit
            && self.opts.data_mode != JournalDataMode::Journal
            && !self.is_datasync_meta_dirty(ino)
            && ind.size() > 0u64
            && ind.size() <= (self.bs as u64)
        {
            if let Ok(ExtentLookup::Mapped(p0, 1u32)) = self.map_extent(&ind, 0u32) {
                if matches!(self.map_extent(&ind, 1u32), Ok(ExtentLookup::Hole)) {
                    reuse_cand = Some((ino, p0, ind.size(), ind.blocks512()));
                }
            }
        }
        let mut orphan_added = false;
        if shrinking && self.active_txn.is_none() {
            match self.orphan_link(ino, true) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            ind = match self.read_inode(ino) {
                Ok(i) => i,
                Err(e) => return Err(e),
            };
            orphan_added = true;
        }
        if shrinking {
            let bs64 = self.bs as u64;
            let rem_tail = (size % bs64) != 0u64;
            let keep64 = (size / bs64) + (if rem_tail { 1u64 } else { 0u64 });
            if keep64 > (u32::MAX as u64) {
                return Err(Error::FileTooBig);
            }
            let keep = keep64 as u32;
            match self.release_blocks(&mut ind, keep) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            if rem_tail && keep > 0u32 {
                if let Some((p, _)) = match self.map(&ind, keep - 1u32) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                } {
                    let mut b = match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    let cut = (size % bs64) as usize;
                    fill_bytes_at(b.as_mut_slice(), cut, self.bs - cut, 0u8);
                    match self.write_blocks_contig(p, b.as_slice()) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                }
            }
        }
        ind.set_size(size);
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut ind) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if orphan_added {
            match self.orphan_link(ino, false) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        if reuse_cand.is_some() {
            self.trunc_reuse = reuse_cand;
        } else if let Some((r_ino, _, _, _)) = self.trunc_reuse {
            if r_ino == ino {
                self.trunc_reuse = None;
            }
        }
        Ok(())
    }

    /// Shrink (or extend with a hole) to `size`.
    pub fn truncate(&mut self, ino: u32, size: u64) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.truncate_inner(ino, size);
        if r.is_ok() {
            self.mark_datasync_meta_dirty(ino);
        }
        self.txn_finish(started, r)
    }

}

} // verus!
