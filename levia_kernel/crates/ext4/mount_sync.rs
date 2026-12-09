// SPDX-License-Identifier: Apache-2.0
//! Filesystem sync, fsync, and clean unmount.

use alloc::vec;
use alloc::vec::Vec;
use crate::jbd2;
use crate::raw::*;
use crate::superblock::{sb_block_num, sb_update_csum};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- sync & unmount ---------------------------------------------------------------

    pub(crate) fn fsync_inner(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.prealloc.is_some() {
            match self.discard_prealloc() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        let had_dirty_data = self.dirty_data_len() > 0;
        match self.flush_dirty_data() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.journal.is_none() {
            return self.sync_inner();
        }
        let (j_meta_dirty, j_ord_dirty) = match &self.journal {
            Some(jw) => (
                !jw.pending.meta_blocks.is_empty() || !jw.pending.revokes.is_empty(),
                jw.pending.ordered_data_dirty,
            ),
            None => (false, false),
        };
        if self.sb_dirty || self.gd_dirty || !self.dirty_inodes.is_empty() || j_meta_dirty {
            match self.commit_txn() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        } else {
            if j_ord_dirty {
                if let Some(ref mut jw) = self.journal {
                    jw.pending.ordered_data_dirty = false;
                }
            }
            if self.opts.barrier && (had_dirty_data || j_ord_dirty) {
                match self.disk.flush() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        }
        Ok(())
    }

    pub fn fsync(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.fsync_inner();
        self.check_err(r)
    }

    /// POSIX fdatasync(ino): flush all dirty file data; only commit the journal
    /// when structural metadata (size, extents, blocks) for `ino` changed.
    pub(crate) fn fdatasync_inner(&mut self, ino: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let had_dirty_data = self.dirty_data_len() > 0;
        match self.flush_dirty_data() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.journal.is_none() || self.is_datasync_meta_dirty(ino) {
            return self.fsync_inner();
        }
        let j_ord_dirty = match &mut self.journal {
            Some(jw) => {
                let d = jw.pending.ordered_data_dirty;
                if d {
                    jw.pending.ordered_data_dirty = false;
                }
                d
            }
            None => false,
        };
        if self.opts.barrier && (had_dirty_data || j_ord_dirty) {
            match self.disk.flush() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    pub fn fdatasync(&mut self, ino: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.fdatasync_inner(ino);
        self.check_err(r)
    }

    pub(crate) fn sync_inner(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        if self.prealloc.is_some() {
            match self.discard_prealloc() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        match self.flush_dirty_data() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        match self.commit_txn() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        match self.journal_checkpoint(usize::MAX) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.gd_dirty {
            match self.sync_dirty_gd_csums() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let bs = self.bs;
            let glen = self.gdt.len();
            if glen > 0usize {
                if glen > usize::MAX - bs {
                    return Err(Error::Corrupt("gdt too large"));
                }
                let gdt_blks = (glen - 1usize) / bs + 1usize;
                proof {
                    let gq = ((glen as int) - 1) / (bs as int);
                    let gr = ((glen as int) - 1) % (bs as int);
                    assert(((glen as int) - 1) == gq * (bs as int) + gr && 0 <= gr < (bs as int)) by (nonlinear_arith)
                        requires glen >= 1, bs > 0, gq == ((glen as int) - 1) / (bs as int), gr == ((glen as int) - 1) % (bs as int);
                    assert((glen as int) <= (gdt_blks as int) * (bs as int) && (gdt_blks as int) * (bs as int) <= (glen as int) + (bs as int) - 1)
                        by (nonlinear_arith)
                        requires glen >= 1, gdt_blks as int == gq + 1, ((glen as int) - 1) == gq * (bs as int) + gr, 0 <= gr < (bs as int);
                }
                let buf_len = gdt_blks * bs;
                let mut buf = vec![0u8; buf_len];
                let gdt_off = match self.gdt_block.checked_mul(bs as u64) {
                    Some(o) => o,
                    None => return Err(Error::Corrupt("gdt offset overflow")),
                };
                match self.disk.read_at(gdt_off, buf.as_mut_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                copy_bytes_at(buf.as_mut_slice(), 0usize, self.gdt.as_slice());
                match self.disk.write_at(gdt_off, buf.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                let mut b: usize = 0usize;
                while b < gdt_blks
                    invariant
                        0 <= b <= gdt_blks,
                        self.wf(),
                        self.spec_same_geom(old(self)),
                    decreases gdt_blks - b,
                {
                    self.cache_remove(self.gdt_block.saturating_add(b as u64));
                    b += 1usize;
                }
            }
            self.gd_dirty = false;
            self.gdt_committed = slice_to_vec(self.gdt.as_slice());
            self.bm_committed = None;
        }
        self.trunc_reuse = None;
        if self.sb_dirty {
            let (now_sec, _) = self.now_ns();
            set32(self.sb.as_mut_slice(), SB_WTIME, now_sec as u32);
            sb_update_csum(self.sb.as_mut_slice(), self.csum);
            match self.disk.write_at(1024u64, self.sb.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            self.cache_remove(sb_block_num(self.bs));
            self.sb_committed_free_blocks = crate::superblock::sb_free_blocks(self.sb.as_slice());
            self.sb_committed_free_inodes = crate::superblock::sb_free_inodes(self.sb.as_slice());
            self.sb_other_dirty = false;
            self.sb_dirty = false;
        }
        self.disk.flush()
    }

    pub fn sync(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        let r = self.sync_inner();
        self.check_err(r)
    }

    /// Cleanly unmount: checkpoint journal, flush metadata/data, write clean journal SB,
    /// clear `INCOMPAT_RECOVER`, and restore `EXT4_VALID_FS`.
    pub fn unmount(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        match self.sync() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if self.mounted_dirty && !self.read_only {
            let bs = self.bs;
            let mut jsb_write: Option<(u64, Vec<u8>)> = None;
            if let Some(ref mut jw) = self.journal {
                jbd2::encode_journal_sb(jw.jsb.as_mut_slice(), jw.next_seq, 0u32, jw.head, jw.incompat, jw.blocktype);
                if !jw.map.is_empty() {
                    if let Some(off) = jw.map[0].checked_mul(bs as u64) {
                        jsb_write = Some((off, slice_to_vec(jw.jsb.as_slice())));
                    }
                }
            }
            if let Some((off, jsb)) = jsb_write {
                match self.disk.write_at(off, jsb.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            let (now_sec, _) = self.now_ns();
            set32(self.sb.as_mut_slice(), SB_WTIME, now_sec as u32);
            let st = le16(self.sb.as_slice(), SB_STATE) | EXT4_VALID_FS;
            set16(self.sb.as_mut_slice(), SB_STATE, st);
            let inc = le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & !INCOMPAT_RECOVER;
            set32(self.sb.as_mut_slice(), SB_FEATURE_INCOMPAT, inc);
            sb_update_csum(self.sb.as_mut_slice(), self.csum);
            match self.disk.write_at(1024u64, self.sb.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            self.cache_remove(sb_block_num(self.bs));
            match self.disk.flush() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            self.mounted_dirty = false;
            self.sb_committed_free_blocks = crate::superblock::sb_free_blocks(self.sb.as_slice());
            self.sb_committed_free_inodes = crate::superblock::sb_free_inodes(self.sb.as_slice());
            self.sb_other_dirty = false;
            self.sb_dirty = false;
        }
        self.trunc_reuse = None;
        Ok(())
    }

}

} // verus!
