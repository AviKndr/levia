// SPDX-License-Identifier: Apache-2.0
//! On-disk orphan inode list and orphan file tracking/recovery.

use crate::crc32c::{crc32c, crc32c_u32_le};
use crate::jbd2;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    pub(crate) fn orphan_link(&mut self, ino: u32, add: bool) -> (res: Result<()>)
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
    {
        if ino == 0u32 || ino > self.inodes_count {
            return Err(Error::Invalid);
        }
        let max_steps = self.inodes_count;
        if add {
            let mut seen: jbd2::VSet<u32> = jbd2::VSet::new();
            let mut cur = le32(self.sb.as_slice(), SB_LAST_ORPHAN);
            let mut steps: u32 = 0u32;
            while cur != 0u32 && steps < max_steps
                invariant
                    steps <= max_steps,
                    seen.wf(),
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
                decreases max_steps - steps,
            {
                if !seen.insert(cur) {
                    break;
                }
                if cur == ino {
                    return Ok(());
                }
                let is_free = match self.inode_is_free(cur) {
                    Ok(f) => f,
                    Err(e) => return Err(e),
                };
                if is_free {
                    break;
                }
                let cind = match self.read_inode(cur) {
                    Ok(i) => i,
                    Err(e) => return Err(e),
                };
                cur = le32(cind.raw.as_slice(), I_DTIME);
                steps += 1u32;
            }
            let prev_head = le32(self.sb.as_slice(), SB_LAST_ORPHAN);
            let mut ind = match self.read_inode(ino) {
                Ok(i) => i,
                Err(e) => return Err(e),
            };
            set32(ind.raw.as_mut_slice(), I_DTIME, prev_head);
            match self.write_inode(&mut ind) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            set32(self.sb.as_mut_slice(), SB_LAST_ORPHAN, ino);
            self.sb_dirty = true;
            self.sb_other_dirty = true;
            return Ok(());
        }
        let mut seen: jbd2::VSet<u32> = jbd2::VSet::new();
        let mut prev: u32 = 0u32;
        let mut cur = le32(self.sb.as_slice(), SB_LAST_ORPHAN);
        let mut steps: u32 = 0u32;
        while cur != 0u32 && steps < max_steps
            invariant
                steps <= max_steps,
                seen.wf(),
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
            decreases max_steps - steps,
        {
            if !seen.insert(cur) {
                break;
            }
            let is_free = match self.inode_is_free(cur) {
                Ok(f) => f,
                Err(e) => return Err(e),
            };
            if is_free {
                break;
            }
            let mut cind = match self.read_inode(cur) {
                Ok(i) => i,
                Err(e) => return Err(e),
            };
            let next = le32(cind.raw.as_slice(), I_DTIME);
            if cur == ino {
                if prev == 0u32 {
                    set32(self.sb.as_mut_slice(), SB_LAST_ORPHAN, next);
                    self.sb_dirty = true;
            self.sb_other_dirty = true;
                } else {
                    let mut pind = match self.read_inode(prev) {
                        Ok(i) => i,
                        Err(e) => return Err(e),
                    };
                    set32(pind.raw.as_mut_slice(), I_DTIME, next);
                    match self.write_inode(&mut pind) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                }
                set32(cind.raw.as_mut_slice(), I_DTIME, 0u32);
                return self.write_inode(&mut cind);
            }
            prev = cur;
            cur = next;
            steps += 1u32;
        }
        Ok(())
    }

    pub fn add_open_orphan(&mut self, ino: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.orphan_link(ino, true);
        self.txn_finish(started, r)
    }

    pub fn remove_open_orphan(&mut self, ino: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.orphan_link(ino, false);
        self.txn_finish(started, r)
    }

    pub(crate) fn cleanup_orphan_inode(&mut self, ino: u32) -> (res: Result<Option<u32>>)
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
    {
        let is_free = match self.inode_is_free(ino) {
            Ok(f) => f,
            Err(e) => return Err(e),
        };
        if is_free {
            return Ok(None);
        }
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let next = le32(ind.raw.as_slice(), I_DTIME);
        match self.check_writable_mut() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if ind.links() == 0u16 {
            match self.destroy(ino) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        } else {
            if !ind.is_dir() && ind.uses_extents() {
                let sz = ind.size();
                let bs64 = self.bs as u64;
                let rem_tail = (sz % bs64) != 0u64;
                proof {
                    assert((sz / bs64) <= (u64::MAX / 1024u64)) by (nonlinear_arith)
                        requires bs64 >= 1024u64;
                }
                let keep64 = (sz / bs64) + (if rem_tail { 1u64 } else { 0u64 });
                let keep = if keep64 > (u32::MAX as u64) { u32::MAX } else { keep64 as u32 };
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
                        let cut = (sz % bs64) as usize;
                        fill_bytes_at(b.as_mut_slice(), cut, self.bs - cut, 0u8);
                        match self.write_block(p, b.as_slice()) {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                    }
                }
            }
            if le32(ind.raw.as_slice(), I_DTIME) != 0u32 {
                set32(ind.raw.as_mut_slice(), I_DTIME, 0u32);
            }
            match self.write_inode(&mut ind) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(Some(next))
    }

    pub(crate) fn cleanup_orphan_step(&mut self, ino: u32) -> (res: Result<Option<u32>>)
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
    {
        match self.cleanup_orphan_inode(ino) {
            Ok(Some(next)) => {
                set32(self.sb.as_mut_slice(), SB_LAST_ORPHAN, next);
                self.sb_dirty = true;
            self.sb_other_dirty = true;
                Ok(Some(next))
            }
            Ok(None) => {
                set32(self.sb.as_mut_slice(), SB_LAST_ORPHAN, 0u32);
                self.sb_dirty = true;
            self.sb_other_dirty = true;
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    pub(crate) fn cleanup_orphan_file(&mut self, orphan_file_ino: u32, seen: &mut jbd2::VSet<u32>) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(seen).wf(),
        ensures
            final(self).wf(),
            final(seen).wf(),
    {
        let compat = le32(self.sb.as_slice(), SB_FEATURE_COMPAT);
        if (compat & COMPAT_ORPHAN_FILE) != 0u32 && orphan_file_ino != 0u32 {
            let oind = match self.read_inode(orphan_file_ino) {
                Ok(i) => i,
                Err(e) => return Err(e),
            };
            let bs = self.bs;
            let nblks64 = oind.size() / (bs as u64);
            let nblks = if nblks64 > (u32::MAX as u64) { u32::MAX } else { nblks64 as u32 };
            let inodes_per_ob = (bs - 8usize) / 4usize;
            let of_seed = oind.seed(self.csum_seed);
            let mut lblk: u32 = 0u32;
            while lblk < nblks
                invariant
                    0 <= lblk <= nblks,
                    self.wf(),
                    seen.wf(),
                    bs == self.bs,
                    oind.valid(),
                    inodes_per_ob * 4usize + 8usize <= bs,
                decreases nblks - lblk,
            {
                let p_opt = match self.map(&oind, lblk) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                if let Some((p, _)) = p_opt {
                    let mut blk = match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    if le32(blk.as_slice(), inodes_per_ob * 4usize) == EXT4_ORPHAN_BLOCK_MAGIC {
                        let mut modified = false;
                        let mut i: usize = 0usize;
                        while i < inodes_per_ob
                            invariant
                                0 <= i <= inodes_per_ob,
                                inodes_per_ob * 4usize + 8usize <= bs,
                                blk@.len() == bs,
                                self.wf(),
                                seen.wf(),
                                bs == self.bs,
                            decreases inodes_per_ob - i,
                        {
                            let oino = le32(blk.as_slice(), i * 4usize);
                            if oino != 0u32 {
                                set32(blk.as_mut_slice(), i * 4usize, 0u32);
                                modified = true;
                                if oino != orphan_file_ino && seen.insert(oino) {
                                    let _ = match self.cleanup_orphan_inode(oino) {
                                        Ok(x) => x,
                                        Err(e) => return Err(e),
                                    };
                                }
                            }
                            i += 1usize;
                        }
                        if modified {
                            if self.csum {
                                proof {
                                    assert((p & 0xffff_ffffu64) <= 0xffff_ffffu64
                                        && ((p >> 32u64) & 0xffff_ffffu64) <= 0xffff_ffffu64)
                                        by (bit_vector);
                                }
                                let c0 = crc32c_u32_le(of_seed, (p & 0xffff_ffffu64) as u32);
                                let c1 = crc32c_u32_le(c0, (p >> 32u64) as u32);
                                let c = crc32c(c1, &blk.as_slice()[..inodes_per_ob * 4usize]);
                                set32(blk.as_mut_slice(), inodes_per_ob * 4usize + 4usize, c);
                            }
                            match self.write_block(p, blk.as_slice()) {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                        }
                    }
                }
                lblk += 1u32;
            }
        }
        let cur_ro = le32(self.sb.as_slice(), SB_FEATURE_RO_COMPAT) & !RO_COMPAT_ORPHAN_PRESENT;
        set32(self.sb.as_mut_slice(), SB_FEATURE_RO_COMPAT, cur_ro);
        self.sb_dirty = true;
        self.sb_other_dirty = true;
        Ok(())
    }

    pub(crate) fn cleanup_orphans(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ino = le32(self.sb.as_slice(), SB_LAST_ORPHAN);
        let ro = le32(self.sb.as_slice(), SB_FEATURE_RO_COMPAT);
        if ino == 0u32 && (ro & RO_COMPAT_ORPHAN_PRESENT) == 0u32 {
            return Ok(());
        }
        let mut seen: jbd2::VSet<u32> = jbd2::VSet::new();
        let max_steps = self.inodes_count;
        let mut steps: u32 = 0u32;
        while ino != 0u32
            invariant
                steps <= max_steps,
                seen.wf(),
                self.wf(),
            decreases max_steps - steps,
        {
            let next = if steps >= max_steps || !seen.insert(ino) {
                None
            } else {
                let started = match self.txn_begin() {
                    Ok(s) => s,
                    Err(e) => return Err(e),
                };
                let sr = self.cleanup_orphan_step(ino);
                match self.txn_finish(started, sr) {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                }
            };
            match next {
                Some(n) => {
                    ino = n;
                    steps += 1u32;
                }
                None => {
                    let started = match self.txn_begin() {
                        Ok(s) => s,
                        Err(e) => return Err(e),
                    };
                    set32(self.sb.as_mut_slice(), SB_LAST_ORPHAN, 0u32);
                    self.sb_dirty = true;
            self.sb_other_dirty = true;
                    match self.txn_finish(started, Ok(())) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                    break;
                }
            }
        }
        let orphan_file_ino = le32(self.sb.as_slice(), SB_ORPHAN_FILE_INUM);
        if (ro & RO_COMPAT_ORPHAN_PRESENT) != 0u32 {
            let started = match self.txn_begin() {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            let of_r = self.cleanup_orphan_file(orphan_file_ino, &mut seen);
            match self.txn_finish(started, of_r) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        if self.sb_dirty || self.gd_dirty {
            match self.sync() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }
}

} // verus!
