// SPDX-License-Identifier: Apache-2.0
//! Block freeing and bitmap/group descriptor updates.

use alloc::sync::Arc;
use crate::bitmap::bitmap_clear_range;
use crate::raw::*;
use crate::superblock::{
    block_group_and_bit, gd_set_u32, gd_store_bitmap_csum, gd_u32, gd_u64, gd_update_csum,
    sb_add_free_blocks_raw,
};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    #[verifier::rlimit(40)]
    pub(crate) fn free_blocks_run(&mut self, start_b: u64, count: u32, is_metadata: bool) -> (res: Result<()>)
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
            final(self).journal == old(self).journal,
            final(self).spec_same_geom(old(self)),
    {
        if count == 0 {
            return Ok(());
        }
        let end_ok = match start_b.checked_add(count as u64) {
            Some(end) => end <= self.blocks_count,
            None => false,
        };
        if start_b < self.first_data_block || !end_ok {
            return Err(Error::Corrupt("free_block out of bounds"));
        }
        let mut cur = start_b;
        let mut rem = count as usize;
        let need_revoke = is_metadata || self.opts.data_mode == JournalDataMode::Journal;
        while rem > 0
            invariant
                rem >= 0,
                self.wf(),
                self.spec_same_geom(old(self)),
                self.bs == old(self).bs,
                self.groups == old(self).groups,
                self.bpg == old(self).bpg,
                self.ipg == old(self).ipg,
                self.inode_size == old(self).inode_size,
                self.desc_size == old(self).desc_size,
                self.first_data_block == old(self).first_data_block,
                self.blocks_count == old(self).blocks_count,
                self.inodes_count == old(self).inodes_count,
                self.journal == old(self).journal,
                rem > 0 ==> (self.first_data_block <= cur && cur + (rem as u64) <= self.blocks_count),
            decreases rem,
        {
            let (g, bit) = block_group_and_bit(cur, self.first_data_block, self.blocks_count, self.bpg, self.groups, self.bs);
            proof {
                assert((g as int) * (self.bpg as int) <= ((self.groups as int) - 1) * (self.bpg as int))
                    by (nonlinear_arith)
                    requires g < self.groups, self.bpg > 0;
            }
            let base = self.first_data_block + (g as u64) * (self.bpg as u64);
            let rem_b = self.blocks_count - base;
            let limit64 = if rem_b < (self.bpg as u64) { rem_b } else { self.bpg as u64 };
            let limit = limit64 as usize;
            if bit >= limit {
                return Err(Error::Corrupt("free_block bit beyond group limit"));
            }
            let take = if rem < (limit - bit) { rem } else { limit - bit };
            let bb = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_BLOCK_BITMAP_LO, GD_BLOCK_BITMAP_HI);
            let mut bm = match self.read_block(bb) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if self.journal.is_some() && self.bm_committed.is_none() {
                let not_active = match &self.active_txn {
                    Some(t) => !t.meta_blocks.contains_key(&bb),
                    None => true,
                };
                let not_pending = match &self.journal {
                    Some(j) => !j.pending.meta_blocks.contains_key(&bb),
                    None => false,
                };
                if not_active && not_pending {
                    self.bm_committed = Some((bb, Arc::new(slice_to_vec(bm.as_slice()))));
                }
            }
            match bitmap_clear_range(bm.as_mut_slice(), bit, take) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && g <= (u32::MAX as usize);
            if !defer_csum {
                gd_store_bitmap_csum(
                    self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size,
                    bm.as_slice(), self.bpg, self.ipg, true,
                );
            }
            match self.write_block_owned(bb, bm) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let f = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_FREE_BLOCKS_LO, GD_FREE_BLOCKS_HI);
            gd_set_u32(
                self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                GD_FREE_BLOCKS_LO, GD_FREE_BLOCKS_HI, f.saturating_add(take as u32),
            );
            if defer_csum {
                self.mark_bb_csum_dirty(g as u32);
            } else {
                gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
            }
            self.gd_dirty = true;
            sb_add_free_blocks_raw(self.sb.as_mut_slice(), take as i64);
            self.sb_dirty = true;
            let mut x: u64 = 0;
            while x < (take as u64)
                invariant
                    0 <= x <= (take as u64),
                    cur + (take as u64) <= self.blocks_count <= u64::MAX,
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.bs == old(self).bs,
                    self.groups == old(self).groups,
                    self.bpg == old(self).bpg,
                    self.ipg == old(self).ipg,
                    self.inode_size == old(self).inode_size,
                    self.desc_size == old(self).desc_size,
                    self.first_data_block == old(self).first_data_block,
                    self.blocks_count == old(self).blocks_count,
                    self.inodes_count == old(self).inodes_count,
                    self.journal == old(self).journal,
                decreases (take as u64) - x,
            {
                let p = cur + x;
                self.cache_remove(p);
                if let Some(ref mut txn) = self.active_txn {
                    txn.meta_blocks.remove(&p);
                    txn.freed_blocks.insert(p);
                    if need_revoke && !txn.alloced_blocks.contains(&p) {
                        txn.revokes.insert(p);
                    }
                }
                x += 1;
            }
            if self.opts.discard {
                proof {
                    assert((cur as int) * (self.bs as int) <= (self.blocks_count as int) * (self.bs as int))
                        by (nonlinear_arith)
                        requires cur < self.blocks_count, self.bs > 0;
                    assert((take as int) * (self.bs as int) <= (self.blocks_count as int) * (self.bs as int))
                        by (nonlinear_arith)
                        requires (take as int) <= (self.blocks_count as int), self.bs > 0;
                }
                let off = cur * (self.bs as u64);
                let len = (take as u64) * (self.bs as u64);
                if let Some(ref mut txn) = self.active_txn {
                    txn.discard_ranges.push((off, len));
                } else {
                    let _ = self.disk.discard(off, len);
                }
            }
            cur += take as u64;
            rem -= take;
        }
        Ok(())
    }

    pub(crate) fn free_block(&mut self, b: u64) -> (res: Result<()>)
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
            final(self).journal == old(self).journal,
            final(self).spec_same_geom(old(self)),
    {
        self.free_blocks_run(b, 1u32, false)
    }
}

} // verus!
