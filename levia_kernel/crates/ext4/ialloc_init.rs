// SPDX-License-Identifier: Apache-2.0
//! Inode table zeroing and uninitialized inode bitmap initialization.

use alloc::vec;
use alloc::vec::Vec;
use crate::raw::*;
use crate::superblock::{
    gd_set_u32, gd_slice_bounds, gd_store_bitmap_csum, gd_u64, gd_update_csum, inode_table_blocks,
    mark_bitmap_end_verified,
};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    pub(crate) fn zero_inode_table(&mut self, g: usize) -> (res: Result<()>)
        requires
            old(self).wf(),
            g < old(self).groups,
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
            final(self).gdt@.len() == old(self).gdt@.len(),
            final(self).journal == old(self).journal,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
            match (final(self).active_txn, old(self).active_txn) {
                (Some(a), Some(b)) => a.alloced_blocks@ == b.alloced_blocks@ && a.freed_blocks@ == b.freed_blocks@,
                _ => true,
            },
    {
        let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
        if (le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & BG_INODE_ZEROED) == 0 {
            let it = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_INODE_TABLE_LO, GD_INODE_TABLE_HI);
            let itb = inode_table_blocks(self.ipg, self.inode_size, self.bs);
            let zero = vec![0u8; self.bs];
            let mut j: u64 = 0;
            while j < (itb as u64)
                invariant
                    0 <= j <= (itb as u64),
                    zero@.len() == self.bs,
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
                    self.gdt@.len() == old(self).gdt@.len(),
                    self.journal == old(self).journal,
                    self.active_txn.is_some() == old(self).active_txn.is_some(),
                    self.active_txn.is_some() ==> (
                        self.active_txn.unwrap().alloced_blocks@ == old(self).active_txn.unwrap().alloced_blocks@
                        && self.active_txn.unwrap().freed_blocks@ == old(self).active_txn.unwrap().freed_blocks@
                    ),
                decreases (itb as u64) - j,
            {
                if it > u64::MAX - j {
                    return Err(Error::Corrupt("inode table overflow"));
                }
                let b = it + j;
                match self.write_block(b, zero.as_slice()) {
                    Ok(()) => {}
                    Err(er) => return Err(er),
                }
                j += 1;
            }
            if self.dirty_inodes.is_empty() {
                self.inode_cache.clear();
                #[cfg(not(verus_keep_ghost))]
                { self.read_fast_ino = 0u32; }
            }
            let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
            let f = le16(&self.gdt.as_slice()[s..e], GD_FLAGS) | BG_INODE_ZEROED;
            set16(self.gdt.as_mut_slice(), s + GD_FLAGS, f);
        }
        Ok(())
    }

    pub(crate) fn init_inode_bitmap(&mut self, g: usize) -> (res: Result<Vec<u8>>)
        requires
            old(self).wf(),
            g < old(self).groups,
        ensures
            final(self).wf(),
            res matches Ok(bm) ==> bm@.len() == final(self).bs,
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
            final(self).gdt@.len() == old(self).gdt@.len(),
            final(self).journal == old(self).journal,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
            match (final(self).active_txn, old(self).active_txn) {
                (Some(a), Some(b)) => a.alloced_blocks@ == b.alloced_blocks@ && a.freed_blocks@ == b.freed_blocks@,
                _ => true,
            },
    {
        if g == 0 {
            return Err(Error::Corrupt("inode bitmap for bg 0 uninitialized"));
        }
        let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
        if (le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & BG_BLOCK_UNINIT) != 0 {
            match self.init_block_bitmap(g) {
                Ok(_) => {}
                Err(er) => return Err(er),
            }
        }
        let mut bm = vec![0u8; self.bs];
        mark_bitmap_end_verified(self.ipg as usize, bm.as_mut_slice());
        match self.zero_inode_table(g) {
            Ok(()) => {}
            Err(er) => return Err(er),
        }
        let ib = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_INODE_BITMAP_LO, GD_INODE_BITMAP_HI);
        match self.write_block(ib, bm.as_slice()) {
            Ok(()) => {}
            Err(er) => return Err(er),
        }
        let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
        let f = le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & !BG_INODE_UNINIT;
        set16(self.gdt.as_mut_slice(), s + GD_FLAGS, f);
        gd_set_u32(self.gdt.as_mut_slice(), g, self.groups, self.desc_size, GD_ITABLE_UNUSED_LO, GD_ITABLE_UNUSED_HI, self.ipg);
        gd_store_bitmap_csum(
            self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size,
            bm.as_slice(), self.bpg, self.ipg, false,
        );
        gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
        self.gd_dirty = true;
        Ok(bm)
    }
}

} // verus!
