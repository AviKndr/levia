// SPDX-License-Identifier: Apache-2.0
//! ext4, for Lane B (M5): read and write the filesystems avos boots with.
//!
//! Written against fs/ext4 rather than invented: the on-disk layouts are
//! `struct ext4_super_block`, `ext4_group_desc`, `ext4_inode`,
//! `ext4_extent_header` and `ext4_dir_entry_2`, and every checksum is the
//! C's recipe -- `ext4_superblock_csum`, `ext4_group_desc_csum`,
//! `ext4_inode_csum`, `ext4_dirblock_csum`, the extent tail -- because a C
//! kernel that mounts what this wrote verifies every one of them.
//!
//! What it is not, yet, and says so: no journal (writes go to their final
//! place, and `needs_recovery` is never set, so a crash mid-write can leave
//! the kind of inconsistency e2fsck repairs); no allocation from block
//! groups whose bitmaps were never initialised (`BLOCK_UNINIT`,
//! `INODE_UNINIT`) -- they are skipped; extent trees of depth two or more
//! are read but not grown into; directories it creates are linear, and one
//! it adds to that was hash-indexed is first de-indexed -- its index blocks
//! rewritten as empty, checksummed leaf blocks -- which leaves valid ext4
//! that the C kernel reads linearly. No indirect-block (ext2/3) files.
#![cfg_attr(not(test), no_std)]
extern crate alloc;
#[allow(unused_imports)]
use alloc::vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub mod crc32c;
pub mod htree;
mod jbd2;
mod jbd2_map;
mod jbd2_replay;
pub mod xattr;

mod balloc;
mod bfree;
mod bitmap;
mod block_io;
mod dir;
mod dir_htree;
mod dirblock;
mod dirblock_edit;
mod extent;
mod extent_leaf_ins;
mod extent_mutate;
mod extent_tree;
mod extent_vec;
mod fallocate;
mod file_read;
mod file_write;
mod ialloc;
mod ialloc_init;
mod inode;
mod journal_ckpt;
mod journal_ckpt_io;
mod journal_ops;
mod mount;
mod mount_sync;
mod namespace;
mod orphan;
mod raw;
mod rename;
mod superblock;
mod txn;
mod txn_finish;
mod xattr_ops;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;

#[allow(unused_imports)]
use crc32c::{crc32c, crc32c_u32_le, crc32c_zeros};

pub use bitmap::*;
pub use dirblock::*;
pub use extent::*;
pub use extent_vec::*;
pub use inode::*;
pub use raw::*;
pub use superblock::*;

#[allow(unused_imports)]
pub(crate) use bitmap::mark_blk_if_in_bg;
#[allow(unused_imports)]
pub(crate) use extent_vec::{apply_leaf_transform_op, leaf_extents_eq, LeafTransformOp};
#[allow(unused_imports)]
pub(crate) use inode::{encode_rdev_into, init_raw_inode, Inode};
#[allow(unused_imports)]
pub(crate) use raw::{
    set16, set32, slice_to_vec,
    BG_BLOCK_UNINIT, BG_INODE_UNINIT, BG_INODE_ZEROED, CACHE_BLOCKS, CACHE_BLOCKS_MIN, COMPAT_ORPHAN_FILE,
    COMPAT_SPARSE_SUPER2, EXT4_ORPHAN_BLOCK_MAGIC, EXT_MAGIC, GD_BLOCK_BITMAP_CSUM_HI,
    GD_BLOCK_BITMAP_CSUM_LO, GD_BLOCK_BITMAP_HI, GD_BLOCK_BITMAP_LO, GD_CHECKSUM, GD_FLAGS,
    GD_FREE_BLOCKS_HI, GD_FREE_BLOCKS_LO, GD_FREE_INODES_HI, GD_FREE_INODES_LO,
    GD_INODE_BITMAP_CSUM_HI, GD_INODE_BITMAP_CSUM_LO, GD_INODE_BITMAP_HI, GD_INODE_BITMAP_LO,
    GD_INODE_TABLE_HI, GD_INODE_TABLE_LO, GD_ITABLE_UNUSED_HI, GD_ITABLE_UNUSED_LO,
    GD_USED_DIRS_HI, GD_USED_DIRS_LO, GOOD_OLD_INODE_SIZE, IFLAG_EXTENTS, IFLAG_HUGE_FILE,
    IFLAG_INDEX, INODE_CACHE_MAX, I_ATIME, I_ATIME_EXTRA, I_BLOCK, I_BLOCKS_HI, I_BLOCKS_LO,
    I_CHECKSUM_HI, I_CHECKSUM_LO, I_CRTIME, I_CRTIME_EXTRA, I_CTIME, I_CTIME_EXTRA, I_DTIME,
    I_EXTRA_ISIZE, I_FILE_ACL_HI, I_FILE_ACL_LO, I_FLAGS, I_GENERATION, I_GID, I_GID_HI,
    I_LINKS, I_MODE, I_MTIME, I_MTIME_EXTRA, I_SIZE_HI, I_SIZE_LO, I_UID, I_UID_HI,
    SB_BACKUP_BGS, SB_BLOCKS_HI, SB_BLOCKS_LO, SB_BLOCKS_PER_GROUP, SB_CHECKSUM_SEED,
    SB_DEF_HASH_VERSION, SB_DESC_SIZE, SB_FEATURE_COMPAT, SB_FEATURE_INCOMPAT,
    SB_FEATURE_RO_COMPAT, SB_FIRST_DATA_BLOCK, SB_FIRST_INO, SB_FIRST_META_BG, SB_FLAGS,
    SB_FREE_BLOCKS_HI, SB_FREE_BLOCKS_LO, SB_FREE_INODES, SB_HASH_SEED, SB_INODES_COUNT,
    SB_INODES_PER_GROUP, SB_INODE_SIZE, SB_LAST_ORPHAN, SB_LOG_BLOCK_SIZE, SB_ORPHAN_FILE_INUM,
    SB_RESERVED_GDT_BLOCKS, SB_REV_LEVEL, SB_STATE, SB_UUID, SB_WTIME,
};

use alloc::collections::VecDeque;
use alloc::sync::Arc;
use alloc::vec::Vec;

verus! {

global size_of usize == 8;

pub struct Ext4<D: Disk> {
    pub(crate) disk: D,
    pub(crate) bs: usize,
    pub(crate) sb: Vec<u8>,
    pub(crate) gdt: Vec<u8>,
    pub(crate) groups: usize,
    pub(crate) ipg: u32,
    pub(crate) bpg: u32,
    pub(crate) inode_size: usize,
    pub(crate) desc_size: usize,
    pub(crate) first_data_block: u64,
    pub(crate) blocks_count: u64,
    pub(crate) inodes_count: u32,
    pub(crate) csum: bool,
    pub(crate) csum_seed: u32,
    pub(crate) huge_file: bool,
    pub(crate) gdt_block: u64,
    pub(crate) gd_dirty: bool,
    pub(crate) sb_dirty: bool,
    pub(crate) sb_committed_free_blocks: u64,
    pub(crate) sb_committed_free_inodes: u64,
    pub(crate) sb_other_dirty: bool,
    pub(crate) gdt_committed: Vec<u8>,
    pub(crate) bm_committed: Option<(u64, Arc<Vec<u8>>)>,
    pub(crate) mounted_dirty: bool,
    pub(crate) cache: jbd2::VMap<u64, (Option<Arc<Vec<u8>>>, bool)>,
    pub(crate) cache_order: VecDeque<u64>,
    pub(crate) cache_max_blocks: usize,
    pub(crate) dirty_data: crate::jbd2_map::DirtyDataMap,
    pub(crate) datasync_meta_dirty: jbd2::VSet<u32>,
    pub(crate) dirty_bb_csum: jbd2::VSet<u32>,
    pub(crate) dirty_ib_csum: jbd2::VSet<u32>,
    pub(crate) dirty_gd_csum: jbd2::VSet<u32>,
    pub(crate) dirty_dir_csum: jbd2::VMap<u64, u32>,
    pub(crate) dirty_inodes: jbd2::VSet<u32>,
    pub(crate) inode_cache: jbd2::VMap<u32, Inode>,
    pub(crate) dir_sort_cache: jbd2::VMap<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
    pub(crate) env: Option<Arc<dyn Ext4Env>>,
    pub(crate) next_gen: u32,
    pub(crate) opts: Ext4MountOpts,
    pub(crate) errors_behavior: ErrorsBehavior,
    pub(crate) journal: Option<jbd2::JournalWriter>,
    pub(crate) active_txn: Option<jbd2::ActiveTxn>,
    pub(crate) sb_snap_pool: Vec<u8>,
    pub(crate) gdt_snap_pool: Vec<u8>,
    pub(crate) blk_pool: Vec<Vec<u8>>,
    pub(crate) last_dirty_ino: u32,
    pub(crate) last_datasync_ino: u32,
    pub(crate) trunc_reuse: Option<(u32, u64, u64, u64)>,
    pub(crate) prealloc: Option<(u32, u64, u32)>,
    pub(crate) ino_rover: usize,
    pub(crate) blk_rover: u64,
    #[cfg(not(verus_keep_ghost))]
    pub(crate) read_fast_ino: u32,
    #[cfg(not(verus_keep_ghost))]
    pub(crate) read_fast_size: u64,
    #[cfg(not(verus_keep_ghost))]
    pub(crate) read_fast_atime: u64,
    #[cfg(not(verus_keep_ghost))]
    pub(crate) read_fast_ext_cnt: u8,
    #[cfg(not(verus_keep_ghost))]
    pub(crate) read_fast_exts: [(u32, u32, u64); 4],
    #[cfg(not(verus_keep_ghost))]
    pub(crate) read_fast_pages: Vec<Option<Arc<Vec<u8>>>>,
    pub read_only: bool,
}


impl<D: Disk> Ext4<D> {
    pub closed spec fn spec_read_only(&self) -> bool {
        self.read_only
    }

    pub fn is_read_only(&self) -> (ro: bool)
        ensures
            ro == self.spec_read_only(),
    {
        self.read_only
    }

    pub(crate) closed spec fn spec_map_bs_ok(m: Map<u64, Vec<u8>>, bs: usize) -> bool {
        forall|b: u64| m.contains_key(b) ==> (#[trigger] m[b])@.len() == bs
    }

    pub(crate) closed spec fn spec_arc_map_bs_ok(m: Map<u64, Arc<Vec<u8>>>, bs: usize) -> bool {
        forall|b: u64| m.contains_key(b) ==> (*#[trigger] m[b])@.len() == bs
    }

    pub open spec fn spec_sorted_dir_ents_ok(ents: Seq<(usize, u32, usize, u8)>, bs: usize) -> bool {
        forall|k: int| 0 <= k < ents.len() ==> ({
            let ent = #[trigger] ents[k];
            ent.1 != 0u32 && ent.2 > 0usize && ent.2 <= 255usize && ent.0 + 8 + ent.2 <= bs
        })
    }

    pub(crate) closed spec fn spec_dir_sort_cache_wf(
        m: Map<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
        bs: usize,
    ) -> bool {
        forall|b: u64| m.contains_key(b) ==>
            Self::spec_sorted_dir_ents_ok((*#[trigger] m[b].1)@, bs)
    }

    pub(crate) proof fn lemma_dir_sort_cache_empty_wf(
        m: Map<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
        bs: usize,
    )
        requires m == Map::<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>::empty(),
        ensures Self::spec_dir_sort_cache_wf(m, bs),
    {
    }

    pub(crate) proof fn lemma_dir_sort_cache_remove_wf(
        old_m: Map<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
        new_m: Map<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
        k: u64,
        bs: usize,
    )
        requires
            Self::spec_dir_sort_cache_wf(old_m, bs),
            new_m == old_m.remove(k),
        ensures
            Self::spec_dir_sort_cache_wf(new_m, bs),
    {
    }

    pub(crate) proof fn lemma_dir_sort_cache_insert_wf(
        old_m: Map<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
        new_m: Map<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
        k: u64,
        v: (bool, Arc<Vec<(usize, u32, usize, u8)>>),
        bs: usize,
    )
        requires
            Self::spec_dir_sort_cache_wf(old_m, bs),
            new_m == old_m.insert(k, v),
            Self::spec_sorted_dir_ents_ok((*v.1)@, bs),
        ensures
            Self::spec_dir_sort_cache_wf(new_m, bs),
    {
    }

    pub(crate) proof fn lemma_dir_sort_cache_get_ok(
        m: Map<u64, (bool, Arc<Vec<(usize, u32, usize, u8)>>)>,
        k: u64,
        v: (bool, Arc<Vec<(usize, u32, usize, u8)>>),
        bs: usize,
    )
        requires
            Self::spec_dir_sort_cache_wf(m, bs),
            m.contains_key(k),
            v == m[k],
        ensures
            Self::spec_sorted_dir_ents_ok((*v.1)@, bs),
    {
    }

    pub(crate) closed spec fn spec_journal_wf(j: &jbd2::JournalWriter) -> bool {
        j.first < j.maxlen
            && j.used_blks <= j.maxlen - j.first
            && (j.maxlen as usize) <= j.map@.len()
            && j.map@.len() > 0
            && j.jsb@.len() >= 1024
            && j.head < j.maxlen
            && j.tail < j.maxlen
            && j.pending.meta_blocks.wf()
            && j.pending.revokes.wf()
            && j.pending.alloced_blocks.wf()
            && j.pending.freed_blocks.wf()
            && (forall|ci: int| 0 <= ci < j.committed@.len() ==> (#[trigger] j.committed@[ci]).home_blocks.wf())
    }

    pub closed spec fn spec_same_geom(&self, other: &Self) -> bool {
        self.bs == other.bs
            && self.groups == other.groups
            && self.bpg == other.bpg
            && self.ipg == other.ipg
            && self.inode_size == other.inode_size
            && self.desc_size == other.desc_size
            && self.first_data_block == other.first_data_block
            && self.blocks_count == other.blocks_count
            && self.inodes_count == other.inodes_count
            && self.csum == other.csum
            && self.csum_seed == other.csum_seed
            && self.huge_file == other.huge_file
            && self.gdt_block == other.gdt_block
    }

    pub(crate) closed spec fn spec_same_layout(&self, other: &Self) -> bool {
        self.spec_same_geom(other)
            && self.sb@ == other.sb@
            && self.gdt@ == other.gdt@
            && self.journal == other.journal
            && self.active_txn.is_some() == other.active_txn.is_some()
            && match (self.active_txn, other.active_txn) {
                (Some(a), Some(b)) =>
                    a.alloced_blocks@ == b.alloced_blocks@
                    && a.freed_blocks@ == b.freed_blocks@,
                _ => true,
            }
    }

    pub closed spec fn wf(&self) -> bool {
        spec_is_valid_block_size(self.bs)
            && 1024 <= self.bs && self.bs <= 65536
            && spec_is_pow2_u64(self.bs as u64)
            && self.bpg > 0 && (self.bpg as usize) <= 8 * self.bs
            && self.ipg > 0 && (self.ipg as usize) <= 8 * self.bs
            && 128 <= self.inode_size && self.inode_size <= self.bs
            && (self.inode_size == 128usize || self.inode_size >= 256usize)
            && spec_is_pow2_u64(self.inode_size as u64)
            && (self.bs % self.inode_size) == 0
            && 32 <= self.desc_size && self.desc_size <= self.bs
            && (self.desc_size == 32usize || self.desc_size >= 64usize)
            && spec_is_pow2_u64(self.desc_size as u64)
            && (self.bs % self.desc_size) == 0
            && self.blocks_count > self.first_data_block
            && self.first_data_block < u64::MAX
            && self.gdt_block == self.first_data_block + 1
            && (self.blocks_count as int) * (self.bs as int) <= u64::MAX as int
            && self.groups > 0
            && (self.groups as int - 1) * (self.bpg as int)
                < (self.blocks_count as int) - (self.first_data_block as int)
            && (self.blocks_count as int) - (self.first_data_block as int)
                <= (self.groups as int) * (self.bpg as int)
            && self.inodes_count > 0
            && (self.inodes_count as int) <= (self.groups as int) * (self.ipg as int)
            && self.sb@.len() == 1024
            && self.gdt@.len() == self.groups * self.desc_size
            && (self.gdt@.len() as int) + (self.bs as int) <= (usize::MAX as int)
            && self.groups <= usize::MAX / 32usize
            && self.cache.wf()
            && self.cache_max_blocks >= CACHE_BLOCKS_MIN
            && crate::block_io::spec_dirty_cache_wf(
                &self.dirty_data,
                &self.datasync_meta_dirty,
                &self.dirty_bb_csum,
                &self.dirty_ib_csum,
                &self.dirty_gd_csum,
                self.bs,
                self.first_data_block,
                self.blocks_count,
            )
            && self.dirty_dir_csum.wf()
            && self.dirty_inodes.wf()
            && self.inode_cache.wf()
            && self.dir_sort_cache.wf()
            && Self::spec_dir_sort_cache_wf(self.dir_sort_cache@, self.bs)
            && (forall|k: int| 0 <= k < self.blk_pool@.len() ==> (#[trigger] self.blk_pool@[k])@.len() == self.bs)
            && (forall|b: u64| self.cache@.contains_key(b) ==> match (#[trigger] self.cache@[b]).0 {
                Some(a) => (*a)@.len() == self.bs,
                None => false,
            })
            && (forall|i: u32| self.inode_cache@.contains_key(i) ==> (#[trigger] self.inode_cache@[i]).raw@.len() == self.inode_size && self.inode_cache@[i].valid())
            && match self.active_txn {
                Some(t) => t.meta_blocks.wf()
                    && t.revokes.wf()
                    && t.alloced_blocks.wf()
                    && t.freed_blocks.wf()
                    && Self::spec_map_bs_ok(t.meta_blocks@, self.bs)
                    && t.sb_snap@.len() == 1024
                    && t.gdt_snap@.len() == self.gdt@.len(),
                None => true,
            }
            && match self.journal {
                Some(j) => Self::spec_journal_wf(&j)
                    && Self::spec_arc_map_bs_ok(j.pending.meta_blocks@, self.bs),
                None => true,
            }
    }

}

} // verus!
