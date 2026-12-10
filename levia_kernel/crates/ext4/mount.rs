// SPDX-License-Identifier: Apache-2.0
//! Filesystem mounting, statfs, label, and environment/timestamp helpers.

use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec;
use crate::jbd2;
use crate::raw::*;
use crate::superblock::{gd_csum_raw, gd_slice_bounds, sb_update_csum, Superblock};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- mount ------------------------------------------------------------------

    pub fn mount(disk: D) -> (res: Result<Self>)
        ensures
            res matches Ok(fs) ==> fs.wf(),
    {
        Self::mount_with_opts(disk, Ext4MountOpts::default())
    }

    pub fn mount_with_opts(disk: D, opts: Ext4MountOpts) -> (res: Result<Self>)
        ensures
            res matches Ok(fs) ==> fs.wf(),
            (opts.buffered_iomap && opts.data_mode == JournalDataMode::Journal)
                ==> (res matches Err(Error::Invalid)),
    {
        if opts.buffered_iomap {
            match opts.data_mode {
                JournalDataMode::Journal => return Err(Error::Invalid),
                _ => {}
            }
        }
        let mut sb = try_vec_zeroed(1024)?;
        match disk.read_at(1024, &mut sb) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let parsed = match Superblock::parse(&sb) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let disk_sz = disk.size_bytes();
        if parsed.block_size == 0
            || parsed.blocks_count > u64::MAX / (parsed.block_size as u64)
            || parsed.gdt_block > parsed.blocks_count
        {
            return Err(Error::Corrupt("ext4 geometry overflow"));
        }
        proof {
            assert((parsed.blocks_count as int) * (parsed.block_size as int) <= u64::MAX as int)
                by (nonlinear_arith)
                requires parsed.blocks_count <= u64::MAX / (parsed.block_size as u64), parsed.block_size > 0;
        }
        let fs_bytes = parsed.blocks_count * (parsed.block_size as u64);
        if disk_sz < fs_bytes {
            return Err(Error::Corrupt("ext4 geometry exceeds disk size"));
        }
        if parsed.gdt_alloc_bytes > 64usize * 1024usize * 1024usize {
            return Err(Error::NoMem);
        }
        let mut gdt_raw = try_vec_zeroed(parsed.gdt_alloc_bytes)?;
        proof {
            assert((parsed.gdt_block as int) * (parsed.block_size as int) <= (parsed.blocks_count as int) * (parsed.block_size as int))
                by (nonlinear_arith)
                requires parsed.gdt_block <= parsed.blocks_count, parsed.block_size > 0;
        }
        let gdt_off = parsed.gdt_block * (parsed.block_size as u64);
        if gdt_off > disk_sz || (parsed.gdt_alloc_bytes as u64) > disk_sz - gdt_off {
            return Err(Error::Corrupt("ext4 gdt exceeds disk size"));
        }
        match disk.read_at(gdt_off, &mut gdt_raw) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let gdt = try_slice_to_vec(&gdt_raw[..parsed.gdt_bytes])?;
        let errors_behavior = match opts.errors {
            Some(e) => e,
            None => errors_from_sb(&sb),
        };
        let init_fb = crate::superblock::sb_free_blocks(&sb);
        let init_fi = crate::superblock::sb_free_inodes(&sb);
        let gdt_committed = try_slice_to_vec(gdt.as_slice())?;
        let mut fs = Ext4 {
            disk,
            bs: parsed.block_size,
            sb,
            gdt,
            groups: parsed.groups,
            ipg: parsed.inodes_per_group,
            bpg: parsed.blocks_per_group,
            inode_size: parsed.inode_size,
            desc_size: parsed.desc_size,
            first_data_block: parsed.first_data_block,
            blocks_count: parsed.blocks_count,
            inodes_count: parsed.inodes_count,
            csum: parsed.csum,
            csum_seed: parsed.csum_seed,
            huge_file: parsed.huge_file,
            gdt_block: parsed.gdt_block,
            gd_dirty: false,
            sb_dirty: false,
            sb_committed_free_blocks: init_fb,
            sb_committed_free_inodes: init_fi,
            sb_other_dirty: false,
            gdt_committed,
            bm_committed: None,
            mounted_dirty: false,
            cache: jbd2::VMap::new(),
            cache_order: VecDeque::new(),
            cache_max_blocks: CACHE_BLOCKS,
            dirty_data: crate::jbd2_map::DirtyDataMap::new(),
            datasync_meta_dirty: jbd2::VSet::new(),
            dirty_bb_csum: jbd2::VSet::new(),
            dirty_ib_csum: jbd2::VSet::new(),
            dirty_gd_csum: jbd2::VSet::new(),
            dirty_dir_csum: jbd2::VMap::new(),
            dirty_inodes: jbd2::VSet::new(),
            inode_cache: jbd2::VMap::new(),
            dir_sort_cache: jbd2::VMap::new(),
            env: None,
            next_gen: 0x5eed,
            opts,
            errors_behavior,
            journal: None,
            active_txn: None,
            sb_snap_pool: alloc::vec::Vec::new(),
            gdt_snap_pool: alloc::vec::Vec::new(),
            blk_pool: alloc::vec::Vec::new(),
            last_dirty_ino: 0,
            last_datasync_ino: 0,
            trunc_reuse: None,
            prealloc: None,
            ino_rover: 0usize,
            blk_rover: 0u64,
            #[cfg(not(verus_keep_ghost))]
            read_fast_ino: 0u32,
            #[cfg(not(verus_keep_ghost))]
            read_fast_size: 0u64,
            #[cfg(not(verus_keep_ghost))]
            read_fast_atime: 0u64,
            #[cfg(not(verus_keep_ghost))]
            read_fast_ext_cnt: 0u8,
            #[cfg(not(verus_keep_ghost))]
            read_fast_exts: [(0u32, 0u32, 0u64); 4],
            #[cfg(not(verus_keep_ghost))]
            read_fast_pages: alloc::vec::Vec::new(),
            read_only: opts.read_only
                || (parsed.incompat & INCOMPAT_EXTENTS == 0)
                || (parsed.ro_compat & !SUPPORTED_RO_COMPAT != 0),
        };
        proof {
            crate::block_io::lemma_dirty_cache_empty_wf(
                &fs.dirty_data,
                &fs.datasync_meta_dirty,
                &fs.dirty_bb_csum,
                &fs.dirty_ib_csum,
                &fs.dirty_gd_csum,
                fs.bs,
                fs.first_data_block,
                fs.blocks_count,
            );
            Self::lemma_dir_sort_cache_empty_wf(fs.dir_sort_cache@, fs.bs);
        }
        if parsed.incompat & INCOMPAT_RECOVER != 0 {
            if parsed.ro_compat & !SUPPORTED_RO_COMPAT != 0 {
                return Err(Error::Unsupported("journal recovery requires supported ro_compat features"));
            }
            if opts.read_only {
                return Err(Error::Unsupported("dirty journal on read-only mount"));
            }
            // the journal first: it may hold newer copies of the descriptors
            match fs.recover_journal() {
                Ok(_) => {}
                Err(e) => return Err(e),
            }
            fs.cache_clear();
            let mut gdt_raw2 = vec![0u8; parsed.gdt_alloc_bytes];
            match fs.disk.read_at(gdt_off, &mut gdt_raw2) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            fs.gdt = slice_to_vec(&gdt_raw2[..parsed.gdt_bytes]);
            let mut sb2 = vec![0u8; 1024];
            match fs.disk.read_at(1024, &mut sb2) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let inc = le32(&sb2, SB_FEATURE_INCOMPAT) & !INCOMPAT_RECOVER;
            set32(&mut sb2, SB_FEATURE_INCOMPAT, inc);
            fs.sb = sb2;
            fs.sb_dirty = true;
            fs.sb_other_dirty = true;
            if !fs.read_only {
                fs.mounted_dirty = true;
            }
            match fs.sync() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        if parsed.csum {
            let mut g: usize = 0;
            while g < parsed.groups
                invariant
                    0 <= g <= parsed.groups,
                    fs.wf(),
                    fs.groups == parsed.groups,
                    !(opts.buffered_iomap && opts.data_mode == JournalDataMode::Journal),
                decreases parsed.groups - g,
            {
                let (s, e) = gd_slice_bounds(g, fs.groups, fs.desc_size, fs.gdt.len());
                let gd = &fs.gdt[s..e];
                if gd_csum_raw(fs.csum_seed, g, gd, fs.desc_size) != le16(gd, GD_CHECKSUM) {
                    return Err(Error::Corrupt("group descriptor checksum"));
                }
                g += 1;
            }
        }
        if !fs.read_only {
            let compat = le32(&fs.sb, SB_FEATURE_COMPAT);
            let jino = le32(&fs.sb, jbd2::SB_JOURNAL_INUM);
            if (compat & COMPAT_HAS_JOURNAL) != 0 && jino != 0 {
                match fs.init_journal_writer() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                let st = le16(&fs.sb, SB_STATE) & !EXT4_VALID_FS;
                let inc = le32(&fs.sb, SB_FEATURE_INCOMPAT) | INCOMPAT_RECOVER;
                set16(&mut fs.sb, SB_STATE, st);
                set32(&mut fs.sb, SB_FEATURE_INCOMPAT, inc);
                sb_update_csum(&mut fs.sb, fs.csum);
                match fs.disk.write_at(1024, &fs.sb) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                match fs.disk.flush() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                fs.mounted_dirty = true;
                fs.sb_committed_free_blocks = crate::superblock::sb_free_blocks(&fs.sb);
                fs.sb_committed_free_inodes = crate::superblock::sb_free_inodes(&fs.sb);
                fs.sb_other_dirty = false;
                fs.sb_dirty = false;
            }
            match fs.cleanup_orphans() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            if fs.groups > 0 {
                let (s0, e0) = gd_slice_bounds(0usize, fs.groups, fs.desc_size, fs.gdt.len());
                let fl0 = le16(&fs.gdt[s0..e0], GD_FLAGS);
                if (fl0 & BG_BLOCK_UNINIT) == 0 {
                    let bb0 = crate::superblock::gd_u64(
                        fs.gdt.as_slice(), 0usize, fs.groups, fs.desc_size,
                        GD_BLOCK_BITMAP_LO, GD_BLOCK_BITMAP_HI,
                    );
                    let _ = fs.read_block(bb0);
                }
            }
        }
        Ok(fs)
    }

    pub(crate) fn now_ns(&self) -> (i64, u32) {
        match &self.env {
            Some(e) => e.now_ns(),
            None => (0, 0),
        }
    }

    pub fn set_env<E: Ext4Env + 'static>(&mut self, env: Arc<E>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let e: Arc<dyn Ext4Env> = env;
        self.env = Some(e);
    }

    pub(crate) fn decode_str(&self, bytes: &[u8]) -> String {
        match &self.env {
            Some(e) => e.decode_utf8_lossy(bytes),
            None => decode_ascii_lossy(bytes),
        }
    }

    pub fn block_size(&self) -> usize { self.bs }
    pub fn disk(&self) -> &D { &self.disk }
    pub fn label(&self) -> String
        requires self.wf(),
    {
        let mut end: usize = 0;
        while end < 16
            invariant
                0 <= end <= 16,
                self.sb@.len() == 1024,
            decreases 16 - end,
        {
            if self.sb[0x78 + end] == 0 {
                break;
            }
            end += 1;
        }
        self.decode_str(&self.sb[0x78..0x78 + end])
    }

    /// (blocks, free blocks, inodes, free inodes), for statfs.
    pub fn statfs(&self) -> (u64, u64, u32, u32)
        requires self.wf(),
    {
        let fb0 = le32(&self.sb, SB_FREE_BLOCKS_LO) as u64 | (le32(&self.sb, SB_FREE_BLOCKS_HI) as u64) << 32;
        let fb = match self.prealloc {
            Some((_, _, r)) => fb0.saturating_add(r as u64),
            None => fb0,
        };
        (self.blocks_count, fb, le32(&self.sb, SB_INODES_COUNT), le32(&self.sb, SB_FREE_INODES))
    }

}

} // verus!
