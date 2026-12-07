// SPDX-License-Identifier: Apache-2.0
//! Namespace operations: create, mkdir, symlink, link, unlink, rmdir, rename, chmod/chown/utimes, tmpfile.

use alloc::vec;
use crate::dirblock::{dir_dec_links_val, dir_inc_links_val, dirblock_init_new_dir, nondir_inc_links_val};
use crate::inode::{encode_rdev_into, init_raw_inode, Inode};
use crate::raw::*;
use crate::xattr::{xattr_block_parse_header, xattr_block_set_refcount};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- namespace operations ------------------------------------------------------

    pub(crate) fn new_inode(&mut self, parent: u32, mode: u16, dir: bool) -> (res: Result<Inode>)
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
            res matches Ok(ind) ==> ind.valid() && ind.raw@.len() == final(self).inode_size && 1u32 <= ind.ino && ind.ino <= final(self).inodes_count,
    {
        let ino = match self.alloc_inode(parent, dir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let (now_sec, now_nsec) = self.now_ns();
        self.next_gen = self.next_gen.wrapping_mul(1103515245u32).wrapping_add(12345u32);
        let raw = init_raw_inode(self.inode_size, mode, now_sec, now_nsec, dir, self.next_gen);
        Ok(Inode { ino, raw })
    }

    pub(crate) fn drop_new_inode<T>(&mut self, mut ind: Inode, err: Error) -> (res: Result<T>)
        requires
            old(self).wf(),
            ind.valid(),
            ind.raw@.len() == old(self).inode_size,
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
        if self.active_txn.is_none() {
            set16(ind.raw.as_mut_slice(), I_LINKS, 0u16);
            let _ = self.write_inode(&mut ind);
            let _ = self.destroy(ind.ino);
        }
        Err(err)
    }

    pub fn create(&mut self, parent: u32, name: &str, mode: u16) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.create_node(parent, name, mode, 0u32);
        if let Ok(ino) = r {
            self.mark_datasync_meta_dirty(ino);
        }
        r
    }

    pub(crate) fn create_node_inner(&mut self, parent: u32, name: &str, mode: u16, rdev: u32, skip_exists: bool) -> (res: Result<u32>)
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
        let mut dir = match self.read_inode(parent) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !dir.is_dir() { return Err(Error::NotDir); }
        if (dir.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        if !skip_exists && self.lookup_in_dir(&dir, name.as_bytes()).is_ok() { return Err(Error::Exists); }
        let mut ind = match self.new_inode(parent, mode, false) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (mode & S_IFMT) == S_IFCHR || (mode & S_IFMT) == S_IFBLK {
            encode_rdev_into(ind.raw.as_mut_slice(), rdev);
        }
        if let Err(e) = self.add_entry(&mut dir, name, ind.ino, ftype_of_mode(mode)) {
            return self.drop_new_inode(ind, e);
        }
        if let Err(e) = self.write_inode_deferred(&mut ind) {
            return Err(e);
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        dir.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        dir.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode_deferred(&mut dir) {
            Ok(()) => Ok(ind.ino),
            Err(e) => Err(e),
        }
    }

    pub fn create_node(&mut self, parent: u32, name: &str, mode: u16, rdev: u32) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if (mode & S_IFMT) == S_IFDIR {
            return self.mkdir(parent, name, mode);
        }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.create_node_inner(parent, name, mode, rdev, false);
        self.txn_finish(started, r)
    }

    /// Create a non-directory node when caller's coherent dcache already confirmed `name` is absent.
    pub fn create_node_unchecked_absent(&mut self, parent: u32, name: &str, mode: u16, rdev: u32) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if (mode & S_IFMT) == S_IFDIR {
            return self.mkdir(parent, name, mode);
        }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.create_node_inner(parent, name, mode, rdev, true);
        self.txn_finish(started, r)
    }

    pub(crate) fn init_new_dir(&mut self, d: &mut Inode, parent: u32) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(d).valid(),
            old(d).raw@.len() == old(self).inode_size,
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
            final(d).ino == old(d).ino,
            final(d).raw@.len() == final(self).inode_size,
    {
        let goal = self.goal_for_inode(d);
        let b = match self.alloc_mapped(d, 0u32, goal) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let blk = dirblock_init_new_dir(d.seed(self.csum_seed), self.bs, self.csum, d.ino, parent);
        match self.write_block(b, blk.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        d.set_size(self.bs as u64);
        self.write_inode(d)
    }

    pub(crate) fn mkdir_inner(&mut self, parent: u32, name: &str, mode: u16) -> (res: Result<u32>)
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
        let mut pdir = match self.read_inode(parent) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !pdir.is_dir() { return Err(Error::NotDir); }
        if (pdir.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        if self.lookup_bytes(parent, name.as_bytes()).is_ok() { return Err(Error::Exists); }
        let ro = le32(self.sb.as_slice(), SB_FEATURE_RO_COMPAT);
        let next_links = match dir_inc_links_val(pdir.links(), ro) {
            Ok(l) => l,
            Err(e) => return Err(e),
        };
        let mut d = match self.new_inode(parent, S_IFDIR | (mode & 0o7777u16), true) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let r = match self.init_new_dir(&mut d, parent) {
            Ok(()) => self.add_entry(&mut pdir, name, d.ino, 2u8),
            Err(e) => Err(e),
        };
        if let Err(e) = r {
            return self.drop_new_inode(d, e);
        }
        set16(pdir.raw.as_mut_slice(), I_LINKS, next_links);
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        pdir.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        pdir.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut pdir) {
            Ok(()) => Ok(d.ino),
            Err(e) => Err(e),
        }
    }

    pub fn mkdir(&mut self, parent: u32, name: &str, mode: u16) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.mkdir_inner(parent, name, mode);
        self.txn_finish(started, r)
    }

    pub(crate) fn symlink_inner(&mut self, parent: u32, name: &str, target: &str) -> (res: Result<u32>)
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
        let mut dir = match self.read_inode(parent) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !dir.is_dir() { return Err(Error::NotDir); }
        if (dir.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        if self.lookup_in_dir(&dir, name.as_bytes()).is_ok() { return Err(Error::Exists); }
        let tbytes = target.as_bytes();
        if tbytes.len() >= self.bs { return Err(Error::NameTooLong); }
        let mut ind = match self.new_inode(parent, S_IFLNK | 0o777u16, false) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let r = if tbytes.len() < 60usize {
            set32(ind.raw.as_mut_slice(), I_FLAGS, 0u32);
            let mut rbuf = vec![0u8; 60usize];
            copy_bytes_at(rbuf.as_mut_slice(), 0usize, tbytes);
            ind.copy_to_root(rbuf.as_slice());
            ind.set_size(tbytes.len() as u64);
            self.write_inode(&mut ind)
        } else {
            self.init_symlink_block(&mut ind, tbytes)
        };
        let r2 = match r {
            Ok(()) => self.add_entry(&mut dir, name, ind.ino, 7u8),
            Err(e) => Err(e),
        };
        if let Err(e) = r2 {
            return self.drop_new_inode(ind, e);
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        dir.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        dir.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut dir) {
            Ok(()) => Ok(ind.ino),
            Err(e) => Err(e),
        }
    }

    pub fn symlink(&mut self, parent: u32, name: &str, target: &str) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.symlink_inner(parent, name, target);
        self.txn_finish(started, r)
    }

    pub(crate) fn init_symlink_block(&mut self, ind: &mut Inode, target: &[u8]) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
            target@.len() <= old(self).bs,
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
        let goal = self.goal_for_inode(ind);
        let p = match self.alloc_mapped(ind, 0u32, goal) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let mut blk = vec![0u8; self.bs];
        copy_bytes_at(blk.as_mut_slice(), 0usize, target);
        match self.write_block(p, blk.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        ind.set_size(target.len() as u64);
        self.write_inode(ind)
    }

    pub(crate) fn link_inner(&mut self, ino: u32, parent: u32, name: &str) -> (res: Result<()>)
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
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        if (ind.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32 { return Err(Error::Invalid); }
        let next_links = match nondir_inc_links_val(ind.links()) {
            Ok(l) => l,
            Err(e) => return Err(e),
        };
        let mut dir = match self.read_inode(parent) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !dir.is_dir() { return Err(Error::NotDir); }
        if (dir.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        if self.lookup_in_dir(&dir, name.as_bytes()).is_ok() { return Err(Error::Exists); }
        match self.add_entry(&mut dir, name, ino, ftype_of_mode(ind.mode())) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        dir.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        dir.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut dir) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        set16(ind.raw.as_mut_slice(), I_LINKS, next_links);
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(&mut ind)
    }

    pub fn link(&mut self, ino: u32, parent: u32, name: &str) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.link_inner(ino, parent, name);
        self.txn_finish(started, r)
    }

    pub(crate) fn unlink_inner_ex(&mut self, parent: u32, name: &str, evict_if_unlinked: bool) -> (res: Result<u32>)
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
        let mut dir = match self.read_inode(parent) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (dir.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32 { return Err(Error::Invalid); }
        let ino = match self.lookup_in_dir(&dir, name.as_bytes()) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        if (ind.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32 { return Err(Error::Invalid); }
        match self.remove_entry(&mut dir, name) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        dir.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        dir.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode_deferred(&mut dir) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let l = ind.links().saturating_sub(1u16);
        set16(ind.raw.as_mut_slice(), I_LINKS, l);
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        if let Some((r_ino, _, _, _)) = self.trunc_reuse {
            if r_ino == ino {
                self.trunc_reuse = None;
            }
        }
        if l == 0u16 && evict_if_unlinked {
            match self.destroy_inode_direct(&mut ind) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            return Ok(ino);
        }
        match self.write_inode_deferred(&mut ind) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if l == 0u16 {
            match self.orphan_link(ino, true) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(ino)
    }

    pub fn unlink(&mut self, parent: u32, name: &str) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.unlink_ex(parent, name, false)
    }

    /// Unlink `name` from `parent`. When `evict_if_unlinked` is true and link count
    /// drops to 0 (file not open), frees data blocks and the inode inside the same
    /// atomic JBD2 transaction without an orphan-list link/unlink round-trip.
    pub fn unlink_ex(&mut self, parent: u32, name: &str, evict_if_unlinked: bool) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.unlink_inner_ex(parent, name, evict_if_unlinked);
        self.txn_finish(started, r)
    }

    pub(crate) fn rmdir_noevict_inner(&mut self, parent: u32, name: &str) -> (res: Result<u32>)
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
        let mut pdir = match self.read_inode(parent) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (pdir.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32 { return Err(Error::Invalid); }
        let ino = match self.lookup_bytes(parent, name.as_bytes()) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let mut d = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !d.is_dir() { return Err(Error::NotDir); }
        if (d.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32 { return Err(Error::Invalid); }
        let empty = match self.dir_is_empty(&d) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        if !empty { return Err(Error::NotEmpty); }
        match self.remove_entry(&mut pdir, name) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        let ro = le32(self.sb.as_slice(), SB_FEATURE_RO_COMPAT);
        let next_links = dir_dec_links_val(pdir.links(), ro);
        set16(pdir.raw.as_mut_slice(), I_LINKS, next_links);
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        pdir.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        pdir.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut pdir) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        set16(d.raw.as_mut_slice(), I_LINKS, 0u16);
        d.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut d) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        match self.orphan_link(ino, true) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        Ok(ino)
    }

    pub fn rmdir_noevict(&mut self, parent: u32, name: &str) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.rmdir_noevict_inner(parent, name);
        self.txn_finish(started, r)
    }

    pub(crate) fn rmdir_inner(&mut self, parent: u32, name: &str) -> (res: Result<()>)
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
        let ino = match self.rmdir_noevict_inner(parent, name) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        self.destroy(ino)
    }

    pub fn rmdir(&mut self, parent: u32, name: &str) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.rmdir_inner(parent, name);
        self.txn_finish(started, r)
    }

    pub fn evict(&mut self, ino: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.read_inode(ino);
        let ind = match self.check_err(r) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.links() != 0u16 { return Ok(()); }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let dr = self.destroy(ino);
        self.txn_finish(started, dr)
    }

    pub(crate) fn destroy_inode_direct(&mut self, ind: &mut Inode) -> (res: Result<()>)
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
            final(ind).raw@.len() == old(ind).raw@.len(),
    {
        let ino = ind.ino;
        let dir = ind.is_dir();
        let fs64 = (le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0u32;
        let acl = ind.file_acl(fs64);
        if acl != 0u64 {
            let mut blk = match self.read_block(acl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let refc = match xattr_block_parse_header(blk.as_slice(), self.bs, acl, self.csum_seed, self.csum) {
                Ok(c) => c,
                Err(e) => return Err(e),
            };
            if refc > 1u32 {
                xattr_block_set_refcount(blk.as_mut_slice(), self.bs, acl, self.csum_seed, self.csum, refc - 1u32);
                match self.write_block_owned(acl, blk) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            } else {
                match self.free_blocks_run(acl, 1u32, true) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            ind.set_file_acl(fs64, 0u64);
            self.add_blocks512(ind, -1i64);
        }
        let fast_symlink = (ind.mode() & S_IFMT) == S_IFLNK && !ind.uses_extents();
        if !fast_symlink {
            match self.release_blocks(ind, 0u32) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        ind.set_size(0u64);
        let (sec, _) = self.now_ns();
        let sec32 = sec as u32;
        let wtime = le32(self.sb.as_slice(), SB_WTIME);
        let dtime = if sec32 != 0u32 {
            sec32
        } else if wtime > 0x6000_0000u32 {
            wtime
        } else {
            0x6000_0000u32
        };
        set32(ind.raw.as_mut_slice(), I_DTIME, dtime);
        match self.free_inode(ino, dir) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        self.write_inode_deferred(ind)
    }

    pub(crate) fn destroy(&mut self, ino: u32) -> (res: Result<()>)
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
        if self.dirty_inodes.contains(&ino) {
            let flush_opt = match self.inode_cache.get(&ino) {
                Some(c) => Some(c.clone_inode()),
                None => None,
            };
            if let Some(mut ind_f) = flush_opt {
                let _ = self.write_inode(&mut ind_f);
            }
        }
        let _ = self.orphan_link(ino, false);
        self.dirty_inodes.remove(&ino);
        if self.last_dirty_ino == ino {
            self.last_dirty_ino = 0;
        }
        self.inode_cache.remove(&ino);
        #[cfg(not(verus_keep_ghost))]
        {
            if self.read_fast_ino == ino {
                self.read_fast_ino = 0u32;
            }
        }
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        self.destroy_inode_direct(&mut ind)
    }

    pub(crate) fn set_mode_inner(&mut self, ino: u32, mode: u16) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        let m = (ind.mode() & S_IFMT) | (mode & 0o7777u16);
        set16(ind.raw.as_mut_slice(), I_MODE, m);
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(&mut ind)
    }

    pub fn set_mode(&mut self, ino: u32, mode: u16) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.opts.defer_commit
            && self.journal.is_some()
            && self.active_txn.is_none()
            && (self.inode_cache.len() < INODE_CACHE_MAX || self.inode_cache.contains_key(&ino))
        {
            if let Err(e) = self.check_writable_mut() {
                return self.check_err(Err(e));
            }
            let mut ind = match self.read_inode(ino) {
                Ok(i) => i,
                Err(e) => return self.check_err(Err(e)),
            };
            if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 {
                return self.check_err(Err(Error::Invalid));
            }
            let m = (ind.mode() & S_IFMT) | (mode & 0o7777u16);
            set16(ind.raw.as_mut_slice(), I_MODE, m);
            let (sec, nsec) = self.now_ns();
            let isz = self.inode_size;
            ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
            let r = self.write_inode_deferred(&mut ind);
            return self.check_err(r);
        }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.set_mode_inner(ino, mode);
        self.txn_finish(started, r)
    }

    pub(crate) fn set_owner_inner(&mut self, ino: u32, uid: u32, gid: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        proof {
            assert((uid & 0xffffu32) <= 0xffffu32 && ((uid >> 16u32) & 0xffffu32) <= 0xffffu32) by (bit_vector);
            assert((gid & 0xffffu32) <= 0xffffu32 && ((gid >> 16u32) & 0xffffu32) <= 0xffffu32) by (bit_vector);
        }
        set16(ind.raw.as_mut_slice(), I_UID, (uid & 0xffffu32) as u16);
        set16(ind.raw.as_mut_slice(), I_UID_HI, ((uid >> 16u32) & 0xffffu32) as u16);
        set16(ind.raw.as_mut_slice(), I_GID, (gid & 0xffffu32) as u16);
        set16(ind.raw.as_mut_slice(), I_GID_HI, ((gid >> 16u32) & 0xffffu32) as u16);
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(&mut ind)
    }

    pub fn set_owner(&mut self, ino: u32, uid: u32, gid: u32) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.opts.defer_commit
            && self.journal.is_some()
            && self.active_txn.is_none()
            && (self.inode_cache.len() < INODE_CACHE_MAX || self.inode_cache.contains_key(&ino))
        {
            if let Err(e) = self.check_writable_mut() {
                return self.check_err(Err(e));
            }
            let mut ind = match self.read_inode(ino) {
                Ok(i) => i,
                Err(e) => return self.check_err(Err(e)),
            };
            if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 {
                return self.check_err(Err(Error::Invalid));
            }
            proof {
                assert((uid & 0xffffu32) <= 0xffffu32 && ((uid >> 16u32) & 0xffffu32) <= 0xffffu32) by (bit_vector);
                assert((gid & 0xffffu32) <= 0xffffu32 && ((gid >> 16u32) & 0xffffu32) <= 0xffffu32) by (bit_vector);
            }
            set16(ind.raw.as_mut_slice(), I_UID, (uid & 0xffffu32) as u16);
            set16(ind.raw.as_mut_slice(), I_UID_HI, ((uid >> 16u32) & 0xffffu32) as u16);
            set16(ind.raw.as_mut_slice(), I_GID, (gid & 0xffffu32) as u16);
            set16(ind.raw.as_mut_slice(), I_GID_HI, ((gid >> 16u32) & 0xffffu32) as u16);
            let (sec, nsec) = self.now_ns();
            let isz = self.inode_size;
            ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
            let r = self.write_inode_deferred(&mut ind);
            return self.check_err(r);
        }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.set_owner_inner(ino, uid, gid);
        self.txn_finish(started, r)
    }

    pub fn set_times(&mut self, ino: u32, atime: Option<u32>, mtime: Option<u32>) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let at_ns = match atime {
            Some(s) => Some((s as i64, 0u32)),
            None => None,
        };
        let mt_ns = match mtime {
            Some(s) => Some((s as i64, 0u32)),
            None => None,
        };
        self.set_times_ns(ino, at_ns, mt_ns, None)
    }

    pub(crate) fn set_times_ns_inner(
        &mut self,
        ino: u32,
        atime: Option<(i64, u32)>,
        mtime: Option<(i64, u32)>,
        ctime: Option<(i64, u32)>,
    ) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        let isz = self.inode_size;
        if let Some((s, ns)) = atime {
            ind.set_xtime_ns(isz, I_ATIME, I_ATIME_EXTRA, s, ns);
        }
        if let Some((s, ns)) = mtime {
            ind.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, s, ns);
        }
        let (cs, cns) = match ctime {
            Some(t) => t,
            None => self.now_ns(),
        };
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, cs, cns);
        self.write_inode(&mut ind)
    }

    pub fn set_times_ns(
        &mut self,
        ino: u32,
        atime: Option<(i64, u32)>,
        mtime: Option<(i64, u32)>,
        ctime: Option<(i64, u32)>,
    ) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.opts.defer_commit
            && self.journal.is_some()
            && self.active_txn.is_none()
            && (self.inode_cache.len() < INODE_CACHE_MAX || self.inode_cache.contains_key(&ino))
        {
            if let Err(e) = self.check_writable_mut() {
                return self.check_err(Err(e));
            }
            let mut ind = match self.read_inode(ino) {
                Ok(i) => i,
                Err(e) => return self.check_err(Err(e)),
            };
            if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 {
                return self.check_err(Err(Error::Invalid));
            }
            let isz = self.inode_size;
            if let Some((s, ns)) = atime {
                ind.set_xtime_ns(isz, I_ATIME, I_ATIME_EXTRA, s, ns);
            }
            if let Some((s, ns)) = mtime {
                ind.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, s, ns);
            }
            let (cs, cns) = match ctime {
                Some(t) => t,
                None => self.now_ns(),
            };
            ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, cs, cns);
            let r = self.write_inode_deferred(&mut ind);
            return self.check_err(r);
        }
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.set_times_ns_inner(ino, atime, mtime, ctime);
        self.txn_finish(started, r)
    }


    pub(crate) fn create_tmpfile_inner(&mut self, parent: u32, mode: u16) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let dir = match self.read_inode(parent) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !dir.is_dir() { return Err(Error::NotDir); }
        if (dir.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        let mut ind = match self.new_inode(parent, S_IFREG | (mode & 0o7777u16), false) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        set16(ind.raw.as_mut_slice(), I_LINKS, 0u16);
        match self.write_inode(&mut ind) {
            Ok(()) => Ok(ind.ino),
            Err(e) => Err(e),
        }
    }

    pub fn create_tmpfile(&mut self, parent: u32, mode: u16) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.create_tmpfile_inner(parent, mode);
        self.txn_finish(started, r)
    }

}

} // verus!
