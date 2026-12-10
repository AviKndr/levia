// SPDX-License-Identifier: Apache-2.0
//! Directory dotdot update, rename, and RENAME_EXCHANGE.

use crate::dirblock::{dir_dec_links_val, dir_inc_links_val, dirblock_csum_write};
use crate::htree::dx_csum_set;
use crate::inode::Inode;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    pub(crate) fn update_dir_dotdot(&mut self, dir: &Inode, new_parent: u32) -> (res: Result<()>)
        requires
            old(self).wf(),
            dir.valid(),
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
        if let Some((p, _)) = match self.map(dir, 0u32) {
            Ok(x) => x,
            Err(e) => return Err(e),
        } {
            let mut blk = match self.read_block(p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            set32(blk.as_mut_slice(), 12usize, new_parent);
            if (dir.flags() & IFLAG_INDEX) != 0u32 {
                let _ = dx_csum_set(dir.seed(self.csum_seed), self.bs, self.csum, blk.as_mut_slice(), true);
            } else {
                dirblock_csum_write(dir.seed(self.csum_seed), self.bs, self.csum, blk.as_mut_slice());
            }
            match self.write_block(p, blk.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    fn rename_evict_victim(
        &mut self,
        ind: &Inode,
        ino: u32,
        ndir: u32,
        nname: &str,
        evict_victim: bool,
    ) -> (res: Result<(bool, Option<u32>)>)
        requires
            old(self).wf(),
            ind.valid(),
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
        if let Ok(victim) = self.lookup_bytes(ndir, nname.as_bytes()) {
            if victim == ino { return Ok((true, None)); }
            let v = match self.read_inode(victim) {
                Ok(i) => i,
                Err(e) => return Err(e),
            };
            if (v.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32 { return Err(Error::Invalid); }
            if v.is_dir() {
                if !ind.is_dir() { return Err(Error::IsDir); }
                let empty = match self.dir_is_empty(&v) {
                    Ok(b) => b,
                    Err(e) => return Err(e),
                };
                if !empty { return Err(Error::NotEmpty); }
                let rino = match self.rmdir_noevict_inner(ndir, nname) {
                    Ok(i) => i,
                    Err(e) => return Err(e),
                };
                if evict_victim {
                    match self.destroy(rino) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                    return Ok((false, None));
                }
                return Ok((false, Some(rino)));
            } else {
                if ind.is_dir() { return Err(Error::NotDir); }
                match self.unlink_inner_ex(ndir, nname, false) {
                    Ok(_) => {}
                    Err(e) => return Err(e),
                }
                let vind = match self.read_inode(victim) {
                    Ok(i) => i,
                    Err(e) => return Err(e),
                };
                if vind.links() == 0u16 {
                    if evict_victim {
                        match self.destroy(victim) {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                        return Ok((false, None));
                    }
                    return Ok((false, Some(victim)));
                }
            }
        }
        Ok((false, None))
    }

    fn rename_remove_source(
        &mut self,
        odir: u32,
        oname: &str,
        ndir: u32,
        ino: u32,
        ind: &mut Inode,
        ro: u32,
        sec: i64,
        nsec: u32,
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
    {
        let mut od = match self.read_inode(odir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        match self.remove_entry(&mut od, oname) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        if ind.is_dir() && odir != ndir {
            let l = dir_dec_links_val(od.links(), ro);
            set16(od.raw.as_mut_slice(), I_LINKS, l);
            let d = match self.read_inode(ino) {
                Ok(i) => i,
                Err(e) => return Err(e),
            };
            match self.update_dir_dotdot(&d, ndir) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        let isz = self.inode_size;
        od.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        od.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut od) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(ind)
    }

    fn is_dir_ancestor(&mut self, anc: u32, start: u32) -> (res: Result<bool>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
    {
        let mut cur = start;
        let mut steps: u32 = 0;
        while steps < 4096u32
            invariant
                0u32 <= steps <= 4096u32,
                self.wf(),
                self.spec_same_geom(old(self)),
            decreases 4096u32 - steps,
        {
            if cur == anc {
                return Ok(true);
            }
            if cur == ROOT_INO {
                return Ok(false);
            }
            let parent = match self.lookup_bytes(cur, b"..") {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            if parent == anc {
                return Ok(true);
            }
            if parent == cur {
                return Ok(false);
            }
            cur = parent;
            steps += 1;
        }
        Err(Error::Invalid)
    }

    pub(crate) fn rename_inner(
        &mut self,
        odir: u32,
        oname: &str,
        ndir: u32,
        nname: &str,
        evict_victim: bool,
    ) -> (res: Result<Option<u32>>)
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
        if slice_eq_bytes(oname.as_bytes(), b".")
            || slice_eq_bytes(oname.as_bytes(), b"..")
            || slice_eq_bytes(nname.as_bytes(), b".")
            || slice_eq_bytes(nname.as_bytes(), b"..")
        {
            return Err(Error::Invalid);
        }
        let ino = match self.lookup_bytes(odir, oname.as_bytes()) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32 { return Err(Error::Invalid); }
        if ind.is_dir() && odir != ndir {
            match self.is_dir_ancestor(ino, ndir) {
                Ok(true) => return Err(Error::Invalid),
                Ok(false) => {}
                Err(e) => return Err(e),
            }
        }
        let odir_ind = match self.read_inode(odir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let ndir_ind = match self.read_inode(ndir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (odir_ind.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32
            || (ndir_ind.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32
        {
            return Err(Error::Invalid);
        }
        if odir == ndir && slice_eq_bytes(oname.as_bytes(), nname.as_bytes()) {
            return Ok(None);
        }
        let orphan = match self.rename_evict_victim(&ind, ino, ndir, nname, evict_victim) {
            Ok((true, _)) => return Ok(None),
            Ok((false, orph)) => orph,
            Err(e) => return Err(e),
        };
        let ro = le32(self.sb.as_slice(), SB_FEATURE_RO_COMPAT);
        let mut nd = match self.read_inode(ndir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        match self.add_entry(&mut nd, nname, ino, ftype_of_mode(ind.mode())) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if ind.is_dir() && odir != ndir {
            let l = match dir_inc_links_val(nd.links(), ro) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            set16(nd.raw.as_mut_slice(), I_LINKS, l);
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        nd.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        nd.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut nd) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        match self.rename_remove_source(odir, oname, ndir, ino, &mut ind, ro, sec, nsec) {
            Ok(()) => Ok(orphan),
            Err(e) => Err(e),
        }
    }

    pub fn rename_ex(
        &mut self,
        odir: u32,
        oname: &str,
        ndir: u32,
        nname: &str,
        evict_victim: bool,
    ) -> (res: Result<Option<u32>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.rename_inner(odir, oname, ndir, nname, evict_victim);
        self.txn_finish(started, r)
    }

    pub(crate) fn rename_exchange_inner(&mut self, odir: u32, oname: &str, ndir: u32, nname: &str) -> (res: Result<()>)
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
        if slice_eq_bytes(oname.as_bytes(), b".")
            || slice_eq_bytes(oname.as_bytes(), b"..")
            || slice_eq_bytes(nname.as_bytes(), b".")
            || slice_eq_bytes(nname.as_bytes(), b"..")
        {
            return Err(Error::Invalid);
        }
        let ino1 = match self.lookup_bytes(odir, oname.as_bytes()) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let ino2 = match self.lookup_bytes(ndir, nname.as_bytes()) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if odir == ndir && slice_eq_bytes(oname.as_bytes(), nname.as_bytes()) {
            return Ok(());
        }
        let mut ind1 = match self.read_inode(ino1) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let mut ind2 = match self.read_inode(ino2) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind1.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32
            || (ind2.flags() & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0u32
        {
            return Err(Error::Invalid);
        }
        if odir != ndir {
            if ind1.is_dir() {
                match self.is_dir_ancestor(ino1, ndir) {
                    Ok(true) => return Err(Error::Invalid),
                    Ok(false) => {}
                    Err(e) => return Err(e),
                }
            }
            if ind2.is_dir() {
                match self.is_dir_ancestor(ino2, odir) {
                    Ok(true) => return Err(Error::Invalid),
                    Ok(false) => {}
                    Err(e) => return Err(e),
                }
            }
        }
        let ro = le32(self.sb.as_slice(), SB_FEATURE_RO_COMPAT);
        let mut od = match self.read_inode(odir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        match self.remove_entry(&mut od, oname) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        match self.write_inode(&mut od) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let mut nd = match self.read_inode(ndir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        match self.remove_entry(&mut nd, nname) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        match self.write_inode(&mut nd) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let mut od = match self.read_inode(odir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        match self.add_entry(&mut od, oname, ino2, ftype_of_mode(ind2.mode())) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if odir != ndir && ind1.is_dir() != ind2.is_dir() {
            let l = if ind2.is_dir() {
                match dir_inc_links_val(od.links(), ro) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                }
            } else {
                dir_dec_links_val(od.links(), ro)
            };
            set16(od.raw.as_mut_slice(), I_LINKS, l);
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        od.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        od.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut od) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let mut nd = match self.read_inode(ndir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        match self.add_entry(&mut nd, nname, ino1, ftype_of_mode(ind1.mode())) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if odir != ndir && ind1.is_dir() != ind2.is_dir() {
            let l = if ind1.is_dir() {
                match dir_inc_links_val(nd.links(), ro) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                }
            } else {
                dir_dec_links_val(nd.links(), ro)
            };
            set16(nd.raw.as_mut_slice(), I_LINKS, l);
        }
        nd.set_xtime_ns(isz, I_MTIME, I_MTIME_EXTRA, sec, nsec);
        nd.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut nd) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if odir != ndir {
            if ind1.is_dir() {
                match self.update_dir_dotdot(&ind1, ndir) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            if ind2.is_dir() {
                match self.update_dir_dotdot(&ind2, odir) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        }
        ind1.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        ind2.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        match self.write_inode(&mut ind1) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        self.write_inode(&mut ind2)
    }

    pub fn rename_exchange(&mut self, odir: u32, oname: &str, ndir: u32, nname: &str) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.rename_exchange_inner(odir, oname, ndir, nname);
        self.txn_finish(started, r)
    }
}

} // verus!
