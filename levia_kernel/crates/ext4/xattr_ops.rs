// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Ext4 extended attribute operations (`get_xattr`, `list_xattr`, `set_xattr`, `remove_xattr`).

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use crate::inode::Inode;
use crate::raw::*;
use crate::xattr::{
    xattr_block_encode, xattr_block_list, xattr_block_set_refcount, xattr_entries_delete,
    xattr_entries_find, xattr_entries_upsert, xattr_format_name, xattr_ibody_list,
    xattr_ibody_range, xattr_ibody_write, xattr_parse_name, xattr_parse_name_slice, XattrEntry,
};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- extended attributes (xattr) ------------------------------------------

    pub(crate) fn get_xattr_inner(&mut self, ino: u32, name: &str) -> (res: Result<Vec<u8>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let nb = name.as_bytes();
        let (idx, suf_off) = match xattr_parse_name_slice(nb) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let fs64 = (le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0u32;
        if let Some(cached) = self.inode_cache.get(&ino) {
            let ex = cached.extra_isize(self.inode_size);
            let ib_zero = match xattr_ibody_range(self.inode_size, ex) {
                Some(h) => le32(cached.raw.as_slice(), h) == 0u32,
                None => true,
            };
            if ib_zero && cached.file_acl(fs64) == 0u64 {
                return Err(Error::NoEntry);
            }
        }
        let ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let ex = ind.extra_isize(self.inode_size);
        let ib_zero = match xattr_ibody_range(self.inode_size, ex) {
            Some(h) => le32(ind.raw.as_slice(), h) == 0u32,
            None => true,
        };
        let acl = ind.file_acl(fs64);
        if ib_zero && acl == 0u64 {
            return Err(Error::NoEntry);
        }
        let suf = &nb[suf_off..];
        if !ib_zero {
            let ib = match xattr_ibody_list(ind.raw.as_slice(), self.inode_size, ex) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if let Some(p) = xattr_entries_find(ib.as_slice(), idx, suf) {
                return Ok(ib[p].value.clone());
            }
        }
        if acl != 0u64 {
            let blk = match self.read_block(acl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (_, eb) = match xattr_block_list(blk.as_slice(), self.bs, acl, self.csum_seed, self.csum) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            if let Some(p) = xattr_entries_find(eb.as_slice(), idx, suf) {
                return Ok(eb[p].value.clone());
            }
        }
        Err(Error::NoEntry)
    }

    pub fn get_xattr(&mut self, ino: u32, name: &str) -> (res: Result<Vec<u8>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.get_xattr_inner(ino, name);
        self.check_err(r)
    }

    pub(crate) fn append_xattr_names(&self, out: &mut Vec<String>, entries: &[XattrEntry]) {
        let mut i: usize = 0usize;
        while i < entries.len()
            invariant 0 <= i <= entries@.len(),
            decreases entries@.len() - i,
        {
            if let Some(full) = xattr_format_name(entries[i].name_index, entries[i].name.as_slice()) {
                out.push(self.decode_str(full.as_slice()));
            }
            i += 1usize;
        }
    }

    pub(crate) fn list_xattr_inner(&mut self, ino: u32) -> (res: Result<Vec<String>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let ex = ind.extra_isize(self.inode_size);
        let ib = match xattr_ibody_list(ind.raw.as_slice(), self.inode_size, ex) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut out: Vec<String> = Vec::new();
        self.append_xattr_names(&mut out, ib.as_slice());
        let fs64 = (le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0u32;
        let acl = ind.file_acl(fs64);
        if acl != 0u64 {
            let blk = match self.read_block(acl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (_, eb) = match xattr_block_list(blk.as_slice(), self.bs, acl, self.csum_seed, self.csum) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            self.append_xattr_names(&mut out, eb.as_slice());
        }
        Ok(out)
    }

    pub fn list_xattr(&mut self, ino: u32) -> (res: Result<Vec<String>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.list_xattr_inner(ino);
        self.check_err(r)
    }

    pub(crate) fn xattr_update_acl_after_delete(
        &mut self,
        ind: &mut Inode,
        acl: u64,
        old_blk: &mut [u8],
        refc: u32,
        eb: &[XattrEntry],
        fs64: bool,
    ) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            old(ind).raw@.len() == old(self).inode_size,
            old(old_blk)@.len() == old(self).bs,
            refc >= 1u32,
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
        if refc > 1u32 {
            xattr_block_set_refcount(old_blk, self.bs, acl, self.csum_seed, self.csum, refc - 1u32);
            match self.write_block(acl, old_blk) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            if eb.is_empty() {
                ind.set_file_acl(fs64, 0u64);
                self.add_blocks512(ind, -1i64);
            } else {
                let new_acl = match self.alloc_block(acl) {
                    Ok(b) => b,
                    Err(e) => return Err(e),
                };
                let mut nb = vec![0u8; self.bs];
                match xattr_block_encode(nb.as_mut_slice(), self.bs, new_acl, self.csum_seed, self.csum, 1u32, eb) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                match self.write_block(new_acl, nb.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                ind.set_file_acl(fs64, new_acl);
            }
        } else if eb.is_empty() {
            match self.free_blocks_run(acl, 1u32, true) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            ind.set_file_acl(fs64, 0u64);
            self.add_blocks512(ind, -1i64);
        } else {
            match xattr_block_encode(old_blk, self.bs, acl, self.csum_seed, self.csum, 1u32, eb) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            match self.write_block(acl, old_blk) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    pub(crate) fn set_xattr_inner(&mut self, ino: u32, idx: u8, suf: Vec<u8>, value: &[u8]) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        let ex = ind.extra_isize(self.inode_size);
        let fs64 = (le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0u32;
        let acl = ind.file_acl(fs64);

        let mut ib = match xattr_ibody_list(ind.raw.as_slice(), self.inode_size, ex) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut cand_ib = ib.clone();
        xattr_entries_upsert(&mut cand_ib, idx, suf.as_slice(), value);
        let mut raw_try = ind.raw.clone();

        if xattr_ibody_write(raw_try.as_mut_slice(), self.inode_size, ex, cand_ib.as_slice()).is_ok() {
            ind.raw = raw_try;
            if acl != 0u64 {
                let mut old_blk = match self.read_block(acl) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                let (refc, mut eb) = match xattr_block_list(old_blk.as_slice(), self.bs, acl, self.csum_seed, self.csum) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                if xattr_entries_delete(&mut eb, idx, suf.as_slice()) {
                    if refc == 0u32 {
                        return Err(Error::Corrupt("zero xattr refcount"));
                    }
                    match self.xattr_update_acl_after_delete(&mut ind, acl, old_blk.as_mut_slice(), refc, eb.as_slice(), fs64) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                }
            }
        } else if acl != 0u64 {
            let mut old_blk = match self.read_block(acl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (refc, mut eb) = match xattr_block_list(old_blk.as_slice(), self.bs, acl, self.csum_seed, self.csum) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            xattr_entries_upsert(&mut eb, idx, suf.as_slice(), value);
            let mut nb = vec![0u8; self.bs];
            match xattr_block_encode(nb.as_mut_slice(), self.bs, acl, self.csum_seed, self.csum, 1u32, eb.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            if refc > 1u32 {
                let new_acl = match self.alloc_block(acl) {
                    Ok(b) => b,
                    Err(e) => return Err(e),
                };
                match xattr_block_encode(nb.as_mut_slice(), self.bs, new_acl, self.csum_seed, self.csum, 1u32, eb.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                match self.write_block(new_acl, nb.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                xattr_block_set_refcount(old_blk.as_mut_slice(), self.bs, acl, self.csum_seed, self.csum, refc - 1u32);
                match self.write_block(acl, old_blk.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                ind.set_file_acl(fs64, new_acl);
            } else {
                match self.write_block(acl, nb.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            if xattr_entries_delete(&mut ib, idx, suf.as_slice()) {
                match xattr_ibody_write(ind.raw.as_mut_slice(), self.inode_size, ex, ib.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        } else {
            let mut eb: Vec<XattrEntry> = Vec::new();
            eb.push(XattrEntry {
                name_index: idx,
                name: suf.clone(),
                value: slice_to_vec(value),
            });
            let mut dry = vec![0u8; self.bs];
            match xattr_block_encode(dry.as_mut_slice(), self.bs, 1u64, self.csum_seed, self.csum, 1u32, eb.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            let goal = self.goal_for_inode(&ind);
            let new_acl = match self.alloc_block(goal) {
                Ok(b) => b,
                Err(e) => return Err(e),
            };
            match xattr_block_encode(dry.as_mut_slice(), self.bs, new_acl, self.csum_seed, self.csum, 1u32, eb.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            match self.write_block(new_acl, dry.as_slice()) {
                Ok(()) => {}
                Err(e) => {
                    if self.active_txn.is_none() {
                        let _ = self.free_block(new_acl);
                    }
                    return Err(e);
                }
            }
            ind.set_file_acl(fs64, new_acl);
            self.add_blocks512(&mut ind, 1i64);
            if xattr_entries_delete(&mut ib, idx, suf.as_slice()) {
                match xattr_ibody_write(ind.raw.as_mut_slice(), self.inode_size, ex, ib.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        }

        let compat = le32(self.sb.as_slice(), SB_FEATURE_COMPAT);
        if (compat & COMPAT_EXT_ATTR) == 0u32 {
            set32(self.sb.as_mut_slice(), SB_FEATURE_COMPAT, compat | COMPAT_EXT_ATTR);
            self.sb_dirty = true;
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(&mut ind)
    }

    pub fn set_xattr(&mut self, ino: u32, name: &str, value: &[u8]) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let (idx, suf) = match xattr_parse_name(name.as_bytes()) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.set_xattr_inner(ino, idx, suf, value);
        self.txn_finish(started, r)
    }

    pub(crate) fn remove_xattr_inner(&mut self, ino: u32, idx: u8, suf: Vec<u8>) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind.flags() & FS_IMMUTABLE_FL) != 0u32 { return Err(Error::Invalid); }
        let ex = ind.extra_isize(self.inode_size);
        let fs64 = (le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0u32;
        let acl = ind.file_acl(fs64);

        let mut ib = match xattr_ibody_list(ind.raw.as_slice(), self.inode_size, ex) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if xattr_entries_delete(&mut ib, idx, suf.as_slice()) {
            match xattr_ibody_write(ind.raw.as_mut_slice(), self.inode_size, ex, ib.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        } else if acl != 0u64 {
            let mut old_blk = match self.read_block(acl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (refc, mut eb) = match xattr_block_list(old_blk.as_slice(), self.bs, acl, self.csum_seed, self.csum) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            if !xattr_entries_delete(&mut eb, idx, suf.as_slice()) {
                return Err(Error::NoEntry);
            }
            if refc == 0u32 {
                return Err(Error::Corrupt("zero xattr refcount"));
            }
            match self.xattr_update_acl_after_delete(&mut ind, acl, old_blk.as_mut_slice(), refc, eb.as_slice(), fs64) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        } else {
            return Err(Error::NoEntry);
        }
        let (sec, nsec) = self.now_ns();
        let isz = self.inode_size;
        ind.set_xtime_ns(isz, I_CTIME, I_CTIME_EXTRA, sec, nsec);
        self.write_inode(&mut ind)
    }

    pub fn remove_xattr(&mut self, ino: u32, name: &str) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let (idx, suf) = match xattr_parse_name(name.as_bytes()) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        let started = match self.txn_begin() {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        let r = self.remove_xattr_inner(ino, idx, suf);
        self.txn_finish(started, r)
    }

}

} // verus!
