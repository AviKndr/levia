// SPDX-License-Identifier: Apache-2.0
//! The `ext4` crate behind the VFS's `FileSystem`: one sleeping lock around
//! the filesystem, ext4's errors as errno, and the C's rule for unlinked
//! files -- the inode's storage is freed at the last close, not at unlink
//! (`ext4_evict_inode()`), so an open file outlives its name.
use crate::*;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use ::ext4::{Disk, Error as E, Ext4};
use sync::hooks::{AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::mutex::{LockInv, Mutex};
use sync::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub exec static EXT4_ACTIVE_MUTS: AtomicU32Cell = AtomicU32Cell::new(0);
pub exec static EXT4_MUT_GEN: AtomicU64Cell = AtomicU64Cell::new(0);

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn ext4_stat_gen() -> u64 {
    let a1 = EXT4_ACTIVE_MUTS.load();
    let g = EXT4_MUT_GEN.load();
    let a2 = EXT4_ACTIVE_MUTS.load();
    if a1 != 0 || a2 != 0 { 1u64 } else { g }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn bump_ext4_stat_gen() {
    let _ = EXT4_MUT_GEN.fetch_add(2);
}

struct Ext4MutGuard;

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn ext4_begin_mut() -> Ext4MutGuard {
    let _ = EXT4_ACTIVE_MUTS.fetch_add(1);
    let _ = EXT4_MUT_GEN.fetch_add(2);
    Ext4MutGuard
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Ext4MutGuard {
    #[inline(always)]
    fn drop(&mut self) {
        let _ = EXT4_MUT_GEN.fetch_add(2);
        let _ = EXT4_ACTIVE_MUTS.fetch_sub(1);
    }
}

pub open spec fn spec_ext4_error_to_errno(x: E) -> i32 {
    match x {
        E::Io => EIO,
        E::Corrupt(_) => EIO,
        E::NoEntry => ENOENT,
        E::Exists => EEXIST,
        E::NotDir => ENOTDIR,
        E::IsDir => EISDIR,
        E::NotEmpty => ENOTEMPTY,
        E::NoSpace => ENOSPC,
        E::NameTooLong => ENAMETOOLONG,
        E::Unsupported(_) => EOPNOTSUPP,
        E::Invalid => EINVAL,
        E::FileTooBig => EFBIG,
        E::NoMem => ENOMEM,
    }
}

/// Total mapping from `ext4::Error` to positive VFS `errno`.
pub fn ext4_error_to_errno(x: E) -> (err: i32)
    ensures
        err == spec_ext4_error_to_errno(x),
        err > 0i32,
{
    match x {
        E::Io => EIO,
        E::Corrupt(_) => EIO,
        E::NoEntry => ENOENT,
        E::Exists => EEXIST,
        E::NotDir => ENOTDIR,
        E::IsDir => EISDIR,
        E::NotEmpty => ENOTEMPTY,
        E::NoSpace => ENOSPC,
        E::NameTooLong => ENAMETOOLONG,
        E::Unsupported(_) => EOPNOTSUPP,
        E::Invalid => EINVAL,
        E::FileTooBig => EFBIG,
        E::NoMem => ENOMEM,
    }
}

/// Total mapping from ext4 on-disk `file_type` byte to VFS `d_type`.
pub fn ext4_ftype_to_dtype(ftype: u8) -> (dt: u8)
    ensures
        ftype == 1u8 <==> dt == 8u8,
        ftype == 2u8 <==> dt == 4u8,
        ftype == 3u8 <==> dt == 2u8,
        ftype == 4u8 <==> dt == 6u8,
        ftype == 5u8 <==> dt == 1u8,
        ftype == 6u8 <==> dt == 12u8,
        ftype == 7u8 <==> dt == 10u8,
        (ftype == 0u8 || ftype > 7u8) <==> dt == 0u8,
        dt == 0u8 || dt == 1u8 || dt == 2u8 || dt == 4u8 || dt == 6u8 || dt == 8u8 || dt == 10u8 || dt == 12u8,
{
    match ftype {
        1 => 8,
        2 => 4,
        3 => 2,
        4 => 6,
        5 => 1,
        6 => 12,
        7 => 10,
        _ => 0,
    }
}

pub open spec fn spec_valid_ext4_bs(bs: usize) -> bool {
    bs == 1024usize || bs == 2048usize || bs == 4096usize
}

/// Narrow VFS `Ino` (`u64`) to ext4 `u32` inode number.
pub fn ext4_ino_u32(ino: Ino) -> (res: Result<u32>)
    ensures
        ino <= u32::MAX as u64 ==> res == Ok(ino as u32),
        ino > u32::MAX as u64 ==> res == Err(ENOENT),
{
    if ino > u32::MAX as u64 {
        Err(ENOENT)
    } else {
        Ok(ino as u32)
    }
}

pub fn ext4_create_mode(mode: u32) -> (norm: u32)
    ensures
        (norm & S_IFMT) != 0u32,
        (mode & S_IFMT) == 0u32 ==> (norm & S_IFMT) == S_IFREG,
        (mode & S_IFMT) != 0u32 ==> norm == mode,
{
    let norm = if (mode & S_IFMT) == 0 { mode | S_IFREG } else { mode };
    proof {
        assert(((mode & 0o170000u32) == 0u32) ==> (((mode | 0o100000u32) & 0o170000u32) == 0o100000u32))
            by (bit_vector);
        assert((norm & 0o170000u32) != 0u32) by (bit_vector)
            requires norm == (if (mode & 0o170000u32) == 0u32 { mode | 0o100000u32 } else { mode });
    }
    norm
}

/// Checked write byte span for `off + len` against `u64::MAX`.
pub fn ext4_write_bounds(off: u64, len: usize) -> (res: Result<usize>)
    ensures
        res.is_ok() <==> (off as int) + (len as int) <= (u64::MAX as int),
        res.is_ok() ==> res.unwrap() == len,
        res.is_err() ==> res.unwrap_err() == EFBIG,
{
    match off.checked_add(len as u64) {
        Some(_) => Ok(len),
        None => Err(EFBIG),
    }
}

/// Compute `(keep_blocks, tail_zero_off)` for ext4 `truncate(new_size)`.
pub fn ext4_truncate_bounds(new_size: u64, bs: usize) -> (res: Result<(u32, Option<usize>)>)
    requires
        spec_valid_ext4_bs(bs),
    ensures
        res.is_ok() ==> ({
            let (keep, tail) = res.unwrap();
            (keep as int) * (bs as int) >= (new_size as int)
            && (new_size == 0u64 ==> keep == 0u32)
            && match tail {
                Some(off) => 0usize < off && off < bs && off as u64 == new_size % (bs as u64),
                None => new_size % (bs as u64) == 0u64,
            }
        }),
        res.is_err() ==> res.unwrap_err() == EFBIG,
{
    let bs64 = bs as u64;
    let q = new_size / bs64;
    let r = new_size % bs64;
    proof {
        assert(q <= u64::MAX / 1024u64 && (q as int) * (bs64 as int) + (r as int) == (new_size as int))
            by (nonlinear_arith)
            requires
                bs64 == 1024u64 || bs64 == 2048u64 || bs64 == 4096u64,
                q == new_size / bs64,
                r == new_size % bs64;
    }
    let keep64 = if r == 0 { q } else { q + 1 };
    if keep64 > u32::MAX as u64 {
        return Err(EFBIG);
    }
    proof {
        assert((keep64 as int) * (bs as int) >= (new_size as int)) by (nonlinear_arith)
            requires
                bs64 == bs as u64,
                0u64 <= r && r < bs64,
                (q as int) * (bs64 as int) + (r as int) == (new_size as int),
                keep64 == (if r == 0u64 { q } else { (q + 1) as u64 });
    }
    let tail = if r == 0 { None } else { Some(r as usize) };
    Ok((keep64 as u32, tail))
}

pub fn ext4_open_ref_dec(cur: usize) -> (res: (usize, bool))
    ensures
        res.0 <= cur,
        cur > 0usize ==> res.0 == cur - 1usize,
        res.1 <==> (res.0 == 0usize),
{
    let next = cur.saturating_sub(1);
    (next, next == 0)
}

pub fn e(x: E) -> i32 {
    ext4_error_to_errno(x)
}

pub exec static EXT4_CLASS: LockClass ensures true {
    LockClass::new("ext4_sb")
}

pub exec static EXT4_NESTED_CLASS: LockClass ensures true {
    LockClass::new("ext4_sb_nested")
}

pub exec static EXT4_DM_CLASS: LockClass ensures true {
    LockClass::new("ext4_sb_dm")
}

pub exec static EXT4_OPEN_REFS_CLASS: LockClass ensures true {
    LockClass::new("ext4_open_refs")
}

pub const EXT4_DCACHE_MAX: usize = 65_536;
pub const EXT4_LCACHE_MAX: usize = 16_384;
pub const EXT4_SCACHE_MAX: usize = 32_768;

/// Per-filesystem cached directory entries (positive + negative), symlink targets,
/// and extended inode metadata (`StatExt`). Always guarded by `Ext4Fs::fs` mutex
/// alongside `Ext4<D>`, so cache state stays coherent with every filesystem mutation
/// without extending `Ext4<D>`'s invariants.
pub struct Ext4MetaCache {
    dirs: BTreeMap<u32, BTreeMap<String, Option<u32>>>,
    complete_dirs: BTreeSet<u32>,
    dir_entries: usize,
    links: BTreeMap<u32, String>,
    stats: BTreeMap<u32, ::ext4::StatExt>,
    last_unstat_ino: u32,
    last_walk_valid: bool,
    last_walk_start: u32,
    last_walk_path: [u8; 128],
    last_walk_plen: usize,
    last_walk_mid_ino: u32,
    last_walk_ino: u32,
    last_walk_parent: u32,
    last_walk_stat: ::ext4::StatExt,
}

impl Ext4MetaCache {
    pub fn new() -> Self {
        Ext4MetaCache {
            dirs: BTreeMap::new(),
            complete_dirs: BTreeSet::new(),
            dir_entries: 0,
            links: BTreeMap::new(),
            stats: BTreeMap::new(),
            last_unstat_ino: 0,
            last_walk_valid: false,
            last_walk_start: 0,
            last_walk_path: [0u8; 128],
            last_walk_plen: 0,
            last_walk_mid_ino: 0,
            last_walk_ino: 0,
            last_walk_parent: 0,
            last_walk_stat: ::ext4::StatExt {
                ino: 0,
                mode: 0,
                links: 0,
                uid: 0,
                gid: 0,
                rdev: 0,
                size: 0,
                blocks512: 0,
                atime_sec: 0,
                mtime_sec: 0,
                ctime_sec: 0,
                btime_sec: 0,
                atime_nsec: 0,
                mtime_nsec: 0,
                ctime_nsec: 0,
                btime_nsec: 0,
                flags: 0,
                generation: 0,
                has_xattrs: false,
            },
        }
    }

    pub fn get_dir_entry(&self, dir: u32, name: &str) -> Option<Option<u32>> {
        if name == "." || name == ".." {
            return None;
        }
        match self.dirs.get(&dir) {
            Some(sub) => match vops::btree_str_get(sub, name) {
                Some(&v) => Some(v),
                None => if self.complete_dirs.contains(&dir) { Some(None) } else { None },
            },
            None => if self.complete_dirs.contains(&dir) { Some(None) } else { None },
        }
    }

    pub fn put_dir_entry(&mut self, dir: u32, name: &str, val: Option<u32>) {
        if name == "." || name == ".." {
            return;
        }
        self.last_walk_valid = false;
        if self.dir_entries >= EXT4_DCACHE_MAX {
            self.dirs.clear();
            self.complete_dirs.clear();
            self.dir_entries = 0;
        }
        if let Some(sub) = self.dirs.get_mut(&dir) {
            let existed = vops::btree_str_contains_key(sub, name);
            sub.insert(String::from(name), val);
            if !existed {
                self.dir_entries = self.dir_entries.saturating_add(1);
            }
        } else {
            let mut sub: BTreeMap<String, Option<u32>> = BTreeMap::new();
            sub.insert(String::from(name), val);
            self.dirs.insert(dir, sub);
            self.dir_entries = self.dir_entries.saturating_add(1);
        }
    }

    pub fn invalidate_entry(&mut self, dir: u32, name: &str) {
        self.last_walk_valid = false;
        if let Some(sub) = self.dirs.get_mut(&dir) {
            if vops::btree_str_remove(sub, name).is_some() {
                self.dir_entries = self.dir_entries.saturating_sub(1);
            }
        }
    }

    pub fn invalidate_dir(&mut self, dir: u32) {
        self.last_walk_valid = false;
        let _ = self.complete_dirs.remove(&dir);
        if let Some(sub) = self.dirs.remove(&dir) {
            self.dir_entries = self.dir_entries.saturating_sub(sub.len());
        }
    }

    pub fn get_link(&self, ino: u32) -> Option<String> {
        match self.links.get(&ino) {
            Some(s) => Some(s.clone()),
            None => None,
        }
    }

    pub fn put_link(&mut self, ino: u32, target: &str) {
        if self.links.len() >= EXT4_LCACHE_MAX {
            self.links.clear();
        }
        self.links.insert(ino, String::from(target));
    }

    pub fn invalidate_link(&mut self, ino: u32) {
        self.last_walk_valid = false;
        let _ = self.links.remove(&ino);
    }

    pub fn get_stat(&self, ino: u32) -> Option<::ext4::StatExt> {
        match self.stats.get(&ino) {
            Some(&s) => Some(s),
            None => None,
        }
    }

    pub fn put_stat(&mut self, ino: u32, s: ::ext4::StatExt) {
        if self.stats.len() >= EXT4_SCACHE_MAX {
            self.stats.clear();
            self.last_walk_valid = false;
        }
        self.stats.insert(ino, s);
        if self.last_unstat_ino == ino {
            self.last_unstat_ino = 0;
        }
        if self.last_walk_valid {
            if self.last_walk_ino == ino {
                self.last_walk_stat = s;
            } else if self.last_walk_mid_ino == ino || self.last_walk_start == ino {
                self.last_walk_valid = false;
            }
        }
    }

    pub fn invalidate_stat(&mut self, ino: u32) {
        if self.last_walk_valid && (self.last_walk_ino == ino || self.last_walk_mid_ino == ino || self.last_walk_start == ino) {
            self.last_walk_valid = false;
        }
        if !self.stats.is_empty() && self.last_unstat_ino != ino {
            let _ = self.stats.remove(&ino);
            self.last_unstat_ino = ino;
        }
    }

    pub fn clear(&mut self) {
        self.dirs.clear();
        self.complete_dirs.clear();
        self.dir_entries = 0;
        self.links.clear();
        self.stats.clear();
        self.last_unstat_ino = 0;
        self.last_walk_valid = false;
    }
}

pub struct Ext4OpenRefs {
    fast_ino: u32,
    fast_cnt: usize,
    map: BTreeMap<u32, usize>,
    orphans: BTreeSet<u32>,
}

impl Ext4OpenRefs {
    pub fn new() -> Self {
        Ext4OpenRefs {
            fast_ino: 0,
            fast_cnt: 0,
            map: BTreeMap::new(),
            orphans: BTreeSet::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.fast_cnt == 0 && self.map.is_empty()
    }

    pub fn contains(&self, ino: u32) -> bool {
        (self.fast_cnt > 0 && self.fast_ino == ino) || self.map.contains_key(&ino)
    }

    pub fn mark_orphan(&mut self, ino: u32) {
        self.orphans.insert(ino);
    }

    pub fn inc(&mut self, ino: u32) {
        if self.fast_cnt > 0 && self.fast_ino == ino {
            self.fast_cnt = self.fast_cnt.saturating_add(1);
        } else if self.fast_cnt == 0 && !self.map.contains_key(&ino) {
            self.fast_ino = ino;
            self.fast_cnt = 1;
        } else {
            let cur = match self.map.get(&ino) {
                Some(&c) => c,
                None => 0usize,
            };
            self.map.insert(ino, cur.saturating_add(1));
        }
    }

    pub fn dec_and_take_orphan(&mut self, ino: u32) -> bool {
        let last = if self.fast_cnt > 0 && self.fast_ino == ino {
            let (next, is_last) = ext4_open_ref_dec(self.fast_cnt);
            self.fast_cnt = next;
            if is_last {
                self.fast_ino = 0;
            }
            is_last
        } else {
            let l = match self.map.get_mut(&ino) {
                Some(c) => {
                    let (next, is_last) = ext4_open_ref_dec(*c);
                    *c = next;
                    is_last
                }
                None => false,
            };
            if l {
                self.map.remove(&ino);
            }
            l
        };
        last && self.orphans.remove(&ino)
    }
}

pub struct Ext4Inv;

impl<D: Disk + Send> LockInv<(Ext4<D>, Ext4MetaCache)> for Ext4Inv {
    open spec fn inv(v: &(Ext4<D>, Ext4MetaCache)) -> bool {
        v.0.wf()
    }
}

pub struct Ext4Fs<D: Disk + Send> {
    sb_id: usize,
    fs: Mutex<(Ext4<D>, Ext4MetaCache), Ext4Inv>,
    open_refs: SpinLock<Ext4OpenRefs>,
    mount_refs: AtomicUsizeCell,
}

impl<D: Disk + Send> Ext4Fs<D> {
    pub fn new(fs: Ext4<D>) -> Self
        requires
            fs.wf(),
    {
        Ext4Fs {
            sb_id: alloc_sb_id(),
            fs: Mutex::new_inv(&EXT4_CLASS, (fs, Ext4MetaCache::new())),
            open_refs: SpinLock::new(&EXT4_OPEN_REFS_CLASS, Ext4OpenRefs::new()),
            mount_refs: AtomicUsizeCell::new(0),
        }
    }

    pub fn new_nested(fs: Ext4<D>) -> Self
        requires
            fs.wf(),
    {
        Ext4Fs {
            sb_id: alloc_sb_id(),
            fs: Mutex::new_inv(&EXT4_NESTED_CLASS, (fs, Ext4MetaCache::new())),
            open_refs: SpinLock::new(&EXT4_OPEN_REFS_CLASS, Ext4OpenRefs::new()),
            mount_refs: AtomicUsizeCell::new(0),
        }
    }

    pub fn new_dm(fs: Ext4<D>) -> Self
        requires
            fs.wf(),
    {
        Ext4Fs {
            sb_id: alloc_sb_id(),
            fs: Mutex::new_inv(&EXT4_DM_CLASS, (fs, Ext4MetaCache::new())),
            open_refs: SpinLock::new(&EXT4_OPEN_REFS_CLASS, Ext4OpenRefs::new()),
            mount_refs: AtomicUsizeCell::new(0),
        }
    }

    fn cached_stat_ext(
        st: &mut (Ext4<D>, Ext4MetaCache),
        ino32: u32,
    ) -> (res: core::result::Result<::ext4::StatExt, E>)
        requires
            old(st).0.wf(),
        ensures
            final(st).0.wf(),
    {
        if let Some(hit) = st.1.get_stat(ino32) {
            return Ok(hit);
        }
        let res = st.0.stat_ext(ino32);
        if let Ok(s) = res {
            st.1.put_stat(ino32, s);
        }
        res
    }

    fn cached_lookup(
        st: &mut (Ext4<D>, Ext4MetaCache),
        dir32: u32,
        name: &str,
    ) -> (res: core::result::Result<u32, E>)
        requires
            old(st).0.wf(),
        ensures
            final(st).0.wf(),
    {
        if name != "." && name != ".." {
            if let Some(hit) = st.1.get_dir_entry(dir32, name) {
                return match hit {
                    Some(ino) => Ok(ino),
                    None => Err(E::NoEntry),
                };
            }
        }
        let res = st.0.lookup(dir32, name);
        match res {
            Ok(ino) => {
                st.1.put_dir_entry(dir32, name, Some(ino));
                Ok(ino)
            }
            Err(E::NoEntry) => {
                st.1.put_dir_entry(dir32, name, None);
                Err(E::NoEntry)
            }
            Err(err) => Err(err),
        }
    }

    fn walk_same_fs_inner(
        open_refs: &SpinLock<Ext4OpenRefs>,
        st: &mut (Ext4<D>, Ext4MetaCache),
        start32: u32,
        path: &str,
        pos0: usize,
        submounts: &[Ino],
        add_open_ref: bool,
        follow_final: bool,
    ) -> (res: WalkFastRes)
        requires
            old(st).0.wf(),
        ensures
            final(st).0.wf(),
    {
        let bytes = path.as_bytes();
        let blen = bytes.len();
        let mut pos = pos0;
        if pos >= blen {
            return WalkFastRes::Fallback;
        }
        let rem_len = blen - pos;
        if st.1.last_walk_valid
            && st.1.last_walk_start == start32
            && rem_len == st.1.last_walk_plen
            && rem_len <= 128usize
        {
            let mut eq = true;
            let mut wi: usize = 0;
            while wi < rem_len
                invariant
                    0 <= wi <= rem_len,
                    rem_len <= 128usize,
                    pos + rem_len == blen,
                    blen == bytes@.len(),
                decreases rem_len - wi,
            {
                if bytes[pos + wi] != st.1.last_walk_path[wi] {
                    eq = false;
                    break;
                }
                wi += 1;
            }
            if eq {
                let target_ext = st.1.last_walk_stat;
                let mode = target_ext.mode as u32;
                if !follow_final || !is_lnk(mode) {
                    let mid64 = st.1.last_walk_mid_ino as Ino;
                    let tgt64 = st.1.last_walk_ino as Ino;
                    let mut sub_hit = false;
                    let mut sj: usize = 0;
                    while sj < submounts.len()
                        invariant 0 <= sj <= submounts@.len(),
                        decreases submounts@.len() - sj,
                    {
                        let sm = submounts[sj];
                        if sm == tgt64 || (mid64 != 0u64 && sm == mid64) {
                            sub_hit = true;
                            break;
                        }
                        sj += 1;
                    }
                    if !sub_hit {
                        if add_open_ref {
                            let fmt = mode & S_IFMT;
                            if fmt != S_IFREG && fmt != S_IFDIR {
                                return WalkFastRes::Fallback;
                            }
                            open_refs.lock_irqsave().inc(st.1.last_walk_ino);
                        }
                        let attr = Attr {
                            ino: tgt64,
                            mode,
                            nlink: target_ext.links as u32,
                            uid: target_ext.uid,
                            gid: target_ext.gid,
                            size: target_ext.size,
                            blocks: target_ext.blocks512,
                            blksize: 4096,
                            rdev: target_ext.rdev,
                            atime: if target_ext.atime_sec > 0 { target_ext.atime_sec as u64 } else { 0 },
                            mtime: if target_ext.mtime_sec > 0 { target_ext.mtime_sec as u64 } else { 0 },
                            ctime: if target_ext.ctime_sec > 0 { target_ext.ctime_sec as u64 } else { 0 },
                        };
                        return WalkFastRes::Hit(WalkFastHit {
                            ino: tgt64,
                            parent_ino: st.1.last_walk_parent as Ino,
                            symlinks_followed: false,
                            self_pid: 0,
                            attr,
                            atime_ns: target_ext.atime_nsec,
                            mtime_ns: target_ext.mtime_nsec,
                            ctime_ns: target_ext.ctime_nsec,
                            iflags: target_ext.flags,
                            has_xattrs: add_open_ref && target_ext.has_xattrs,
                        });
                    }
                }
            }
        }
        let mut cur: u32 = start32;
        let mut cur_st = match Self::cached_stat_ext(st, cur) {
            Ok(s) => s,
            Err(err) => return WalkFastRes::Err(e(err)),
        };
        if blen == 1 && bytes[0] == b'.' {
            let mode = cur_st.mode as u32;
            if follow_final && is_lnk(mode) {
                return WalkFastRes::Fallback;
            }
            if add_open_ref {
                let fmt = mode & S_IFMT;
                if fmt != S_IFREG && fmt != S_IFDIR {
                    return WalkFastRes::Fallback;
                }
                open_refs.lock_irqsave().inc(cur);
            }
            let cur64 = cur as Ino;
            let attr = Attr {
                ino: cur64,
                mode,
                nlink: cur_st.links as u32,
                uid: cur_st.uid,
                gid: cur_st.gid,
                size: cur_st.size,
                blocks: cur_st.blocks512,
                blksize: 4096,
                rdev: cur_st.rdev,
                atime: if cur_st.atime_sec > 0 { cur_st.atime_sec as u64 } else { 0 },
                mtime: if cur_st.mtime_sec > 0 { cur_st.mtime_sec as u64 } else { 0 },
                ctime: if cur_st.ctime_sec > 0 { cur_st.ctime_sec as u64 } else { 0 },
            };
            return WalkFastRes::Hit(WalkFastHit {
                ino: cur64,
                parent_ino: cur64,
                symlinks_followed: false,
                self_pid: 0,
                attr,
                atime_ns: cur_st.atime_nsec,
                mtime_ns: cur_st.mtime_nsec,
                ctime_ns: cur_st.ctime_nsec,
                iflags: cur_st.flags,
                has_xattrs: add_open_ref && cur_st.has_xattrs,
            });
        }
        let mut comp_cnt: usize = 0;
        let mut mid_ino: u32 = 0;
        while pos < blen
            invariant
                0 <= pos <= blen,
                pos0 + rem_len == blen,
                blen == bytes@.len(),
                st.0.wf(),
            decreases blen - pos,
        {
            let cstart = pos;
            while pos < blen && bytes[pos] != b'/'
                invariant cstart <= pos <= blen, blen == bytes@.len(),
                decreases blen - pos,
            {
                pos += 1;
            }
            let cend = pos;
            while pos < blen && bytes[pos] == b'/'
                invariant cstart <= cend <= pos <= blen, blen == bytes@.len(),
                decreases blen - pos,
            {
                pos += 1;
            }
            let comp = match vops::str_subslice(path, cstart, cend) {
                Some(s) => s,
                None => return WalkFastRes::Fallback,
            };
            if comp == ".." {
                return WalkFastRes::Fallback;
            }
            if comp == "." {
                let dm = cur_st.mode as u32;
                if !is_dir(dm) {
                    return WalkFastRes::Err(ENOTDIR);
                }
                if cur_st.links == 0 {
                    return WalkFastRes::Err(ENOENT);
                }
                if (((dm >> 6) & (dm >> 3) & dm) & MAY_EXEC) != MAY_EXEC {
                    return WalkFastRes::Fallback;
                }
                if pos >= blen {
                    if add_open_ref {
                        let fmt = dm & S_IFMT;
                        if fmt != S_IFREG && fmt != S_IFDIR {
                            return WalkFastRes::Fallback;
                        }
                        open_refs.lock_irqsave().inc(cur);
                    }
                    let cur64 = cur as Ino;
                    let attr = Attr {
                        ino: cur64,
                        mode: dm,
                        nlink: cur_st.links as u32,
                        uid: cur_st.uid,
                        gid: cur_st.gid,
                        size: cur_st.size,
                        blocks: cur_st.blocks512,
                        blksize: 4096,
                        rdev: cur_st.rdev,
                        atime: if cur_st.atime_sec > 0 { cur_st.atime_sec as u64 } else { 0 },
                        mtime: if cur_st.mtime_sec > 0 { cur_st.mtime_sec as u64 } else { 0 },
                        ctime: if cur_st.ctime_sec > 0 { cur_st.ctime_sec as u64 } else { 0 },
                    };
                    return WalkFastRes::Hit(WalkFastHit {
                        ino: cur64,
                        parent_ino: cur64,
                        symlinks_followed: false,
                        self_pid: 0,
                        attr,
                        atime_ns: cur_st.atime_nsec,
                        mtime_ns: cur_st.mtime_nsec,
                        ctime_ns: cur_st.ctime_nsec,
                        iflags: cur_st.flags,
                        has_xattrs: add_open_ref && cur_st.has_xattrs,
                    });
                }
                continue;
            }
            comp_cnt = comp_cnt.saturating_add(1);
            if comp.len() > NAME_MAX {
                return WalkFastRes::Err(ENAMETOOLONG);
            }
            let dm = cur_st.mode as u32;
            if !is_dir(dm) {
                return WalkFastRes::Err(ENOTDIR);
            }
            if cur_st.links == 0 {
                return WalkFastRes::Err(ENOENT);
            }
            if (((dm >> 6) & (dm >> 3) & dm) & MAY_EXEC) != MAY_EXEC {
                return WalkFastRes::Fallback;
            }
            let next_ino32 = match Self::cached_lookup(st, cur, comp) {
                Ok(i) => i,
                Err(err) => return WalkFastRes::Err(e(err)),
            };
            let next_ino = next_ino32 as Ino;
            let mut is_sub = false;
            let mut sj: usize = 0;
            while sj < submounts.len()
                invariant 0 <= sj <= submounts@.len(),
                decreases submounts@.len() - sj,
            {
                if submounts[sj] == next_ino {
                    is_sub = true;
                    break;
                }
                sj += 1;
            }
            if is_sub {
                return WalkFastRes::MountCross { ino: next_ino, rest_off: pos, symlinks_followed: false };
            }
            let parent_ino = cur as Ino;
            let parent32 = cur;
            cur = next_ino32;
            if pos >= blen {
                let target_ext = match Self::cached_stat_ext(st, next_ino32) {
                    Ok(s) => s,
                    Err(err) => return WalkFastRes::Err(e(err)),
                };
                let mode = target_ext.mode as u32;
                if follow_final && is_lnk(mode) {
                    return WalkFastRes::Fallback;
                }
                if add_open_ref {
                    let fmt = mode & S_IFMT;
                    if fmt != S_IFREG && fmt != S_IFDIR {
                        return WalkFastRes::Fallback;
                    }
                    open_refs.lock_irqsave().inc(cur);
                }
                if comp_cnt <= 2usize && !is_lnk(mode) && rem_len <= 128usize {
                    st.1.last_walk_start = start32;
                    st.1.last_walk_plen = rem_len;
                    let mut wi: usize = 0;
                    while wi < rem_len
                        invariant
                            0 <= wi <= rem_len,
                            rem_len <= 128usize,
                            pos0 + rem_len == blen,
                            blen == bytes@.len(),
                        decreases rem_len - wi,
                    {
                        st.1.last_walk_path[wi] = bytes[pos0 + wi];
                        wi += 1;
                    }
                    st.1.last_walk_mid_ino = mid_ino;
                    st.1.last_walk_ino = next_ino32;
                    st.1.last_walk_parent = parent32;
                    st.1.last_walk_stat = target_ext;
                    st.1.last_walk_valid = true;
                }
                let attr = Attr {
                    ino: next_ino,
                    mode,
                    nlink: target_ext.links as u32,
                    uid: target_ext.uid,
                    gid: target_ext.gid,
                    size: target_ext.size,
                    blocks: target_ext.blocks512,
                    blksize: 4096,
                    rdev: target_ext.rdev,
                    atime: if target_ext.atime_sec > 0 { target_ext.atime_sec as u64 } else { 0 },
                    mtime: if target_ext.mtime_sec > 0 { target_ext.mtime_sec as u64 } else { 0 },
                    ctime: if target_ext.ctime_sec > 0 { target_ext.ctime_sec as u64 } else { 0 },
                };
                return WalkFastRes::Hit(WalkFastHit {
                    ino: next_ino,
                    parent_ino,
                    symlinks_followed: false,
                    self_pid: 0,
                    attr,
                    atime_ns: target_ext.atime_nsec,
                    mtime_ns: target_ext.mtime_nsec,
                    ctime_ns: target_ext.ctime_nsec,
                    iflags: target_ext.flags,
                    has_xattrs: add_open_ref && target_ext.has_xattrs,
                });
            }
            let target_st = match Self::cached_stat_ext(st, next_ino32) {
                Ok(s) => s,
                Err(err) => return WalkFastRes::Err(e(err)),
            };
            if is_lnk(target_st.mode as u32) {
                return WalkFastRes::Fallback;
            }
            if comp_cnt == 1usize {
                mid_ino = next_ino32;
            }
            cur_st = target_st;
        }
        WalkFastRes::Fallback
    }

    fn unlink_inner(open_refs: &SpinLock<Ext4OpenRefs>, st: &mut (Ext4<D>, Ext4MetaCache), dir32: u32, name: &str) -> (res: Result<u32>)
        requires
            old(st).0.wf(),
        ensures
            final(st).0.wf(),
    {
        if open_refs.lock_irqsave().is_empty() {
            match st.0.unlink_ex(dir32, name, true) {
                Ok(ino) => {
                    st.1.invalidate_entry(dir32, name);
                    st.1.invalidate_link(ino);
                    st.1.invalidate_stat(dir32);
                    st.1.invalidate_stat(ino);
                    return Ok(ino);
                }
                Err(err) => return Err(e(err)),
            }
        }
        let target_ino = match Self::cached_lookup(st, dir32, name) {
            Ok(i) => i,
            Err(err) => return Err(e(err)),
        };
        let is_open = open_refs.lock_irqsave().contains(target_ino);
        let ino = match st.0.unlink_ex(dir32, name, !is_open) {
            Ok(i) => i,
            Err(err) => return Err(e(err)),
        };
        st.1.invalidate_entry(dir32, name);
        st.1.invalidate_link(ino);
        st.1.invalidate_stat(dir32);
        st.1.invalidate_stat(ino);
        let still_open = if is_open {
            let mut or = open_refs.lock_irqsave();
            if or.contains(ino) {
                or.mark_orphan(ino);
                true
            } else {
                false
            }
        } else {
            false
        };
        if is_open && !still_open {
            if let Err(err) = st.0.evict(ino) {
                return Err(e(err));
            }
        }
        Ok(ino)
    }

    fn rmdir_inner(open_refs: &SpinLock<Ext4OpenRefs>, st: &mut (Ext4<D>, Ext4MetaCache), dir32: u32, name: &str) -> (res: Result<()>)
        requires
            old(st).0.wf(),
        ensures
            final(st).0.wf(),
    {
        let ino = match st.0.rmdir_noevict(dir32, name) {
            Ok(i) => i,
            Err(err) => return Err(e(err)),
        };
        st.1.invalidate_entry(dir32, name);
        st.1.invalidate_dir(ino);
        st.1.invalidate_link(ino);
        st.1.invalidate_stat(dir32);
        st.1.invalidate_stat(ino);
        let still_open = {
            let mut or = open_refs.lock_irqsave();
            if or.contains(ino) {
                or.mark_orphan(ino);
                true
            } else {
                false
            }
        };
        if !still_open {
            if let Err(err) = st.0.evict(ino) {
                return Err(e(err));
            }
        }
        Ok(())
    }

    fn setattr_inner(f: &mut Ext4<D>, ino32: u32, a: &SetAttr) -> (res: Result<()>)
        requires
            old(f).wf(),
        ensures
            final(f).wf(),
    {
        if let Some(s) = a.size {
            let bs = f.block_size();
            if bs == 1024 || bs == 2048 || bs == 4096 {
                let _ = ext4_truncate_bounds(s, bs)?;
            }
            if let Err(err) = f.truncate(ino32, s) {
                return Err(e(err));
            }
        }
        if let Some(m) = a.mode {
            if let Err(err) = f.set_mode(ino32, m as u16) {
                return Err(e(err));
            }
        }
        if a.uid.is_some() || a.gid.is_some() {
            let st = match f.stat(ino32) {
                Ok(s) => s,
                Err(err) => return Err(e(err)),
            };
            let uid = match a.uid {
                Some(u) => u,
                None => st.uid,
            };
            let gid = match a.gid {
                Some(g) => g,
                None => st.gid,
            };
            if let Err(err) = f.set_owner(ino32, uid, gid) {
                return Err(e(err));
            }
        }
        if a.atime.is_some() || a.mtime.is_some() {
            let at = match a.atime {
                Some(t) => Some(t as u32),
                None => None,
            };
            let mt = match a.mtime {
                Some(t) => Some(t as u32),
                None => None,
            };
            if let Err(err) = f.set_times(ino32, at, mt) {
                return Err(e(err));
            }
        }
        Ok(())
    }

    fn fs_ctl_inner(f: &mut Ext4<D>, ino: Ino, ino32: u32, op: FsOp<'_>) -> (res: Result<FsOpReply>)
        requires
            old(f).wf(),
        ensures
            final(f).wf(),
    {
        match op {
            FsOp::GetXattr(name) => {
                match f.get_xattr(ino32, name) {
                    Ok(v) => Ok(FsOpReply::Bytes(v)),
                    Err(E::NoEntry) => Err(ENODATA),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::SetXattr { name, val, flags } => {
                if (flags & !3) != 0 {
                    return Err(EINVAL);
                }
                if (flags & 1) != 0 && f.get_xattr(ino32, name).is_ok() {
                    return Err(EEXIST);
                }
                if (flags & 2) != 0 {
                    match f.get_xattr(ino32, name) {
                        Ok(_) => {}
                        Err(E::NoEntry) => return Err(ENODATA),
                        Err(err) => return Err(e(err)),
                    }
                }
                match f.set_xattr(ino32, name, val) {
                    Ok(()) => Ok(FsOpReply::Ok),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::ListXattr => {
                match f.list_xattr(ino32) {
                    Ok(v) => Ok(FsOpReply::Names(v)),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::RemoveXattr(name) => {
                match f.remove_xattr(ino32, name) {
                    Ok(()) => Ok(FsOpReply::Ok),
                    Err(E::NoEntry) => Err(ENODATA),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::GetIflags => {
                match f.get_iflags(ino32) {
                    Ok(fl) => Ok(FsOpReply::U32(fl)),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::SetIflags(fl) => {
                match f.set_iflags(ino32, fl) {
                    Ok(()) => Ok(FsOpReply::Ok),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::GetAttrExt => {
                let s = match f.stat_ext(ino32) {
                    Ok(s) => s,
                    Err(err) => return Err(e(err)),
                };
                Ok(FsOpReply::Attr(AttrExt {
                    attr: Attr {
                        ino,
                        mode: s.mode as u32,
                        nlink: s.links as u32,
                        uid: s.uid,
                        gid: s.gid,
                        rdev: s.rdev,
                        size: s.size,
                        blocks: s.blocks512,
                        blksize: 4096,
                        atime: if s.atime_sec > 0 { s.atime_sec as u64 } else { 0 },
                        mtime: if s.mtime_sec > 0 { s.mtime_sec as u64 } else { 0 },
                        ctime: if s.ctime_sec > 0 { s.ctime_sec as u64 } else { 0 },
                    },
                    atime_ns: s.atime_nsec,
                    mtime_ns: s.mtime_nsec,
                    ctime_ns: s.ctime_nsec,
                    btime: if s.btime_sec > 0 { s.btime_sec as u64 } else { 0 },
                    btime_ns: s.btime_nsec,
                }))
            }
            FsOp::SetAttrExt(se) => {
                if let Some(s) = se.base.size {
                    let bs = f.block_size();
                    if bs == 1024 || bs == 2048 || bs == 4096 {
                        let _ = ext4_truncate_bounds(s, bs)?;
                    }
                    if let Err(err) = f.truncate(ino32, s) {
                        return Err(e(err));
                    }
                }
                if let Some(m) = se.base.mode {
                    if let Err(err) = f.set_mode(ino32, m as u16) {
                        return Err(e(err));
                    }
                }
                if se.base.uid.is_some() || se.base.gid.is_some() {
                    let st = match f.stat(ino32) {
                        Ok(s) => s,
                        Err(err) => return Err(e(err)),
                    };
                    let uid = match se.base.uid {
                        Some(u) => u,
                        None => st.uid,
                    };
                    let gid = match se.base.gid {
                        Some(g) => g,
                        None => st.gid,
                    };
                    if let Err(err) = f.set_owner(ino32, uid, gid) {
                        return Err(e(err));
                    }
                }
                if se.base.atime.is_some() || se.base.mtime.is_some() || se.atime_ns.is_some() || se.mtime_ns.is_some() {
                    let at = match (se.base.atime, se.atime_ns) {
                        (Some(sec), Some(ns)) => Some((sec as i64, ns)),
                        (Some(sec), None) => Some((sec as i64, 0u32)),
                        (None, Some(ns)) => {
                            let cur = match f.stat_ext(ino32) {
                                Ok(c) => c,
                                Err(err) => return Err(e(err)),
                            };
                            Some((cur.atime_sec, ns))
                        }
                        (None, None) => None,
                    };
                    let mt = match (se.base.mtime, se.mtime_ns) {
                        (Some(sec), Some(ns)) => Some((sec as i64, ns)),
                        (Some(sec), None) => Some((sec as i64, 0u32)),
                        (None, Some(ns)) => {
                            let cur = match f.stat_ext(ino32) {
                                Ok(c) => c,
                                Err(err) => return Err(e(err)),
                            };
                            Some((cur.mtime_sec, ns))
                        }
                        (None, None) => None,
                    };
                    if let Err(err) = f.set_times_ns(ino32, at, mt, None) {
                        return Err(e(err));
                    }
                }
                Ok(FsOpReply::Ok)
            }
            FsOp::Fallocate { mode, off, len } => {
                match f.fallocate(ino32, mode, off, len) {
                    Ok(()) => Ok(FsOpReply::Ok),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::FsyncFile(datasync) => {
                let res = if datasync { f.fdatasync(ino32) } else { f.fsync() };
                match res {
                    Ok(()) => Ok(FsOpReply::Ok),
                    Err(err) => Err(e(err)),
                }
            }
            FsOp::FlushFile(_) | FsOp::Forget(_) | FsOp::LinkFollowed { .. } => Ok(FsOpReply::Ok),
        }
    }

    fn swap_pages_arc_locked(
        st: &mut (Ext4<D>, Ext4MetaCache),
        ino32: u32,
        start_pg: usize,
        pages: &mut [Option<Arc<Vec<u8>>>],
    ) -> (res: Result<bool>)
        requires
            old(st).0.wf(),
            pages@.len() > 0,
            start_pg <= u32::MAX as usize,
            pages@.len() <= (u32::MAX as usize) - start_pg,
        ensures
            final(st).0.wf(),
    {
        let count = pages.len();
        if count >= 2usize {
            match st.0.write_pages_arc_append(ino32, start_pg, pages) {
                Ok(true) => {
                    st.1.invalidate_stat(ino32);
                    return Ok(true);
                }
                Ok(false) => {}
                Err(err) => return Err(e(err)),
            }
        }
        let mut i: usize = 0;
        let mut any_ok = false;
        while i < count
            invariant
                0 <= i <= count,
                count == pages@.len(),
                start_pg + count <= u32::MAX as usize,
                st.0.wf(),
            decreases count - i,
        {
            let Some(p) = pages[i].take() else {
                if any_ok {
                    st.1.invalidate_stat(ino32);
                }
                return Ok(false);
            };
            match st.0.write_page_arc(ino32, start_pg + i, p) {
                Ok(Some(old_opt)) => {
                    any_ok = true;
                    pages[i] = old_opt;
                }
                Ok(None) => {
                    if any_ok {
                        st.1.invalidate_stat(ino32);
                    }
                    return Ok(false);
                }
                Err(err) => {
                    if any_ok {
                        st.1.invalidate_stat(ino32);
                    }
                    return Err(e(err));
                }
            }
            i += 1;
        }
        if any_ok {
            st.1.invalidate_stat(ino32);
        }
        Ok(true)
    }
}

impl<D: Disk + Send> FileSystem for Ext4Fs<D> {
    fn name(&self) -> &'static str { "ext4" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { ::ext4::ROOT_INO as Ino }

    fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> {
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let res = Self::cached_lookup(g.borrow_mut(), dir32, name);
        g.unlock();
        match res {
            Ok(i) => Ok(i as Ino),
            Err(err) => Err(e(err)),
        }
    }

    fn getattr(&self, ino: Ino) -> Result<Attr> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = Self::cached_stat_ext(g.borrow_mut(), ino32);
        g.unlock();
        match res {
            Ok(s) => Ok(Attr {
                ino,
                mode: s.mode as u32,
                nlink: s.links as u32,
                uid: s.uid,
                gid: s.gid,
                rdev: s.rdev,
                size: s.size,
                blocks: s.blocks512,
                blksize: 4096,
                atime: if s.atime_sec > 0 { s.atime_sec as u64 } else { 0 },
                mtime: if s.mtime_sec > 0 { s.mtime_sec as u64 } else { 0 },
                ctime: if s.ctime_sec > 0 { s.ctime_sec as u64 } else { 0 },
            }),
            Err(err) => Err(e(err)),
        }
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<usize> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.read(ino32, off, buf);
        g.unlock();
        match res {
            Ok(n) => Ok(n),
            Err(err) => Err(e(err)),
        }
    }

    fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<(usize, Attr)> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.read_with_stat(ino32, off, buf);
        g.unlock();
        let (n, s) = match res {
            Ok(x) => x,
            Err(err) => return Err(e(err)),
        };
        Ok((n, Attr {
            ino,
            mode: s.mode as u32,
            nlink: s.links as u32,
            uid: s.uid,
            gid: s.gid,
            size: s.size,
            blocks: s.blocks512,
            blksize: 4096,
            rdev: s.rdev,
            atime: s.atime as u64,
            mtime: s.mtime as u64,
            ctime: s.ctime as u64,
        }))
    }

    fn read_page_arc(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, Attr)>> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.read_page_arc(ino32, pg);
        g.unlock();
        match res {
            Ok(Some((page_opt, file_len, s))) => Ok(Some((
                page_opt,
                file_len,
                Attr {
                    ino,
                    mode: s.mode as u32,
                    nlink: s.links as u32,
                    uid: s.uid,
                    gid: s.gid,
                    size: s.size,
                    blocks: s.blocks512,
                    blksize: 4096,
                    rdev: s.rdev,
                    atime: s.atime as u64,
                    mtime: s.mtime as u64,
                    ctime: s.ctime as u64,
                },
            ))),
            Ok(None) => Ok(None),
            Err(err) => Err(e(err)),
        }
    }

    fn read_page_arc_fast(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, u64)>> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.read_page_arc_fast(ino32, pg);
        g.unlock();
        match res {
            Ok(v) => Ok(v),
            Err(err) => Err(e(err)),
        }
    }

    fn read_pages_arc_fast(&self, ino: Ino, start_pg: usize, out: &mut [Option<Arc<Vec<u8>>>]) -> Result<Option<(usize, usize, u64)>> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.read_pages_arc_fast(ino32, start_pg, out);
        g.unlock();
        match res {
            Ok(v) => Ok(v),
            Err(err) => Err(e(err)),
        }
    }

    fn shrink_cache(&self, target_pages: usize) -> usize {
        if target_pages == 0 {
            return 0;
        }
        let Some(mut g) = self.fs.try_lock_inv() else {
            return 0;
        };
        let evicted = g.borrow_mut().0.shrink_cache(target_pages);
        g.unlock();
        evicted
    }

    fn walk_same_fs(&self, start: Ino, path: &str, submounts: &[Ino], _mount_prefix: Option<&str>, add_open_ref: bool, follow_final: bool) -> WalkFastRes {
        let Ok(start32) = ext4_ino_u32(start) else {
            return WalkFastRes::Fallback;
        };
        let bytes = path.as_bytes();
        let blen = bytes.len();
        if blen == 0 || bytes[blen - 1] == b'/' {
            return WalkFastRes::Fallback;
        }
        let mut si: usize = 0;
        while si < submounts.len()
            invariant 0 <= si <= submounts@.len(),
            decreases submounts@.len() - si,
        {
            if submounts[si] == start {
                return WalkFastRes::Fallback;
            }
            si += 1;
        }
        let mut pos: usize = 0;
        while pos < blen && bytes[pos] == b'/'
            invariant 0 <= pos <= blen, blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        if pos >= blen {
            return WalkFastRes::Fallback;
        }
        let mut g = self.fs.lock_inv();
        let res = Self::walk_same_fs_inner(&self.open_refs, g.borrow_mut(), start32, path, pos, submounts, add_open_ref, follow_final);
        g.unlock();
        res
    }

    fn inode_gen(&self, ino: Ino) -> u32 {
        let Ok(ino32) = ext4_ino_u32(ino) else {
            return 0;
        };
        let mut g = self.fs.lock_inv();
        let res = Self::cached_stat_ext(g.borrow_mut(), ino32);
        g.unlock();
        match res {
            Ok(s) => s.generation,
            Err(_) => 0,
        }
    }

    fn swap_page_arc(&self, ino: Ino, pg: usize, page: Arc<Vec<u8>>) -> Result<Option<Option<Arc<Vec<u8>>>>> {
        let ino32 = ext4_ino_u32(ino)?;
        if pg >= (u32::MAX as usize) {
            return Err(EFBIG);
        }
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let res = st.0.write_page_arc(ino32, pg, page);
        if res.is_ok() {
            st.1.invalidate_stat(ino32);
        }
        g.unlock();
        match res {
            Ok(v) => Ok(v),
            Err(err) => Err(e(err)),
        }
    }

    fn swap_pages_arc_slice(&self, ino: Ino, start_pg: usize, pages: &mut [Option<Arc<Vec<u8>>>]) -> Result<bool> {
        let count = pages.len();
        if count == 0 {
            return Ok(true);
        }
        let ino32 = ext4_ino_u32(ino)?;
        if start_pg > (u32::MAX as usize) || count > (u32::MAX as usize) - start_pg {
            return Err(EFBIG);
        }
        let mut vi: usize = 0;
        while vi < count
            invariant 0 <= vi <= count, count == pages@.len(),
            decreases count - vi,
        {
            match &pages[vi] {
                Some(p) if p.len() == 4096usize => {}
                _ => return Ok(false),
            }
            vi += 1;
        }
        let mut g = self.fs.lock_inv();
        let res = Self::swap_pages_arc_locked(g.borrow_mut(), ino32, start_pg, pages);
        g.unlock();
        res
    }

    fn getdents64_into(&self, dir: Ino, start_idx: usize, dst: &mut [u8]) -> Result<Option<(usize, usize, Attr)>> {
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.getdents64_into(dir32, start_idx, dst);
        g.unlock();
        match res {
            Ok((pos, next_idx, s)) => Ok(Some((
                pos,
                next_idx,
                Attr {
                    ino: dir,
                    mode: s.mode as u32,
                    nlink: s.links as u32,
                    uid: s.uid,
                    gid: s.gid,
                    size: s.size,
                    blocks: s.blocks512,
                    blksize: 4096,
                    rdev: s.rdev,
                    atime: s.atime as u64,
                    mtime: s.mtime as u64,
                    ctime: s.ctime as u64,
                },
            ))),
            Err(err) => Err(e(err)),
        }
    }

    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> Result<usize> {
        let _mg = ext4_begin_mut();
        let ino32 = ext4_ino_u32(ino)?;
        let _ = ext4_write_bounds(off, buf.len())?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        if !buf.is_empty() && off >= st.0.max_bytes() {
            g.unlock();
            return Err(EFBIG);
        }
        let res = st.0.write(ino32, off, buf);
        if res.is_ok() {
            st.1.invalidate_stat(ino32);
        }
        g.unlock();
        match res {
            Ok(n) => Ok(n),
            Err(err) => Err(e(err)),
        }
    }

    fn readdir(&self, dir: Ino) -> Result<Vec<DirEntry>> {
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.readdir(dir32);
        g.unlock();
        let v = match res {
            Ok(v) => v,
            Err(err) => return Err(e(err)),
        };
        let n = v.len();
        let mut out = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == v@.len(),
            decreases n - i,
        {
            out.push(DirEntry {
                ino: v[i].ino as Ino,
                name: v[i].name.clone(),
                dtype: ext4_ftype_to_dtype(v[i].ftype),
            });
            i += 1;
        }
        Ok(out)
    }

    fn find_child_name(&self, dir: Ino, child: Ino) -> Result<Option<String>> {
        let dir32 = ext4_ino_u32(dir)?;
        let child32 = ext4_ino_u32(child)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.find_child_name(dir32, child32);
        g.unlock();
        match res {
            Ok(v) => Ok(v),
            Err(err) => Err(e(err)),
        }
    }

    fn create(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mode = ext4_create_mode(mode);
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let known_absent = matches!(st.1.get_dir_entry(dir32, name), Some(None));
        let res = if known_absent {
            st.0.create_node_unchecked_absent(dir32, name, mode as u16, rdev)
        } else {
            st.0.create_node(dir32, name, mode as u16, rdev)
        };
        if let Ok(i) = res {
            st.1.put_dir_entry(dir32, name, Some(i));
            st.1.invalidate_stat(dir32);
            st.1.invalidate_stat(i);
            st.1.invalidate_dir(i);
            let _ = st.1.complete_dirs.insert(i);
        }
        g.unlock();
        match res {
            Ok(i) => Ok(i as Ino),
            Err(err) => Err(e(err)),
        }
    }

    fn create_open(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mode = ext4_create_mode(mode);
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let known_absent = matches!(st.1.get_dir_entry(dir32, name), Some(None));
        let res = if known_absent {
            st.0.create_node_unchecked_absent(dir32, name, mode as u16, rdev)
        } else {
            st.0.create_node(dir32, name, mode as u16, rdev)
        };
        if let Ok(i) = res {
            self.open_refs.lock_irqsave().inc(i);
            st.1.put_dir_entry(dir32, name, Some(i));
            st.1.invalidate_stat(dir32);
            st.1.invalidate_stat(i);
        }
        g.unlock();
        match res {
            Ok(i) => Ok(i as Ino),
            Err(err) => Err(e(err)),
        }
    }

    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> Result<Ino> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let res = st.0.mkdir(dir32, name, mode as u16);
        if let Ok(i) = res {
            st.1.put_dir_entry(dir32, name, Some(i));
            st.1.invalidate_stat(dir32);
            st.1.invalidate_stat(i);
            st.1.invalidate_dir(i);
            let _ = st.1.complete_dirs.insert(i);
        }
        g.unlock();
        match res {
            Ok(i) => Ok(i as Ino),
            Err(err) => Err(e(err)),
        }
    }

    fn unlink(&self, dir: Ino, name: &str) -> Result<()> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let res = Self::unlink_inner(&self.open_refs, g.borrow_mut(), dir32, name);
        g.unlock();
        res.map(|_| ())
    }

    fn unlink_ino(&self, dir: Ino, name: &str) -> Result<Option<Ino>> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let res = Self::unlink_inner(&self.open_refs, g.borrow_mut(), dir32, name);
        g.unlock();
        res.map(|i| Some(i as Ino))
    }

    fn rmdir(&self, dir: Ino, name: &str) -> Result<()> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let res = Self::rmdir_inner(&self.open_refs, g.borrow_mut(), dir32, name);
        g.unlock();
        res
    }

    fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> {
        let _mg = ext4_begin_mut();
        let odir32 = ext4_ino_u32(odir)?;
        let ndir32 = ext4_ino_u32(ndir)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let victim_open = if self.open_refs.lock_irqsave().is_empty() {
            false
        } else {
            match Self::cached_lookup(st, ndir32, nname) {
                Ok(v) => self.open_refs.lock_irqsave().contains(v),
                Err(_) => false,
            }
        };
        let res = st.0.rename_ex(odir32, oname, ndir32, nname, !victim_open);
        let final_res = match res {
            Ok(orphan_opt) => {
                if odir32 != ndir32 || oname != nname {
                    if let Some(Some(moved)) = st.1.get_dir_entry(odir32, oname) {
                        st.1.invalidate_stat(moved);
                    }
                    if let Some(Some(prev)) = st.1.get_dir_entry(ndir32, nname) {
                        st.1.invalidate_dir(prev);
                        st.1.invalidate_link(prev);
                        st.1.invalidate_stat(prev);
                    }
                    st.1.invalidate_entry(odir32, oname);
                    st.1.invalidate_entry(ndir32, nname);
                    let _ = st.1.complete_dirs.remove(&ndir32);
                    st.1.invalidate_stat(odir32);
                    st.1.invalidate_stat(ndir32);
                }
                if let Some(orph) = orphan_opt {
                    st.1.invalidate_dir(orph);
                    st.1.invalidate_link(orph);
                    st.1.invalidate_stat(orph);
                    let still_open = {
                        let mut or = self.open_refs.lock_irqsave();
                        if or.contains(orph) {
                            or.mark_orphan(orph);
                            true
                        } else {
                            false
                        }
                    };
                    if !still_open {
                        let _ = st.0.evict(orph);
                    }
                }
                Ok(())
            }
            Err(err) => Err(e(err)),
        };
        g.unlock();
        final_res
    }

    fn rename_exchange(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> {
        let _mg = ext4_begin_mut();
        let odir32 = ext4_ino_u32(odir)?;
        let ndir32 = ext4_ino_u32(ndir)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let res = st.0.rename_exchange(odir32, oname, ndir32, nname);
        if res.is_ok() {
            if let Some(Some(a)) = st.1.get_dir_entry(odir32, oname) {
                st.1.invalidate_stat(a);
            }
            if let Some(Some(b)) = st.1.get_dir_entry(ndir32, nname) {
                st.1.invalidate_stat(b);
            }
            st.1.invalidate_entry(odir32, oname);
            st.1.invalidate_entry(ndir32, nname);
            let _ = st.1.complete_dirs.remove(&odir32);
            let _ = st.1.complete_dirs.remove(&ndir32);
            st.1.invalidate_stat(odir32);
            st.1.invalidate_stat(ndir32);
        }
        g.unlock();
        match res {
            Ok(()) => Ok(()),
            Err(err) => Err(e(err)),
        }
    }

    fn symlink(&self, dir: Ino, name: &str, target: &str) -> Result<Ino> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let res = st.0.symlink(dir32, name, target);
        if let Ok(i) = res {
            st.1.put_dir_entry(dir32, name, Some(i));
            st.1.put_link(i, target);
            st.1.invalidate_stat(dir32);
            st.1.invalidate_stat(i);
        }
        g.unlock();
        match res {
            Ok(i) => Ok(i as Ino),
            Err(err) => Err(e(err)),
        }
    }

    fn readlink(&self, ino: Ino) -> Result<String> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        if let Some(hit) = st.1.get_link(ino32) {
            g.unlock();
            return Ok(hit);
        }
        let res = st.0.read_link(ino32);
        if let Ok(ref s) = res {
            st.1.put_link(ino32, s.as_str());
        }
        g.unlock();
        match res {
            Ok(s) => Ok(s),
            Err(err) => Err(e(err)),
        }
    }

    fn link(&self, ino: Ino, dir: Ino, name: &str) -> Result<()> {
        let _mg = ext4_begin_mut();
        let ino32 = ext4_ino_u32(ino)?;
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let res = st.0.link(ino32, dir32, name);
        if res.is_ok() {
            st.1.put_dir_entry(dir32, name, Some(ino32));
            st.1.invalidate_stat(dir32);
            st.1.invalidate_stat(ino32);
        }
        g.unlock();
        match res {
            Ok(()) => Ok(()),
            Err(err) => Err(e(err)),
        }
    }

    fn setattr(&self, ino: Ino, a: &SetAttr) -> Result<()> {
        let _mg = ext4_begin_mut();
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let res = Self::setattr_inner(&mut st.0, ino32, a);
        st.1.invalidate_stat(ino32);
        g.unlock();
        res
    }

    fn sync(&self) -> Result<()> {
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.sync();
        g.unlock();
        match res {
            Ok(()) => Ok(()),
            Err(err) => Err(e(err)),
        }
    }

    fn unmount(&self) -> Result<()> {
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        st.1.clear();
        let res = st.0.unmount();
        g.unlock();
        match res {
            Ok(()) => Ok(()),
            Err(err) => Err(e(err)),
        }
    }

    fn has_open_refs(&self) -> bool {
        !self.open_refs.lock_irqsave().is_empty()
    }

    fn on_mount_add(&self) {
        let _ = self.mount_refs.fetch_add(1);
    }

    fn on_mount_remove(&self) {
        let _ = self.mount_refs.fetch_dec_sat();
    }

    fn mount_refs(&self) -> usize {
        self.mount_refs.load()
    }

    fn create_tmpfile(&self, dir: Ino, mode: u32) -> Result<Ino> {
        let _mg = ext4_begin_mut();
        let dir32 = ext4_ino_u32(dir)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.create_tmpfile(dir32, mode as u16);
        if let Ok(i) = res {
            self.open_refs.lock_irqsave().mark_orphan(i);
        }
        g.unlock();
        match res {
            Ok(i) => Ok(i as Ino),
            Err(err) => Err(e(err)),
        }
    }

    fn seek_data(&self, ino: Ino, off: u64) -> Result<u64> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.seek_data_opt(ino32, off);
        g.unlock();
        match res {
            Ok(Some(pos)) => Ok(pos),
            Ok(None) => Err(ENXIO),
            Err(err) => Err(e(err)),
        }
    }

    fn seek_hole(&self, ino: Ino, off: u64) -> Result<u64> {
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let res = g.borrow_mut().0.seek_hole_opt(ino32, off);
        g.unlock();
        match res {
            Ok(Some(pos)) => Ok(pos),
            Ok(None) => Err(ENXIO),
            Err(err) => Err(e(err)),
        }
    }

    fn statfs(&self) -> StatFs {
        let g = self.fs.lock_inv();
        let st = g.borrow();
        let (b, bf, i, fi) = st.0.statfs();
        let bsize = st.0.block_size() as u64;
        g.unlock();
        StatFs { fs_type: 0xef53, bsize, blocks: b, bfree: bf, files: i as u64, ffree: fi as u64, namelen: 255 }
    }

    fn open_ref(&self, ino: Ino) {
        if let Ok(ino32) = ext4_ino_u32(ino) {
            self.open_refs.lock_irqsave().inc(ino32);
        }
    }

    fn release(&self, ino: Ino) {
        if let Ok(ino32) = ext4_ino_u32(ino) {
            let need_evict = self.open_refs.lock_irqsave().dec_and_take_orphan(ino32);
            if need_evict {
                let mut g = self.fs.lock_inv();
                let st = g.borrow_mut();
                st.1.invalidate_dir(ino32);
                st.1.invalidate_link(ino32);
                st.1.invalidate_stat(ino32);
                let _ = st.0.evict(ino32);
                g.unlock();
            }
        }
    }

    fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> Result<FsOpReply> {
        if matches!(op, FsOp::FlushFile(_) | FsOp::Forget(_) | FsOp::LinkFollowed { .. }) {
            return Ok(FsOpReply::Ok);
        }
        let _mg = if matches!(
            op,
            FsOp::SetXattr { .. }
                | FsOp::RemoveXattr(_)
                | FsOp::SetIflags(_)
                | FsOp::SetAttrExt(_)
                | FsOp::Fallocate { .. }
        ) {
            Some(ext4_begin_mut())
        } else {
            None
        };
        let ino32 = ext4_ino_u32(ino)?;
        let mut g = self.fs.lock_inv();
        let st = g.borrow_mut();
        let res = match op {
            FsOp::GetAttrExt => match Self::cached_stat_ext(st, ino32) {
                Ok(s) => Ok(FsOpReply::Attr(AttrExt {
                    attr: Attr {
                        ino,
                        mode: s.mode as u32,
                        nlink: s.links as u32,
                        uid: s.uid,
                        gid: s.gid,
                        rdev: s.rdev,
                        size: s.size,
                        blocks: s.blocks512,
                        blksize: 4096,
                        atime: if s.atime_sec > 0 { s.atime_sec as u64 } else { 0 },
                        mtime: if s.mtime_sec > 0 { s.mtime_sec as u64 } else { 0 },
                        ctime: if s.ctime_sec > 0 { s.ctime_sec as u64 } else { 0 },
                    },
                    atime_ns: s.atime_nsec,
                    mtime_ns: s.mtime_nsec,
                    ctime_ns: s.ctime_nsec,
                    btime: if s.btime_sec > 0 { s.btime_sec as u64 } else { 0 },
                    btime_ns: s.btime_nsec,
                })),
                Err(err) => Err(e(err)),
            },
            FsOp::GetIflags => match Self::cached_stat_ext(st, ino32) {
                Ok(s) => Ok(FsOpReply::U32(s.flags)),
                Err(err) => Err(e(err)),
            },
            other => {
                let mutates = matches!(
                    other,
                    FsOp::SetXattr { .. }
                        | FsOp::RemoveXattr(_)
                        | FsOp::SetIflags(_)
                        | FsOp::SetAttrExt(_)
                        | FsOp::Fallocate { .. }
                );
                let r = Self::fs_ctl_inner(&mut st.0, ino, ino32, other);
                if mutates {
                    st.1.invalidate_stat(ino32);
                }
                r
            }
        };
        g.unlock();
        res
    }
}

} // verus!
