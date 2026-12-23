// SPDX-License-Identifier: Apache-2.0
//! Verified VFS runtime: permission hooks, FileSystem/CharDevice traits,
//! path walking, mount namespace management, bind/propagation, pivot_root, and umount.
use crate::ramfs::RamFs;
use crate::*;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell, OnceSlot};
use sync::lockdep::LockClass;
use sync::mutex::{LockInv, Mutex, MutexGuard};
use sync::rwsem::RwSem;
use sync::shared::{Shared, WeakShared};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

/// Who is asking: the credential side of fs/namei.c, supplied by the
/// kernel that owns processes. Without hooks (host tests, boot) everything
/// is allowed and new files belong to root.
pub trait PermHooks: Sync {
    /// `inode_permission()`: may the caller `mask` (`MAY_*`) this inode?
    fn may(&self, a: &Attr, mask: u32) -> Result<()>;
    /// The caller's filesystem ids `(fsuid, fsgid)`, for new inodes.
    fn fsids(&self) -> (u32, u32);
    /// `check_sticky()`: in a sticky directory, only the file's or the
    /// directory's owner (or CAP_FOWNER) may remove or rename it.
    fn may_delete_sticky(&self, dir: &Attr, victim: &Attr) -> Result<()>;
    /// The caller's root (chroot): where absolute paths start and `..` stops.
    fn root(&self) -> Option<Loc>;
}

/// Non-faulting user copy callback used by in-memory filesystems (`RamFs`/`tmpfs`)
/// to copy directly from EL0 into page-cache buffers under the filesystem lock.
pub trait UserCopyFrom: Sync {
    fn copy_from_user_nofault(&self, dst: &mut [u8], ubuf: u64) -> bool;
}

pub exec static PERM: OnceSlot<Option<&'static dyn PermHooks>> = OnceSlot::new(None);
pub exec static SB_ID_SEQ: AtomicUsizeCell = AtomicUsizeCell::new(1);
pub exec static HAS_ANY_IDMAP: AtomicBoolCell = AtomicBoolCell::new(false);
pub exec static HAS_NONDIR_MOUNTS: AtomicBoolCell = AtomicBoolCell::new(false);
pub exec static VFS_RENAME_CLASS: LockClass = LockClass::new("vfs_rename");

pub fn alloc_sb_id() -> (id: usize) {
    let id = SB_ID_SEQ.fetch_add(1);
    if id == 0 { 1 } else { id }
}

pub fn set_perm<P: PermHooks + 'static>(p: &'static P) {
    PERM.set(Some(p as &'static dyn PermHooks));
}

fn perm() -> Option<&'static dyn PermHooks> {
    PERM.get()
}

pub fn may(a: &Attr, mask: u32) -> Result<()> {
    match perm() {
        Some(p) => p.may(a, mask),
        None => Ok(()),
    }
}

pub struct DcacheInv;

impl LockInv<Dcache> for DcacheInv {
    open spec fn inv(v: &Dcache) -> bool {
        v.wf()
    }
}

fn format_join_path(dp: &str, name: &str) -> String {
    let mut s = String::new();
    if !vops::str_eq(dp, "/") {
        s.push_str(dp);
    }
    s.push('/');
    s.push_str(name);
    s
}

fn format_parts_reverse(parts: &[String]) -> String {
    if parts.is_empty() {
        return String::from("/");
    }
    let mut s = String::new();
    let mut i = parts.len();
    while i > 0
        invariant
            i <= parts@.len(),
        decreases i,
    {
        i -= 1;
        s.push('/');
        s.push_str(parts[i].as_str());
    }
    s
}

/// One filesystem instance.
pub trait FileSystem: Send + Sync {
    fn name(&self) -> &'static str;
    fn root(&self) -> Ino;
    fn sb_id(&self) -> usize { 0 }
    /// Whether this filesystem tracks `atime` updates on read (false for virtual filesystems like procfs/sysfs).
    fn has_atime(&self) -> bool { true }
    /// Whether the kernel enforces generic POSIX DAC checks on this filesystem.
    /// FUSE mounts without `-o default_permissions` delegate permission enforcement
    /// to the userspace FUSE daemon (required by Android scoped storage `/sdcard`).
    fn default_permissions(&self) -> bool { true }
    fn lookup(&self, _dir: Ino, _name: &str) -> Result<Ino> { Err(ENOENT) }
    fn getattr(&self, ino: Ino) -> Result<Attr>;
    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<usize>;
    fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<(usize, Attr)> {
        let a = self.getattr(ino)?;
        if is_dir(a.mode) {
            return Err(EISDIR);
        }
        let n = self.read(ino, off, buf)?;
        Ok((n, a))
    }
    /// Zero-copy page fetch for single-page reads: returns `Some((page_opt, file_len, attr))`
    /// when supported (e.g. RamFs/tmpfs), or `None` to fall back to `read()`.
    fn read_page_arc(&self, _ino: Ino, _pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, Attr)>> {
        Ok(None)
    }
    /// Slimmer zero-copy page fetch returning `(page_opt, file_len, atime_sec)` without
    /// constructing a full `Attr` struct on the read hot path.
    fn read_page_arc_fast(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, u64)>> {
        match self.read_page_arc(ino, pg)? {
            Some((p, len, a)) => Ok(Some((p, len, a.atime))),
            None => Ok(None),
        }
    }
    /// Direct page-to-page write from caller-held `Arc<Vec<u8>>` pages (zero intermediate buffer,
    /// in-place copy into uniquely owned pages for `copy_file_range`).
    fn write_pages_from_arcs(
        &self,
        _ino: Ino,
        _off: u64,
        _pages: &[Option<Arc<Vec<u8>>>],
        _first_off: usize,
        _len: usize,
    ) -> Result<Option<usize>> {
        Ok(None)
    }
    /// Zero-alloc batch page fetch into caller-owned slice: returns `Some((filled, file_len, atime_sec))`.
    fn read_pages_arc_fast(&self, _ino: Ino, _start_pg: usize, _out: &mut [Option<Arc<Vec<u8>>>]) -> Result<Option<(usize, usize, u64)>> {
        Ok(None)
    }
    /// Non-blocking shrink of clean filesystem block/buffer caches (returns blocks evicted).
    fn shrink_cache(&self, _target_pages: usize) -> usize {
        0
    }
    /// Zero-copy aligned 4 KiB page swap for full-page writes: returns `Some(old_page_opt)`
    /// when supported (e.g. RamFs/tmpfs), or `None` to fall back to `write()`.
    fn swap_page_arc(&self, _ino: Ino, _pg: usize, _page: Arc<Vec<u8>>) -> Result<Option<Option<Arc<Vec<u8>>>>> {
        Ok(None)
    }
    /// Zero-alloc batch aligned 4 KiB page swap in-place on caller's slice (swaps old pages back into `_pages`).
    fn swap_pages_arc_slice(&self, _ino: Ino, _start_pg: usize, _pages: &mut [Option<Arc<Vec<u8>>>]) -> Result<bool> {
        Ok(false)
    }
    /// Single-copy direct non-faulting user write into an existing page (`Some(written)` on hit).
    fn write_direct_from_user(&self, _ino: Ino, _off: u64, _len: usize, _ubuf: u64, _copier: &'static dyn UserCopyFrom) -> Result<Option<usize>> {
        Ok(None)
    }
    /// Zero-alloc direct `linux_dirent64` encoder: returns `Some((bytes_written, next_idx, dir_attr))`
    /// when supported, or `None` to fall back to `readdir()`.
    fn dir_is_eof(&self, _dir: Ino, _idx: usize) -> bool {
        false
    }
    fn getdents64_into(&self, _dir: Ino, _start_idx: usize, _dst: &mut [u8]) -> Result<Option<(usize, usize, Attr)>> {
        Ok(None)
    }
    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> Result<usize>;
    fn readdir(&self, _dir: Ino) -> Result<Vec<DirEntry>> { Ok(Vec::new()) }
    fn find_child_name(&self, dir: Ino, child: Ino) -> Result<Option<String>> {
        let ents = self.readdir(dir)?;
        let mut i: usize = 0;
        while i < ents.len()
            invariant
                0 <= i <= ents@.len(),
            decreases ents@.len() - i,
        {
            let e = &ents[i];
            if e.ino == child && !(e.name.as_str() == ".") && !(e.name.as_str() == "..") {
                return Ok(Some(e.name.clone()));
            }
            i += 1;
        }
        Ok(None)
    }
    /// `mknod(2)`: regular files, devices, fifos, sockets.
    fn create(&self, _dir: Ino, _name: &str, _mode: u32, _rdev: u32) -> Result<Ino> { Err(EACCES) }
    /// Atomically create a node and take an open reference (when supported cleanly under one lock).
    fn create_open(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> {
        let ino = self.create(dir, name, mode, rdev)?;
        self.open_ref(ino);
        Ok(ino)
    }
    fn mkdir(&self, _dir: Ino, _name: &str, _mode: u32) -> Result<Ino> { Err(EACCES) }
    fn unlink(&self, _dir: Ino, _name: &str) -> Result<()> { Err(EACCES) }
    fn unlink_ino(&self, dir: Ino, name: &str) -> Result<Option<Ino>> {
        self.unlink(dir, name)?;
        Ok(None)
    }
    fn rmdir(&self, _dir: Ino, _name: &str) -> Result<()> { Err(EACCES) }
    fn rename(&self, _odir: Ino, _oname: &str, _ndir: Ino, _nname: &str) -> Result<()> { Err(EACCES) }
    fn rename_exchange(&self, _odir: Ino, _oname: &str, _ndir: Ino, _nname: &str) -> Result<()> { Err(EINVAL) }
    fn symlink(&self, _dir: Ino, _name: &str, _target: &str) -> Result<Ino> { Err(EACCES) }
    fn readlink(&self, _ino: Ino) -> Result<String> { Err(EINVAL) }
    fn link(&self, _ino: Ino, _dir: Ino, _name: &str) -> Result<()> { Err(EACCES) }
    fn setattr(&self, _ino: Ino, _a: &SetAttr) -> Result<()> { Ok(()) }
    fn fallocate(&self, _ino: Ino, _mode: u32, _off: u64, _len: u64) -> Result<()> { Err(EOPNOTSUPP) }
    fn create_tmpfile(&self, _dir: Ino, _mode: u32) -> Result<Ino> { Err(EOPNOTSUPP) }
    fn seek_data(&self, ino: Ino, off: u64) -> Result<u64> {
        let a = self.getattr(ino)?;
        if is_dir(a.mode) { return Err(EISDIR); }
        if off >= a.size { Err(ENXIO) } else { Ok(off) }
    }
    fn seek_hole(&self, ino: Ino, off: u64) -> Result<u64> {
        let a = self.getattr(ino)?;
        if is_dir(a.mode) { return Err(EISDIR); }
        if off >= a.size { Err(ENXIO) } else { Ok(a.size) }
    }
    fn allocated_pages_in_range(&self, ino: Ino, start: u64, end: u64) -> Result<u64> {
        let sz = self.getattr(ino)?.size;
        Ok(allocated_pages_count(start, end, sz))
    }
    fn sync(&self) -> Result<()> { Ok(()) }
    fn unmount(&self) -> Result<()> { self.sync() }
    fn has_open_refs(&self) -> bool { false }
    fn on_mount_add(&self) {}
    fn on_mount_remove(&self) {}
    fn mount_refs(&self) -> usize { 1 }
    fn statfs(&self) -> StatFs {
        StatFs { fs_type: 0, bsize: 0, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 0 }
    }
    /// A "magic" symlink (`proc_get_link()`): where following it lands,
    /// without going through its text -- `/proc/<pid>/fd/N` to the open file
    /// even if unlinked, `ns/*` to the namespace's inode.
    fn magic(&self, _ino: Ino) -> Option<Magic> { None }
    fn backing_fs(&self, _ino: Ino) -> Option<(usize, Ino)> { None }
    fn open_ref(&self, _ino: Ino) {}
    fn release(&self, _ino: Ino) {}
    fn inode_gen(&self, _ino: Ino) -> u32 { 0 }
    /// Optional single-lock same-filesystem fast path walk from `start` through `path`.
    /// Returns `None` to fall back to the general VFS walk (symlinks, submounts, `.`/`..`,
    /// trailing slash, non-world-exec intermediate dirs, or unsupported filesystems).
    fn walk_same_fs(&self, _start: Ino, _path: &str, _submounts: &[Ino], _mount_prefix: Option<&str>, _add_open_ref: bool, _follow_final: bool) -> WalkFastRes {
        WalkFastRes::Fallback
    }
    fn fs_ctl(&self, _ino: Ino, op: FsOp<'_>) -> Result<FsOpReply> {
        match op {
            FsOp::FlushFile(_) | FsOp::Forget(_) | FsOp::LinkFollowed { .. } => Ok(FsOpReply::Ok),
            FsOp::FsyncFile(_) => {
                self.sync()?;
                Ok(FsOpReply::Ok)
            }
            FsOp::GetAttrExt => {
                let attr = self.getattr(_ino)?;
                Ok(FsOpReply::Attr(AttrExt {
                    attr,
                    atime_ns: 0,
                    mtime_ns: 0,
                    ctime_ns: 0,
                    btime: 0,
                    btime_ns: 0,
                }))
            }
            FsOp::SetAttrExt(s) => {
                self.setattr(_ino, &s.base)?;
                Ok(FsOpReply::Ok)
            }
            FsOp::Fallocate { mode, off, len } => {
                self.fallocate(_ino, mode, off, len)?;
                Ok(FsOpReply::Ok)
            }
            FsOp::GetIflags | FsOp::SetIflags(_) => Err(ENOTTY),
            FsOp::GetXattr(_) | FsOp::SetXattr { .. } | FsOp::ListXattr | FsOp::RemoveXattr(_) => Err(EOPNOTSUPP),
        }
    }
}

struct FsBox {
    inner: Arc<dyn FileSystem>,
    rename_lock: Mutex<()>,
}

/// Concrete handle wrapping a dynamically dispatched [`FileSystem`] so cross-crate
/// verified modules can store and invoke filesystems inside `verus!` without passing
/// `dyn FileSystem` across crate boundaries.
pub struct FsHandle {
    inner: Shared<FsBox>,
}

/// Weak reference companion to [`FsHandle`] usable inside `verus!`.
pub struct WeakFsHandle {
    inner: WeakShared<FsBox>,
}

impl FsHandle {
    pub fn new<F: FileSystem + 'static>(fs: Arc<F>) -> FsHandle {
        let inner: Arc<dyn FileSystem> = fs;
        FsHandle { inner: Shared::new(FsBox { inner, rename_lock: Mutex::new(&VFS_RENAME_CLASS, ()) }) }
    }

    pub fn lock_rename(&self) -> MutexGuard<'_, ()> {
        self.inner.get().rename_lock.lock()
    }

    pub fn clone_ref(&self) -> FsHandle {
        FsHandle { inner: self.inner.clone() }
    }

    pub fn downgrade(&self) -> WeakFsHandle {
        WeakFsHandle { inner: Shared::downgrade(&self.inner) }
    }

    pub fn ptr_eq(&self, other: &FsHandle) -> bool {
        Shared::ptr_eq(&self.inner, &other.inner)
    }

    pub fn id(&self) -> u64 {
        Shared::id(&self.inner)
    }

    pub fn name(&self) -> &'static str { self.inner.get().inner.name() }
    pub fn root(&self) -> Ino { self.inner.get().inner.root() }
    pub fn sb_id(&self) -> usize { self.inner.get().inner.sb_id() }
    pub fn has_atime(&self) -> bool { self.inner.get().inner.has_atime() }
    pub fn default_permissions(&self) -> bool { self.inner.get().inner.default_permissions() }
    pub fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> { self.inner.get().inner.lookup(dir, name) }
    pub fn getattr(&self, ino: Ino) -> Result<Attr> { self.inner.get().inner.getattr(ino) }
    pub fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<usize> { self.inner.get().inner.read(ino, off, buf) }
    pub fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<(usize, Attr)> { self.inner.get().inner.read_with_attr(ino, off, buf) }
    pub fn read_page_arc(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, Attr)>> { self.inner.get().inner.read_page_arc(ino, pg) }
    pub fn read_page_arc_fast(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, u64)>> { self.inner.get().inner.read_page_arc_fast(ino, pg) }
    pub fn write_pages_from_arcs(&self, ino: Ino, off: u64, pages: &[Option<Arc<Vec<u8>>>], first_off: usize, len: usize) -> Result<Option<usize>> { self.inner.get().inner.write_pages_from_arcs(ino, off, pages, first_off, len) }
    pub fn read_pages_arc_fast(&self, ino: Ino, start_pg: usize, out: &mut [Option<Arc<Vec<u8>>>]) -> Result<Option<(usize, usize, u64)>> { self.inner.get().inner.read_pages_arc_fast(ino, start_pg, out) }
    pub fn shrink_cache(&self, target_pages: usize) -> usize { self.inner.get().inner.shrink_cache(target_pages) }
    pub fn swap_page_arc(&self, ino: Ino, pg: usize, page: Arc<Vec<u8>>) -> Result<Option<Option<Arc<Vec<u8>>>>> { self.inner.get().inner.swap_page_arc(ino, pg, page) }
    pub fn swap_pages_arc_slice(&self, ino: Ino, start_pg: usize, pages: &mut [Option<Arc<Vec<u8>>>]) -> Result<bool> { self.inner.get().inner.swap_pages_arc_slice(ino, start_pg, pages) }
    pub fn write_direct_from_user_with<U: UserCopyFrom + 'static>(
        &self,
        ino: Ino,
        off: u64,
        len: usize,
        ubuf: u64,
        copier: &'static U,
    ) -> Result<Option<usize>> {
        self.inner.get().inner.write_direct_from_user(ino, off, len, ubuf, copier as &'static dyn UserCopyFrom)
    }
    pub fn dir_is_eof(&self, dir: Ino, idx: usize) -> bool { self.inner.get().inner.dir_is_eof(dir, idx) }
    pub fn getdents64_into(&self, dir: Ino, start_idx: usize, dst: &mut [u8]) -> Result<Option<(usize, usize, Attr)>> { self.inner.get().inner.getdents64_into(dir, start_idx, dst) }
    pub fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> Result<usize> { self.inner.get().inner.write(ino, off, buf) }
    pub fn readdir(&self, dir: Ino) -> Result<Vec<DirEntry>> { self.inner.get().inner.readdir(dir) }
    pub fn find_child_name(&self, dir: Ino, child: Ino) -> Result<Option<String>> { self.inner.get().inner.find_child_name(dir, child) }
    pub fn create(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> { self.inner.get().inner.create(dir, name, mode, rdev) }
    pub fn create_open(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> { self.inner.get().inner.create_open(dir, name, mode, rdev) }
    pub fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> Result<Ino> { self.inner.get().inner.mkdir(dir, name, mode) }
    pub fn unlink(&self, dir: Ino, name: &str) -> Result<()> { self.inner.get().inner.unlink(dir, name) }
    pub fn unlink_ino(&self, dir: Ino, name: &str) -> Result<Option<Ino>> { self.inner.get().inner.unlink_ino(dir, name) }
    pub fn rmdir(&self, dir: Ino, name: &str) -> Result<()> { self.inner.get().inner.rmdir(dir, name) }
    pub fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> { self.inner.get().inner.rename(odir, oname, ndir, nname) }
    pub fn rename_exchange(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> { self.inner.get().inner.rename_exchange(odir, oname, ndir, nname) }
    pub fn symlink(&self, dir: Ino, name: &str, target: &str) -> Result<Ino> { self.inner.get().inner.symlink(dir, name, target) }
    pub fn readlink(&self, ino: Ino) -> Result<String> { self.inner.get().inner.readlink(ino) }
    pub fn link(&self, ino: Ino, dir: Ino, name: &str) -> Result<()> { self.inner.get().inner.link(ino, dir, name) }
    pub fn setattr(&self, ino: Ino, a: &SetAttr) -> Result<()> {
        let r = self.inner.get().inner.setattr(ino, a);
        if r.is_ok() && a.mode.is_some() {
            let _ = TOP_MOUNT_GEN.fetch_add(1);
        }
        r
    }
    pub fn fallocate(&self, ino: Ino, mode: u32, off: u64, len: u64) -> Result<()> { self.inner.get().inner.fallocate(ino, mode, off, len) }
    pub fn create_tmpfile(&self, dir: Ino, mode: u32) -> Result<Ino> { self.inner.get().inner.create_tmpfile(dir, mode) }
    pub fn seek_data(&self, ino: Ino, off: u64) -> Result<u64> { self.inner.get().inner.seek_data(ino, off) }
    pub fn seek_hole(&self, ino: Ino, off: u64) -> Result<u64> { self.inner.get().inner.seek_hole(ino, off) }
    pub fn allocated_pages_in_range(&self, ino: Ino, start: u64, end: u64) -> Result<u64> { self.inner.get().inner.allocated_pages_in_range(ino, start, end) }
    pub fn sync(&self) -> Result<()> { self.inner.get().inner.sync() }
    pub fn unmount(&self) -> Result<()> { self.inner.get().inner.unmount() }
    pub fn has_open_refs(&self) -> bool { self.inner.get().inner.has_open_refs() }
    pub fn on_mount_add(&self) { self.inner.get().inner.on_mount_add() }
    pub fn on_mount_remove(&self) { self.inner.get().inner.on_mount_remove() }
    pub fn mount_refs(&self) -> usize { self.inner.get().inner.mount_refs() }
    pub fn statfs(&self) -> StatFs { self.inner.get().inner.statfs() }
    pub fn magic(&self, ino: Ino) -> Option<Magic> { self.inner.get().inner.magic(ino) }
    pub fn backing_fs(&self, ino: Ino) -> Option<(usize, Ino)> { self.inner.get().inner.backing_fs(ino) }
    pub fn open_ref(&self, ino: Ino) { self.inner.get().inner.open_ref(ino) }
    pub fn release(&self, ino: Ino) { self.inner.get().inner.release(ino) }
    pub fn walk_same_fs(&self, start: Ino, path: &str, submounts: &[Ino], mount_prefix: Option<&str>, add_open_ref: bool, follow_final: bool) -> WalkFastRes {
        self.inner.get().inner.walk_same_fs(start, path, submounts, mount_prefix, add_open_ref, follow_final)
    }
    pub fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> Result<FsOpReply> { self.inner.get().inner.fs_ctl(ino, op) }
}

impl Clone for FsHandle {
    fn clone(&self) -> FsHandle {
        self.clone_ref()
    }
}

impl WeakFsHandle {
    pub const fn new() -> WeakFsHandle {
        WeakFsHandle { inner: WeakShared::new() }
    }

    pub fn upgrade(&self) -> Option<FsHandle> {
        match self.inner.upgrade() {
            Some(inner) => Some(FsHandle { inner }),
            None => None,
        }
    }

    pub fn strong_count(&self) -> usize {
        self.inner.strong_count()
    }
}

impl Clone for WeakFsHandle {
    fn clone(&self) -> WeakFsHandle {
        WeakFsHandle { inner: self.inner.clone() }
    }
}

impl FileSystem for FsHandle {
    fn name(&self) -> &'static str { self.inner.get().inner.name() }
    fn root(&self) -> Ino { self.inner.get().inner.root() }
    fn sb_id(&self) -> usize { self.inner.get().inner.sb_id() }
    fn has_atime(&self) -> bool { self.inner.get().inner.has_atime() }
    fn default_permissions(&self) -> bool { self.inner.get().inner.default_permissions() }
    fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> { self.inner.get().inner.lookup(dir, name) }
    fn getattr(&self, ino: Ino) -> Result<Attr> { self.inner.get().inner.getattr(ino) }
    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<usize> { self.inner.get().inner.read(ino, off, buf) }
    fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<(usize, Attr)> { self.inner.get().inner.read_with_attr(ino, off, buf) }
    fn read_page_arc(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, Attr)>> { self.inner.get().inner.read_page_arc(ino, pg) }
    fn read_page_arc_fast(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, u64)>> { self.inner.get().inner.read_page_arc_fast(ino, pg) }
    fn write_pages_from_arcs(&self, ino: Ino, off: u64, pages: &[Option<Arc<Vec<u8>>>], first_off: usize, len: usize) -> Result<Option<usize>> { self.inner.get().inner.write_pages_from_arcs(ino, off, pages, first_off, len) }
    fn read_pages_arc_fast(&self, ino: Ino, start_pg: usize, out: &mut [Option<Arc<Vec<u8>>>]) -> Result<Option<(usize, usize, u64)>> { self.inner.get().inner.read_pages_arc_fast(ino, start_pg, out) }
    fn shrink_cache(&self, target_pages: usize) -> usize { self.inner.get().inner.shrink_cache(target_pages) }
    fn swap_page_arc(&self, ino: Ino, pg: usize, page: Arc<Vec<u8>>) -> Result<Option<Option<Arc<Vec<u8>>>>> { self.inner.get().inner.swap_page_arc(ino, pg, page) }
    fn swap_pages_arc_slice(&self, ino: Ino, start_pg: usize, pages: &mut [Option<Arc<Vec<u8>>>]) -> Result<bool> { self.inner.get().inner.swap_pages_arc_slice(ino, start_pg, pages) }
    fn write_direct_from_user(&self, ino: Ino, off: u64, len: usize, ubuf: u64, copier: &'static dyn UserCopyFrom) -> Result<Option<usize>> {
        self.inner.get().inner.write_direct_from_user(ino, off, len, ubuf, copier)
    }
    fn dir_is_eof(&self, dir: Ino, idx: usize) -> bool { self.inner.get().inner.dir_is_eof(dir, idx) }
    fn getdents64_into(&self, dir: Ino, start_idx: usize, dst: &mut [u8]) -> Result<Option<(usize, usize, Attr)>> { self.inner.get().inner.getdents64_into(dir, start_idx, dst) }
    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> Result<usize> { self.inner.get().inner.write(ino, off, buf) }
    fn readdir(&self, dir: Ino) -> Result<Vec<DirEntry>> { self.inner.get().inner.readdir(dir) }
    fn find_child_name(&self, dir: Ino, child: Ino) -> Result<Option<String>> { self.inner.get().inner.find_child_name(dir, child) }
    fn create(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> { self.inner.get().inner.create(dir, name, mode, rdev) }
    fn create_open(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> { self.inner.get().inner.create_open(dir, name, mode, rdev) }
    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> Result<Ino> { self.inner.get().inner.mkdir(dir, name, mode) }
    fn unlink(&self, dir: Ino, name: &str) -> Result<()> { self.inner.get().inner.unlink(dir, name) }
    fn unlink_ino(&self, dir: Ino, name: &str) -> Result<Option<Ino>> { self.inner.get().inner.unlink_ino(dir, name) }
    fn rmdir(&self, dir: Ino, name: &str) -> Result<()> { self.inner.get().inner.rmdir(dir, name) }
    fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> { self.inner.get().inner.rename(odir, oname, ndir, nname) }
    fn rename_exchange(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> { self.inner.get().inner.rename_exchange(odir, oname, ndir, nname) }
    fn symlink(&self, dir: Ino, name: &str, target: &str) -> Result<Ino> { self.inner.get().inner.symlink(dir, name, target) }
    fn readlink(&self, ino: Ino) -> Result<String> { self.inner.get().inner.readlink(ino) }
    fn link(&self, ino: Ino, dir: Ino, name: &str) -> Result<()> { self.inner.get().inner.link(ino, dir, name) }
    fn setattr(&self, ino: Ino, a: &SetAttr) -> Result<()> { self.inner.get().inner.setattr(ino, a) }
    fn fallocate(&self, ino: Ino, mode: u32, off: u64, len: u64) -> Result<()> { self.inner.get().inner.fallocate(ino, mode, off, len) }
    fn create_tmpfile(&self, dir: Ino, mode: u32) -> Result<Ino> { self.inner.get().inner.create_tmpfile(dir, mode) }
    fn seek_data(&self, ino: Ino, off: u64) -> Result<u64> { self.inner.get().inner.seek_data(ino, off) }
    fn seek_hole(&self, ino: Ino, off: u64) -> Result<u64> { self.inner.get().inner.seek_hole(ino, off) }
    fn allocated_pages_in_range(&self, ino: Ino, start: u64, end: u64) -> Result<u64> { self.inner.get().inner.allocated_pages_in_range(ino, start, end) }
    fn sync(&self) -> Result<()> { self.inner.get().inner.sync() }
    fn unmount(&self) -> Result<()> { self.inner.get().inner.unmount() }
    fn has_open_refs(&self) -> bool { self.inner.get().inner.has_open_refs() }
    fn on_mount_add(&self) { self.inner.get().inner.on_mount_add() }
    fn on_mount_remove(&self) { self.inner.get().inner.on_mount_remove() }
    fn mount_refs(&self) -> usize { self.inner.get().inner.mount_refs() }
    fn statfs(&self) -> StatFs { self.inner.get().inner.statfs() }
    fn magic(&self, ino: Ino) -> Option<Magic> { self.inner.get().inner.magic(ino) }
    fn backing_fs(&self, ino: Ino) -> Option<(usize, Ino)> { self.inner.get().inner.backing_fs(ino) }
    fn open_ref(&self, ino: Ino) { self.inner.get().inner.open_ref(ino) }
    fn release(&self, ino: Ino) { self.inner.get().inner.release(ino) }
    fn inode_gen(&self, ino: Ino) -> u32 { self.inner.get().inner.inode_gen(ino) }
    fn walk_same_fs(&self, start: Ino, path: &str, submounts: &[Ino], mount_prefix: Option<&str>, add_open_ref: bool, follow_final: bool) -> WalkFastRes {
        self.inner.get().inner.walk_same_fs(start, path, submounts, mount_prefix, add_open_ref, follow_final)
    }
    fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> Result<FsOpReply> { self.inner.get().inner.fs_ctl(ino, op) }
}

/// A character device's behaviour, for inodes with `S_IFCHR`.
pub trait CharDevice: Send + Sync {
    /// Called when the last `File` reference to this device closes.
    fn close(&self) {}
    fn read(&self, off: u64, buf: &mut [u8], nonblock: bool) -> Result<usize>;
    fn write(&self, off: u64, buf: &[u8]) -> Result<usize>;
    /// A write that may not sleep if `nonblock`. A device that never has to wait for room need not say.
    fn write_nb(&self, off: u64, buf: &[u8], _nonblock: bool) -> Result<usize> { self.write(off, buf) }
    fn ioctl(&self, _cmd: u32, _arg: u64) -> Result<i64> { Err(ENOTTY) }
    fn seekable(&self) -> bool { false }
    /// `POLLIN` (1) / `POLLOUT` (4) as things stand; a device that does not say is always both.
    fn poll(&self) -> u16 { 1 | 4 }
    /// Whether epoll/poll monitors this device (`false` for `/dev/null`, `/dev/zero`, `/dev/full`).
    fn pollable(&self) -> bool { true }
    /// Unique FUSE daemon connection ID if this device is a `/dev/fuse` connection.
    fn fuse_conn_id(&self) -> Option<u64> { None }
    /// Device size in bytes for `SEEK_END` on seekable block/char devices.
    fn seek_size(&self) -> Option<u64> { None }
    /// Optional opaque device-instance identity for subtype matching (e.g., DRM files).
    fn dev_id(&self) -> Option<u64> { None }
    /// Whether writes to this device have `/dev/null` discard semantics.
    fn is_null_dev(&self) -> bool { false }
}

/// Concrete handle wrapping a dynamically dispatched [`CharDevice`] for cross-crate
/// verified modules inside `verus!`.
pub struct CharDeviceHandle {
    inner: Arc<dyn CharDevice>,
}

impl CharDeviceHandle {
    pub fn new<C: CharDevice + 'static>(c: Arc<C>) -> CharDeviceHandle {
        let inner: Arc<dyn CharDevice> = c;
        CharDeviceHandle { inner }
    }

    pub fn close(&self) { self.inner.close(); }
    pub fn read(&self, off: u64, buf: &mut [u8], nonblock: bool) -> Result<usize> { self.inner.read(off, buf, nonblock) }
    pub fn write(&self, off: u64, buf: &[u8]) -> Result<usize> { self.inner.write(off, buf) }
    pub fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64> { self.inner.ioctl(cmd, arg) }
    pub fn seekable(&self) -> bool { self.inner.seekable() }
    pub fn poll(&self) -> u16 { self.inner.poll() }
    pub fn pollable(&self) -> bool { self.inner.pollable() }
    pub fn fuse_conn_id(&self) -> Option<u64> { self.inner.fuse_conn_id() }
    pub fn seek_size(&self) -> Option<u64> { self.inner.seek_size() }
    pub fn dev_id(&self) -> Option<u64> { self.inner.dev_id() }
    pub fn is_null_dev(&self) -> bool { self.inner.is_null_dev() }
}

impl Clone for CharDeviceHandle {
    fn clone(&self) -> CharDeviceHandle {
        CharDeviceHandle { inner: self.inner.clone() }
    }
}

impl CharDevice for CharDeviceHandle {
    fn close(&self) { self.inner.close(); }
    fn read(&self, off: u64, buf: &mut [u8], nonblock: bool) -> Result<usize> { self.inner.read(off, buf, nonblock) }
    fn write(&self, off: u64, buf: &[u8]) -> Result<usize> { self.inner.write(off, buf) }
    fn write_nb(&self, off: u64, buf: &[u8], nonblock: bool) -> Result<usize> { self.inner.write_nb(off, buf, nonblock) }
    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64> { self.inner.ioctl(cmd, arg) }
    fn seekable(&self) -> bool { self.inner.seekable() }
    fn poll(&self) -> u16 { self.inner.poll() }
    fn pollable(&self) -> bool { self.inner.pollable() }
    fn fuse_conn_id(&self) -> Option<u64> { self.inner.fuse_conn_id() }
    fn seek_size(&self) -> Option<u64> { self.inner.seek_size() }
    fn dev_id(&self) -> Option<u64> { self.inner.dev_id() }
}

/// A registered character-device node that may instantiate a per-open `CharDeviceHandle`.
pub trait CharDeviceNode: CharDevice {
    /// Optional per-open instance (e.g., `/dev/ptmx`, evdev client, DRM file).
    fn open(&self, _flags: u32) -> Result<Option<CharDeviceHandle>> { Ok(None) }
}

/// Concrete handle wrapping a registered [`CharDeviceNode`] and its base [`CharDeviceHandle`].
pub struct CharDeviceNodeHandle {
    node: Arc<dyn CharDeviceNode>,
    dev: CharDeviceHandle,
}

impl CharDeviceNodeHandle {
    pub fn new<C: CharDeviceNode + 'static>(c: Arc<C>) -> CharDeviceNodeHandle {
        let dev_arc: Arc<dyn CharDevice> = c.clone();
        let node: Arc<dyn CharDeviceNode> = c;
        CharDeviceNodeHandle {
            node,
            dev: CharDeviceHandle { inner: dev_arc },
        }
    }

    pub fn open_dev(&self, flags: u32) -> Result<CharDeviceHandle> {
        match self.node.open(flags)? {
            Some(d) => Ok(d),
            None => Ok(self.dev.clone()),
        }
    }

    pub fn as_dev(&self) -> CharDeviceHandle {
        self.dev.clone()
    }
}

impl Clone for CharDeviceNodeHandle {
    fn clone(&self) -> CharDeviceNodeHandle {
        CharDeviceNodeHandle { node: self.node.clone(), dev: self.dev.clone() }
    }
}

impl CharDevice for CharDeviceNodeHandle {
    fn close(&self) { self.dev.close(); }
    fn read(&self, off: u64, buf: &mut [u8], nonblock: bool) -> Result<usize> { self.dev.read(off, buf, nonblock) }
    fn write(&self, off: u64, buf: &[u8]) -> Result<usize> { self.dev.write(off, buf) }
    fn write_nb(&self, off: u64, buf: &[u8], nonblock: bool) -> Result<usize> { self.dev.write_nb(off, buf, nonblock) }
    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64> { self.dev.ioctl(cmd, arg) }
    fn seekable(&self) -> bool { self.dev.seekable() }
    fn poll(&self) -> u16 { self.dev.poll() }
    fn pollable(&self) -> bool { self.dev.pollable() }
    fn fuse_conn_id(&self) -> Option<u64> { self.dev.fuse_conn_id() }
    fn seek_size(&self) -> Option<u64> { self.dev.seek_size() }
    fn dev_id(&self) -> Option<u64> { self.dev.dev_id() }
}

impl CharDeviceNode for CharDeviceNodeHandle {
    fn open(&self, flags: u32) -> Result<Option<CharDeviceHandle>> {
        self.node.open(flags)
    }
}

pub exec static PEER_GROUP_SEQ: AtomicU32Cell = AtomicU32Cell::new(1);
pub exec static UNIQUE_MNT_ID_SEQ: AtomicU64Cell = AtomicU64Cell::new(0x8000_0001u64);

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone)]
struct MountAux {
    fs: FsHandle,
    /// Parent directory and entry name when mounted over a non-directory (file bind).
    on_parent: Option<(Loc, String)>,
    on_key: Option<(usize, Ino, u32)>,
    on_pin: Option<(FsHandle, Ino)>,
    source: String,
    ro: bool,
    flags: u32,
    locked_flags: u32,
    unique_id: u64,
    idmap: Option<IdMap>,
    cached_target: String,
    cached_root_path: String,
    cached_path_gen: u64,
}

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone)]
struct TopMount {
    name: String,
    root_mnt: usize,
    mnt: usize,
    root: Ino,
    fs: FsHandle,
    fs_id: usize,
    ro: bool,
    st_dev: u64,
    subs: [Ino; 64],
    sub_n: usize,
}

#[derive(Clone)]
struct NsMounts {
    metas: Vec<MountNodeMeta>,
    aux: Vec<MountAux>,
    root_mnt: usize,
    top_mounts: Vec<TopMount>,
    top_mounts_gen: u64,
    root_fast: Option<TopMount>,
}

exec static EMPTY_NS: NsMounts = NsMounts {
    metas: Vec::new(),
    aux: Vec::new(),
    root_mnt: 0,
    top_mounts: Vec::new(),
    top_mounts_gen: 0,
    root_fast: None,
};

impl NsMounts {
    fn len(&self) -> (n: usize)
        ensures
            n == self.metas@.len(),
    {
        self.metas.len()
    }
    fn push(&mut self, meta: MountNodeMeta, aux: MountAux) {
        mount_push_live_meta(&mut self.metas, meta);
        self.aux.push(aux);
    }
    fn pop_dead_tail(&mut self) {
        let _ = mount_pop_dead_tail_meta(&mut self.metas);
        if self.aux.len() > self.metas.len() {
            self.aux.truncate(self.metas.len());
        }
    }
}

fn fs_id_of(fs: &FsHandle) -> usize {
    fs.sb_id()
}

pub exec static MOUNTS_CLASS: LockClass = LockClass::new("vfs_mounts");
pub exec static DEVS_CLASS: LockClass = LockClass::new("vfs_chrdevs");
pub exec static DCACHE_CLASS: LockClass = LockClass::new("vfs_dcache");
pub exec static NS_ID_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);
pub exec static SYNC_MOUNTS_ANY: sync::hooks::AtomicBoolCell = sync::hooks::AtomicBoolCell::new(false);
pub exec static TOP_MOUNT_GEN: AtomicU64Cell = AtomicU64Cell::new(1);

pub fn top_mount_gen() -> u64 {
    TOP_MOUNT_GEN.load()
}
pub exec static RENAME_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
/// Renames running now, from before the filesystem rename until the dcache
/// has dropped the old names. A rename bumps RENAME_GEN before it leaves this
/// count, so a scoped lookup that sees 0 here also sees the new generation.
pub exec static RENAME_IN_FLIGHT: AtomicU64Cell = AtomicU64Cell::new(0);
/// Bumped by every change of a mount table, under the table's write lock
/// (`MountTable::ns_mut`). Unlike TOP_MOUNT_GEN it does not move on chmod or
/// unlink, so scoped lookups are not failed by unrelated activity.
pub exec static MNT_TOPO_GEN: AtomicU64Cell = AtomicU64Cell::new(1);

/// Whether a ".." step of a RESOLVE_BENEATH / RESOLVE_IN_ROOT lookup can be
/// trusted: no rename ran or is running and the mount tree did not change
/// since the lookup started. Linux handle_dots() fails the step with EAGAIN
/// when rename_lock or mount_lock moved, because a directory moved out of the
/// scope lets ".." climb above the scope without passing through it.
pub fn scoped_dotdot_safe(rgen0: u64, rgen_now: u64, renames_in_flight: u64, mgen0: u64, mgen_now: u64) -> (ok: bool)
    ensures
        ok == (renames_in_flight == 0u64 && rgen_now == rgen0 && mgen_now == mgen0),
{
    renames_in_flight == 0 && rgen_now == rgen0 && mgen_now == mgen0
}

struct MountTable {
    nss: BTreeMap<u64, NsMounts>,
    gens: BTreeMap<u64, Arc<AtomicU64Cell>>,
    dead_fs: FsHandle,
}

impl MountTable {
    fn ns(&self, ns_id: u64) -> &NsMounts {
        match self.nss.get(&ns_id) {
            Some(m) => m,
            None => &EMPTY_NS,
        }
    }
    fn ns_mut(&mut self, ns_id: u64) -> &mut NsMounts {
        let _ = TOP_MOUNT_GEN.fetch_add(1);
        let _ = MNT_TOPO_GEN.fetch_add(1);
        if !self.nss.contains_key(&ns_id) {
            self.nss.insert(ns_id, NsMounts { metas: Vec::new(), aux: Vec::new(), root_mnt: 0, top_mounts: Vec::new(), top_mounts_gen: 0, root_fast: None });
        }
        match self.nss.get_mut(&ns_id) {
            Some(m) => m,
            None => unreachable_loop(),
        }
    }
    fn ns_mut_cache_only(&mut self, ns_id: u64) -> Option<&mut NsMounts> {
        self.nss.get_mut(&ns_id)
    }
    fn bump_ns_gen(&self, ns_id: u64) {
        if let Some(g) = self.gens.get(&ns_id) {
            let _ = g.fetch_add(1);
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn unreachable_loop() -> ! {
    loop {}
}

pub struct Vfs {
    ns_id: u64,
    table: Arc<RwSem<MountTable>>,
    chrdevs: Arc<Mutex<Vec<(u32, CharDeviceNodeHandle)>>>,
    dcache: Arc<Mutex<Dcache, DcacheInv>>,
    dcache_nonempty: Arc<AtomicBoolCell>,
    gen: Arc<AtomicU64Cell>,
}

fn clone_aux(a: &MountAux) -> MountAux {
    MountAux {
        fs: a.fs.clone(),
        on_parent: clone_opt_loc_str(&a.on_parent),
        on_key: a.on_key,
        on_pin: match &a.on_pin {
            Some((f, i)) => Some((f.clone(), *i)),
            None => None,
        },
        source: a.source.clone(),
        ro: a.ro,
        flags: a.flags,
        locked_flags: a.locked_flags,
        unique_id: a.unique_id,
        idmap: clone_opt_idmap(&a.idmap),
        cached_target: a.cached_target.clone(),
        cached_root_path: a.cached_root_path.clone(),
        cached_path_gen: a.cached_path_gen,
    }
}

fn clone_opt_loc_str(o: &Option<(Loc, String)>) -> Option<(Loc, String)> {
    match o {
        Some((l, s)) => Some((*l, s.clone())),
        None => None,
    }
}

fn clone_opt_idmap(o: &Option<IdMap>) -> Option<IdMap> {
    match o {
        Some(m) => Some(IdMap { uids: clone_idmap_vec(&m.uids), gids: clone_idmap_vec(&m.gids) }),
        None => None,
    }
}

fn clone_idmap_vec(v: &[IdMapRange]) -> Vec<IdMapRange> {
    let mut out = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        out.push(v[i]);
        i += 1;
    }
    out
}

fn clone_ns_mounts(src: &NsMounts) -> NsMounts {
    let mut metas = Vec::with_capacity(src.metas.len());
    let mut i: usize = 0;
    while i < src.metas.len()
        invariant 0 <= i <= src.metas@.len(),
        decreases src.metas@.len() - i,
    {
        metas.push(src.metas[i]);
        i += 1;
    }
    let mut aux = Vec::with_capacity(src.aux.len());
    let mut j: usize = 0;
    while j < src.aux.len()
        invariant 0 <= j <= src.aux@.len(),
        decreases src.aux@.len() - j,
    {
        aux.push(clone_aux(&src.aux[j]));
        j += 1;
    }
    NsMounts { metas, aux, root_mnt: src.root_mnt, top_mounts: Vec::new(), top_mounts_gen: 0, root_fast: None }
}

fn first_abs_comp(path: &str) -> Option<(&str, usize)> {
    let b = path.as_bytes();
    let blen = b.len();
    if blen < 3 || b[0] != b'/' {
        return None;
    }
    let mut start: usize = 0;
    while start < blen && b[start] == b'/'
        invariant
            0 <= start <= blen,
            blen == b@.len(),
        decreases blen - start,
    {
        start += 1;
    }
    if start >= blen {
        return None;
    }
    let cstart = start;
    while start < blen && b[start] != b'/'
        invariant
            cstart <= start <= blen,
            blen == b@.len(),
        decreases blen - start,
    {
        start += 1;
    }
    let cend = start;
    if cend <= cstart {
        return None;
    }
    while start < blen && b[start] == b'/'
        invariant
            cend <= start <= blen,
            blen == b@.len(),
        decreases blen - start,
    {
        start += 1;
    }
    match vops::str_subslice(path, cstart, cend) {
        Some(c) if c.len() > 0 && c != "." && c != ".." => Some((c, start)),
        _ => None,
    }
}

enum MountUnderneath {
    Yes,
    No,
    NeedDescendant(FsHandle, Ino, Ino),
}

enum UnderCacheRetry {
    Done(Vec<FsHandle>, Vec<(FsHandle, Ino)>, Vec<(FsHandle, Ino)>),
    NeedDesc(FsHandle, Ino, Ino),
}

enum PivotRetry {
    Done,
    NeedDesc(FsHandle, Ino, Ino),
}

impl Vfs {
    /// A namespace whose root is `rootfs`.
    pub fn new(rootfs: FsHandle) -> Vfs {
        Self::new_ro(rootfs, false)
    }

    pub fn new_ro(rootfs: FsHandle, ro: bool) -> Vfs {
        let root = rootfs.root();
        let flags = MNT_RELATIME | if ro { MNT_RDONLY } else { 0u32 };
        let fs_id = fs_id_of(&rootfs);
        rootfs.on_mount_add();
        let ns_id = NS_ID_SEQ.fetch_add(1);
        let gen = Arc::new(AtomicU64Cell::new(1));
        let mut nss = BTreeMap::new();
        let mut gens = BTreeMap::new();
        let mut ns = NsMounts { metas: Vec::new(), aux: Vec::new(), root_mnt: 0, top_mounts: Vec::new(), top_mounts_gen: 0, root_fast: None };
        ns.push(
            MountNodeMeta {
                root,
                on: None,
                live: true,
                shared_group: 0,
                master_group: 0,
                unbindable: false,
                fs_active: true,
                refs: 0,
                fs_id,
            },
            MountAux {
                fs: rootfs,
                on_parent: None,
                on_key: None,
                on_pin: None,
                source: String::from("rootfs"),
                ro,
                flags,
                locked_flags: 0,
                unique_id: UNIQUE_MNT_ID_SEQ.fetch_add(1),
                idmap: None,
                cached_target: String::new(),
                cached_root_path: String::new(),
                cached_path_gen: 0,
            },
        );
        nss.insert(ns_id, ns);
        gens.insert(ns_id, gen.clone());
        let dead_fs = FsHandle::new(Arc::new(RamFs::new("unmounted")));
        Vfs {
            ns_id,
            table: Arc::new(RwSem::new(&MOUNTS_CLASS, MountTable { nss, gens, dead_fs })),
            chrdevs: Arc::new(Mutex::new(&DEVS_CLASS, Vec::new())),
            dcache: Arc::new(Mutex::new_inv(&DCACHE_CLASS, Dcache::new(DCACHE_CAP))),
            dcache_nonempty: Arc::new(AtomicBoolCell::new(false)),
            gen,
        }
    }

    pub fn clone_ns_with_lock(&self, lock_flags: bool) -> Vfs {
        let new_ns_id = NS_ID_SEQ.fetch_add(1);
        let gen = Arc::new(AtomicU64Cell::new(1));
        let (added, added_pins) = {
            let mut tbl = self.table.write();
            let mut mounts = clone_ns_mounts(tbl.ns(self.ns_id));
            let mut added = Vec::new();
            let mut added_pins: Vec<(FsHandle, Ino)> = Vec::new();
            let cnt = if mounts.metas.len() < mounts.aux.len() { mounts.metas.len() } else { mounts.aux.len() };
            let mut i: usize = 0;
            while i < cnt
                invariant
                    0 <= i <= cnt,
                    cnt <= mounts.metas@.len(),
                    cnt <= mounts.aux@.len(),
                decreases cnt - i,
            {
                mounts.aux[i].unique_id = UNIQUE_MNT_ID_SEQ.fetch_add(1);
                if lock_flags {
                    let fl = mounts.aux[i].flags;
                    mounts.aux[i].locked_flags = mounts.aux[i].locked_flags
                        | (fl & (MNT_RDONLY | MNT_NOSUID | MNT_NODEV | MNT_NOEXEC))
                        | MNT_LOCK_ATIME;
                }
                if mounts.metas[i].fs_active {
                    added.push(mounts.aux[i].fs.clone());
                }
                if mounts.metas[i].live {
                    if let Some((ref pfs, pino)) = mounts.aux[i].on_pin {
                        added_pins.push((pfs.clone(), pino));
                    }
                } else {
                    mounts.aux[i].on_pin = None;
                }
                i += 1;
            }
            tbl.nss.insert(new_ns_id, mounts);
            tbl.gens.insert(new_ns_id, gen.clone());
            (added, added_pins)
        };
        let mut k: usize = 0;
        while k < added.len()
            invariant 0 <= k <= added@.len(),
            decreases added@.len() - k,
        {
            added[k].on_mount_add();
            k += 1;
        }
        let mut pk: usize = 0;
        while pk < added_pins.len()
            invariant 0 <= pk <= added_pins@.len(),
            decreases added_pins@.len() - pk,
        {
            added_pins[pk].0.open_ref(added_pins[pk].1);
            pk += 1;
        }
        Vfs {
            ns_id: new_ns_id,
            table: self.table.clone(),
            chrdevs: self.chrdevs.clone(),
            dcache: self.dcache.clone(),
            dcache_nonempty: self.dcache_nonempty.clone(),
            gen,
        }
    }

    pub fn invalidate_dcache_if_nonempty(&self, fs_id: usize, dir_ino: Ino, name: &str) {
        if self.dcache_nonempty.load_relaxed() {
            let mut dc = self.dcache.lock_inv();
            dc.borrow_mut().invalidate_entry(fs_id, dir_ino, name.as_bytes());
            dc.unlock();
        }
    }

    pub fn gen(&self) -> u64 { self.gen.load() }

    pub fn id(&self) -> u64 { self.ns_id }
    pub fn bump_gen(&self) { let _ = self.gen.fetch_add(1); }

    pub fn root(&self) -> Loc {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        mount_topmost_root(&m.metas, m.root_mnt)
    }

    pub fn fs(&self, l: Loc) -> FsHandle {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        if l.mnt < m.aux.len() {
            m.aux[l.mnt].fs.clone()
        } else {
            tbl.dead_fs.clone()
        }
    }

    pub fn fs_handle(&self, l: Loc) -> FsHandle {
        self.fs(l)
    }

    pub fn try_fs(&self, l: Loc) -> Option<FsHandle> {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        if l.mnt < m.aux.len() {
            Some(m.aux[l.mnt].fs.clone())
        } else {
            None
        }
    }

    /// Superblock identity for `l`: identical across bind mounts and mount
    /// namespaces sharing the same mounted filesystem instance.
    pub fn fs_id(&self, l: Loc) -> usize {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        if l.mnt < m.metas.len() {
            let id = m.metas[l.mnt].fs_id;
            if id != 0 {
                return id;
            }
        }
        if l.mnt < m.aux.len() {
            m.aux[l.mnt].fs.sb_id()
        } else {
            0
        }
    }

    pub fn register_chrdev(&self, rdev: u32, d: CharDeviceNodeHandle) {
        let mut devs = self.chrdevs.lock();
        let kept = {
            let list: &Vec<(u32, CharDeviceNodeHandle)> = &*devs;
            let n = list.len();
            let mut kept = Vec::with_capacity(n.saturating_add(1));
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == list@.len(),
                decreases n - i,
            {
                if list[i].0 != rdev {
                    kept.push((list[i].0, list[i].1.clone()));
                }
                i += 1;
            }
            kept.push((rdev, d));
            kept
        };
        *devs = kept;
    }

    pub fn ns_id_val(&self) -> u64 {
        self.ns_id
    }

    pub fn unregister_chrdev(&self, rdev: u32) {
        let mut devs = self.chrdevs.lock();
        let kept = {
            let list: &Vec<(u32, CharDeviceNodeHandle)> = &*devs;
            let n = list.len();
            let mut kept = Vec::with_capacity(n);
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == list@.len(),
                decreases n - i,
            {
                if list[i].0 != rdev {
                    kept.push((list[i].0, list[i].1.clone()));
                }
                i += 1;
            }
            kept
        };
        *devs = kept;
    }

    pub fn chrdev(&self, rdev: u32) -> Option<CharDeviceNodeHandle> {
        let devs = self.chrdevs.lock();
        let list: &Vec<(u32, CharDeviceNodeHandle)> = &*devs;
        let n = list.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == list@.len(),
            decreases n - i,
        {
            if list[i].0 == rdev {
                return Some(list[i].1.clone());
            }
            i += 1;
        }
        None
    }

    /// If a filesystem is mounted on `l`, the root of the topmost one.
    fn cross_down(&self, l: Loc) -> Loc {
        let tbl = self.table.read();
        mount_cross_down_meta(&tbl.ns(self.ns_id).metas, l)
    }

    fn lookup_one(&self, dir: Loc, name: &str) -> Result<Loc> {
        self.lookup_one_with_dir_attr(dir, name, true).0
    }

    fn lookup_one_with_dir_attr(&self, dir: Loc, name: &str, cache_miss: bool) -> (Result<Loc>, Option<Attr>) {
        if name == "." || name.as_bytes().len() == 0 {
            return (Ok(dir), None);
        }
        let (fs, idmap, fs_id) = {
            let tbl = self.table.read();
            let ns = tbl.ns(self.ns_id);
            if dir.mnt >= ns.aux.len() {
                return (Err(ENOENT), None);
            }
            let fid = if dir.mnt < ns.metas.len() { ns.metas[dir.mnt].fs_id } else { 0 };
            let m = &ns.aux[dir.mnt];
            (m.fs.clone(), clone_opt_idmap(&m.idmap), fid)
        };
        let mut raw_dir_attr = match fs.getattr(dir.ino) {
            Ok(a) => a,
            Err(e) => return (Err(e), None),
        };
        if raw_dir_attr.ino == 0 { raw_dir_attr.ino = dir.ino; }
        let dir_attr = match idmap {
            Some(ref map) => map.map_attr_to_user(raw_dir_attr),
            None => raw_dir_attr,
        };
        if !is_dir(dir_attr.mode) {
            return (Err(ENOTDIR), Some(dir_attr));
        }
        // A dead directory has no names, but `..` still leads to its old
        // parent (follow_dotdot()) where the filesystem keeps that parent
        // for it (ramfs: retire_dir()).
        if dir_attr.nlink == 0
            && !(name == ".." && (vops::str_eq(fs.name(), "tmpfs") || vops::str_eq(fs.name(), "ramfs")))
        {
            return (Err(ENOENT), Some(dir_attr));
        }
        if perm().is_some() && is_dir(dir_attr.mode) && fs.default_permissions() {
            if let Err(e) = may(&dir_attr, MAY_EXEC) {
                return (Err(e), Some(dir_attr));
            }
        }
        if name == ".." {
            if let Some(p) = perm() {
                if p.root() == Some(dir) {
                    return (Ok(dir), Some(dir_attr));
                }
            }
            let d = {
                let tbl = self.table.read();
                match mount_dotdot_climb_meta(&tbl.ns(self.ns_id).metas, dir) {
                    DotDotStep::StayAtRoot(r) => return (Ok(r), Some(dir_attr)),
                    DotDotStep::ClimbToFs(d) => d,
                }
            };
            let fs = self.fs(d);
            let ino = match fs.lookup(d.ino, "..") {
                Ok(i) => i,
                Err(e) => return (Err(e), Some(dir_attr)),
            };
            return (Ok(Loc { mnt: d.mnt, ino }), Some(dir_attr));
        }
        if let Err(e) = check_name_len(name) {
            return (Err(e), Some(dir_attr));
        }
        let use_dcache = !is_dcache_skip_fs(fs.name()) && fs_id != 0;
        let mut gen0: u64 = 0;
        if use_dcache {
            let mut dc = self.dcache.lock_inv();
            let lu = dc.borrow_mut().lookup(fs_id, dir.ino, name.as_bytes());
            if matches!(lu, DcacheLookup::Miss) {
                gen0 = dc.borrow().gen;
            }
            dc.unlock();
            match lu {
                DcacheLookup::Positive(ino) => {
                    return (Ok(self.cross_down(Loc { mnt: dir.mnt, ino })), Some(dir_attr));
                }
                DcacheLookup::Negative => return (Err(ENOENT), Some(dir_attr)),
                DcacheLookup::Miss => {}
            }
        }
        match fs.lookup(dir.ino, name) {
            Ok(ino) => {
                if use_dcache && cache_miss {
                    let mut dc = self.dcache.lock_inv();
                    if dc.borrow().gen == gen0 {
                        dc.borrow_mut().insert_positive(fs_id, dir.ino, name.as_bytes(), ino);
                        self.dcache_nonempty.store(true);
                    }
                    dc.unlock();
                }
                (Ok(self.cross_down(Loc { mnt: dir.mnt, ino })), Some(dir_attr))
            }
            Err(e) => {
                if e == ENOENT && use_dcache && cache_miss {
                    let mut dc = self.dcache.lock_inv();
                    if dc.borrow().gen == gen0 {
                        dc.borrow_mut().insert_negative(fs_id, dir.ino, name.as_bytes());
                        self.dcache_nonempty.store(true);
                    }
                    dc.unlock();
                }
                (Err(e), Some(dir_attr))
            }
        }
    }

    /// Fast mount-aware path walk using `FileSystem::walk_same_fs` (handling up to 4 mount crossings
    /// such as `/tmp/...` with zero dcache/string/general-walk overhead).
    /// When `start` is `None`, walks from the namespace root mount (`mnt = 0`, `metas[0].root`).
    /// Returns `Some(Ok((loc, hit, fs, fs_id, is_ro, st_dev)))` on hit, `Some(Err(e))` on definite
    /// error (e.g. `ENOENT`/`ENOTDIR`/`ENAMETOOLONG`), or `None` to fall back to the general walk.
    pub fn walk_same_fs_try(
        &self,
        start: Option<Loc>,
        path: &str,
        add_open_ref: bool,
        follow_final: bool,
    ) -> Option<Result<(Loc, WalkFastHit, FsHandle, usize, bool, u64)>> {
        let mut cur_start = start;
        let mut owned_buf = String::new();
        let mut use_owned = false;
        let mut path_off: usize = 0;
        let mut cross_mount = false;
        let mut had_abs_sym = false;
        let mut pending_cache_comp: Option<&str> = None;
        let mut hops: usize = 0;
        while hops < 8
            invariant
                0 <= hops <= 8,
            decreases 8 - hops,
        {
            let full_len = if use_owned { owned_buf.as_str().len() } else { path.len() };
            let cur_path = if path_off >= full_len && cross_mount {
                ""
            } else if use_owned {
                match vops::str_subslice(owned_buf.as_str(), path_off, full_len) {
                    Some(s) => s,
                    None => return None,
                }
            } else {
                match vops::str_subslice(path, path_off, full_len) {
                    Some(s) => s,
                    None => return None,
                }
            };
            let abs_comp = if cur_start.is_none() && !cross_mount {
                first_abs_comp(cur_path)
            } else {
                None
            };
            let cur_gen = TOP_MOUNT_GEN.load_relaxed();
            let mut subs: [Ino; 64] = [0u64; 64];
            let mut sub_n: usize = 0;
            let (start_loc, fs, fs_id, is_ro, st_dev, sub_off, top_hit, need_cache_root) = {
                let tbl = self.table.read();
                let ns = tbl.ns(self.ns_id);
                let mut hit_tm: Option<(Loc, FsHandle, usize, bool, u64, usize, bool)> = None;
                if let Some((comp, rest_in_cur)) = abs_comp {
                    if ns.top_mounts_gen == cur_gen {
                        let mut ti: usize = 0;
                        let n_tm = ns.top_mounts.len();
                        while ti < n_tm
                            invariant
                                0 <= ti <= n_tm == ns.top_mounts@.len(),
                                sub_n <= 64usize,
                            decreases n_tm - ti,
                        {
                            let tm = &ns.top_mounts[ti];
                            if tm.root_mnt == ns.root_mnt && vops::str_eq(tm.name.as_str(), comp) {
                                sub_n = if tm.sub_n <= 64usize { tm.sub_n } else { 64usize };
                                if sub_n > 0 {
                                    subs = tm.subs;
                                }
                                hit_tm = Some((
                                    Loc { mnt: tm.mnt, ino: tm.root },
                                    tm.fs.clone(),
                                    tm.fs_id,
                                    tm.ro,
                                    tm.st_dev,
                                    rest_in_cur,
                                    true,
                                ));
                                break;
                            }
                            ti += 1;
                        }
                    }
                }
                if hit_tm.is_none() && cur_start.is_none() && !cross_mount && ns.top_mounts_gen == cur_gen {
                    if let Some(ref rf) = ns.root_fast {
                        if rf.root_mnt == ns.root_mnt {
                            sub_n = if rf.sub_n <= 64usize { rf.sub_n } else { 64usize };
                            if sub_n > 0 {
                                subs = rf.subs;
                            }
                            hit_tm = Some((
                                Loc { mnt: rf.mnt, ino: rf.root },
                                rf.fs.clone(),
                                rf.fs_id,
                                rf.ro,
                                rf.st_dev,
                                0usize,
                                false,
                            ));
                        }
                    }
                }
                match hit_tm {
                    Some((sl, fsh, fid, ro, dev, roff, is_top)) => (sl, fsh, fid, ro, dev, roff, is_top, false),
                    None => {
                        let mut sl = match cur_start {
                            Some(l) => l,
                            None => {
                                if ns.metas.len() == 0 {
                                    return None;
                                }
                                mount_topmost_root(&ns.metas, ns.root_mnt)
                            }
                        };
                        // On mount-cross hops, follow stacked mounts down to the topmost live child.
                        if cross_mount {
                            let mut depth: usize = 0;
                            let limit = ns.metas.len();
                            while depth < limit
                                invariant
                                    0 <= depth <= limit,
                                    limit == ns.metas@.len(),
                                decreases limit - depth,
                            {
                                let mut found_child: Option<usize> = None;
                                let mut j: usize = 0;
                                while j < limit
                                    invariant
                                        0 <= j <= limit,
                                        limit == ns.metas@.len(),
                                        found_child.is_some() ==> found_child.unwrap() < limit,
                                    decreases limit - j,
                                {
                                    let m = &ns.metas[j];
                                    if m.live {
                                        if let Some(on) = m.on {
                                            if on.mnt == sl.mnt && on.ino == sl.ino {
                                                found_child = Some(j);
                                            }
                                        }
                                    }
                                    j += 1;
                                }
                                match found_child {
                                    Some(cid) => {
                                        sl = Loc { mnt: cid, ino: ns.metas[cid].root };
                                        depth += 1;
                                    }
                                    None => break,
                                }
                            }
                            if depth == 0 {
                                return None;
                            }
                        }
                        if sl.mnt >= ns.aux.len() || sl.mnt >= ns.metas.len() {
                            return None;
                        }
                        if ns.aux[sl.mnt].idmap.is_some() {
                            return None;
                        }
                        let mut i: usize = 0;
                        let n_metas = ns.metas.len();
                        while i < n_metas
                            invariant
                                0 <= i <= n_metas,
                                n_metas == ns.metas@.len(),
                                sub_n <= 64usize,
                            decreases n_metas - i,
                        {
                            let m = &ns.metas[i];
                            if m.live {
                                if let Some(on) = m.on {
                                    if on.mnt == sl.mnt {
                                        if sub_n >= 64usize {
                                            return None;
                                        }
                                        subs[sub_n] = on.ino;
                                        sub_n += 1;
                                    }
                                }
                            }
                            i += 1;
                        }
                        let fid = ns.metas[sl.mnt].fs_id;
                        let aux = &ns.aux[sl.mnt];
                        let dev = if crate::vops::str_eq(aux.fs.name(), "pidfs") { PIDFS_DEV } else { source_dev(&aux.source, sl.mnt) };
                        let cache_r = cur_start.is_none() && !cross_mount;
                        (sl, aux.fs.clone(), fid, aux.ro, dev, 0usize, false, cache_r)
                    }
                }
            };
            if need_cache_root && sub_n <= 64usize && TOP_MOUNT_GEN.load_relaxed() == cur_gen {
                let mut tbl = self.table.write();
                if TOP_MOUNT_GEN.load_relaxed() == cur_gen {
                    if let Some(ns) = tbl.ns_mut_cache_only(self.ns_id) {
                        if ns.top_mounts_gen != cur_gen {
                            ns.top_mounts.clear();
                            ns.root_fast = None;
                            ns.top_mounts_gen = cur_gen;
                        }
                        ns.root_fast = Some(TopMount {
                            name: String::new(),
                            root_mnt: ns.root_mnt,
                            mnt: start_loc.mnt,
                            root: start_loc.ino,
                            fs: fs.clone(),
                            fs_id,
                            ro: is_ro,
                            st_dev,
                            subs,
                            sub_n,
                        });
                    }
                }
            }
            let cache_comp_now = pending_cache_comp;
            pending_cache_comp = None;
            if cross_mount {
                if let Some(comp_s) = cache_comp_now {
                    if sub_n <= 64usize && TOP_MOUNT_GEN.load_relaxed() == cur_gen {
                        let mut tbl = self.table.write();
                        if TOP_MOUNT_GEN.load_relaxed() == cur_gen {
                            if let Some(ns) = tbl.ns_mut_cache_only(self.ns_id) {
                                if start_loc.mnt != ns.root_mnt {
                                    if ns.top_mounts_gen != cur_gen {
                                        ns.top_mounts.clear();
                                        ns.root_fast = None;
                                        ns.top_mounts_gen = cur_gen;
                                    }
                                    let mut exists = false;
                                    let mut ci: usize = 0;
                                    while ci < ns.top_mounts.len()
                                        invariant 0 <= ci <= ns.top_mounts@.len(),
                                        decreases ns.top_mounts@.len() - ci,
                                    {
                                        if ns.top_mounts[ci].root_mnt == ns.root_mnt
                                            && vops::str_eq(ns.top_mounts[ci].name.as_str(), comp_s)
                                        {
                                            exists = true;
                                            break;
                                        }
                                        ci += 1;
                                    }
                                    if !exists && ns.top_mounts.len() < 64usize {
                                        ns.top_mounts.push(TopMount {
                                            name: String::from(comp_s),
                                            root_mnt: ns.root_mnt,
                                            mnt: start_loc.mnt,
                                            root: start_loc.ino,
                                            fs: fs.clone(),
                                            fs_id,
                                            ro: is_ro,
                                            st_dev,
                                            subs,
                                            sub_n,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let at_mount_root = sub_off >= cur_path.len();
            let walk_path = if at_mount_root {
                "."
            } else if sub_off > 0 {
                match vops::str_subslice(cur_path, sub_off, cur_path.len()) {
                    Some(s) => s,
                    None => return None,
                }
            } else {
                cur_path
            };
            let walk_subs = if at_mount_root { &subs[..0] } else { &subs[..sub_n] };
            let walk_start_off = path_off.saturating_add(sub_off);
            let mnt_pfx: Option<&str> = if top_hit {
                match abs_comp {
                    Some((c, _)) => Some(c),
                    None => None,
                }
            } else if cross_mount {
                cache_comp_now
            } else {
                None
            };
            match fs.walk_same_fs(start_loc.ino, walk_path, walk_subs, mnt_pfx, add_open_ref, follow_final) {
                WalkFastRes::Hit(mut hit) => {
                    if had_abs_sym {
                        hit.symlinks_followed = true;
                        hit.self_pid = 0;
                    }
                    return Some(Ok((Loc { mnt: start_loc.mnt, ino: hit.ino }, hit, fs, fs_id, is_ro, st_dev)));
                }
                WalkFastRes::Err(e) => return Some(Err(e)),
                WalkFastRes::MountCross { ino, rest_off, symlinks_followed } => {
                    if symlinks_followed { had_abs_sym = true; }
                    // Only a mount point's own name: a symlink to it is not one.
                    if hops == 0 && !use_owned && cur_start.is_none() && !top_hit && !symlinks_followed {
                        if let Some((comp_s, after_slash)) = first_abs_comp(path) {
                            if rest_off == after_slash {
                                pending_cache_comp = Some(comp_s);
                            }
                        }
                    }
                    let next_off = walk_start_off.saturating_add(rest_off);
                    cur_start = Some(Loc { mnt: start_loc.mnt, ino });
                    path_off = next_off;
                    cross_mount = true;
                    hops += 1;
                }
                WalkFastRes::AbsSymlink { target, rest_off } => {
                    let next_off = walk_start_off.saturating_add(rest_off);
                    let mut next_owned = target;
                    if next_off < full_len {
                        let tail = if use_owned {
                            match vops::str_subslice(owned_buf.as_str(), next_off, full_len) {
                                Some(s) => s,
                                None => return None,
                            }
                        } else {
                            match vops::str_subslice(path, next_off, full_len) {
                                Some(s) => s,
                                None => return None,
                            }
                        };
                        if !tail.is_empty() {
                            next_owned.push('/');
                            next_owned.push_str(tail);
                        }
                    }
                    owned_buf = next_owned;
                    use_owned = true;
                    path_off = 0;
                    cur_start = None;
                    cross_mount = false;
                    had_abs_sym = true;
                    hops += 1;
                }
                WalkFastRes::Fallback => return None,
            }
        }
        None
    }

    /// `filename_lookup()`: resolve `path` relative to `cwd`, following
    /// symlinks along the way and, if `follow`, at the end.
    pub fn resolve(&self, cwd: Loc, path: &str, follow: bool) -> Result<Loc> {
        let mut budget = MAX_SYMLINKS;
        let res = self.walk_tracked_ex(cwd, cwd, path, follow, &mut budget, 0, false, None)?;
        Ok(res.0)
    }

    pub fn resolve_mountpoint(&self, cwd: Loc, path: &str, follow: bool) -> Result<Loc> {
        let l = self.resolve(cwd, path, follow)?;
        Ok(self.cross_down(l))
    }

    pub fn resolve_with_path(&self, cwd: Loc, path: &str, follow: bool) -> Result<(Loc, Option<String>)> {
        self.resolve_with_path_ex(cwd, cwd, path, follow, 0)
    }

    pub fn resolve_with_path_ex(&self, cwd: Loc, scope: Loc, path: &str, follow: bool, resolve: u64) -> Result<(Loc, Option<String>)> {
        let mut budget = MAX_SYMLINKS;
        let (l, mp, lp, cp) = self.walk_tracked_ex(cwd, scope, path, follow, &mut budget, resolve, true, None)?;
        let rp = self.format_resolved_path(l, mp, &lp, cp);
        Ok((l, rp))
    }

    pub fn resolve_with_parent(&self, cwd: Loc, path: &str, follow: bool) -> Result<(Loc, Option<(Loc, String)>)> {
        let mut budget = MAX_SYMLINKS;
        let (l, mp, parent, _) = self.walk_tracked_ex(cwd, cwd, path, follow, &mut budget, 0, false, None)?;
        let parent = if parent.is_some() {
            parent
        } else if let Some(ref mp_str) = mp {
            let mb = mp_str.as_str().as_bytes();
            match split_parent_ranges(mb) {
                ParentSplit::AtRoot { name_end } => {
                    match vops::bytes_slice_to_utf8_string(&mb[1..name_end]) {
                        Ok(name_s) => {
                            let root = match perm() {
                                Some(p) => match p.root() { Some(r) => r, None => self.root() },
                                None => self.root(),
                            };
                            match self.resolve(root, "/", true) {
                                Ok(dir_loc) => Some((dir_loc, name_s)),
                                Err(_) => None,
                            }
                        }
                        Err(_) => None,
                    }
                }
                ParentSplit::Sub { dir_end, name_end } => {
                    match (
                        vops::bytes_slice_to_utf8_string(&mb[..dir_end]),
                        vops::bytes_slice_to_utf8_string(&mb[dir_end + 1..name_end]),
                    ) {
                        (Ok(d_s), Ok(name_s)) => {
                            let root = match perm() {
                                Some(p) => match p.root() { Some(r) => r, None => self.root() },
                                None => self.root(),
                            };
                            match self.resolve(root, &d_s, true) {
                                Ok(dir_loc) => Some((dir_loc, name_s)),
                                Err(_) => None,
                            }
                        }
                        _ => None,
                    }
                }
                _ => None,
            }
        } else {
            None
        };
        Ok((l, parent))
    }

    fn format_resolved_path(
        &self,
        cur: Loc,
        magic_path: Option<String>,
        last_parent: &Option<(Loc, String)>,
        cur_parts: Option<Vec<String>>,
    ) -> Option<String> {
        if magic_path.is_some() {
            magic_path
        } else if let Some(ps) = cur_parts {
            if ps.is_empty() {
                Some(String::from("/"))
            } else {
                let mut s = String::new();
                let mut i: usize = 0;
                while i < ps.len()
                    invariant 0 <= i <= ps@.len(),
                    decreases ps@.len() - i,
                {
                    s.push('/');
                    s.push_str(ps[i].as_str());
                    i += 1;
                }
                Some(s)
            }
        } else if let Some((dir, name)) = last_parent {
            match self.path_of(*dir) {
                Ok(dp) => Some(format_join_path(&dp, name)),
                Err(_) => None,
            }
        } else {
            self.path_of(cur).ok()
        }
    }

    fn split_abs_path_parts(s: &str) -> Vec<String> {
        let bytes = s.as_bytes();
        let mut out: Vec<String> = Vec::new();
        let mut pos: usize = 0;
        let mut start: usize = 0;
        while pos < bytes.len()
            invariant
                0 <= start <= pos <= bytes@.len(),
            decreases bytes@.len() - pos,
        {
            if bytes[pos] == b'/' {
                if pos > start {
                    if let Some(comp) = vops::str_subslice(s, start, pos) {
                        out.push(String::from(comp));
                    }
                }
                start = pos + 1;
            }
            pos += 1;
        }
        if pos > start {
            if let Some(comp) = vops::str_subslice(s, start, pos) {
                out.push(String::from(comp));
            }
        }
        out
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn walk_tracked_ex(
        &self,
        cwd: Loc,
        scope: Loc,
        path: &str,
        follow: bool,
        budget: &mut usize,
        resolve: u64,
        want_path: bool,
        base_parts: Option<Vec<String>>,
    ) -> Result<(Loc, Option<String>, Option<(Loc, String)>, Option<Vec<String>>)> {
        const RESOLVE_NO_XDEV: u64 = 0x01;
        const RESOLVE_NO_MAGICLINKS: u64 = 0x02;
        const RESOLVE_NO_SYMLINKS: u64 = 0x04;
        const RESOLVE_BENEATH: u64 = 0x08;
        const RESOLVE_IN_ROOT: u64 = 0x10;
        if path.is_empty() {
            return Err(ENOENT);
        }
        let scoped = resolve & (RESOLVE_BENEATH | RESOLVE_IN_ROOT) != 0;
        // rename_lock / mount_lock samples (Linux path_init for LOOKUP_IS_SCOPED).
        // The mount generation is read under the table lock, so no mount change
        // is half done when it is sampled.
        let rgen0 = if scoped { RENAME_GEN.load() } else { 0 };
        let mgen0 = if scoped {
            let tbl = self.table.read();
            let g = MNT_TOPO_GEN.load();
            let _ = tbl.ns(self.ns_id);
            g
        } else {
            0
        };
        let proot = match perm() {
            Some(p) => p.root(),
            None => None,
        };
        let root = match proot {
            Some(r) => r,
            None => self.root(),
        };
        let path_abs = vops::str_starts_with(path, "/");
        let mut cur = if path_abs {
            if resolve & RESOLVE_BENEATH != 0 { return Err(EXDEV); }
            if resolve & RESOLVE_IN_ROOT != 0 { scope } else { root }
        } else {
            cwd
        };
        if resolve & RESOLVE_NO_XDEV != 0 && cur.mnt != scope.mnt {
            return Err(EXDEV);
        }
        let mut cur_parts: Option<Vec<String>> = if !want_path {
            None
        } else if resolve & RESOLVE_IN_ROOT != 0 {
            if path_abs {
                match self.path_of(scope) {
                    Ok(p) => Some(Self::split_abs_path_parts(p.as_str())),
                    Err(_) => None,
                }
            } else if base_parts.is_some() {
                base_parts
            } else {
                match self.path_of(cur) {
                    Ok(p) => Some(Self::split_abs_path_parts(p.as_str())),
                    Err(_) => None,
                }
            }
        } else if path_abs {
            Some(Vec::new())
        } else if base_parts.is_some() {
            base_parts
        } else if cur == root {
            Some(Vec::new())
        } else {
            match self.path_of(cur) {
                Ok(p) => Some(Self::split_abs_path_parts(p.as_str())),
                Err(_) => None,
            }
        };
        let mut last_parent: Option<(Loc, String)> = None;
        let mut magic_path: Option<String> = None;
        let mut stack: Vec<(Option<String>, usize, bool, bool)> = Vec::new();
        let mut cur_owned: Option<String> = None;
        let mut cur_pos: usize = 0;
        let mut cur_must_be_dir: bool = vops::str_ends_with(path, "/");
        let mut cur_follow: bool = follow;
        loop {
            let cur_str: &str = match &cur_owned {
                Some(ref s) => s.as_str(),
                None => path,
            };
            let bytes: &[u8] = cur_str.as_bytes();
            if cur_pos < bytes.len() {
                while cur_pos < bytes.len() && bytes[cur_pos] == b'/'
                    invariant
                        0 <= cur_pos <= bytes@.len(),
                    decreases bytes@.len() - cur_pos,
                {
                    cur_pos += 1;
                }
            }
            if cur_pos >= bytes.len() {
                if cur_must_be_dir && !is_dir(self.fs(cur).getattr(cur.ino)?.mode) {
                    return Err(ENOTDIR);
                }
                if magic_path.is_some() {
                    last_parent = None;
                }
                if let Some((po, pp, pm, pf)) = stack.pop() {
                    cur_owned = po;
                    cur_pos = pp;
                    cur_must_be_dir = pm;
                    cur_follow = pf;
                    continue;
                }
                return Ok((cur, magic_path, last_parent, cur_parts));
            }
            let start = cur_pos;
            while cur_pos < bytes.len() && bytes[cur_pos] != b'/'
                invariant
                    start <= cur_pos <= bytes@.len(),
                decreases bytes@.len() - cur_pos,
            {
                cur_pos += 1;
            }
            let end = cur_pos;
            while cur_pos < bytes.len() && bytes[cur_pos] == b'/'
                invariant
                    start <= end <= cur_pos <= bytes@.len(),
                decreases bytes@.len() - cur_pos,
            {
                cur_pos += 1;
            }
            let last = cur_pos >= bytes.len();
            let part_str: &str = match vops::str_subslice(cur_str, start, end) {
                Some(s) => s,
                None => return Err(EINVAL),
            };
            if part_str == ".." {
                if resolve & RESOLVE_BENEATH != 0 && cur == scope { return Err(EXDEV); }
                if resolve & RESOLVE_IN_ROOT != 0 && cur == scope {
                    last_parent = None;
                    magic_path = None;
                    continue;
                }
            }
            let next = self.lookup_one(cur, part_str)?;
            if scoped && part_str == ".."
                && !scoped_dotdot_safe(rgen0, RENAME_GEN.load(), RENAME_IN_FLIGHT.load(), mgen0, MNT_TOPO_GEN.load())
            {
                return Err(EAGAIN);
            }
            if resolve & RESOLVE_NO_XDEV != 0 && next.mnt != scope.mnt {
                return Err(EXDEV);
            }
            let a = self.fs(next).getattr(next.ino)?;
            if is_lnk(a.mode) && (!last || cur_follow || cur_must_be_dir) {
                if *budget == 0 {
                    return Err(ELOOP);
                }
                *budget -= 1;
                if let Some(m) = self.fs(next).magic(next.ino) {
                    if let Magic::Err(e) = m {
                        return Err(e);
                    }
                    if resolve & (RESOLVE_NO_MAGICLINKS | RESOLVE_NO_SYMLINKS) != 0 {
                        return Err(ELOOP);
                    }
                    if resolve & (RESOLVE_BENEATH | RESOLVE_IN_ROOT) != 0 {
                        return Err(EXDEV);
                    }
                    last_parent = None;
                    cur_parts = None;
                    match m {
                        Magic::Loc(l) => { cur = l; magic_path = None; }
                        Magic::LocPath(l, p) => { cur = l; magic_path = Some(p); }
                        Magic::Local(ino) => { cur = Loc { mnt: next.mnt, ino }; magic_path = None; }
                        Magic::Err(e) => { return Err(e); }
                    }
                    if resolve & RESOLVE_NO_XDEV != 0 && cur.mnt != scope.mnt {
                        return Err(EXDEV);
                    }
                    continue;
                }
                if resolve & RESOLVE_NO_SYMLINKS != 0 || self.mount_flags(next) & MNT_NOSYMFOLLOW != 0 {
                    return Err(ELOOP);
                }
                let target = self.fs(next).readlink(next.ino)?;
                if !self.is_ro(next) {
                    let _ = self.fs(next).fs_ctl(next.ino, FsOp::LinkFollowed { mnt_flags: self.mount_flags(next) });
                }
                let target_bytes = target.as_str().as_bytes();
                if target_bytes.is_empty() {
                    return Err(ENOENT);
                }
                let target_abs = vops::bytes_starts_with(target_bytes, b"/");
                if target_abs {
                    if resolve & RESOLVE_BENEATH != 0 { return Err(EXDEV); }
                    cur = if resolve & RESOLVE_IN_ROOT != 0 { scope } else { root };
                }
                if resolve & RESOLVE_NO_XDEV != 0 && cur.mnt != scope.mnt {
                    return Err(EXDEV);
                }
                cur_parts = if !want_path {
                    None
                } else if target_abs {
                    if resolve & RESOLVE_IN_ROOT != 0 {
                        match self.path_of(scope) {
                            Ok(p) => Some(Self::split_abs_path_parts(p.as_str())),
                            Err(_) => None,
                        }
                    } else {
                        Some(Vec::new())
                    }
                } else if cur_parts.is_some() {
                    cur_parts
                } else if cur == root {
                    Some(Vec::new())
                } else {
                    match self.path_of(cur) {
                        Ok(p) => Some(Self::split_abs_path_parts(p.as_str())),
                        Err(_) => None,
                    }
                };
                last_parent = None;
                magic_path = None;
                stack.push((cur_owned, cur_pos, cur_must_be_dir, cur_follow));
                cur_must_be_dir = vops::bytes_ends_with(target_bytes, b"/");
                cur_owned = Some(target);
                cur_pos = 0;
                cur_follow = true;
            } else {
                if part_str == "." {
                    last_parent = None;
                } else if part_str == ".." {
                    last_parent = None;
                    if let Some(ref mut ps) = cur_parts {
                        let _ = ps.pop();
                    }
                } else {
                    if last && stack.is_empty() {
                        last_parent = Some((cur, String::from(part_str)));
                    } else {
                        last_parent = None;
                    }
                    if let Some(ref mut ps) = cur_parts {
                        ps.push(String::from(part_str));
                    }
                }
                magic_path = None;
                cur = next;
            }
        }
    }

    /// The directory a path names its last component in, and that component.
    pub fn resolve_parent(&self, cwd: Loc, path: &str) -> Result<(Loc, String)> {
        self.resolve_parent_ex(cwd, cwd, path, 0)
    }

    fn resolve_parent_no_stat_ex(&self, cwd: Loc, scope: Loc, path: &str, resolve: u64) -> Result<(Loc, String)> {
        let pb = path.as_bytes();
        let (dir, name) = match split_parent_ranges(pb) {
            ParentSplit::Empty => return Err(ENOENT),
            ParentSplit::Root => {
                if resolve & 0x08 != 0 { return Err(EXDEV); }
                if resolve & 0x10 != 0 { return Err(EEXIST); }
                return Err(EEXIST);
            }
            ParentSplit::InCwd { name_end } => (
                String::from("."),
                vops::bytes_slice_to_utf8_string(&pb[..name_end])?,
            ),
            ParentSplit::AtRoot { name_end } => (
                String::from("/"),
                vops::bytes_slice_to_utf8_string(&pb[1..name_end])?,
            ),
            ParentSplit::Sub { dir_end, name_end } => (
                vops::bytes_slice_to_utf8_string(&pb[..dir_end])?,
                vops::bytes_slice_to_utf8_string(&pb[dir_end + 1..name_end])?,
            ),
        };
        let mut budget = MAX_SYMLINKS;
        let (d, _, _, _) = self.walk_tracked_ex(cwd, scope, &dir, true, &mut budget, resolve, false, None)?;
        Ok((d, name))
    }

    pub fn resolve_parent_ex(&self, cwd: Loc, scope: Loc, path: &str, resolve: u64) -> Result<(Loc, String)> {
        let (d, name) = self.resolve_parent_no_stat_ex(cwd, scope, path, resolve)?;
        if !is_dir(self.fs(d).getattr(d.ino)?.mode) {
            return Err(ENOTDIR);
        }
        check_name_len(&name)?;
        Ok((d, name))
    }

    pub fn stat(&self, l: Loc) -> Result<Attr> {
        let (fs, idmap) = {
            let tbl = self.table.read();
            let ns = tbl.ns(self.ns_id);
            if l.mnt >= ns.aux.len() {
                return Err(EINVAL);
            }
            let m = &ns.aux[l.mnt];
            (m.fs.clone(), clone_opt_idmap(&m.idmap))
        };
        let mut a = fs.getattr(l.ino)?;
        if a.ino == 0 { a.ino = l.ino; }
        match idmap {
            Some(ref map) => Ok(map.map_attr_to_user(a)),
            None => Ok(a),
        }
    }

    pub fn map_ugid_from_user(&self, l: Loc, uid: Option<u32>, gid: Option<u32>) -> Result<(Option<u32>, Option<u32>)> {
        let idmap = {
            let tbl = self.table.read();
            let m = tbl.ns(self.ns_id);
            if l.mnt < m.aux.len() { clone_opt_idmap(&m.aux[l.mnt].idmap) } else { None }
        };
        let Some(ref map) = idmap else {
            return Ok((uid, gid));
        };
        let u = match uid {
            Some(v) => match idmap_from_user(&map.uids, v) {
                Some(fv) => Some(fv),
                None => return Err(EOVERFLOW),
            },
            None => None,
        };
        let g = match gid {
            Some(v) => match idmap_from_user(&map.gids, v) {
                Some(fv) => Some(fv),
                None => return Err(EOVERFLOW),
            },
            None => None,
        };
        Ok((u, g))
    }

    pub fn ctl(&self, op: VfsCtl) -> Result<VfsCtlReply> {
        match op {
            VfsCtl::DropDcache => {
                let mut dc = self.dcache.lock_inv();
                dc.borrow_mut().clear();
                self.dcache_nonempty.store(false);
                dc.unlock();
                Ok(VfsCtlReply::Ok)
            }
            VfsCtl::DcacheStats => {
                let dc = self.dcache.lock_inv();
                let (len, hits, neg_hits, misses) = dc.borrow().stats();
                dc.unlock();
                Ok(VfsCtlReply::DcacheStats { len, hits, neg_hits, misses })
            }
            VfsCtl::SetMountIdmap { mnt_root, map } => {
                map.validate()?;
                let mut tbl = self.table.write();
                let t = &mut *tbl;
                {
                    let m = t.ns_mut(self.ns_id);
                    if mnt_root.mnt >= m.metas.len() || mnt_root.mnt >= m.aux.len() {
                        return Err(EINVAL);
                    }
                    let meta = m.metas[mnt_root.mnt];
                    if (!meta.live && !meta.fs_active) || meta.root != mnt_root.ino {
                        return Err(EINVAL);
                    }
                    m.aux[mnt_root.mnt].idmap = Some(map);
                    HAS_ANY_IDMAP.store(true);
                }
                t.bump_ns_gen(self.ns_id);
                Ok(VfsCtlReply::Ok)
            }
            VfsCtl::StatMapped(l) => Ok(VfsCtlReply::Attr(self.stat(l)?)),
            VfsCtl::PinMount(l) => {
                let mut tbl = self.table.write();
                let m = tbl.ns_mut(self.ns_id);
                mount_pin_meta(&mut m.metas, l.mnt)?;
                Ok(VfsCtlReply::Ok)
            }
            VfsCtl::UnpinMount(l) => {
                let old_pair = {
                    let mut tbl = self.table.write();
                    let t = &mut *tbl;
                    let dead_fs = t.dead_fs.clone();
                    let m = t.ns_mut(self.ns_id);
                    let released = mount_unpin_meta(&mut m.metas, l.mnt)?;
                    let pair = match released {
                        Some(old_fs_id) => {
                            if l.mnt < m.aux.len() {
                                m.aux[l.mnt].idmap = None;
                                m.aux[l.mnt].source.clear();
                                let old_fs = vops::mem_replace(&mut m.aux[l.mnt].fs, dead_fs);
                                Some((old_fs, old_fs_id))
                            } else {
                                None
                            }
                        }
                        None => None,
                    };
                    m.pop_dead_tail();
                    pair
                };
                if let Some((fs, fs_id)) = old_pair {
                    if fs_id != 0 {
                        let mut dc = self.dcache.lock_inv();
                        dc.borrow_mut().invalidate_fs(fs_id);
                        dc.unlock();
                    }
                    fs.on_mount_remove();
                    if fs.mount_refs() == 0 && !fs.has_open_refs() {
                        fs.unmount()?;
                    }
                }
                Ok(VfsCtlReply::Ok)
            }
            VfsCtl::PruneDeadMounts => {
                let removed = {
                    let mut tbl = self.table.write();
                    let t = &mut *tbl;
                    let dead_fs = t.dead_fs.clone();
                    let m = t.ns_mut(self.ns_id);
                    let mut removed: Vec<(FsHandle, usize)> = Vec::new();
                    let cnt = if m.metas.len() < m.aux.len() { m.metas.len() } else { m.aux.len() };
                    if cnt > 1 {
                        let mut i: usize = 1;
                        while i < cnt
                            invariant
                                1 <= i <= cnt,
                                cnt <= m.metas@.len(),
                                cnt <= m.aux@.len(),
                            decreases cnt - i,
                        {
                            if mount_can_prune_entry(&m.metas[i], m.aux[i].fs.has_open_refs()) {
                                let old_fs_id = m.metas[i].fs_id;
                                mount_mark_pruned_meta(&mut m.metas, i);
                                m.aux[i].idmap = None;
                                m.aux[i].source.clear();
                                let old_fs = vops::mem_replace(&mut m.aux[i].fs, dead_fs.clone());
                                removed.push((old_fs, old_fs_id));
                            }
                            i += 1;
                        }
                    }
                    m.pop_dead_tail();
                    removed
                };
                let mut i: usize = 0;
                while i < removed.len()
                    invariant 0 <= i <= removed@.len(),
                    decreases removed@.len() - i,
                {
                    let fs = &removed[i].0;
                    let fs_id = removed[i].1;
                    if fs_id != 0 {
                        let mut dc = self.dcache.lock_inv();
                        dc.borrow_mut().invalidate_fs(fs_id);
                        dc.unlock();
                    }
                    fs.on_mount_remove();
                    if fs.mount_refs() == 0 && !fs.has_open_refs() {
                        fs.unmount()?;
                    }
                    i += 1;
                }
                Ok(VfsCtlReply::Ok)
            }
        }
    }

    // ---- mounting -------------------------------------------------------------

    pub fn mount(&self, at: Loc, fs: FsHandle, source: &str) -> Result<()> {
        self.mount_ro(at, fs, source, false)
    }

    pub fn mount_ro(&self, at: Loc, fs: FsHandle, source: &str, ro: bool) -> Result<()> {
        let flags = MNT_RELATIME | if ro { MNT_RDONLY } else { 0u32 };
        self.mount_with_flags(at, fs, source, flags)
    }

    pub fn mount_with_flags(&self, at: Loc, fs: FsHandle, source: &str, flags: u32) -> Result<()> {
        self.mount_with_flags_locked(at, fs, source, flags, 0)
    }

    pub fn mount_with_flags_locked(&self, at: Loc, fs: FsHandle, source: &str, flags: u32, locked: u32) -> Result<()> {
        if (flags & MNT_SYNCHRONOUS) != 0 { SYNC_MOUNTS_ANY.store(true); }
        let at_fs = match self.try_fs(at) {
            Some(f) => f,
            None => return Err(ENOENT),
        };
        let at_attr = at_fs.getattr(at.ino)?;
        if !is_dir(at_attr.mode) {
            return Err(ENOTDIR);
        }
        if at_attr.nlink == 0 {
            return Err(ENOENT);
        }
        let root = fs.root();
        let ro = flags & MNT_RDONLY != 0;
        let fid = fs_id_of(&fs);
        let at_fid = fs_id_of(&at_fs);
        let at_gen = FileSystem::inode_gen(&at_fs, at.ino);
        let anchor_ancestors = self.collect_anchor_ancestors(at, &at_fs, &None);
        let (added, added_pins, rel_pins) = {
            let mut tbl = self.table.write();
            let attached_mnt = {
                let m = tbl.ns_mut(self.ns_id);
                if at.mnt >= m.len() || !m.metas[at.mnt].live {
                    return Err(ENOENT);
                }
                let idx = m.len();
                m.push(
                    MountNodeMeta {
                        root,
                        on: Some(at),
                        live: true,
                        shared_group: 0,
                        master_group: 0,
                        unbindable: false,
                        fs_active: true,
                        refs: 0,
                        fs_id: fid,
                    },
                    MountAux {
                        fs: fs.clone(),
                        on_parent: None,
                        on_key: Some((at_fid, at.ino, at_gen)),
                        on_pin: Some((at_fs.clone(), at.ino)),
                        source: String::from(source),
                        ro,
                        flags,
                        locked_flags: locked,
                        unique_id: UNIQUE_MNT_ID_SEQ.fetch_add(1),
                        idmap: None,
                        cached_target: String::new(),
                        cached_root_path: String::new(),
                        cached_path_gen: 0,
                    },
                );
                idx
            };
            let mut added = Vec::new();
            added.push(fs);
            let mut added_pins: Vec<(FsHandle, Ino)> = Vec::new();
            let mut rel_pins: Vec<(FsHandle, Ino)> = Vec::new();
            added_pins.push((at_fs, at.ino));
            let prop = Self::propagate_attached_subtree_locked(&mut *tbl, self.ns_id, at.mnt, at.ino, None, attached_mnt, false, &anchor_ancestors, at_gen, &mut added_pins, &mut rel_pins);
            let mut j: usize = 0;
            while j < prop.len()
                invariant 0 <= j <= prop@.len(),
                decreases prop@.len() - j,
            {
                added.push(prop[j].clone());
                j += 1;
            }
            let _ = prop.len();
            (added, added_pins, rel_pins)
        };
        let mut i: usize = 0;
        while i < added.len()
            invariant 0 <= i <= added@.len(),
            decreases added@.len() - i,
        {
            added[i].on_mount_add();
            i += 1;
        }
        let mut pi: usize = 0;
        while pi < added_pins.len()
            invariant 0 <= pi <= added_pins@.len(),
            decreases added_pins@.len() - pi,
        {
            added_pins[pi].0.open_ref(added_pins[pi].1);
            pi += 1;
        }
        let mut rpi: usize = 0;
        while rpi < rel_pins.len()
            invariant 0 <= rpi <= rel_pins@.len(),
            decreases rel_pins@.len() - rpi,
        {
            rel_pins[rpi].0.release(rel_pins[rpi].1);
            rpi += 1;
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().clear();
        dc.unlock();
        Ok(())
    }

    /// A bind mount: the subtree at `src` appears again at `at`.
    pub fn bind(&self, src: Loc, at: Loc, ro: bool) -> Result<()> {
        self.bind_at(src, at, None, ro)
    }

    pub fn bind_at(&self, src: Loc, at: Loc, at_parent: Option<(Loc, String)>, ro: bool) -> Result<()> {
        let at_fs = match self.try_fs(at) {
            Some(f) => f,
            None => return Err(ENOENT),
        };
        let at_attr = at_fs.getattr(at.ino)?;
        if at_attr.nlink == 0 { return Err(ENOENT); }
        let at_mode = at_attr.mode;
        if !is_dir(at_mode) && is_dir(self.stat(src)?.mode) { return Err(ENOTDIR); }
        let on_parent = if is_dir(at_mode) { None } else { HAS_NONDIR_MOUNTS.store(true); at_parent };
        let at_fid = fs_id_of(&at_fs);
        let at_gen = FileSystem::inode_gen(&at_fs, at.ino);
        let anchor_ancestors = self.collect_anchor_ancestors(at, &at_fs, &on_parent);
        let (added, added_pins, rel_pins) = {
            let mut tbl = self.table.write();
            let (fs, source, mut flags, locked_flags, sg, mg, unbindable, src_idmap, fid) = {
                let m = tbl.ns(self.ns_id);
                if src.mnt >= m.metas.len() || src.mnt >= m.aux.len()
                    || (!m.metas[src.mnt].live && !m.metas[src.mnt].fs_active)
                {
                    return Err(ENOENT);
                }
                if at.mnt >= m.metas.len() || !m.metas[at.mnt].live {
                    return Err(ENOENT);
                }
                let meta = m.metas[src.mnt];
                let aux = &m.aux[src.mnt];
                (aux.fs.clone(), aux.source.clone(), aux.flags, aux.locked_flags, meta.shared_group, meta.master_group, meta.unbindable, clone_opt_idmap(&aux.idmap), meta.fs_id)
            };
            if unbindable { return Err(EINVAL); }
            if ro { flags = flags | MNT_RDONLY; }
            let attached_mnt = {
                let m = tbl.ns_mut(self.ns_id);
                let idx = m.len();
                m.push(
                    MountNodeMeta {
                        root: src.ino,
                        on: Some(at),
                        live: true,
                        shared_group: sg,
                        master_group: mg,
                        unbindable: false,
                        fs_active: true,
                        refs: 0,
                        fs_id: fid,
                    },
                    MountAux {
                        fs: fs.clone(),
                        on_parent: clone_opt_loc_str(&on_parent),
                        on_key: Some((at_fid, at.ino, at_gen)),
                        on_pin: Some((at_fs.clone(), at.ino)),
                        source,
                        ro,
                        flags,
                        locked_flags,
                        unique_id: UNIQUE_MNT_ID_SEQ.fetch_add(1),
                        idmap: src_idmap,
                        cached_target: String::new(),
                        cached_root_path: String::new(),
                        cached_path_gen: 0,
                    },
                );
                idx
            };
            let mut added = Vec::new();
            added.push(fs);
            let mut added_pins: Vec<(FsHandle, Ino)> = Vec::new();
            let mut rel_pins: Vec<(FsHandle, Ino)> = Vec::new();
            added_pins.push((at_fs, at.ino));
            let prop = Self::propagate_attached_subtree_locked(&mut *tbl, self.ns_id, at.mnt, at.ino, on_parent, attached_mnt, false, &anchor_ancestors, at_gen, &mut added_pins, &mut rel_pins);
            let mut j: usize = 0;
            while j < prop.len()
                invariant 0 <= j <= prop@.len(),
                decreases prop@.len() - j,
            {
                added.push(prop[j].clone());
                j += 1;
            }
            (added, added_pins, rel_pins)
        };
        let mut i: usize = 0;
        while i < added.len()
            invariant 0 <= i <= added@.len(),
            decreases added@.len() - i,
        {
            added[i].on_mount_add();
            i += 1;
        }
        let mut pi: usize = 0;
        while pi < added_pins.len()
            invariant 0 <= pi <= added_pins@.len(),
            decreases added_pins@.len() - pi,
        {
            added_pins[pi].0.open_ref(added_pins[pi].1);
            pi += 1;
        }
        let mut rpi: usize = 0;
        while rpi < rel_pins.len()
            invariant 0 <= rpi <= rel_pins@.len(),
            decreases rel_pins@.len() - rpi,
        {
            rel_pins[rpi].0.release(rel_pins[rpi].1);
            rpi += 1;
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().clear();
        dc.unlock();
        Ok(())
    }

    fn collect_ancestors(fs: &FsHandle, ino: Ino) -> Vec<Ino> {
        let fs_root = fs.root();
        let mut out: Vec<Ino> = Vec::new();
        let mut cur = ino;
        let mut step: usize = 0;
        while step < 512
            invariant 0 <= step <= 512,
            decreases 512 - step,
        {
            out.push(cur);
            if cur == fs_root { break; }
            let p = match fs.lookup(cur, "..") {
                Ok(v) => v,
                Err(_) => break,
            };
            if p == cur { break; }
            cur = p;
            step += 1;
        }
        out
    }

    fn collect_anchor_ancestors(&self, at: Loc, at_fs: &FsHandle, on_parent: &Option<(Loc, String)>) -> Vec<Ino> {
        match on_parent {
            Some((d, _)) => {
                if d.mnt == at.mnt {
                    Self::collect_ancestors(at_fs, d.ino)
                } else {
                    let df = match self.try_fs(*d) {
                        Some(f) => f,
                        None => at_fs.clone(),
                    };
                    Self::collect_ancestors(&df, d.ino)
                }
            }
            None => Self::collect_ancestors(at_fs, at.ino),
        }
    }

    fn find_missing_direct_child_anchors(
        m: &NsMounts,
        src: Loc,
        cache: &BTreeMap<Ino, bool>,
    ) -> Option<(FsHandle, Ino, Vec<Ino>)> {
        if src.mnt >= m.metas.len() || src.mnt >= m.aux.len() {
            return None;
        }
        let src_root = m.metas[src.mnt].root;
        if src.ino == src_root {
            return None;
        }
        let cnt = if m.metas.len() < m.aux.len() { m.metas.len() } else { m.aux.len() };
        let mut missing: Vec<Ino> = Vec::new();
        let mut idx: usize = 0;
        while idx < cnt
            invariant
                0 <= idx <= cnt,
                cnt <= m.metas@.len(),
                cnt <= m.aux@.len(),
            decreases cnt - idx,
        {
            let meta = m.metas[idx];
            if meta.live {
                if let Some(o) = meta.on {
                    if o.mnt == src.mnt {
                        let op_dir = match &m.aux[idx].on_parent {
                            Some((d, _)) => Some(d.ino),
                            None => None,
                        };
                        if !(op_dir.is_none() && o.ino == src.ino) {
                            let anchor = match op_dir { Some(d) => d, None => o.ino };
                            if !cache.contains_key(&anchor) && !vec_contains_u64(missing.as_slice(), anchor) {
                                missing.push(anchor);
                            }
                        }
                    }
                }
            }
            idx += 1;
        }
        if missing.is_empty() {
            None
        } else {
            Some((m.aux[src.mnt].fs.clone(), src_root, missing))
        }
    }

    /// rename(2)'s loop check (lock_rename()/d_ancestor()): EINVAL if `anc`,
    /// the directory being moved, is `ino` or one of the directories walked
    /// up through from it, the new parent, to the mount's or filesystem's root.
    fn check_rename_not_descendant(fs: &FsHandle, fs_root: Ino, mnt_root: Ino, anc: Ino, ino0: Ino) -> (res: Result<()>)
        ensures
            // Only the start and the error are specified: each step up is a
            // lookup through the filesystem's trait object, which has no spec.
            ino0 == anc ==> res == Err::<(), i32>(EINVAL),
            res.is_err() ==> res == Err::<(), i32>(EINVAL),
            res.is_ok() ==> ino0 != anc,
    {
        let mut ino = ino0;
        let mut step: usize = 0;
        while step < 4096
            invariant
                0 <= step <= 4096,
                step == 0 ==> ino == ino0,
                step > 0 ==> ino0 != anc,
            decreases 4096 - step,
        {
            if ino == anc {
                return Err(EINVAL);
            }
            if ino == mnt_root || ino == fs_root {
                return Ok(());
            }
            let p = match fs.lookup(ino, "..") {
                Ok(v) => v,
                Err(_) => return Err(EINVAL),
            };
            if p == ino {
                return Ok(());
            }
            ino = p;
            step += 1;
        }
        Err(EINVAL)
    }

    fn is_descendant(fs: &FsHandle, fs_root: Ino, anc: Ino, mut ino: Ino) -> bool {
        let mut step: usize = 0;
        while step < 512
            invariant 0 <= step <= 512,
            decreases 512 - step,
        {
            if ino == anc { return true; }
            if ino == fs_root { return false; }
            let p = match fs.lookup(ino, "..") {
                Ok(v) => v,
                Err(_) => return false,
            };
            if p == ino { return false; }
            ino = p;
            step += 1;
        }
        false
    }

    fn has_live_peer_locked(tbl: &MountTable, sg: u32) -> bool {
        if sg == 0 {
            return false;
        }
        let ns_keys = vops::btree_keys(&tbl.nss);
        let mut i: usize = 0;
        while i < ns_keys.len()
            invariant 0 <= i <= ns_keys@.len(),
            decreases ns_keys@.len() - i,
        {
            if let Some(ms) = tbl.nss.get(&ns_keys[i]) {
                if prop_has_live_peer_ns(&ms.metas, sg) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    fn reparent_slaves_map_locked(tbl: &mut MountTable, dead_sg_map: &BTreeMap<u32, u32>) {
        if dead_sg_map.is_empty() {
            return;
        }
        let mut live_sgs: Vec<u32> = Vec::new();
        let ns_keys = vops::btree_keys(&tbl.nss);
        let mut ki: usize = 0;
        while ki < ns_keys.len()
            invariant 0 <= ki <= ns_keys@.len(),
            decreases ns_keys@.len() - ki,
        {
            if let Some(ms) = tbl.nss.get(&ns_keys[ki]) {
                prop_collect_live_sgs_ns(&ms.metas, &mut live_sgs);
            }
            ki += 1;
        }
        let dead_ents = vops::btree_entries(dead_sg_map);
        let mut dead_keys: Vec<u32> = Vec::with_capacity(dead_ents.len());
        let mut dead_vals: Vec<u32> = Vec::with_capacity(dead_ents.len());
        let mut di: usize = 0;
        while di < dead_ents.len()
            invariant 0 <= di <= dead_ents@.len(),
            decreases dead_ents@.len() - di,
        {
            dead_keys.push(dead_ents[di].0);
            dead_vals.push(dead_ents[di].1);
            di += 1;
        }
        let mut i: usize = 0;
        while i < ns_keys.len()
            invariant 0 <= i <= ns_keys@.len(),
            decreases ns_keys@.len() - i,
        {
            let k = ns_keys[i];
            if let Some(ms) = tbl.nss.get_mut(&k) {
                if dead_keys.len() == dead_vals.len() {
                    prop_reparent_slaves_ns(&mut ms.metas, &live_sgs, &dead_keys, &dead_vals);
                }
            }
            let _ = TOP_MOUNT_GEN.fetch_add(1);
            i += 1;
        }
    }

    fn mountpoint_visible_in(meta: &MountNodeMeta, dest_fs_id: usize, anchor_ancestors: &[Ino]) -> bool {
        meta.live && meta.fs_id == dest_fs_id && vec_contains_u64(anchor_ancestors, meta.root)
    }

    fn clone_attached_into_target_locked(
        tbl: &mut MountTable,
        src_snap: &[(MountNodeMeta, MountAux)],
        src_id_to_k: &BTreeMap<usize, usize>,
        src_ids: &[usize],
        clone_sgs: &[u32],
        clone_mgs: &[u32],
        dest_mnt: usize,
        mp_ino: Ino,
        on_parent: Option<&(Loc, String)>,
        t_ns: u64,
        t_mnt: usize,
        added_fss: &mut Vec<FsHandle>,
        visited_targets: &mut BTreeSet<(u64, usize)>,
        root_mp_gen: u32,
        added_pins: &mut Vec<(FsHandle, Ino)>,
        rel_pins: &mut Vec<(FsHandle, Ino)>,
    ) {
        let mut k_to_new: Vec<usize> = Vec::with_capacity(src_snap.len());
        let under_q: Option<usize>;
        {
            let tm = tbl.ns_mut(t_ns);
            let (t_fid, t_fs_opt) = if t_mnt < tm.metas.len() && t_mnt < tm.aux.len() {
                (tm.metas[t_mnt].fs_id, Some(tm.aux[t_mnt].fs.clone()))
            } else {
                (0usize, None)
            };
            let mut found_q: Option<usize> = None;
            let mut qi: usize = 0;
            while qi < tm.metas.len() && found_q.is_none()
                invariant 0 <= qi <= tm.metas@.len(),
                decreases tm.metas@.len() - qi,
            {
                let x = &tm.metas[qi];
                if x.live {
                    if let Some(ol) = x.on {
                        if ol.mnt == t_mnt && ol.ino == mp_ino {
                            found_q = Some(qi);
                        }
                    }
                }
                qi += 1;
            }
            under_q = found_q;
            let mut k: usize = 0;
            while k < src_snap.len()
                invariant 0 <= k <= src_snap@.len(),
                decreases src_snap@.len() - k,
            {
                let src_meta = &src_snap[k].0;
                let src_aux = &src_snap[k].1;
                let sg_k = if k < clone_sgs.len() { clone_sgs[k] } else { 0 };
                let mg_k = if k < clone_mgs.len() { clone_mgs[k] } else { 0 };
                let (new_on, new_op) = if k == 0 {
                    let op = match on_parent {
                        Some((d, n)) => Some((Loc { mnt: if d.mnt == dest_mnt { t_mnt } else { d.mnt }, ino: d.ino }, n.clone())),
                        None => None,
                    };
                    (Some(Loc { mnt: t_mnt, ino: mp_ino }), op)
                } else {
                    match src_meta.on {
                        None => {
                            k_to_new.push(usize::MAX);
                            k += 1;
                            continue;
                        }
                        Some(old_on) => {
                            match src_id_to_k.get(&old_on.mnt) {
                                None => {
                                    k_to_new.push(usize::MAX);
                                    k += 1;
                                    continue;
                                }
                                Some(&pk) => {
                                    if pk >= k_to_new.len() {
                                        k_to_new.push(usize::MAX);
                                        k += 1;
                                        continue;
                                    }
                                    let parent_new = k_to_new[pk];
                                    let op = match &src_aux.on_parent {
                                        Some((d, n)) => {
                                            let dm = match src_id_to_k.get(&d.mnt) {
                                                Some(&dk) => if dk < k_to_new.len() { k_to_new[dk] } else { d.mnt },
                                                None => d.mnt,
                                            };
                                            Some((Loc { mnt: dm, ino: d.ino }, n.clone()))
                                        }
                                        None => None,
                                    };
                                    (Some(Loc { mnt: parent_new, ino: old_on.ino }), op)
                                }
                            }
                        }
                    }
                };
                let (new_on_key, new_on_pin) = if k == 0 {
                    match t_fs_opt {
                        Some(ref tf) => {
                            added_pins.push((tf.clone(), mp_ino));
                            (Some((t_fid, mp_ino, root_mp_gen)), Some((tf.clone(), mp_ino)))
                        }
                        None => (None, None),
                    }
                } else {
                    match new_on {
                        Some(no) if no.mnt < tm.metas.len() && no.mnt < tm.aux.len() => {
                            let pfid = tm.metas[no.mnt].fs_id;
                            let pfs = tm.aux[no.mnt].fs.clone();
                            let pgen = match src_aux.on_key {
                                Some((_, _, g)) => g,
                                None => 0,
                            };
                            added_pins.push((pfs.clone(), no.ino));
                            (Some((pfid, no.ino, pgen)), Some((pfs, no.ino)))
                        }
                        _ => (None, None),
                    }
                };
                let new_id = tm.len();
                added_fss.push(src_aux.fs.clone());
                tm.push(
                    MountNodeMeta {
                        root: src_meta.root,
                        on: new_on,
                        live: true,
                        shared_group: sg_k,
                        master_group: mg_k,
                        unbindable: false,
                        fs_active: true,
                        refs: 0,
                        fs_id: src_meta.fs_id,
                    },
                    MountAux {
                        fs: src_aux.fs.clone(),
                        on_parent: new_op,
                        on_key: new_on_key,
                        on_pin: new_on_pin,
                        source: src_aux.source.clone(),
                        ro: src_aux.ro,
                        flags: src_aux.flags,
                        locked_flags: src_aux.locked_flags,
                        unique_id: UNIQUE_MNT_ID_SEQ.fetch_add(1),
                        idmap: clone_opt_idmap(&src_aux.idmap),
                        cached_target: String::new(),
                        cached_root_path: String::new(),
                        cached_path_gen: 0,
                    },
                );
                k_to_new.push(new_id);
                visited_targets.insert((t_ns, new_id));
                if k < src_ids.len() {
                    let _ = src_ids[k];
                }
                k += 1;
            }
            if let Some(q) = under_q {
                if q < tm.metas.len() && q < tm.aux.len() && k_to_new.len() > 0 {
                    let root_new = k_to_new[0];
                    if root_new != usize::MAX && root_new < tm.metas.len() && root_new < tm.aux.len() {
                        let top_loc = mount_cross_down_meta(&tm.metas, Loc { mnt: root_new, ino: tm.metas[root_new].root });
                        if top_loc.mnt < tm.metas.len() && top_loc.mnt < tm.aux.len() {
                            let top_root = tm.metas[top_loc.mnt].root;
                            let mut qm = tm.metas[q];
                            qm.on = Some(Loc { mnt: top_loc.mnt, ino: top_root });
                            tm.metas[q] = qm;
                            let top_fid = tm.metas[top_loc.mnt].fs_id;
                            let top_fs = tm.aux[top_loc.mnt].fs.clone();
                            tm.aux[q].on_key = Some((top_fid, top_root, 0));
                            if let Some(oldp) = vops::mem_replace(&mut tm.aux[q].on_pin, Some((top_fs.clone(), top_root))) {
                                rel_pins.push(oldp);
                            }
                            added_pins.push((top_fs, top_root));
                        }
                    }
                }
            }
        }
        tbl.bump_ns_gen(t_ns);
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn propagate_attached_subtree_locked(
        tbl: &mut MountTable,
        dest_ns: u64,
        dest_mnt: usize,
        mp_ino: Ino,
        on_parent: Option<(Loc, String)>,
        attached_root: usize,
        is_move: bool,
        anchor_ancestors: &[Ino],
        mp_gen: u32,
        added_pins: &mut Vec<(FsHandle, Ino)>,
        rel_pins: &mut Vec<(FsHandle, Ino)>,
    ) -> Vec<FsHandle> {
        let mut added_fss = Vec::new();
        let (parent_sg, dest_fs_id) = {
            let m = tbl.ns(dest_ns);
            if dest_mnt >= m.metas.len() {
                return added_fss;
            }
            (m.metas[dest_mnt].shared_group, m.metas[dest_mnt].fs_id)
        };
        if parent_sg == 0 {
            return added_fss;
        }
        let sub_ids = {
            let m = tbl.ns(dest_ns);
            if attached_root >= m.metas.len() {
                return added_fss;
            }
            prop_collect_attached_subtree(&m.metas, attached_root)
        };
        {
            let m = tbl.ns_mut(dest_ns);
            let mut si: usize = 0;
            while si < sub_ids.len() {
                let sid = sub_ids[si];
                if sid < m.metas.len() && m.metas[sid].live && !m.metas[sid].unbindable && m.metas[sid].shared_group == 0 {
                    m.metas[sid].shared_group = PEER_GROUP_SEQ.fetch_add(1);
                }
                si += 1;
            }
        }
        let mut src_snap: Vec<(MountNodeMeta, MountAux)> = Vec::with_capacity(sub_ids.len());
        let mut src_id_to_k: BTreeMap<usize, usize> = BTreeMap::new();
        let mut visited_targets: BTreeSet<(u64, usize)> = BTreeSet::new();
        visited_targets.insert((dest_ns, dest_mnt));
        {
            let m = tbl.ns(dest_ns);
            let mut k: usize = 0;
            while k < sub_ids.len() {
                let sid = sub_ids[k];
                if sid < m.metas.len() && sid < m.aux.len() {
                    src_snap.push((m.metas[sid], clone_aux(&m.aux[sid])));
                    src_id_to_k.insert(sid, k);
                    if !is_move {
                        visited_targets.insert((dest_ns, sid));
                    }
                }
                k += 1;
            }
        }
        let mut root_sgs: Vec<u32> = Vec::with_capacity(src_snap.len());
        let mut root_mgs: Vec<u32> = Vec::with_capacity(src_snap.len());
        let mut si: usize = 0;
        while si < src_snap.len() {
            root_sgs.push(src_snap[si].0.shared_group);
            root_mgs.push(src_snap[si].0.master_group);
            si += 1;
        }
        let anchor_ino = match &on_parent {
            Some((d, _)) => d.ino,
            None => mp_ino,
        };

        let mut direct_peers: Vec<(u64, usize)> = Vec::new();
        {
            let mut it = tbl.nss.iter();
            while let Some((&ns_k, ms)) = it.next() {
                let cnt = if ms.metas.len() < ms.aux.len() { ms.metas.len() } else { ms.aux.len() };
                let mut idx: usize = 0;
                while idx < cnt
                    invariant
                        0 <= idx <= cnt,
                        cnt <= ms.metas@.len(),
                        cnt <= ms.aux@.len(),
                    decreases cnt - idx,
                {
                    let pm = &ms.metas[idx];
                    if !visited_targets.contains(&(ns_k, idx))
                        && prop_is_direct_peer_candidate(pm, parent_sg)
                        && Self::mountpoint_visible_in(pm, dest_fs_id, anchor_ancestors)
                    {
                        direct_peers.push((ns_k, idx));
                    }
                    idx += 1;
                }
            }
        }
        let _ = anchor_ino;
        let mut dp_i: usize = 0;
        while dp_i < direct_peers.len() {
            let (t_ns, t_mnt) = direct_peers[dp_i];
            Self::clone_attached_into_target_locked(
                tbl, &src_snap, &src_id_to_k, &sub_ids, &root_sgs, &root_mgs,
                dest_mnt, mp_ino, on_parent.as_ref(), t_ns, t_mnt, &mut added_fss, &mut visited_targets,
                mp_gen, added_pins, rel_pins,
            );
            dp_i += 1;
        }

        let mut q: VecDeque<(u32, Vec<u32>)> = VecDeque::new();
        let mut visited_groups: BTreeSet<u32> = BTreeSet::new();
        let mut handled_slaves: BTreeSet<(u64, usize)> = BTreeSet::new();
        visited_groups.insert(parent_sg);
        q.push_back((parent_sg, root_sgs));
        while let Some((cur_pg, cur_copy_sgs)) = q.pop_front() {
            let mut pure_slaves: Vec<(u64, usize)> = Vec::new();
            let mut child_groups: Vec<u32> = Vec::new();
            {
                let mut it = tbl.nss.iter();
                while let Some((&ns_k, ms)) = it.next() {
                    let mut idx: usize = 0;
                    while idx < ms.metas.len() {
                        let m = &ms.metas[idx];
                        if m.live && !visited_targets.contains(&(ns_k, idx)) && m.master_group == cur_pg {
                            if m.shared_group == 0 {
                                pure_slaves.push((ns_k, idx));
                            } else if !visited_groups.contains(&m.shared_group) && !vec_contains_u32(&child_groups, m.shared_group) {
                                child_groups.push(m.shared_group);
                            }
                        }
                        idx += 1;
                    }
                }
            }
            let mut zero_sgs: Vec<u32> = Vec::with_capacity(src_snap.len());
            let mut zi: usize = 0;
            while zi < src_snap.len() {
                zero_sgs.push(0);
                zi += 1;
            }
            let mut psi: usize = 0;
            while psi < pure_slaves.len() {
                let (t_ns, t_mnt) = pure_slaves[psi];
                psi += 1;
                if handled_slaves.contains(&(t_ns, t_mnt)) {
                    continue;
                }
                let ok = {
                    let tms = tbl.ns(t_ns);
                    t_mnt < tms.metas.len() && t_mnt < tms.aux.len()
                        && Self::mountpoint_visible_in(&tms.metas[t_mnt], dest_fs_id, anchor_ancestors)
                };
                handled_slaves.insert((t_ns, t_mnt));
                if ok {
                    Self::clone_attached_into_target_locked(
                        tbl, &src_snap, &src_id_to_k, &sub_ids, &zero_sgs, &cur_copy_sgs,
                        dest_mnt, mp_ino, on_parent.as_ref(), t_ns, t_mnt, &mut added_fss, &mut visited_targets,
                        mp_gen, added_pins, rel_pins,
                    );
                }
            }
            let mut cgi: usize = 0;
            while cgi < child_groups.len() {
                let child_sg = child_groups[cgi];
                cgi += 1;
                if !visited_groups.insert(child_sg) {
                    continue;
                }
                let mut child_copy_sgs: Vec<u32> = Vec::with_capacity(src_snap.len());
                let mut ci: usize = 0;
                while ci < src_snap.len() {
                    child_copy_sgs.push(PEER_GROUP_SEQ.fetch_add(1));
                    ci += 1;
                }
                let mut peers_in_grp: Vec<(u64, usize)> = Vec::new();
                {
                    let mut it = tbl.nss.iter();
                    while let Some((&ns_k, ms)) = it.next() {
                        let mut idx: usize = 0;
                        while idx < ms.metas.len() {
                            let m = &ms.metas[idx];
                            if m.live
                                && !visited_targets.contains(&(ns_k, idx))
                                && !handled_slaves.contains(&(ns_k, idx))
                                && m.shared_group == child_sg
                            {
                                peers_in_grp.push((ns_k, idx));
                            }
                            idx += 1;
                        }
                    }
                }
                let mut pi: usize = 0;
                while pi < peers_in_grp.len() {
                    let (p_ns, p_mnt) = peers_in_grp[pi];
                    pi += 1;
                    let ok = {
                        let pms = tbl.ns(p_ns);
                        p_mnt < pms.metas.len() && p_mnt < pms.aux.len()
                            && Self::mountpoint_visible_in(&pms.metas[p_mnt], dest_fs_id, anchor_ancestors)
                    };
                    handled_slaves.insert((p_ns, p_mnt));
                    if ok {
                        Self::clone_attached_into_target_locked(
                            tbl, &src_snap, &src_id_to_k, &sub_ids, &child_copy_sgs, &cur_copy_sgs,
                            dest_mnt, mp_ino, on_parent.as_ref(), p_ns, p_mnt, &mut added_fss, &mut visited_targets,
                            mp_gen, added_pins, rel_pins,
                        );
                    }
                }
                q.push_back((child_sg, child_copy_sgs));
            }
        }
        added_fss
    }

    fn clone_subtree_locked(
        m: &mut NsMounts,
        src: Loc,
        at: Option<Loc>,
        on_parent: Option<(Loc, String)>,
        ro: bool,
        live: bool,
        desc_cache: &BTreeMap<Ino, bool>,
        added_fss: &mut Vec<FsHandle>,
        at_pin: Option<(usize, FsHandle, Ino, u32)>,
        added_pins: &mut Vec<(FsHandle, Ino)>,
    ) -> Loc {
        if src.mnt >= m.metas.len() || src.mnt >= m.aux.len() {
            return src;
        }
        let sm = m.metas[src.mnt];
        let src_fs = m.aux[src.mnt].fs.clone();
        let src_root = sm.root;
        let src_source = m.aux[src.mnt].source.clone();
        let mut src_flags = m.aux[src.mnt].flags;
        let src_locked = m.aux[src.mnt].locked_flags;
        let src_ro = m.aux[src.mnt].ro;
        let src_sg = sm.shared_group;
        let src_mg = sm.master_group;
        let src_idmap = clone_opt_idmap(&m.aux[src.mnt].idmap);
        let src_fs_id = sm.fs_id;
        let snap_cnt = if m.metas.len() < m.aux.len() { m.metas.len() } else { m.aux.len() };
        let mut snap: Vec<(usize, bool, Option<Loc>, Option<Loc>)> = Vec::with_capacity(snap_cnt);
        let mut si: usize = 0;
        while si < snap_cnt
            invariant
                0 <= si <= snap_cnt,
                snap_cnt <= m.metas@.len(),
                snap_cnt <= m.aux@.len(),
            decreases snap_cnt - si,
        {
            let op_dir = match &m.aux[si].on_parent {
                Some((d, _)) => Some(*d),
                None => None,
            };
            snap.push((si, m.metas[si].live, m.metas[si].on, op_dir));
            si += 1;
        }
        if ro { src_flags = src_flags | MNT_RDONLY; }
        let mut direct_children: Vec<usize> = Vec::new();
        if src.ino != src_root {
            let mut j: usize = 0;
            while j < snap.len()
                invariant 0 <= j <= snap@.len(),
                decreases snap@.len() - j,
            {
                let (idx, is_live, on, op_dir) = snap[j];
                j += 1;
                if !is_live { continue; }
                let o = match on { Some(v) => v, None => continue };
                if o.mnt != src.mnt { continue; }
                if op_dir.is_none() && o.ino == src.ino { continue; }
                let anchor = match op_dir { Some(d) => d.ino, None => o.ino };
                let is_desc = match desc_cache.get(&anchor) {
                    Some(&b) => b,
                    None => false,
                };
                if is_desc {
                    direct_children.push(idx);
                }
            }
        }
        let orig_len = m.len();
        let new_root_id = orig_len;
        added_fss.push(src_fs.clone());
        let (root_on_key, root_on_pin) = if live {
            match at_pin {
                Some((afid, afs, aino, agen)) => {
                    added_pins.push((afs.clone(), aino));
                    (Some((afid, aino, agen)), Some((afs, aino)))
                }
                None => (None, None),
            }
        } else {
            (None, None)
        };
        m.push(
            MountNodeMeta {
                root: src.ino,
                on: at,
                live,
                shared_group: src_sg,
                master_group: src_mg,
                unbindable: false,
                fs_active: true,
                refs: 0,
                fs_id: src_fs_id,
            },
            MountAux {
                fs: src_fs,
                on_parent,
                on_key: root_on_key,
                on_pin: root_on_pin,
                source: src_source,
                ro: ro || src_ro,
                flags: src_flags,
                locked_flags: src_locked,
                unique_id: UNIQUE_MNT_ID_SEQ.fetch_add(1),
                idmap: src_idmap,
                cached_target: String::new(),
                cached_root_path: String::new(),
                cached_path_gen: 0,
            },
        );
        let mut map: BTreeMap<usize, usize> = BTreeMap::new();
        map.insert(src.mnt, new_root_id);
        let mut pass: usize = 0;
        while pass < orig_len
            invariant 0 <= pass <= orig_len,
            decreases orig_len - pass,
        {
            let prev = map.len();
            let mut old_id: usize = 0;
            while old_id < orig_len
                invariant 0 <= old_id <= orig_len,
                decreases orig_len - old_id,
            {
                if old_id >= m.metas.len() || old_id >= m.aux.len() {
                    old_id += 1;
                    continue;
                }
                if map.contains_key(&old_id) || !m.metas[old_id].live {
                    old_id += 1;
                    continue;
                }
                let old_on = match m.metas[old_id].on {
                    Some(v) => v,
                    None => { old_id += 1; continue; }
                };
                let new_parent = match map.get(&old_on.mnt) {
                    Some(&np) => np,
                    None => { old_id += 1; continue; }
                };
                if old_on.mnt == src.mnt && src.ino != src_root && !vec_contains_usize(&direct_children, old_id) {
                    old_id += 1;
                    continue;
                }
                if m.metas[old_id].unbindable {
                    old_id += 1;
                    continue;
                }
                let new_on = Loc { mnt: new_parent, ino: old_on.ino };
                let new_on_parent = match &m.aux[old_id].on_parent {
                    Some((d, n)) => {
                        let mapped_mnt = match map.get(&d.mnt) {
                            Some(&nm) => nm,
                            None => d.mnt,
                        };
                        Some((Loc { mnt: mapped_mnt, ino: d.ino }, n.clone()))
                    }
                    None => None,
                };
                let cfs = m.aux[old_id].fs.clone();
                added_fss.push(cfs.clone());
                let old_meta = m.metas[old_id];
                let new_meta = MountNodeMeta {
                    root: old_meta.root,
                    on: Some(new_on),
                    live,
                    shared_group: old_meta.shared_group,
                    master_group: old_meta.master_group,
                    unbindable: false,
                    fs_active: true,
                    refs: 0,
                    fs_id: old_meta.fs_id,
                };
                let (c_on_key, c_on_pin) = if live && new_parent < m.metas.len() && new_parent < m.aux.len() {
                    let pfid = m.metas[new_parent].fs_id;
                    let pfs = m.aux[new_parent].fs.clone();
                    let pgen = match m.aux[old_id].on_key {
                        Some((_, _, g)) => g,
                        None => 0,
                    };
                    added_pins.push((pfs.clone(), new_on.ino));
                    (Some((pfid, new_on.ino, pgen)), Some((pfs, new_on.ino)))
                } else {
                    (None, None)
                };
                let new_aux = MountAux {
                    fs: cfs,
                    on_parent: new_on_parent,
                    on_key: c_on_key,
                    on_pin: c_on_pin,
                    source: m.aux[old_id].source.clone(),
                    ro: m.aux[old_id].ro,
                    flags: m.aux[old_id].flags,
                    locked_flags: m.aux[old_id].locked_flags,
                    unique_id: UNIQUE_MNT_ID_SEQ.fetch_add(1),
                    idmap: clone_opt_idmap(&m.aux[old_id].idmap),
                    cached_target: String::new(),
                    cached_root_path: String::new(),
                    cached_path_gen: 0,
                };
                let new_id = m.len();
                m.push(new_meta, new_aux);
                map.insert(old_id, new_id);
                old_id += 1;
            }
            if map.len() == prev { break; }
            pass += 1;
        }
        Loc { mnt: new_root_id, ino: src.ino }
    }

    pub fn bind_recursive_at(&self, src: Loc, at: Loc, at_parent: Option<(Loc, String)>, ro: bool) -> Result<()> {
        let at_fs = match self.try_fs(at) {
            Some(f) => f,
            None => return Err(ENOENT),
        };
        let at_attr = at_fs.getattr(at.ino)?;
        if at_attr.nlink == 0 { return Err(ENOENT); }
        let at_mode = at_attr.mode;
        if !is_dir(at_mode) && is_dir(self.stat(src)?.mode) { return Err(ENOTDIR); }
        let on_parent = if is_dir(at_mode) { None } else { HAS_NONDIR_MOUNTS.store(true); at_parent };
        let at_fid = fs_id_of(&at_fs);
        let at_gen = FileSystem::inode_gen(&at_fs, at.ino);
        let anchor_ancestors = self.collect_anchor_ancestors(at, &at_fs, &on_parent);
        let mut desc_cache: BTreeMap<Ino, bool> = BTreeMap::new();
        let initial_missing = {
            let tbl = self.table.read();
            Self::find_missing_direct_child_anchors(tbl.ns(self.ns_id), src, &desc_cache)
        };
        if let Some((dfs, src_root, missing)) = initial_missing {
            let fs_root = dfs.root();
            let mut mi: usize = 0;
            while mi < missing.len()
                invariant 0 <= mi <= missing@.len(),
                decreases missing@.len() - mi,
            {
                let anc = missing[mi];
                let val = Self::is_descendant(&dfs, fs_root, src.ino, anc);
                desc_cache.insert(anc, val);
                mi += 1;
            }
            let _ = src_root;
        }
        let mut added_opt: Option<(Vec<FsHandle>, Vec<(FsHandle, Ino)>, Vec<(FsHandle, Ino)>)> = None;
        let mut attempt: usize = 0;
        while attempt < 8
            invariant 0 <= attempt <= 8,
            decreases 8 - attempt,
        {
            let missing_now: Option<(FsHandle, Ino, Vec<Ino>)>;
            let mut done_added: Option<(Vec<FsHandle>, Vec<(FsHandle, Ino)>, Vec<(FsHandle, Ino)>)> = None;
            {
                let mut tbl = self.table.write();
                {
                    let m = tbl.ns(self.ns_id);
                    if src.mnt >= m.len() || (!m.metas[src.mnt].live && !m.metas[src.mnt].fs_active) {
                        return Err(ENOENT);
                    }
                    if at.mnt >= m.len() || !m.metas[at.mnt].live {
                        return Err(ENOENT);
                    }
                    if m.metas[src.mnt].unbindable {
                        return Err(EINVAL);
                    }
                    missing_now = Self::find_missing_direct_child_anchors(m, src, &desc_cache);
                }
                if missing_now.is_none() {
                    let mut added = Vec::new();
                    let mut added_pins: Vec<(FsHandle, Ino)> = Vec::new();
                    let mut rel_pins: Vec<(FsHandle, Ino)> = Vec::new();
                    let cloned_root = Self::clone_subtree_locked(
                        tbl.ns_mut(self.ns_id), src, Some(at), clone_opt_loc_str(&on_parent), ro, true, &desc_cache, &mut added,
                        Some((at_fid, at_fs.clone(), at.ino, at_gen)), &mut added_pins,
                    );
                    let prop = Self::propagate_attached_subtree_locked(
                        &mut *tbl, self.ns_id, at.mnt, at.ino, clone_opt_loc_str(&on_parent), cloned_root.mnt, false, &anchor_ancestors,
                        at_gen, &mut added_pins, &mut rel_pins,
                    );
                    let mut j: usize = 0;
                    while j < prop.len()
                        invariant 0 <= j <= prop@.len(),
                        decreases prop@.len() - j,
                    {
                        added.push(prop[j].clone());
                        j += 1;
                    }
                    done_added = Some((added, added_pins, rel_pins));
                }
            }
            if let Some(a) = done_added {
                added_opt = Some(a);
                break;
            }
            if let Some((dfs, _src_root, missing)) = missing_now {
                let fs_root = dfs.root();
                let mut mi: usize = 0;
                while mi < missing.len()
                    invariant 0 <= mi <= missing@.len(),
                    decreases missing@.len() - mi,
                {
                    let anc = missing[mi];
                    let val = Self::is_descendant(&dfs, fs_root, src.ino, anc);
                    desc_cache.insert(anc, val);
                    mi += 1;
                }
            }
            attempt += 1;
        }
        let (added, added_pins, rel_pins) = match added_opt {
            Some(v) => v,
            None => return Err(EBUSY),
        };
        let mut i: usize = 0;
        while i < added.len()
            invariant 0 <= i <= added@.len(),
            decreases added@.len() - i,
        {
            added[i].on_mount_add();
            i += 1;
        }
        let mut pi: usize = 0;
        while pi < added_pins.len()
            invariant 0 <= pi <= added_pins@.len(),
            decreases added_pins@.len() - pi,
        {
            added_pins[pi].0.open_ref(added_pins[pi].1);
            pi += 1;
        }
        let mut rpi: usize = 0;
        while rpi < rel_pins.len()
            invariant 0 <= rpi <= rel_pins@.len(),
            decreases rel_pins@.len() - rpi,
        {
            rel_pins[rpi].0.release(rel_pins[rpi].1);
            rpi += 1;
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().clear();
        dc.unlock();
        Ok(())
    }

    /// Create an unattached mount entry (`fsmount` / `open_tree(OPEN_TREE_CLONE)`).
    pub fn mount_detached(&self, fs: FsHandle, root: Ino, source: &str, ro: bool) -> Loc {
        self.mount_detached_flags(fs, root, source, MNT_RELATIME | if ro { MNT_RDONLY } else { 0u32 })
    }

    pub fn mount_detached_flags(&self, fs: FsHandle, root: Ino, source: &str, flags: u32) -> Loc {
        self.mount_detached_flags_locked(fs, root, source, flags, 0)
    }

    pub fn mount_detached_flags_locked(&self, fs: FsHandle, root: Ino, source: &str, flags: u32, locked: u32) -> Loc {
        if (flags & MNT_SYNCHRONOUS) != 0 { SYNC_MOUNTS_ANY.store(true); }
        let fid = fs_id_of(&fs);
        let mnt = {
            let mut tbl = self.table.write();
            let m = tbl.ns_mut(self.ns_id);
            let mnt = m.len();
            let ro = flags & MNT_RDONLY != 0;
            m.push(
                MountNodeMeta {
                    root,
                    on: None,
                    live: false,
                    shared_group: 0,
                    master_group: 0,
                    unbindable: false,
                    fs_active: true,
                    refs: 0,
                    fs_id: fid,
                },
                MountAux {
                    fs: fs.clone(),
                    on_parent: None,
                    on_key: None,
                    on_pin: None,
                    source: String::from(source),
                    ro,
                    flags,
                    locked_flags: locked,
                    unique_id: UNIQUE_MNT_ID_SEQ.fetch_add(1),
                    idmap: None,
                    cached_target: String::new(),
                    cached_root_path: String::new(),
                    cached_path_gen: 0,
                },
            );
            mnt
        };
        fs.on_mount_add();
        Loc { mnt, ino: root }
    }

    pub fn clone_detached(&self, src: Loc) -> Loc {
        let (fs, source, flags, locked) = {
            let tbl = self.table.read();
            let m = tbl.ns(self.ns_id);
            if src.mnt < m.aux.len() {
                (m.aux[src.mnt].fs.clone(), m.aux[src.mnt].source.clone(), m.aux[src.mnt].flags, m.aux[src.mnt].locked_flags)
            } else {
                (tbl.dead_fs.clone(), String::new(), 0, 0)
            }
        };
        self.mount_detached_flags_locked(fs, src.ino, &source, flags, locked)
    }

    pub fn clone_detached_recursive(&self, src: Loc) -> Loc {
        let ro = self.is_ro(src);
        let mut desc_cache: BTreeMap<Ino, bool> = BTreeMap::new();
        let initial_missing = {
            let tbl = self.table.read();
            Self::find_missing_direct_child_anchors(tbl.ns(self.ns_id), src, &desc_cache)
        };
        if let Some((dfs, _src_root, missing)) = initial_missing {
            let fs_root = dfs.root();
            let mut mi: usize = 0;
            while mi < missing.len()
                invariant 0 <= mi <= missing@.len(),
                decreases missing@.len() - mi,
            {
                let anc = missing[mi];
                let val = Self::is_descendant(&dfs, fs_root, src.ino, anc);
                desc_cache.insert(anc, val);
                mi += 1;
            }
        }
        let mut added = Vec::new();
        let mut dummy_pins: Vec<(FsHandle, Ino)> = Vec::new();
        let mut loc_opt: Option<Loc> = None;
        let mut attempt: usize = 0;
        while attempt < 8
            invariant 0 <= attempt <= 8,
            decreases 8 - attempt,
        {
            let missing_now: Option<(FsHandle, Ino, Vec<Ino>)>;
            {
                let mut tbl = self.table.write();
                missing_now = Self::find_missing_direct_child_anchors(tbl.ns(self.ns_id), src, &desc_cache);
                if missing_now.is_none() || attempt == 7 {
                    loc_opt = Some(Self::clone_subtree_locked(
                        tbl.ns_mut(self.ns_id), src, None, None, ro, false, &desc_cache, &mut added,
                        None, &mut dummy_pins,
                    ));
                }
            }
            if loc_opt.is_some() {
                break;
            }
            if let Some((dfs, _src_root, missing)) = missing_now {
                let fs_root = dfs.root();
                let mut mi: usize = 0;
                while mi < missing.len()
                    invariant 0 <= mi <= missing@.len(),
                    decreases missing@.len() - mi,
                {
                    let anc = missing[mi];
                    let val = Self::is_descendant(&dfs, fs_root, src.ino, anc);
                    desc_cache.insert(anc, val);
                    mi += 1;
                }
            }
            attempt += 1;
        }
        let loc = match loc_opt {
            Some(l) => l,
            None => src,
        };
        let mut i: usize = 0;
        while i < added.len()
            invariant 0 <= i <= added@.len(),
            decreases added@.len() - i,
        {
            added[i].on_mount_add();
            i += 1;
        }
        loc
    }

    fn has_unbindable_in_subtree(m: &NsMounts, mnt_id: usize) -> bool {
        let sub = Self::subtree_ids(m, mnt_id);
        let mut i: usize = 0;
        while i < sub.len()
            invariant 0 <= i <= sub@.len(),
            decreases sub@.len() - i,
        {
            let sid = sub[i];
            if sid < m.metas.len() && m.metas[sid].unbindable {
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn attach_mount_at(&self, mnt_id: usize, at: Loc, at_parent: Option<(Loc, String)>) -> Result<()> {
        if at.mnt == mnt_id { return Err(EINVAL); }
        let mut under_cache: Option<(usize, Ino, Ino, bool)> = None;
        let (fs, root, under_chk) = {
            let tbl = self.table.read();
            let m = tbl.ns(self.ns_id);
            if mnt_id == 0 || mnt_id >= m.metas.len() || mnt_id >= m.aux.len() { return Err(EINVAL); }
            mount_check_no_mount_cycle(&m.metas, mnt_id, at.mnt)?;
            let under_chk = Self::check_mount_underneath_locked(m, at, Loc { mnt: mnt_id, ino: m.metas[mnt_id].root });
            if matches!(under_chk, MountUnderneath::Yes) {
                return Err(EINVAL);
            }
            if at.mnt < m.metas.len() && m.metas[at.mnt].shared_group != 0 && Self::has_unbindable_in_subtree(m, mnt_id) {
                return Err(EINVAL);
            }
            (m.aux[mnt_id].fs.clone(), m.metas[mnt_id].root, under_chk)
        };
        if let MountUnderneath::NeedDescendant(ufs, a, c) = under_chk {
            let val = Self::is_descendant(&ufs, ufs.root(), a, c);
            if val {
                return Err(EINVAL);
            }
            under_cache = Some((fs_id_of(&ufs), a, c, val));
        }
        let at_fs = match self.try_fs(at) {
            Some(f) => f,
            None => return Err(ENOENT),
        };
        let at_attr = at_fs.getattr(at.ino)?;
        if at_attr.nlink == 0 { return Err(ENOENT); }
        let at_mode = at_attr.mode;
        let src_mode = fs.getattr(root)?.mode;
        if !is_dir(at_mode) && is_dir(src_mode) { return Err(ENOTDIR); }
        let on_parent = if is_dir(at_mode) { None } else { HAS_NONDIR_MOUNTS.store(true); at_parent };
        let at_fid = fs_id_of(&at_fs);
        let at_gen = FileSystem::inode_gen(&at_fs, at.ino);
        let anchor_ancestors = self.collect_anchor_ancestors(at, &at_fs, &on_parent);
        let mut added_opt: Option<(Vec<FsHandle>, Vec<(FsHandle, Ino)>, Vec<(FsHandle, Ino)>)> = None;
        let mut attempt: usize = 0;
        while attempt < 8
            invariant 0 <= attempt <= 8,
            decreases 8 - attempt,
        {
            let step = {
                let mut tbl = self.table.write();
                let mut retry: Option<(FsHandle, Ino, Ino)> = None;
                {
                    let m = tbl.ns(self.ns_id);
                    if mnt_id >= m.metas.len() || mnt_id >= m.aux.len() || at.mnt >= m.metas.len() {
                        return Err(EINVAL);
                    }
                    mount_check_no_mount_cycle(&m.metas, mnt_id, at.mnt)?;
                    match Self::check_mount_underneath_locked(m, at, Loc { mnt: mnt_id, ino: m.metas[mnt_id].root }) {
                        MountUnderneath::Yes => return Err(EINVAL),
                        MountUnderneath::No => {}
                        MountUnderneath::NeedDescendant(ufs, a, c) => {
                            let fid = fs_id_of(&ufs);
                            match under_cache {
                                Some((cfid, ca, cc, cv)) if cfid == fid && ca == a && cc == c => {
                                    if cv { return Err(EINVAL); }
                                }
                                _ => { retry = Some((ufs, a, c)); }
                            }
                        }
                    }
                    if retry.is_none() && m.metas[at.mnt].shared_group != 0 && Self::has_unbindable_in_subtree(m, mnt_id) {
                        return Err(EINVAL);
                    }
                }
                if let Some((ufs, a, c)) = retry {
                    UnderCacheRetry::NeedDesc(ufs, a, c)
                } else {
                    let mut added_pins: Vec<(FsHandle, Ino)> = Vec::new();
                    let mut rel_pins: Vec<(FsHandle, Ino)> = Vec::new();
                    {
                        let m = tbl.ns_mut(self.ns_id);
                        mount_activate_attached_subtree_meta(&mut m.metas, mnt_id, at)?;
                        if mnt_id >= m.aux.len() {
                            return Err(EINVAL);
                        }
                        m.aux[mnt_id].on_parent = clone_opt_loc_str(&on_parent);
                        m.aux[mnt_id].on_key = Some((at_fid, at.ino, at_gen));
                        m.aux[mnt_id].on_pin = Some((at_fs.clone(), at.ino));
                        added_pins.push((at_fs.clone(), at.ino));
                        let sub = Self::subtree_ids(m, mnt_id);
                        let mut si: usize = 0;
                        while si < sub.len()
                            invariant 0 <= si <= sub@.len(),
                            decreases sub@.len() - si,
                        {
                            let sid = sub[si];
                            si += 1;
                            if sid == mnt_id || sid >= m.metas.len() || sid >= m.aux.len() {
                                continue;
                            }
                            if m.metas[sid].live {
                                if let Some(son) = m.metas[sid].on {
                                    if son.mnt < m.metas.len() && son.mnt < m.aux.len() {
                                        let pfid = m.metas[son.mnt].fs_id;
                                        let pfs = m.aux[son.mnt].fs.clone();
                                        let pgen = match m.aux[sid].on_key {
                                            Some((_, _, g)) => g,
                                            None => 0,
                                        };
                                        m.aux[sid].on_key = Some((pfid, son.ino, pgen));
                                        m.aux[sid].on_pin = Some((pfs.clone(), son.ino));
                                        added_pins.push((pfs, son.ino));
                                    }
                                }
                            }
                        }
                    }
                    let prop = Self::propagate_attached_subtree_locked(
                        &mut *tbl, self.ns_id, at.mnt, at.ino, clone_opt_loc_str(&on_parent), mnt_id, false, &anchor_ancestors,
                        at_gen, &mut added_pins, &mut rel_pins,
                    );
                    UnderCacheRetry::Done(prop, added_pins, rel_pins)
                }
            };
            match step {
                UnderCacheRetry::Done(prop, added_pins, rel_pins) => {
                    added_opt = Some((prop, added_pins, rel_pins));
                    break;
                }
                UnderCacheRetry::NeedDesc(ufs, a, c) => {
                    let val = Self::is_descendant(&ufs, ufs.root(), a, c);
                    if val {
                        return Err(EINVAL);
                    }
                    under_cache = Some((fs_id_of(&ufs), a, c, val));
                }
            }
            attempt += 1;
        }
        let (added, added_pins, rel_pins) = match added_opt {
            Some(v) => v,
            None => return Err(EBUSY),
        };
        let mut i: usize = 0;
        while i < added.len()
            invariant 0 <= i <= added@.len(),
            decreases added@.len() - i,
        {
            added[i].on_mount_add();
            i += 1;
        }
        let mut pi: usize = 0;
        while pi < added_pins.len()
            invariant 0 <= pi <= added_pins@.len(),
            decreases added_pins@.len() - pi,
        {
            added_pins[pi].0.open_ref(added_pins[pi].1);
            pi += 1;
        }
        let mut rpi: usize = 0;
        while rpi < rel_pins.len()
            invariant 0 <= rpi <= rel_pins@.len(),
            decreases rel_pins@.len() - rpi,
        {
            rel_pins[rpi].0.release(rel_pins[rpi].1);
            rpi += 1;
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().clear();
        dc.unlock();
        Ok(())
    }

    pub fn move_mount_at(&self, src: Loc, at: Loc, at_parent: Option<(Loc, String)>) -> Result<()> {
        if at.mnt == src.mnt {
            return Err(EINVAL);
        }
        let mut under_cache: Option<(usize, Ino, Ino, bool)> = None;
        let (src_fs, src_root, under_chk) = {
            let tbl = self.table.read();
            let m = tbl.ns(self.ns_id);
            if src.mnt == m.root_mnt {
                return Err(EINVAL);
            }
            if src.mnt >= m.metas.len() || src.mnt >= m.aux.len() || at.mnt >= m.metas.len() { return Err(EINVAL); }
            let sm = m.metas[src.mnt];
            let old_on = match sm.on { Some(v) => v, None => return Err(EINVAL) };
            if !sm.live || sm.root != src.ino {
                return Err(EINVAL);
            }
            if old_on.mnt >= m.metas.len() || m.metas[old_on.mnt].shared_group != 0 {
                return Err(EINVAL);
            }
            mount_check_no_mount_cycle(&m.metas, src.mnt, at.mnt)?;
            let under_chk = Self::check_mount_underneath_locked(m, at, src);
            if matches!(under_chk, MountUnderneath::Yes) {
                return Err(EINVAL);
            }
            if m.metas[at.mnt].shared_group != 0 && Self::has_unbindable_in_subtree(m, src.mnt) {
                return Err(EINVAL);
            }
            (m.aux[src.mnt].fs.clone(), sm.root, under_chk)
        };
        if let MountUnderneath::NeedDescendant(ufs, a, c) = under_chk {
            let val = Self::is_descendant(&ufs, ufs.root(), a, c);
            if val {
                return Err(EINVAL);
            }
            under_cache = Some((fs_id_of(&ufs), a, c, val));
        }
        let at_fs = match self.try_fs(at) {
            Some(f) => f,
            None => return Err(ENOENT),
        };
        let at_attr = at_fs.getattr(at.ino)?;
        if at_attr.nlink == 0 { return Err(ENOENT); }
        let at_mode = at_attr.mode;
        let src_mode = src_fs.getattr(src_root)?.mode;
        if is_dir(at_mode) != is_dir(src_mode) {
            return Err(EINVAL);
        }
        let on_parent = if is_dir(at_mode) { None } else { HAS_NONDIR_MOUNTS.store(true); at_parent };
        let at_fid = fs_id_of(&at_fs);
        let at_gen = FileSystem::inode_gen(&at_fs, at.ino);
        let anchor_ancestors = self.collect_anchor_ancestors(at, &at_fs, &on_parent);
        let mut added_opt: Option<(Vec<FsHandle>, Vec<(FsHandle, Ino)>, Vec<(FsHandle, Ino)>)> = None;
        let mut attempt: usize = 0;
        while attempt < 8
            invariant 0 <= attempt <= 8,
            decreases 8 - attempt,
        {
            let step = {
                let mut tbl = self.table.write();
                let mut retry: Option<(FsHandle, Ino, Ino)> = None;
                {
                    let m = tbl.ns(self.ns_id);
                    if src.mnt == m.root_mnt {
                        return Err(EINVAL);
                    }
                    if src.mnt >= m.metas.len() || src.mnt >= m.aux.len() || at.mnt >= m.metas.len() { return Err(EINVAL); }
                    let sm = m.metas[src.mnt];
                    let old_on = match sm.on { Some(v) => v, None => return Err(EINVAL) };
                    if !sm.live || sm.root != src.ino || old_on.mnt >= m.metas.len() || m.metas[old_on.mnt].shared_group != 0 {
                        return Err(EINVAL);
                    }
                    mount_check_no_mount_cycle(&m.metas, src.mnt, at.mnt)?;
                    match Self::check_mount_underneath_locked(m, at, src) {
                        MountUnderneath::Yes => return Err(EINVAL),
                        MountUnderneath::No => {}
                        MountUnderneath::NeedDescendant(ufs, a, c) => {
                            let fid = fs_id_of(&ufs);
                            match under_cache {
                                Some((cfid, ca, cc, cv)) if cfid == fid && ca == a && cc == c => {
                                    if cv { return Err(EINVAL); }
                                }
                                _ => { retry = Some((ufs, a, c)); }
                            }
                        }
                    }
                    if retry.is_none() && m.metas[at.mnt].shared_group != 0 && Self::has_unbindable_in_subtree(m, src.mnt) {
                        return Err(EINVAL);
                    }
                }
                if let Some((ufs, a, c)) = retry {
                    UnderCacheRetry::NeedDesc(ufs, a, c)
                } else {
                    let mut added_pins: Vec<(FsHandle, Ino)> = Vec::new();
                    let mut rel_pins: Vec<(FsHandle, Ino)> = Vec::new();
                    {
                        let m = tbl.ns_mut(self.ns_id);
                        mount_move_set_parent_meta(&mut m.metas, src.mnt, at)?;
                        if src.mnt >= m.aux.len() {
                            return Err(EINVAL);
                        }
                        m.aux[src.mnt].on_parent = clone_opt_loc_str(&on_parent);
                        m.aux[src.mnt].on_key = Some((at_fid, at.ino, at_gen));
                        if let Some(oldp) = vops::mem_replace(&mut m.aux[src.mnt].on_pin, Some((at_fs.clone(), at.ino))) {
                            rel_pins.push(oldp);
                        }
                        added_pins.push((at_fs.clone(), at.ino));
                    }
                    let prop = Self::propagate_attached_subtree_locked(
                        &mut *tbl, self.ns_id, at.mnt, at.ino, clone_opt_loc_str(&on_parent), src.mnt, true, &anchor_ancestors,
                        at_gen, &mut added_pins, &mut rel_pins,
                    );
                    UnderCacheRetry::Done(prop, added_pins, rel_pins)
                }
            };
            match step {
                UnderCacheRetry::Done(prop, added_pins, rel_pins) => {
                    added_opt = Some((prop, added_pins, rel_pins));
                    break;
                }
                UnderCacheRetry::NeedDesc(ufs, a, c) => {
                    let val = Self::is_descendant(&ufs, ufs.root(), a, c);
                    if val {
                        return Err(EINVAL);
                    }
                    under_cache = Some((fs_id_of(&ufs), a, c, val));
                }
            }
            attempt += 1;
        }
        let (added, added_pins, rel_pins) = match added_opt {
            Some(v) => v,
            None => return Err(EBUSY),
        };
        let mut i: usize = 0;
        while i < added.len()
            invariant 0 <= i <= added@.len(),
            decreases added@.len() - i,
        {
            added[i].on_mount_add();
            i += 1;
        }
        let mut pi: usize = 0;
        while pi < added_pins.len()
            invariant 0 <= pi <= added_pins@.len(),
            decreases added_pins@.len() - pi,
        {
            added_pins[pi].0.open_ref(added_pins[pi].1);
            pi += 1;
        }
        let mut rpi: usize = 0;
        while rpi < rel_pins.len()
            invariant 0 <= rpi <= rel_pins@.len(),
            decreases rel_pins@.len() - rpi,
        {
            rel_pins[rpi].0.release(rel_pins[rpi].1);
            rpi += 1;
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().clear();
        dc.unlock();
        let _ = RENAME_GEN.fetch_add(1);
        Ok(())
    }

    fn subtree_ids(m: &NsMounts, root_mnt: usize) -> Vec<usize> {
        mount_collect_subtree_ids(&m.metas, root_mnt)
    }

    pub fn mount_flags(&self, l: Loc) -> u32 {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        if l.mnt < m.aux.len() { m.aux[l.mnt].flags } else { 0 }
    }

    pub fn mount_dev(&self, l: Loc) -> u64 {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        if l.mnt < m.aux.len() {
            if crate::vops::str_eq(m.aux[l.mnt].fs.name(), "pidfs") {
                PIDFS_DEV
            } else {
                source_dev(&m.aux[l.mnt].source, l.mnt)
            }
        } else {
            0x800u64.saturating_add(l.mnt as u64)
        }
    }

    pub fn mount_root(&self, mnt: usize) -> Option<Ino> {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        if mnt < m.metas.len() { Some(m.metas[mnt].root) } else { None }
    }

    /// Is `l` on a read-only mount?
    pub fn is_ro(&self, l: Loc) -> bool {
        let tbl = self.table.read();
        let m = tbl.ns(self.ns_id);
        if l.mnt < m.aux.len() { m.aux[l.mnt].ro } else { false }
    }

    pub fn has_sync_mounts(&self) -> bool {
        SYNC_MOUNTS_ANY.load_relaxed()
    }

    pub fn remount_flags(&self, l: Loc, flags: u32) -> Result<()> {
        if (flags & MNT_SYNCHRONOUS) != 0 { SYNC_MOUNTS_ANY.store(true); }
        let flush_ro: Option<FsHandle> = {
            let mut tbl = self.table.write();
            let m = tbl.ns_mut(self.ns_id);
            if l.mnt >= m.metas.len() || l.mnt >= m.aux.len() { return Err(EINVAL); }
            if m.metas[l.mnt].root != l.ino { return Err(EINVAL); }
            let x = &mut m.aux[l.mnt];
            let locked = x.locked_flags & (MNT_RDONLY | MNT_NOSUID | MNT_NODEV | MNT_NOEXEC);
            if (locked & !flags) != 0 {
                return Err(EPERM);
            }
            let was_ro = x.ro;
            let now_ro = (flags & MNT_RDONLY) != 0;
            x.flags = flags;
            x.ro = now_ro;
            if now_ro && !was_ro { Some(x.fs.clone()) } else { None }
        };
        if let Some(fs) = flush_ro {
            let _ = fs.unmount();
        }
        Ok(())
    }

    pub fn modify_mount_flags(&self, l: Loc, attr_set: u64, attr_clr: u64, recursive: bool) -> Result<()> {
        let abits: [u64; 6] = [0x01, 0x02, 0x04, 0x08, 0x80, 0x0020_0000];
        let mbits: [u32; 6] = [MNT_RDONLY, MNT_NOSUID, MNT_NODEV, MNT_NOEXEC, MNT_NODIRATIME, MNT_NOSYMFOLLOW];
        let mut tbl = self.table.write();
        let m = tbl.ns_mut(self.ns_id);
        if l.mnt >= m.len() { return Err(EINVAL); }
        let targets = if recursive {
            Self::subtree_ids(m, l.mnt)
        } else {
            let mut v = Vec::new();
            v.push(l.mnt);
            v
        };
        let mut ci: usize = 0;
        while ci < targets.len()
            invariant 0 <= ci <= targets@.len(),
            decreases targets@.len() - ci,
        {
            let i = targets[ci];
            ci += 1;
            if i >= m.aux.len() { continue; }
            let x = &m.aux[i];
            let mut bi: usize = 0;
            while bi < 6
                invariant 0 <= bi <= 6,
                decreases 6 - bi,
            {
                let abit = abits[bi];
                let mbit = mbits[bi];
                if (x.locked_flags & mbit) != 0 && (attr_clr & abit) != 0 && (attr_set & abit) == 0 {
                    return Err(EPERM);
                }
                bi += 1;
            }
            if (x.locked_flags & MNT_LOCK_ATIME) != 0 && ((attr_clr & 0x70) != 0 || (attr_set & 0x70) != 0) {
                let old_atime = x.flags & (MNT_RELATIME | MNT_NOATIME);
                let mut new_atime = old_atime;
                if (attr_clr & 0x70) != 0 {
                    new_atime = MNT_RELATIME;
                }
                let atime_set = attr_set & 0x70;
                if atime_set == 0x10 {
                    new_atime = MNT_NOATIME;
                } else if atime_set == 0x20 {
                    new_atime = 0;
                } else if (attr_clr & 0x70) != 0 && atime_set == 0 {
                    new_atime = MNT_RELATIME;
                }
                if new_atime != old_atime {
                    return Err(EPERM);
                }
            }
        }
        let mut ti: usize = 0;
        while ti < targets.len()
            invariant 0 <= ti <= targets@.len(),
            decreases targets@.len() - ti,
        {
            let i = targets[ti];
            ti += 1;
            if i >= m.aux.len() { continue; }
            let x = &mut m.aux[i];
            let mut bi: usize = 0;
            while bi < 6
                invariant 0 <= bi <= 6,
                decreases 6 - bi,
            {
                let abit = abits[bi];
                let mbit = mbits[bi];
                if attr_clr & abit != 0 { x.flags = x.flags & !mbit; }
                if attr_set & abit != 0 { x.flags = x.flags | mbit; }
                bi += 1;
            }
            if attr_clr & 0x70 != 0 {
                x.flags = (x.flags & !(MNT_RELATIME | MNT_NOATIME)) | MNT_RELATIME;
            }
            let atime_set = attr_set & 0x70;
            if atime_set == 0x10 {
                x.flags = (x.flags & !MNT_RELATIME) | MNT_NOATIME;
            } else if atime_set == 0x20 {
                x.flags = x.flags & !(MNT_RELATIME | MNT_NOATIME);
            } else if attr_clr & 0x70 != 0 && atime_set == 0 {
                x.flags = x.flags | MNT_RELATIME;
            }
            x.ro = (x.flags & MNT_RDONLY) != 0;
        }
        Ok(())
    }

    pub fn set_propagation(&self, l: Loc, prop: u32, recursive: bool) -> Result<()> {
        if prop != MS_UNBINDABLE && prop != MS_PRIVATE && prop != MS_SLAVE && prop != MS_SHARED {
            return Err(EINVAL);
        }
        let mut tbl = self.table.write();
        if l.mnt >= tbl.ns(self.ns_id).len() { return Err(EINVAL); }
        let targets = if recursive {
            Self::subtree_ids(tbl.ns(self.ns_id), l.mnt)
        } else {
            let mut v = Vec::new();
            v.push(l.mnt);
            v
        };
        let mut ti: usize = 0;
        while ti < targets.len()
            invariant 0 <= ti <= targets@.len(),
            decreases targets@.len() - ti,
        {
            let i = targets[ti];
            ti += 1;
            let (live, old_sg, old_mg) = {
                let ns = tbl.ns(self.ns_id);
                if i >= ns.metas.len() { continue; }
                let x = ns.metas[i];
                (x.live, x.shared_group, x.master_group)
            };
            if !live { continue; }
            let fresh_sg = if prop == MS_SHARED && old_sg == 0 {
                let mut sg = PEER_GROUP_SEQ.fetch_add(1);
                let mut tries: usize = 0;
                while (sg == 0 || sg == old_mg) && tries < 4
                    invariant 0 <= tries <= 4,
                    decreases 4 - tries,
                {
                    sg = PEER_GROUP_SEQ.fetch_add(1);
                    tries += 1;
                }
                sg
            } else if old_mg == 1 {
                2
            } else {
                1
            };
            let has_peer = if prop != MS_SHARED && old_sg != 0 {
                let saved = {
                    let m = tbl.ns_mut(self.ns_id);
                    if i < m.metas.len() {
                        let s = m.metas[i].shared_group;
                        m.metas[i].shared_group = 0;
                        Some(s)
                    } else {
                        None
                    }
                };
                match saved {
                    Some(s) => {
                        let hp = Self::has_live_peer_locked(&tbl, old_sg);
                        let m = tbl.ns_mut(self.ns_id);
                        if i < m.metas.len() {
                            m.metas[i].shared_group = s;
                        }
                        hp
                    }
                    None => false,
                }
            } else {
                false
            };
            let rep_opt = {
                let m = tbl.ns_mut(self.ns_id);
                if i < m.metas.len() && fresh_sg != 0 && fresh_sg != m.metas[i].master_group {
                    prop_apply_set_propagation_ns(&mut m.metas, i, prop, fresh_sg, has_peer)
                } else {
                    None
                }
            };
            if let Some((rep_sg, rep_mg)) = rep_opt {
                let mut map = BTreeMap::new();
                map.insert(rep_sg, rep_mg);
                Self::reparent_slaves_map_locked(&mut *tbl, &map);
            }
        }
        Ok(())
    }

    pub fn attach_mount_beneath(&self, mnt_id: usize, to: Loc) -> Result<()> {
        if mnt_id == 0 || mnt_id == to.mnt || to.mnt == 0 { return Err(EINVAL); }
        let new_pin = {
            let mut tbl = self.table.write();
            let m = tbl.ns_mut(self.ns_id);
            if mnt_id >= m.metas.len() || mnt_id >= m.aux.len() || to.mnt >= m.metas.len() || to.mnt >= m.aux.len() {
                return Err(EINVAL);
            }
            let orig_op = m.aux[to.mnt].on_parent.take();
            if mount_attach_beneath_meta(&mut m.metas, mnt_id, to).is_err() {
                m.aux[to.mnt].on_parent = orig_op;
                return Err(EINVAL);
            }
            let m_root = m.metas[mnt_id].root;
            let m_fid = m.metas[mnt_id].fs_id;
            let m_fs = m.aux[mnt_id].fs.clone();
            m.aux[mnt_id].on_parent = orig_op;
            m.aux[mnt_id].on_key = m.aux[to.mnt].on_key.take();
            m.aux[mnt_id].on_pin = m.aux[to.mnt].on_pin.take();
            m.aux[to.mnt].on_key = Some((m_fid, m_root, 0));
            m.aux[to.mnt].on_pin = Some((m_fs.clone(), m_root));
            (m_fs, m_root)
        };
        new_pin.0.open_ref(new_pin.1);
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().clear();
        dc.unlock();
        Ok(())
    }

    fn check_mount_underneath_locked(m: &NsMounts, mut cur: Loc, anc: Loc) -> MountUnderneath {
        let mut step: usize = 0;
        while step < 512
            invariant 0 <= step <= 512,
            decreases 512 - step,
        {
            if cur == anc { return MountUnderneath::Yes; }
            if cur.mnt == anc.mnt {
                if anc.mnt >= m.metas.len() || anc.mnt >= m.aux.len() {
                    return MountUnderneath::No;
                }
                let sm = m.metas[anc.mnt];
                if anc.ino == sm.root {
                    return MountUnderneath::Yes;
                }
                return MountUnderneath::NeedDescendant(m.aux[anc.mnt].fs.clone(), anc.ino, cur.ino);
            }
            if cur.mnt >= m.metas.len() {
                return MountUnderneath::No;
            }
            match m.metas[cur.mnt].on {
                Some(mp) => cur = mp,
                None => return MountUnderneath::No,
            }
            step += 1;
        }
        MountUnderneath::No
    }

    pub fn pivot_root(&self, cur_root: Loc, new_root: Loc, put_old: Loc) -> Result<()> {
        let put_old_fs = match self.try_fs(put_old) {
            Some(f) => f,
            None => return Err(EINVAL),
        };
        let put_old_fid = fs_id_of(&put_old_fs);
        let put_old_gen = FileSystem::inode_gen(&put_old_fs, put_old.ino);
        let mut under_cache: Option<(usize, Ino, Ino, bool)> = None;
        let mut added_pin: Option<(FsHandle, Ino)> = None;
        let mut rel_pin: Option<(FsHandle, Ino)> = None;
        let mut done = false;
        let mut attempt: usize = 0;
        while attempt < 8
            invariant 0 <= attempt <= 8,
            decreases 8 - attempt,
        {
            let step = {
                let mut tbl = self.table.write();
                let mut retry: Option<(FsHandle, Ino, Ino)> = None;
                {
                    let m = tbl.ns(self.ns_id);
                    if new_root.mnt >= m.metas.len() || put_old.mnt >= m.metas.len() || cur_root.mnt >= m.metas.len() {
                        return Err(EINVAL);
                    }
                    if new_root.mnt >= m.aux.len() || cur_root.mnt >= m.aux.len() {
                        return Err(EINVAL);
                    }
                    if new_root.mnt == cur_root.mnt || put_old.mnt == cur_root.mnt {
                        return Err(EBUSY);
                    }
                    if m.metas[new_root.mnt].root != new_root.ino || !m.metas[new_root.mnt].live {
                        return Err(EBUSY);
                    }
                    match Self::check_mount_underneath_locked(m, put_old, new_root) {
                        MountUnderneath::No => return Err(EINVAL),
                        MountUnderneath::Yes => {}
                        MountUnderneath::NeedDescendant(ufs, a, c) => {
                            let fid = fs_id_of(&ufs);
                            match under_cache {
                                Some((cfid, ca, cc, cv)) if cfid == fid && ca == a && cc == c => {
                                    if !cv { return Err(EINVAL); }
                                }
                                _ => { retry = Some((ufs, a, c)); }
                            }
                        }
                    }
                }
                if let Some((ufs, a, c)) = retry {
                    PivotRetry::NeedDesc(ufs, a, c)
                } else {
                    let m = tbl.ns_mut(self.ns_id);
                    if new_root.mnt >= m.metas.len() || cur_root.mnt >= m.metas.len() || new_root.mnt >= m.aux.len() || cur_root.mnt >= m.aux.len() {
                        return Err(EINVAL);
                    }
                    let saved_new = m.metas[new_root.mnt];
                    let saved_cur = m.metas[cur_root.mnt];
                    mount_pivot_root_meta(&mut m.metas, cur_root, new_root, put_old)?;
                    if !mount_table_is_acyclic(&m.metas) {
                        if new_root.mnt < m.metas.len() && cur_root.mnt < m.metas.len() {
                            m.metas[new_root.mnt] = saved_new;
                            m.metas[cur_root.mnt] = saved_cur;
                        }
                        return Err(EINVAL);
                    }
                    let old_op = m.aux[cur_root.mnt].on_parent.take();
                    let old_key = m.aux[cur_root.mnt].on_key.take();
                    let old_pin = m.aux[cur_root.mnt].on_pin.take();
                    let new_root_old_pin = m.aux[new_root.mnt].on_pin.take();
                    m.aux[new_root.mnt].on_parent = old_op;
                    m.aux[new_root.mnt].on_key = old_key;
                    m.aux[new_root.mnt].on_pin = old_pin;
                    m.aux[cur_root.mnt].on_parent = None;
                    m.aux[cur_root.mnt].on_key = Some((put_old_fid, put_old.ino, put_old_gen));
                    m.aux[cur_root.mnt].on_pin = Some((put_old_fs.clone(), put_old.ino));
                    if cur_root.mnt == m.root_mnt {
                        m.root_mnt = new_root.mnt;
                    }
                    added_pin = Some((put_old_fs.clone(), put_old.ino));
                    rel_pin = new_root_old_pin;
                    PivotRetry::Done
                }
            };
            match step {
                PivotRetry::Done => {
                    done = true;
                    break;
                }
                PivotRetry::NeedDesc(ufs, a, c) => {
                    let val = Self::is_descendant(&ufs, ufs.root(), a, c);
                    if !val {
                        return Err(EINVAL);
                    }
                    under_cache = Some((fs_id_of(&ufs), a, c, val));
                }
            }
            attempt += 1;
        }
        if !done {
            return Err(EBUSY);
        }
        if let Some((pfs, pino)) = added_pin {
            pfs.open_ref(pino);
        }
        if let Some((pfs, pino)) = rel_pin {
            pfs.release(pino);
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().clear();
        dc.unlock();
        let _ = RENAME_GEN.fetch_add(1);
        Ok(())
    }

    /// `umount(2)` of the filesystem whose root `l` is.
    pub fn umount(&self, l: Loc) -> Result<()> {
        self.umount_opts(l, false)
    }

    pub fn umount_detach(&self, l: Loc) -> Result<()> {
        self.umount_opts(l, true)
    }

    fn umount_opts(&self, l: Loc, detach: bool) -> Result<()> {
        self.umount_ns_opts(self.ns_id, l, detach)
    }

    /// Unmount `l` in mount namespace `ns_id` (normally `self.ns_id`; another
    /// namespace only for `detach_foreign_mounts_on`).
    #[verifier::exec_allows_no_decreases_clause]
    fn umount_ns_opts(&self, ns_id: u64, l: Loc, detach: bool) -> Result<()> {
        let mut drop_fs: Vec<FsHandle> = Vec::new();
        let mut removed_fs: Vec<(FsHandle, usize)> = Vec::new();
        let mut add_pins: Vec<(FsHandle, Ino)> = Vec::new();
        let mut rel_pins: Vec<(FsHandle, Ino)> = Vec::new();
        let (direct_fs, direct_fid, dead_fs_ids) = {
            let mut tbl = self.table.write();
            let t = &mut *tbl;
            let dead_fs = t.dead_fs.clone();
            let (direct_fs, direct_fid) = {
                let m = t.ns(ns_id);
                mount_check_umount_preconditions(&m.metas, l, detach)?;
                if l.mnt >= m.aux.len() {
                    return Err(EINVAL);
                }
                (m.aux[l.mnt].fs.clone(), m.metas[l.mnt].fs_id)
            };
            let set: Vec<(u64, usize)> = if !detach {
                let mut s = Vec::new();
                s.push((ns_id, l.mnt));
                s
            } else {
                let mut all_sub: Vec<(u64, usize)> = Vec::new();
                all_sub.push((ns_id, l.mnt));
                let mut head: usize = 0;
                while head < all_sub.len() {
                    let (d_ns, d_mnt) = all_sub[head];
                    head += 1;
                    let ms = t.ns(d_ns);
                    let mut i: usize = 0;
                    while i < ms.metas.len() {
                        let y = &ms.metas[i];
                        let parent_match = match y.on { Some(o) => o.mnt == d_mnt, None => false };
                        if y.live && parent_match && !vec_contains_pair_u64_usize(&all_sub, d_ns, i) {
                            all_sub.push((d_ns, i));
                        }
                        i += 1;
                    }
                }
                all_sub
            };
            let mut will_unmount: BTreeSet<(u64, usize)> = BTreeSet::new();
            let mut is_cand: BTreeSet<(u64, usize)> = BTreeSet::new();
            let mut si: usize = 0;
            while si < set.len() {
                will_unmount.insert(set[si]);
                is_cand.insert(set[si]);
                si += 1;
            }
            let mut candidates: Vec<(u64, usize)> = Vec::new();
            let mut sj: usize = 0;
            while sj < set.len() {
                let (m_ns, m_mnt) = set[sj];
                sj += 1;
                let mp = {
                    let ms = t.ns(m_ns);
                    if m_mnt >= ms.metas.len() { continue; }
                    match ms.metas[m_mnt].on { Some(v) => v, None => continue }
                };
                let p_sg = {
                    let ms = t.ns(m_ns);
                    if mp.mnt >= ms.metas.len() { continue; }
                    ms.metas[mp.mnt].shared_group
                };
                if p_sg == 0 { continue; }
                let mut prop_parents: Vec<(u64, usize)> = Vec::new();
                let mut visited_groups: BTreeSet<u32> = BTreeSet::new();
                let mut q: VecDeque<u32> = VecDeque::new();
                visited_groups.insert(p_sg);
                q.push_back(p_sg);
                {
                    let mut it = t.nss.iter();
                    while let Some((&ns_k, ms)) = it.next() {
                        let mut idx: usize = 0;
                        while idx < ms.metas.len() {
                            let m = &ms.metas[idx];
                            if m.live && m.shared_group == p_sg && (ns_k != m_ns || idx != mp.mnt) {
                                prop_parents.push((ns_k, idx));
                            }
                            idx += 1;
                        }
                    }
                }
                while let Some(cur_sg) = q.pop_front() {
                    let mut it = t.nss.iter();
                    while let Some((&ns_k, ms)) = it.next() {
                        let mut idx: usize = 0;
                        while idx < ms.metas.len() {
                            let m = &ms.metas[idx];
                            if !m.live || m.master_group != cur_sg || (ns_k == m_ns && idx == mp.mnt) {
                                idx += 1;
                                continue;
                            }
                            if m.shared_group == 0 {
                                if !vec_contains_pair_u64_usize(&prop_parents, ns_k, idx) {
                                    prop_parents.push((ns_k, idx));
                                }
                            } else if visited_groups.insert(m.shared_group) {
                                let csg = m.shared_group;
                                q.push_back(csg);
                                let mut it2 = t.nss.iter();
                                while let Some((&p_ns, pms)) = it2.next() {
                                    let mut p_idx: usize = 0;
                                    while p_idx < pms.metas.len() {
                                        let pm = &pms.metas[p_idx];
                                        if pm.live
                                            && pm.shared_group == csg
                                            && (p_ns != m_ns || p_idx != mp.mnt)
                                            && !vec_contains_pair_u64_usize(&prop_parents, p_ns, p_idx)
                                        {
                                            prop_parents.push((p_ns, p_idx));
                                        }
                                        p_idx += 1;
                                    }
                                }
                            }
                            idx += 1;
                        }
                    }
                }
                let mut pi: usize = 0;
                while pi < prop_parents.len() {
                    let (q_ns, q_mnt) = prop_parents[pi];
                    pi += 1;
                    let ms = t.ns(q_ns);
                    let mut c_idx: usize = 0;
                    while c_idx < ms.metas.len() {
                        let c = &ms.metas[c_idx];
                        if c.live {
                            if let Some(ol) = c.on {
                                if ol.mnt == q_mnt && ol.ino == mp.ino {
                                    let child = (q_ns, c_idx);
                                    if is_cand.insert(child) && !will_unmount.contains(&child) {
                                        candidates.push(child);
                                    }
                                    break;
                                }
                            }
                        }
                        c_idx += 1;
                    }
                }
            }
            let mut sx: usize = 0;
            while sx < set.len() {
                is_cand.remove(&set[sx]);
                sx += 1;
            }
            let mut to_umount: Vec<(u64, usize)> = Vec::new();
            let mut is_marked: BTreeSet<(u64, usize)> = BTreeSet::new();
            let mut removed_cands: BTreeSet<(u64, usize)> = BTreeSet::new();
            let mut ci: usize = 0;
            while ci < candidates.len() {
                let m = candidates[ci];
                ci += 1;
                if !is_cand.contains(&m) {
                    removed_cands.insert(m);
                    continue;
                }
                let (found, remove_this, has_vis) = {
                    let ms = t.ns(m.0);
                    let m_root = if m.1 < ms.metas.len() { ms.metas[m.1].root } else { 0 };
                    let mut found = false;
                    let mut remove_this = false;
                    let mut has_vis = false;
                    let mut n_idx: usize = 0;
                    while n_idx < ms.metas.len() {
                        let n = &ms.metas[n_idx];
                        let on_match = match n.on { Some(o) => o.mnt == m.1, None => false };
                        if !n.live || !on_match {
                            n_idx += 1;
                            continue;
                        }
                        let child = (m.0, n_idx);
                        if will_unmount.contains(&child) {
                            n_idx += 1;
                            continue;
                        }
                        has_vis = true;
                        if !is_cand.contains(&child) {
                            found = true;
                            let root_match = match n.on { Some(o) => o.mnt == m.1 && o.ino == m_root, None => false };
                            if !root_match {
                                remove_this = true;
                                break;
                            }
                        }
                        n_idx += 1;
                    }
                    (found, remove_this, has_vis)
                };
                let mut umount_this = false;
                let mut final_remove = remove_this;
                if found {
                    let mut cur = m;
                    loop {
                        let p_mnt = {
                            let ms = t.ns(cur.0);
                            if cur.1 >= ms.metas.len() { break; }
                            match ms.metas[cur.1].on { Some(o) => o.mnt, None => break }
                        };
                        let p = (cur.0, p_mnt);
                        if !is_cand.contains(&p) || !is_marked.insert(cur) {
                            break;
                        }
                        let diff_ino = {
                            let ms = t.ns(p.0);
                            let p_root = if p.1 < ms.metas.len() { ms.metas[p.1].root } else { 0 };
                            if cur.1 >= ms.metas.len() {
                                true
                            } else {
                                match ms.metas[cur.1].on {
                                    Some(o) => o.mnt != p.1 || o.ino != p_root,
                                    None => true,
                                }
                            }
                        };
                        if diff_ino {
                            is_cand.remove(&p);
                        }
                        cur = p;
                    }
                } else if !has_vis {
                    final_remove = true;
                    umount_this = true;
                }
                if final_remove {
                    removed_cands.insert(m);
                    is_cand.remove(&m);
                    is_marked.remove(&m);
                    if umount_this && !will_unmount.contains(&m) {
                        will_unmount.insert(m);
                        to_umount.push(m);
                    }
                }
            }
            let mut cj: usize = 0;
            while cj < candidates.len() {
                let m = candidates[cj];
                cj += 1;
                if removed_cands.contains(&m) {
                    continue;
                }
                if !is_cand.contains(&m) {
                    removed_cands.insert(m);
                    is_marked.remove(&m);
                    continue;
                }
                let mut cutoff = m;
                let mut p = m;
                while is_cand.contains(&p) {
                    removed_cands.insert(p);
                    is_cand.remove(&p);
                    is_marked.remove(&p);
                    let on_p = {
                        let ms = t.ns(p.0);
                        if p.1 < ms.metas.len() { ms.metas[p.1].on } else { None }
                    };
                    if let Some(mp) = on_p {
                        let np = (p.0, mp.mnt);
                        cutoff = np;
                        p = np;
                    } else {
                        break;
                    }
                }
                let mut cur = m;
                while cur != cutoff {
                    if !will_unmount.contains(&cur) {
                        will_unmount.insert(cur);
                        to_umount.push(cur);
                    }
                    let on_c = {
                        let ms = t.ns(cur.0);
                        if cur.1 < ms.metas.len() { ms.metas[cur.1].on } else { None }
                    };
                    match on_c {
                        Some(mp) => cur = (cur.0, mp.mnt),
                        None => break,
                    }
                }
            }
            let mut dead = set;
            let mut tui: usize = 0;
            while tui < to_umount.len() {
                dead.push(to_umount[tui]);
                tui += 1;
            }
            if !detach {
                let mut dead_by_ns: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
                let mut di: usize = 0;
                while di < dead.len() {
                    let (dns, dmnt) = dead[di];
                    di += 1;
                    if !dead_by_ns.contains_key(&dns) {
                        dead_by_ns.insert(dns, Vec::new());
                    }
                    if let Some(v) = dead_by_ns.get_mut(&dns) {
                        v.push(dmnt);
                    }
                }
                let mut checked_ptrs: Vec<usize> = Vec::new();
                let mut dk: usize = 0;
                while dk < dead.len() {
                    let (dns, dmnt) = dead[dk];
                    dk += 1;
                    let ms = t.ns(dns);
                    if dmnt >= ms.metas.len() || dmnt >= ms.aux.len() { continue; }
                    let meta = ms.metas[dmnt];
                    let entry_fs = &ms.aux[dmnt].fs;
                    mount_check_busy_refs(meta.refs, false, false, 0, 0)?;
                    if !meta.fs_active { continue; }
                    let ptr = meta.fs_id;
                    if vec_contains_usize(&checked_ptrs, ptr) { continue; }
                    checked_ptrs.push(ptr);
                    let mut removed_same: usize = 0;
                    let mut it = dead_by_ns.iter();
                    while let Some((&ns2, dlist)) = it.next() {
                        removed_same = removed_same.saturating_add(mount_count_removed_same_fs(&t.ns(ns2).metas, dlist, ptr));
                    }
                    mount_check_busy_refs(
                        meta.refs,
                        meta.fs_active,
                        entry_fs.has_open_refs(),
                        entry_fs.mount_refs(),
                        removed_same,
                    )?;
                }
            }
            let mut di: usize = 0;
            while di < dead.len() {
                let (m_ns, m_mnt) = dead[di];
                di += 1;
                let (over_idxs, will_flags) = {
                    let ns = t.ns(m_ns);
                    let mr = if m_mnt < ns.metas.len() { ns.metas[m_mnt].root } else { 0 };
                    let mut wf: Vec<bool> = Vec::with_capacity(ns.len());
                    let mut wi: usize = 0;
                    while wi < ns.len() {
                        wf.push(will_unmount.contains(&(m_ns, wi)));
                        wi += 1;
                    }
                    let mut ov: Vec<usize> = Vec::new();
                    let mut oi: usize = 0;
                    while oi < ns.metas.len() {
                        let x = &ns.metas[oi];
                        let match_on = match x.on { Some(o) => o.mnt == m_mnt && o.ino == mr, None => false };
                        if x.live && !will_unmount.contains(&(m_ns, oi)) && match_on {
                            ov.push(oi);
                        }
                        oi += 1;
                    }
                    (ov, wf)
                };
                let mut ovi: usize = 0;
                while ovi < over_idxs.len() {
                    let over_idx = over_idxs[ovi];
                    ovi += 1;
                    let mp = {
                        let ns = t.ns(m_ns);
                        if will_flags.len() == ns.metas.len() {
                            mount_find_reparent_target(&ns.metas, m_mnt, &will_flags)
                        } else {
                            None
                        }
                    };
                    let mut op = {
                        let ns = t.ns(m_ns);
                        if over_idx < ns.aux.len() { clone_opt_loc_str(&ns.aux[over_idx].on_parent) } else { None }
                    };
                    let mut cur = (m_ns, m_mnt);
                    while will_unmount.contains(&cur) {
                        let (cm_on, next_op) = {
                            let ns = t.ns(cur.0);
                            if cur.1 >= ns.metas.len() || cur.1 >= ns.aux.len() { break; }
                            (ns.metas[cur.1].on, clone_opt_loc_str(&ns.aux[cur.1].on_parent))
                        };
                        op = next_op;
                        match cm_on {
                            Some(loc) => cur = (cur.0, loc.mnt),
                            None => break,
                        }
                    }
                    {
                        let ms_mut = t.ns_mut(m_ns);
                        if over_idx < ms_mut.metas.len() {
                            ms_mut.metas[over_idx].on = mp;
                        }
                        if over_idx < ms_mut.aux.len() {
                            let cur_under_umount = match &ms_mut.aux[over_idx].on_parent {
                                Some((d, _)) => will_unmount.contains(&(m_ns, d.mnt)),
                                None => false,
                            };
                            if cur_under_umount || (ms_mut.aux[over_idx].on_parent.is_none() && op.is_some()) {
                                ms_mut.aux[over_idx].on_parent = op;
                            }
                            if let Some(new_mp) = mp {
                                if new_mp.mnt < ms_mut.metas.len() && new_mp.mnt < ms_mut.aux.len() {
                                    let pfid = ms_mut.metas[new_mp.mnt].fs_id;
                                    let pfs = ms_mut.aux[new_mp.mnt].fs.clone();
                                    ms_mut.aux[over_idx].on_key = Some((pfid, new_mp.ino, 0));
                                    if let Some(oldp) = vops::mem_replace(&mut ms_mut.aux[over_idx].on_pin, Some((pfs.clone(), new_mp.ino))) {
                                        rel_pins.push(oldp);
                                    }
                                    add_pins.push((pfs, new_mp.ino));
                                }
                            } else {
                                ms_mut.aux[over_idx].on_key = None;
                                if let Some(oldp) = ms_mut.aux[over_idx].on_pin.take() {
                                    rel_pins.push(oldp);
                                }
                            }
                        }
                    }
                    t.bump_ns_gen(m_ns);
                }
            }
            let mut dead_sg_map: BTreeMap<u32, u32> = BTreeMap::new();
            let mut affected_nss: Vec<u64> = Vec::new();
            let mut dead_fs_ptrs: Vec<usize> = Vec::new();
            let mut dbi: usize = 0;
            while dbi < dead.len() {
                let (d_ns, d_mnt) = dead[dbi];
                dbi += 1;
                if !vec_contains_u64(&affected_nss, d_ns) {
                    affected_nss.push(d_ns);
                }
                {
                    let ns = t.ns_mut(d_ns);
                    if d_mnt < ns.metas.len() {
                        let (old_sg, old_mg, became_inactive, ptr) = mount_mark_unmounted_meta(&mut ns.metas, d_mnt);
                        if old_sg != 0 && !dead_sg_map.contains_key(&old_sg) {
                            dead_sg_map.insert(old_sg, old_mg);
                        }
                        if d_mnt < ns.aux.len() {
                            ns.aux[d_mnt].on_parent = None;
                            ns.aux[d_mnt].on_key = None;
                            if let Some(op) = ns.aux[d_mnt].on_pin.take() {
                                rel_pins.push(op);
                            }
                            if ns.metas[d_mnt].refs == 0 {
                                ns.aux[d_mnt].idmap = None;
                                ns.aux[d_mnt].source.clear();
                                if ptr != 0 && !vec_contains_usize(&dead_fs_ptrs, ptr) {
                                    dead_fs_ptrs.push(ptr);
                                }
                                let old_fs = vops::mem_replace(&mut ns.aux[d_mnt].fs, dead_fs.clone());
                                if became_inactive {
                                    removed_fs.push((old_fs, ptr));
                                } else {
                                    drop_fs.push(old_fs);
                                }
                            }
                        }
                    }
                }
                t.bump_ns_gen(d_ns);
            }
            Self::reparent_slaves_map_locked(t, &dead_sg_map);
            let mut ai: usize = 0;
            while ai < affected_nss.len() {
                t.ns_mut(affected_nss[ai]).pop_dead_tail();
                ai += 1;
            }
            (direct_fs, direct_fid, dead_fs_ptrs)
        };
        { let _ = drop_fs; }
        {
            let mut dc = self.dcache.lock_inv();
            let mut pi: usize = 0;
            while pi < dead_fs_ids.len()
                invariant
                    0 <= pi <= dead_fs_ids@.len(),
                    dc@.wf(),
                decreases dead_fs_ids@.len() - pi,
            {
                dc.borrow_mut().invalidate_fs(dead_fs_ids[pi]);
                pi += 1;
            }
            dc.borrow_mut().clear();
            dc.unlock();
        }
        let mut unique_fs: Vec<FsHandle> = Vec::new();
        let mut seen_fids: Vec<usize> = Vec::new();
        unique_fs.push(direct_fs);
        if direct_fid != 0 {
            seen_fids.push(direct_fid);
        }
        let mut ri: usize = 0;
        while ri < removed_fs.len() {
            let (rfs, rfid) = (removed_fs[ri].0.clone(), removed_fs[ri].1);
            ri += 1;
            rfs.on_mount_remove();
            if rfid == 0 || !vec_contains_usize(&seen_fids, rfid) {
                if rfid != 0 {
                    seen_fids.push(rfid);
                }
                unique_fs.push(rfs);
            }
        }
        let mut api: usize = 0;
        while api < add_pins.len() {
            add_pins[api].0.open_ref(add_pins[api].1);
            api += 1;
        }
        let mut rpi: usize = 0;
        while rpi < rel_pins.len() {
            rel_pins[rpi].0.release(rel_pins[rpi].1);
            rpi += 1;
        }
        let mut ui: usize = 0;
        while ui < unique_fs.len() {
            let fs = &unique_fs[ui];
            ui += 1;
            if fs.mount_refs() == 0 && !(detach && fs.has_open_refs()) {
                fs.unmount()?;
            } else {
                fs.sync()?;
            }
        }
        Ok(())
    }

    pub fn sync_all(&self) -> Result<()> {
        let fss: Vec<FsHandle> = {
            let tbl = self.table.read();
            let ns = tbl.ns(self.ns_id);
            let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
            let mut v = Vec::new();
            let mut i: usize = 0;
            while i < cnt
                invariant 0 <= i <= cnt, cnt <= ns.metas@.len(), cnt <= ns.aux@.len(),
                decreases cnt - i,
            {
                if ns.metas[i].live {
                    v.push(ns.aux[i].fs.clone());
                }
                i += 1;
            }
            v
        };
        let mut i: usize = 0;
        while i < fss.len()
            invariant 0 <= i <= fss@.len(),
            decreases fss@.len() - i,
        {
            fss[i].sync()?;
            i += 1;
        }
        Ok(())
    }

    pub fn unmount_all(&self) -> Result<()> {
        let fss: Vec<FsHandle> = {
            let tbl = self.table.read();
            let ns = tbl.ns(self.ns_id);
            let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
            let mut v = Vec::new();
            let mut i: usize = 0;
            while i < cnt
                invariant 0 <= i <= cnt, cnt <= ns.metas@.len(), cnt <= ns.aux@.len(),
                decreases cnt - i,
            {
                if ns.metas[i].live {
                    v.push(ns.aux[i].fs.clone());
                }
                i += 1;
            }
            v
        };
        let mut i: usize = 0;
        while i < fss.len()
            invariant 0 <= i <= fss@.len(),
            decreases fss@.len() - i,
        {
            fss[i].unmount()?;
            i += 1;
        }
        Ok(())
    }

    /// The path of `l`, walking `".."` to the root: `getcwd(2)`, `/proc/mounts`.
    pub fn path_of(&self, l: Loc) -> Result<String> {
        match self.path_of_walk(l, false) {
            Ok((s, _)) => Ok(s),
            Err(e) => Err(e),
        }
    }

    /// The path of `l`, and whether the walk met the process root. With
    /// `allow_outside` a location outside that root yields its global path and
    /// `false` instead of ENOENT.
    pub fn path_of_walk(&self, mut l: Loc, allow_outside: bool) -> (res: Result<(String, bool)>)
        ensures
            (res.is_ok() && !allow_outside) ==> res.unwrap().1,
    {
        let mut parts: Vec<String> = Vec::new();
        let proot = match perm() {
            Some(p) => p.root(),
            None => None,
        };
        let mut hit_proot = false;
        let mut step: usize = 0;
        while step < 4096
            invariant 0 <= step <= 4096,
            decreases 4096 - step,
        {
            if Some(l) == proot { hit_proot = true; break; }
            let (root, on, on_parent) = {
                let tbl = self.table.read();
                let ns = tbl.ns(self.ns_id);
                if l.mnt >= ns.metas.len() || l.mnt >= ns.aux.len() {
                    return Err(ENOENT);
                }
                let meta = ns.metas[l.mnt];
                (meta.root, meta.on, clone_opt_loc_str(&ns.aux[l.mnt].on_parent))
            };
            if l.ino == root {
                if let Some((dir, name)) = on_parent {
                    parts.push(name);
                    l = dir;
                    step += 1;
                    continue;
                }
                match on {
                    Some(mp) => {
                        l = mp;
                        step += 1;
                        continue;
                    }
                    None => break,
                }
            }
            let fs = match self.try_fs(l) {
                Some(f) => f,
                None => return Err(ENOENT),
            };
            let parent = fs.lookup(l.ino, "..")?;
            let name = match fs.find_child_name(parent, l.ino)? {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            parts.push(name);
            l = Loc { mnt: l.mnt, ino: parent };
            step += 1;
        }
        if proot.is_some() && !hit_proot {
            if !allow_outside {
                return Err(ENOENT);
            }
            return Ok((format_parts_reverse(&parts), false));
        }
        Ok((format_parts_reverse(&parts), true))
    }

    fn fs_root_path(fs: &FsHandle, ino: Ino) -> String {
        let fs_root = fs.root();
        let mut cur = ino;
        let mut parts: Vec<String> = Vec::new();
        let mut step: usize = 0;
        while step < 512
            invariant 0 <= step <= 512,
            decreases 512 - step,
        {
            if cur == fs_root { break; }
            let parent = match fs.lookup(cur, "..") {
                Ok(p) => p,
                Err(_) => break,
            };
            if parent == cur { break; }
            let name = match fs.find_child_name(parent, cur) {
                Ok(Some(n)) => n,
                _ => break,
            };
            parts.push(name);
            cur = parent;
            step += 1;
        }
        format_parts_reverse(&parts)
    }

    pub fn mount_unique_id(&self, mnt: usize) -> u64 {
        let tbl = self.table.read();
        let ns = tbl.ns(self.ns_id);
        if mnt < ns.aux.len() { ns.aux[mnt].unique_id } else { 0 }
    }

    pub fn find_mount_by_unique_id(&self, uid: u64) -> Option<usize> {
        let tbl = self.table.read();
        let ns = tbl.ns(self.ns_id);
        let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
        let mut i: usize = 0;
        while i < cnt
            invariant 0 <= i <= cnt, cnt <= ns.metas@.len(), cnt <= ns.aux@.len(),
            decreases cnt - i,
        {
            if ns.metas[i].live && ns.aux[i].unique_id == uid {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn is_mount_reachable(&self, mnt_idx: usize, caller_root: Loc) -> bool {
        let chk = {
            let tbl = self.table.read();
            let m = tbl.ns(self.ns_id);
            if mnt_idx >= m.metas.len() || !m.metas[mnt_idx].live { return false; }
            Self::check_mount_underneath_locked(m, Loc { mnt: mnt_idx, ino: m.metas[mnt_idx].root }, caller_root)
        };
        match chk {
            MountUnderneath::Yes => true,
            MountUnderneath::No => false,
            MountUnderneath::NeedDescendant(fs, anc_ino, cur_ino) => {
                Self::is_descendant(&fs, fs.root(), anc_ino, cur_ino)
            }
        }
    }

    pub fn stat_mount(&self, mnt_idx: usize) -> Option<MountStat> {
        let (fs, root, on, on_parent, source, fstype, flags, sg, mg, unbindable, unique_id, parent_unique_id, id_old, parent_id_old, propagate_from) = {
            let tbl = self.table.read();
            let m = tbl.ns(self.ns_id);
            if mnt_idx >= m.metas.len() || mnt_idx >= m.aux.len() {
                return None;
            }
            let meta = m.metas[mnt_idx];
            if !meta.live { return None; }
            let aux = &m.aux[mnt_idx];
            let parent_idx = match meta.on { Some(o) => o.mnt, None => mnt_idx };
            let parent_uid = if parent_idx < m.aux.len() { m.aux[parent_idx].unique_id } else { aux.unique_id };
            let prop_from = if meta.master_group != 0 && Self::has_live_peer_locked(&tbl, meta.master_group) {
                meta.master_group
            } else {
                0
            };
            (
                aux.fs.clone(), meta.root, meta.on, clone_opt_loc_str(&aux.on_parent), aux.source.clone(),
                aux.fs.name(), aux.flags, meta.shared_group, meta.master_group, meta.unbindable,
                aux.unique_id, parent_uid, (mnt_idx.saturating_add(1)) as u32, (parent_idx.saturating_add(1)) as u32, prop_from,
            )
        };
        let sb_magic = fs.statfs().fs_type;
        let root_path = Self::fs_root_path(&fs, root);
        let mp_from_parent = match on_parent {
            Some((dir, name)) => match self.path_of(dir) {
                Ok(dp) => Some(format_join_path(&dp, &name)),
                Err(_) => None,
            },
            None => None,
        };
        let mountpoint = match mp_from_parent {
            Some(p) => p,
            None => match on {
                Some(l) => match self.path_of(l) {
                    Ok(p) => p,
                    Err(_) => String::from("?"),
                },
                None => String::from("/"),
            },
        };
        let dev = if crate::vops::str_eq(fstype, "pidfs") { PIDFS_DEV } else { source_dev(&source, mnt_idx) };
        Some(MountStat {
            unique_id,
            parent_unique_id,
            id_old,
            parent_id_old,
            dev,
            sb_magic,
            flags,
            shared_group: sg,
            master_group: mg,
            unbindable,
            propagate_from,
            root_path,
            mountpoint,
            fstype,
            source,
        })
    }

    pub fn list_child_mounts(&self, parent_idx: usize, last_mnt_id: u64, reverse: bool) -> Vec<u64> {
        let mut ids: Vec<u64> = {
            let tbl = self.table.read();
            let ns = tbl.ns(self.ns_id);
            let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
            let mut v = Vec::new();
            let mut i: usize = 0;
            while i < cnt
                invariant 0 <= i <= cnt, cnt <= ns.metas@.len(), cnt <= ns.aux@.len(),
                decreases cnt - i,
            {
                if ns.metas[i].live {
                    if let Some(o) = ns.metas[i].on {
                        if o.mnt == parent_idx {
                            v.push(ns.aux[i].unique_id);
                        }
                    }
                }
                i += 1;
            }
            v
        };
        vops::sort_u64(&mut ids, reverse);
        if last_mnt_id == 0 {
            return ids;
        }
        let mut filtered = Vec::with_capacity(ids.len());
        let mut i: usize = 0;
        while i < ids.len()
            invariant 0 <= i <= ids@.len(),
            decreases ids@.len() - i,
        {
            let id = ids[i];
            if (reverse && id < last_mnt_id) || (!reverse && id > last_mnt_id) {
                filtered.push(id);
            }
            i += 1;
        }
        filtered
    }

    /// Non-blocking shrink across all live mounted filesystems in this VFS namespace.
    pub fn shrink_caches(&self, target_pages: usize) -> usize {
        if target_pages == 0 {
            return 0;
        }
        let handles: Vec<FsHandle> = {
            let Some(tbl) = self.table.try_read() else { return 0; };
            let ns = tbl.ns(self.ns_id);
            let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
            let mut v = Vec::new();
            let mut i: usize = 0;
            while i < cnt
                invariant
                    0 <= i <= cnt,
                    cnt <= ns.metas@.len(),
                    cnt <= ns.aux@.len(),
                decreases cnt - i,
            {
                if ns.metas[i].live {
                    v.push(ns.aux[i].fs.clone());
                }
                i += 1;
            }
            v
        };
        let mut freed: usize = 0;
        let mut i: usize = 0;
        while i < handles.len() && freed < target_pages
            invariant
                0 <= i <= handles@.len(),
            decreases handles@.len() - i,
        {
            freed = freed.saturating_add(handles[i].shrink_cache(target_pages - freed));
            i += 1;
        }
        freed
    }

    pub fn mounts_cache_key(&self) -> (u64, u64, u64, u64) {
        (self.ns_id, self.gen.load_relaxed(), TOP_MOUNT_GEN.load_relaxed(), RENAME_GEN.load_relaxed())
    }

    pub fn mounts(&self) -> Vec<MountInfo> {
        let cur_rgen = RENAME_GEN.load_relaxed();
        // Under a chroot a target is relative to the task's root, so neither
        // read from nor written to the namespace-relative cache.
        let proot = match perm() { Some(p) => p.root(), None => None };
        let chrooted = match proot { Some(r) => r != self.root(), None => false };
        let snapshot: Vec<(usize, usize, String, Option<Loc>, Option<(Loc, String)>, FsHandle, Ino, &'static str, bool, u32, u32, u32, bool, bool, String, String)> = {
            let tbl = self.table.read();
            let ns = tbl.ns(self.ns_id);
            let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
            let mut v = Vec::new();
            let mut i: usize = 0;
            while i < cnt
                invariant 0 <= i <= cnt, cnt <= ns.metas@.len(), cnt <= ns.aux@.len(),
                decreases cnt - i,
            {
                let meta = ns.metas[i];
                if meta.live {
                    let aux = &ns.aux[i];
                    let parent_id = match meta.on { Some(o) => o.mnt.saturating_add(1), None => 0 };
                    let cached_ok = !chrooted && cur_rgen != 0
                        && aux.cached_path_gen == cur_rgen
                        && !aux.cached_target.is_empty()
                        && !aux.cached_root_path.is_empty();
                    let (ct, cr) = if cached_ok {
                        (aux.cached_target.clone(), aux.cached_root_path.clone())
                    } else {
                        (String::new(), String::new())
                    };
                    v.push((
                        i, parent_id, aux.source.clone(), meta.on, clone_opt_loc_str(&aux.on_parent),
                        aux.fs.clone(), meta.root, aux.fs.name(), aux.ro, aux.flags,
                        meta.shared_group, meta.master_group, meta.unbindable,
                        cached_ok, ct, cr,
                    ));
                }
                i += 1;
            }
            v
        };
        let mut out = Vec::with_capacity(snapshot.len());
        let mut updates: Vec<(usize, String, String)> = Vec::new();
        let mut i: usize = 0;
        while i < snapshot.len()
            invariant 0 <= i <= snapshot@.len(),
            decreases snapshot@.len() - i,
        {
            let (id, parent_id, ref source, on, ref on_parent, ref fs, root, fstype, ro, flags, shared_group, master_group, unbindable, cached_ok, ref ct, ref cr) = snapshot[i];
            if chrooted {
                // seq_path_root(): the mount's own root walked up to the task's
                // root; a mount the walk does not reach is not listed.
                match self.path_of_walk(Loc { mnt: id, ino: root }, true) {
                    Ok(pair) => {
                        if pair.1 {
                            out.push(MountInfo {
                                id,
                                parent_id,
                                source: source.clone(),
                                target: pair.0,
                                root_path: Self::fs_root_path(fs, root),
                                fstype,
                                ro,
                                flags,
                                shared_group,
                                master_group,
                                unbindable,
                            });
                        }
                    }
                    Err(_) => {}
                }
                i += 1;
                continue;
            }
            let (target, root_path) = if cached_ok {
                (ct.clone(), cr.clone())
            } else {
                let rp = Self::fs_root_path(fs, root);
                let target_p = match on_parent {
                    Some((dir, name)) => match self.path_of(*dir) {
                        Ok(dp) => Some(format_join_path(&dp, name)),
                        Err(_) => None,
                    },
                    None => None,
                };
                let t = match target_p {
                    Some(t) => t,
                    None => match on {
                        Some(l) => match self.path_of(l) {
                            Ok(p) => p,
                            Err(_) => String::from("?"),
                        },
                        None => String::from("/"),
                    },
                };
                updates.push((id, t.clone(), rp.clone()));
                (t, rp)
            };
            out.push(MountInfo {
                id,
                parent_id,
                source: source.clone(),
                target,
                root_path,
                fstype,
                ro,
                flags,
                shared_group,
                master_group,
                unbindable,
            });
            i += 1;
        }
        if !updates.is_empty() && cur_rgen != 0 && RENAME_GEN.load_relaxed() == cur_rgen {
            let mut tbl = self.table.write();
            if let Some(ns) = tbl.ns_mut_cache_only(self.ns_id) {
                let mut ui: usize = 0;
                while ui < updates.len()
                    invariant 0 <= ui <= updates@.len(),
                    decreases updates@.len() - ui,
                {
                    let (id, ref t, ref rp) = updates[ui];
                    if id < ns.metas.len() && id < ns.aux.len() && ns.metas[id].live {
                        ns.aux[id].cached_target = t.clone();
                        ns.aux[id].cached_root_path = rp.clone();
                        ns.aux[id].cached_path_gen = cur_rgen;
                    }
                    ui += 1;
                }
            }
        }
        out
    }

    // ---- namespace operations by path ------------------------------------------------

    fn may_create(&self, d: Loc) -> Result<Attr> {
        if self.is_ro(d) { return Err(EROFS); }
        let a = self.stat(d)?;
        self.may_create_with_attr(d, a)
    }

    fn may_create_with_attr(&self, d: Loc, a: Attr) -> Result<Attr> {
        if self.is_ro(d) { return Err(EROFS); }
        if a.nlink == 0 { return Err(ENOENT); }
        if self.fs(d).default_permissions() {
            may(&a, MAY_WRITE | MAY_EXEC)?;
        }
        if HAS_ANY_IDMAP.load_relaxed() {
            if let Some(p) = perm() {
                let (uid, gid) = p.fsids();
                let idmap = {
                    let tbl = self.table.read();
                    let m = tbl.ns(self.ns_id);
                    if d.mnt < m.aux.len() { clone_opt_idmap(&m.aux[d.mnt].idmap) } else { None }
                };
                if let Some(ref map) = idmap {
                    map.map_ugid_from_user(uid, gid)?;
                }
            }
        }
        Ok(a)
    }

    fn own_new(&self, d_attr: &Attr, l: Loc, dir: bool) -> Result<()> {
        if !self.fs(l).default_permissions() {
            return Ok(());
        }
        let p = match perm() { Some(v) => v, None => return Ok(()) };
        let (uid, caller_gid) = p.fsids();
        let child_mode = if dir && has_sgid(d_attr.mode) { self.stat(l)?.mode } else { 0 };
        let (gid, mode) = inherit_sgid_on_create(d_attr.mode, d_attr.gid, caller_gid, child_mode, dir);
        let idmap = if HAS_ANY_IDMAP.load_relaxed() {
            let tbl = self.table.read();
            let m = tbl.ns(self.ns_id);
            if l.mnt < m.aux.len() { clone_opt_idmap(&m.aux[l.mnt].idmap) } else { None }
        } else {
            None
        };
        let (fs_uid, fs_gid) = match idmap {
            Some(ref map) => map.map_ugid_from_user(uid, gid)?,
            None => (uid, gid),
        };
        if uid != 0 || gid != 0 || idmap.is_some() || mode.is_some() {
            self.fs(l).setattr(l.ino, &SetAttr { mode, uid: Some(fs_uid), gid: Some(fs_gid), size: None, atime: None, mtime: None })?;
        }
        Ok(())
    }

    fn may_delete(&self, d: Loc, victim: Loc) -> Result<()> {
        if self.is_ro(d) { return Err(EROFS); }
        if !self.fs(d).default_permissions() { return Ok(()); }
        let p = match perm() { Some(v) => v, None => return Ok(()) };
        let da = self.stat(d)?;
        may(&da, MAY_WRITE | MAY_EXEC)?;
        if has_sticky(da.mode) {
            let va = self.stat(victim)?;
            p.may_delete_sticky(&da, &va)?;
        }
        Ok(())
    }

    fn may_delete_with_attr(&self, d: Loc, da: &Attr, va: &Attr) -> Result<()> {
        if self.is_ro(d) { return Err(EROFS); }
        if !self.fs(d).default_permissions() { return Ok(()); }
        let p = match perm() { Some(v) => v, None => return Ok(()) };
        may(da, MAY_WRITE | MAY_EXEC)?;
        if has_sticky(da.mode) {
            p.may_delete_sticky(da, va)?;
        }
        Ok(())
    }

    pub fn mkdir(&self, cwd: Loc, path: &str, mode: u32) -> Result<Loc> {
        let (d, name) = self.resolve_parent(cwd, path)?;
        if self.lookup_one(d, &name).is_ok() { return Err(EEXIST); }
        let da = self.may_create(d)?;
        let ino = self.fs(d).mkdir(d.ino, &name, mode)?;
        let fid = self.fs_id(d);
        self.invalidate_dcache_if_nonempty(fid, d.ino, &name);
        let l = Loc { mnt: d.mnt, ino };
        self.own_new(&da, l, true)?;
        Ok(l)
    }

    pub fn mknod(&self, cwd: Loc, path: &str, mode: u32, rdev: u32) -> Result<Loc> {
        let (d, name) = self.resolve_parent(cwd, path)?;
        if self.lookup_one(d, &name).is_ok() { return Err(EEXIST); }
        let da = self.may_create(d)?;
        let ino = self.fs(d).create(d.ino, &name, mode, rdev)?;
        let fid = self.fs_id(d);
        self.invalidate_dcache_if_nonempty(fid, d.ino, &name);
        let l = Loc { mnt: d.mnt, ino };
        self.own_new(&da, l, false)?;
        Ok(l)
    }

    pub fn symlink(&self, cwd: Loc, target: &str, path: &str) -> Result<()> {
        let (d, name) = self.resolve_parent(cwd, path)?;
        if self.lookup_one(d, &name).is_ok() { return Err(EEXIST); }
        let da = self.may_create(d)?;
        let ino = self.fs(d).symlink(d.ino, &name, target)?;
        let fid = self.fs_id(d);
        self.invalidate_dcache_if_nonempty(fid, d.ino, &name);
        self.own_new(&da, Loc { mnt: d.mnt, ino }, false)
    }

    /// Linux `is_local_mountpoint`: only a mount in the caller's own mount
    /// namespace makes unlink/rmdir/rename fail with EBUSY. A mount another
    /// namespace placed on the same inode must not let that namespace (for
    /// example an unprivileged user namespace with its own bind mounts) block
    /// removal for everyone; those mounts are detached instead
    /// (`detach_foreign_mounts_on`).
    fn is_active_mountpoint(&self, fs_id: usize, ino: Ino, ino_gen: u32) -> bool {
        let tbl = self.table.read();
        if let Some(ns) = tbl.nss.get(&self.ns_id) {
            let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
            let mut i: usize = 0;
            while i < cnt
                invariant 0 <= i <= cnt, cnt <= ns.metas@.len(), cnt <= ns.aux@.len(),
                decreases cnt - i,
            {
                if ns.metas[i].live {
                    if let Some((pfid, pino, pgen)) = ns.aux[i].on_key {
                        if pfid == fs_id && pino == ino && (pgen == 0 || ino_gen == 0 || pgen == ino_gen) {
                            return true;
                        }
                    }
                }
                i += 1;
            }
        }
        false
    }

    /// Linux `detach_mounts`: after the inode a mount sits on has been
    /// unlinked, removed or renamed over, lazily unmount every mount on it
    /// that lives in another mount namespace (the caller's own namespace had
    /// none, or `is_active_mountpoint` would have returned EBUSY).
    fn detach_foreign_mounts_on(&self, fs_id: usize, ino: Ino, ino_gen: u32) {
        let mut found: Vec<(u64, usize, Ino)> = Vec::new();
        {
            let tbl = self.table.read();
            let ns_keys = vops::btree_keys(&tbl.nss);
            let mut ki: usize = 0;
            while ki < ns_keys.len()
                invariant 0 <= ki <= ns_keys@.len(),
                decreases ns_keys@.len() - ki,
            {
                let nk = ns_keys[ki];
                if nk != self.ns_id {
                    if let Some(ns) = tbl.nss.get(&nk) {
                        let cnt = if ns.metas.len() < ns.aux.len() { ns.metas.len() } else { ns.aux.len() };
                        let mut i: usize = 0;
                        while i < cnt
                            invariant 0 <= i <= cnt, cnt <= ns.metas@.len(), cnt <= ns.aux@.len(),
                            decreases cnt - i,
                        {
                            if ns.metas[i].live {
                                if let Some((pfid, pino, pgen)) = ns.aux[i].on_key {
                                    if pfid == fs_id && pino == ino && (pgen == 0 || ino_gen == 0 || pgen == ino_gen) {
                                        found.push((nk, i, ns.metas[i].root));
                                    }
                                }
                            }
                            i += 1;
                        }
                    }
                }
                ki += 1;
            }
        }
        let mut j: usize = 0;
        while j < found.len()
            invariant 0 <= j <= found@.len(),
            decreases found@.len() - j,
        {
            let (nk, idx, root) = found[j];
            let _ = self.umount_ns_opts(nk, Loc { mnt: idx, ino: root }, true);
            j += 1;
        }
    }

    pub fn unlink(&self, cwd: Loc, path: &str) -> Result<()> {
        let _ = self.unlink_info(cwd, path)?;
        Ok(())
    }

    pub fn unlink_info(&self, cwd: Loc, path: &str) -> Result<(Loc, Loc, Attr)> {
        let (d, name) = self.resolve_parent_no_stat_ex(cwd, cwd, path, 0)?;
        let (l_res, da_opt) = self.lookup_one_with_dir_attr(d, &name, false);
        let l = l_res?;
        if l.mnt != d.mnt { return Err(EBUSY); }
        let da = match da_opt {
            Some(a) => a,
            None => {
                let a = self.stat(d)?;
                if !is_dir(a.mode) { return Err(ENOTDIR); }
                a
            }
        };
        let st = self.stat(l)?;
        if is_dir(st.mode) { return Err(EISDIR); }
        let fid = self.fs_id(d);
        let fs_d = self.fs(d);
        let lgen = FileSystem::inode_gen(&fs_d, l.ino);
        if self.is_active_mountpoint(fid, l.ino, lgen) { return Err(EBUSY); }
        self.may_delete_with_attr(d, &da, &st)?;
        fs_d.unlink(d.ino, &name)?;
        self.detach_foreign_mounts_on(fid, l.ino, lgen);
        if d.mnt == 0 {
            let _ = TOP_MOUNT_GEN.fetch_add(1);
        }
        self.invalidate_dcache_if_nonempty(fid, d.ino, &name);
        Ok((l, d, st))
    }

    pub fn rmdir(&self, cwd: Loc, path: &str) -> Result<()> {
        let (d, name) = self.resolve_parent(cwd, path)?;
        if name.as_str() == "." { return Err(EINVAL); }
        if name.as_str() == ".." { return Err(ENOTEMPTY); }
        let l = self.lookup_one(d, &name)?;
        if l.mnt != d.mnt { return Err(EBUSY); }
        if !is_dir(self.stat(l)?.mode) { return Err(ENOTDIR); }
        self.may_delete(d, l)?;
        if self.cross_down(l) != l { return Err(EBUSY); }
        let fs_d = self.fs(d);
        let fid_d = self.fs_id(d);
        let lgen = FileSystem::inode_gen(&fs_d, l.ino);
        if self.is_active_mountpoint(fid_d, l.ino, lgen) { return Err(EBUSY); }
        fs_d.rmdir(d.ino, &name)?;
        self.detach_foreign_mounts_on(fid_d, l.ino, lgen);
        if d.mnt == 0 {
            let _ = TOP_MOUNT_GEN.fetch_add(1);
        }
        let fid_l = self.fs_id(l);
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().invalidate_dir(fid_l, l.ino);
        dc.borrow_mut().invalidate_entry(fid_d, d.ino, name.as_str().as_bytes());
        dc.unlock();
        Ok(())
    }

    pub fn link_loc(&self, src: Loc, cwd: Loc, new: &str) -> Result<()> {
        let trailing_slash = vops::bytes_ends_with(new.as_bytes(), b"/");
        let (d, name) = self.resolve_parent(cwd, new)?;
        if self.lookup_one(d, &name).is_ok() { return Err(EEXIST); }
        // filename_create(): with a trailing slash a directory was asked for.
        if trailing_slash { return Err(ENOENT); }
        let _ = self.may_create(d)?;
        if src.mnt != d.mnt { return Err(EXDEV); }
        if is_dir(self.stat(src)?.mode) { return Err(EPERM); }
        self.fs(d).link(src.ino, d.ino, &name)?;
        let fid = self.fs_id(d);
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().invalidate_entry(fid, d.ino, name.as_str().as_bytes());
        dc.unlock();
        Ok(())
    }

    pub fn rename(&self, cwd: Loc, old: &str, new: &str) -> Result<()> {
        let (od, on) = self.resolve_parent(cwd, old)?;
        let (nd, nn) = self.resolve_parent(cwd, new)?;
        if on.as_str() == "." || on.as_str() == ".." || nn.as_str() == "." || nn.as_str() == ".." {
            return Err(EINVAL);
        }
        if od.mnt != nd.mnt { return Err(EXDEV); }
        let fs = self.fs(od);
        let fsid = self.fs_id(od);
        let fs_root = fs.root();
        let mnt_root = self.mount_root(od.mnt).unwrap_or(fs_root);
        let _rg = fs.lock_rename();
        let src = self.lookup_one(od, &on)?;
        if src.mnt != od.mnt || self.is_active_mountpoint(fsid, src.ino, FileSystem::inode_gen(&fs, src.ino)) {
            return Err(EBUSY);
        }
        self.may_delete(od, src)?;
        let src_attr = self.stat(src)?;
        if is_dir(src_attr.mode) && od.ino != nd.ino {
            Self::check_rename_not_descendant(&fs, fs_root, mnt_root, src.ino, nd.ino)?;
        }
        let mut dst_gen: u32 = 0;
        let dst_ino = match self.lookup_one(nd, &nn) {
            Ok(dst) => {
                dst_gen = FileSystem::inode_gen(&fs, dst.ino);
                if dst.mnt != nd.mnt || self.is_active_mountpoint(fsid, dst.ino, dst_gen) {
                    return Err(EBUSY);
                }
                self.may_delete(nd, dst)?;
                Some(dst.ino)
            }
            Err(_) => {
                self.may_create(nd)?;
                None
            }
        };
        let _ = RENAME_IN_FLIGHT.fetch_add(1);
        if let Err(e) = fs.rename(od.ino, &on, nd.ino, &nn) {
            let _ = RENAME_GEN.fetch_add(1);
            let _ = RENAME_IN_FLIGHT.fetch_sub(1);
            return Err(e);
        }
        if let Some(di) = dst_ino {
            if di != src.ino {
                self.detach_foreign_mounts_on(fsid, di, dst_gen);
            }
        }
        let _ = RENAME_GEN.fetch_add(1);
        if od.mnt == 0 || nd.mnt == 0 {
            let _ = TOP_MOUNT_GEN.fetch_add(1);
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().invalidate_entry(fsid, od.ino, on.as_str().as_bytes());
        dc.borrow_mut().invalidate_entry(fsid, nd.ino, nn.as_str().as_bytes());
        if let Some(di) = dst_ino {
            dc.borrow_mut().invalidate_dir(fsid, di);
        }
        dc.unlock();
        let _ = RENAME_GEN.fetch_add(1);
        let _ = RENAME_IN_FLIGHT.fetch_sub(1);
        Ok(())
    }

    pub fn rename_exchange(&self, cwd: Loc, old: &str, new: &str) -> Result<()> {
        let (od, on) = self.resolve_parent(cwd, old)?;
        let (nd, nn) = self.resolve_parent(cwd, new)?;
        if on.as_str() == "." || on.as_str() == ".." || nn.as_str() == "." || nn.as_str() == ".." {
            return Err(EINVAL);
        }
        if od.mnt != nd.mnt { return Err(EXDEV); }
        let fs = self.fs(od);
        let fsid = self.fs_id(od);
        let fs_root = fs.root();
        let _rg = fs.lock_rename();
        let src = self.lookup_one(od, &on)?;
        if src.mnt != od.mnt || self.is_active_mountpoint(fsid, src.ino, FileSystem::inode_gen(&fs, src.ino)) {
            return Err(EBUSY);
        }
        let dst = self.lookup_one(nd, &nn)?;
        if dst.mnt != nd.mnt || self.is_active_mountpoint(fsid, dst.ino, FileSystem::inode_gen(&fs, dst.ino)) {
            return Err(EBUSY);
        }
        self.may_delete(od, src)?;
        self.may_delete(nd, dst)?;
        let mnt_root = self.mount_root(od.mnt).unwrap_or(fs_root);
        let src_attr = self.stat(src)?;
        let dst_attr = self.stat(dst)?;
        if od.ino != nd.ino {
            if is_dir(src_attr.mode) {
                Self::check_rename_not_descendant(&fs, fs_root, mnt_root, src.ino, nd.ino)?;
            }
            if is_dir(dst_attr.mode) {
                Self::check_rename_not_descendant(&fs, fs_root, mnt_root, dst.ino, od.ino)?;
            }
        }
        let _ = RENAME_IN_FLIGHT.fetch_add(1);
        if let Err(e) = fs.rename_exchange(od.ino, &on, nd.ino, &nn) {
            let _ = RENAME_GEN.fetch_add(1);
            let _ = RENAME_IN_FLIGHT.fetch_sub(1);
            return Err(e);
        }
        let _ = RENAME_GEN.fetch_add(1);
        if od.mnt == 0 || nd.mnt == 0 {
            let _ = TOP_MOUNT_GEN.fetch_add(1);
        }
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().invalidate_entry(fsid, od.ino, on.as_str().as_bytes());
        dc.borrow_mut().invalidate_entry(fsid, nd.ino, nn.as_str().as_bytes());
        dc.unlock();
        let _ = RENAME_GEN.fetch_add(1);
        let _ = RENAME_IN_FLIGHT.fetch_sub(1);
        Ok(())
    }

    pub fn link(&self, cwd: Loc, old: &str, new: &str) -> Result<()> {
        let src = self.resolve(cwd, old, false)?;
        let (nd, nn) = self.resolve_parent(cwd, new)?;
        if src.mnt != nd.mnt { return Err(EXDEV); }
        if is_dir(self.stat(src)?.mode) { return Err(EPERM); }
        if self.lookup_one(nd, &nn).is_ok() { return Err(EEXIST); }
        self.may_create(nd)?;
        self.fs(nd).link(src.ino, nd.ino, &nn)?;
        let fid = self.fs_id(nd);
        let mut dc = self.dcache.lock_inv();
        dc.borrow_mut().invalidate_entry(fid, nd.ino, nn.as_str().as_bytes());
        dc.unlock();
        Ok(())
    }

    pub fn readlink(&self, cwd: Loc, path: &str) -> Result<String> {
        let l = self.resolve(cwd, path, false)?;
        if !is_lnk(self.stat(l)?.mode) { return Err(EINVAL); }
        self.fs(l).readlink(l.ino)
    }

    // ---- opening ----------------------------------------------------------------------

    pub fn open(&self, cwd: Loc, path: &str, create: Option<u32>, excl: bool, follow: bool) -> Result<Loc> {
        Ok(self.open_with_path(cwd, path, create, excl, follow)?.0)
    }

    pub fn open_with_path(&self, cwd: Loc, path: &str, create: Option<u32>, excl: bool, follow: bool) -> Result<(Loc, Option<String>)> {
        let (l, rp, _) = self.open_with_info(cwd, path, create, excl, follow)?;
        Ok((l, rp))
    }

    pub fn open_with_info(&self, cwd: Loc, path: &str, create: Option<u32>, excl: bool, follow: bool) -> Result<(Loc, Option<String>, bool)> {
        self.open_with_info_resolve(cwd, path, create, excl, follow, 0)
    }

    pub fn open_with_info_resolve(&self, cwd: Loc, path: &str, create: Option<u32>, excl: bool, follow: bool, resolve: u64) -> Result<(Loc, Option<String>, bool)> {
        let (l, rp, _, created) = self.open_with_info_parent_resolve(cwd, path, create, excl, follow, resolve)?;
        Ok((l, rp, created))
    }

    pub fn open_with_info_parent_resolve(
        &self,
        cwd: Loc,
        path: &str,
        create: Option<u32>,
        excl: bool,
        follow: bool,
        resolve: u64,
    ) -> Result<(Loc, Option<String>, Option<(Loc, String)>, bool)> {
        self.open_with_info_parent_resolve_opt(cwd, path, create, excl, follow, resolve, true)
    }

    pub fn open_with_info_parent_resolve_opt(
        &self,
        cwd: Loc,
        path: &str,
        create: Option<u32>,
        excl: bool,
        follow: bool,
        resolve: u64,
        want_path: bool,
    ) -> Result<(Loc, Option<String>, Option<(Loc, String)>, bool)> {
        if let Some(cmode) = create {
            if resolve == 0 && !vops::bytes_ends_with(path.as_bytes(), b"/") {
                if let Ok((d, name)) = self.resolve_parent_no_stat_ex(cwd, cwd, path, 0) {
                    if !(name.as_str() == ".") && !(name.as_str() == "..") && name.as_str().as_bytes().len() > 0 {
                        match self.lookup_one_with_dir_attr(d, &name, false) {
                            (Err(e), da_opt) if e == ENOENT => {
                                let da = match da_opt {
                                    Some(a) => self.may_create_with_attr(d, a)?,
                                    None => self.may_create(d)?,
                                };
                                let ino = self.fs(d).create(d.ino, &name, S_IFREG | mode_perms(cmode), 0)?;
                                let fid = self.fs_id(d);
                                self.invalidate_dcache_if_nonempty(fid, d.ino, &name);
                                let l = Loc { mnt: d.mnt, ino };
                                self.own_new(&da, l, false)?;
                                let rp = if !want_path {
                                    None
                                } else {
                                    match self.path_of(d) {
                                        Ok(dp) => Some(format_join_path(&dp, &name)),
                                        Err(_) => None,
                                    }
                                };
                                return Ok((l, rp, Some((d, name)), true));
                            }
                            (Ok(l), _) => {
                                if excl { return Err(EEXIST); }
                                let is_sym = match self.stat(l) {
                                    Ok(st) => is_lnk(st.mode),
                                    Err(_) => true,
                                };
                                if !follow || !is_sym {
                                    let rp = if !want_path {
                                        None
                                    } else {
                                        match self.path_of(d) {
                                            Ok(dp) => Some(format_join_path(&dp, &name)),
                                            Err(_) => None,
                                        }
                                    };
                                    return Ok((l, rp, Some((d, name)), false));
                                }
                            }
                            (Err(e), _) => return Err(e),
                        }
                    }
                }
            }
        }
        let mut budget = MAX_SYMLINKS;
        match self.walk_tracked_ex(cwd, cwd, path, follow, &mut budget, resolve, want_path, None) {
            Ok((l, mp, parent, cp)) => {
                if create.is_some() && excl { return Err(EEXIST); }
                let rp = if want_path { self.format_resolved_path(l, mp, &parent, cp) } else { None };
                Ok((l, rp, parent, false))
            }
            Err(e) => {
                if e == ENOENT {
                    if let Some(cmode) = create {
                        let (mut d, mut name) = self.resolve_parent_ex(cwd, cwd, path, resolve)?;
                        if vops::bytes_ends_with(path.as_bytes(), b"/") { return Err(EISDIR); }
                        // open_last_lookups(): a dangling symlink as the last component
                        // is followed, and its target is what gets created (relative
                        // targets from the link's directory). O_EXCL implies O_NOFOLLOW
                        // (build_open_flags()), so there the link itself is EEXIST.
                        let mut hops: usize = 0;
                        while follow && !excl && hops < MAX_SYMLINKS
                            invariant hops <= MAX_SYMLINKS,
                            decreases MAX_SYMLINKS - hops,
                        {
                            let lnk = match self.resolve(d, &name, false) {
                                Ok(l) => l,
                                Err(_) => break,
                            };
                            let st = self.stat(lnk)?;
                            if !is_lnk(st.mode) { break; }
                            let target = self.fs(lnk).readlink(lnk.ino)?;
                            if !self.is_ro(lnk) {
                                let _ = self.fs(lnk).fs_ctl(lnk.ino, FsOp::LinkFollowed { mnt_flags: self.mount_flags(lnk) });
                            }
                            if target.as_str().as_bytes().len() == 0 { return Err(ENOENT); }
                            if vops::bytes_ends_with(target.as_str().as_bytes(), b"/") { return Err(EISDIR); }
                            let (nd, nn) = self.resolve_parent_ex(d, cwd, &target, resolve)?;
                            d = nd;
                            name = nn;
                            hops += 1;
                        }
                        if hops >= MAX_SYMLINKS { return Err(ELOOP); }
                        let da = self.may_create(d)?;
                        let ino = self.fs(d).create(d.ino, &name, S_IFREG | mode_perms(cmode), 0)?;
                        let fid = self.fs_id(d);
                        self.invalidate_dcache_if_nonempty(fid, d.ino, &name);
                        let l = Loc { mnt: d.mnt, ino };
                        self.own_new(&da, l, false)?;
                        let rp = if !want_path {
                            None
                        } else if !(name.as_str() == ".") && !(name.as_str() == "..") {
                            match self.path_of(d) {
                                Ok(dp) => Some(format_join_path(&dp, &name)),
                                Err(_) => None,
                            }
                        } else {
                            self.path_of(l).ok()
                        };
                        return Ok((l, rp, Some((d, name)), true));
                    }
                }
                Err(e)
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn read_file(&self, cwd: Loc, path: &str) -> Result<Vec<u8>> {
        let l = self.resolve(cwd, path, true)?;
        let fs = self.fs(l);
        let a = fs.getattr(l.ino)?;
        if is_dir(a.mode) { return Err(EISDIR); }
        let mut v: Vec<u8> = Vec::new();
        let chunk_sz = if a.size > 4096 { a.size as usize } else { 4096usize };
        let mut chunk = vops::vec_zeroed(chunk_sz);
        loop {
            let n = fs.read(l.ino, v.len() as u64, chunk.as_mut_slice())?;
            if n == 0 { break; }
            let take = if n <= chunk.len() { n } else { chunk.len() };
            v.extend_from_slice(&chunk[..take]);
        }
        Ok(v)
    }

    pub fn write_file(&self, cwd: Loc, path: &str, data: &[u8]) -> Result<()> {
        let l = self.open(cwd, path, Some(0o644), false, true)?;
        let fs = self.fs(l);
        fs.setattr(l.ino, &SetAttr { mode: None, uid: None, gid: None, size: Some(0), atime: None, mtime: None })?;
        let mut off: usize = 0;
        while off < data.len()
            invariant
                off <= data@.len(),
            decreases data@.len() - off,
        {
            let w = fs.write(l.ino, off as u64, &data[off..])?;
            if w == 0 {
                return Err(EIO);
            }
            if w > data.len() - off {
                off = data.len();
            } else {
                off += w;
            }
        }
        Ok(())
    }

    fn drop_inner(&mut self) {
        let ms = {
            let mut tbl = self.table.write();
            let t = &mut *tbl;
            t.gens.remove(&self.ns_id);
            let ms = match t.nss.remove(&self.ns_id) {
                Some(m) => m,
                None => NsMounts { metas: Vec::new(), aux: Vec::new(), root_mnt: 0, top_mounts: Vec::new(), top_mounts_gen: 0, root_fast: None },
            };
            let mut dead_sg_map: BTreeMap<u32, u32> = BTreeMap::new();
            let mut i: usize = 0;
            while i < ms.metas.len()
                invariant 0 <= i <= ms.metas@.len(),
                decreases ms.metas@.len() - i,
            {
                let m = ms.metas[i];
                if m.live && m.shared_group != 0 && !dead_sg_map.contains_key(&m.shared_group) {
                    dead_sg_map.insert(m.shared_group, m.master_group);
                }
                i += 1;
            }
            Self::reparent_slaves_map_locked(t, &dead_sg_map);
            ms
        };
        let cnt = if ms.aux.len() < ms.metas.len() { ms.aux.len() } else { ms.metas.len() };
        let mut i: usize = 0;
        while i < cnt
            invariant 0 <= i <= cnt, cnt <= ms.aux@.len(), cnt <= ms.metas@.len(),
            decreases cnt - i,
        {
            if ms.metas[i].fs_active {
                ms.aux[i].fs.on_mount_remove();
            }
            if let Some((ref pfs, pino)) = ms.aux[i].on_pin {
                pfs.release(pino);
            }
            i += 1;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Vfs {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

fn vec_contains_u64(v: &[u64], x: u64) -> (found: bool) {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == x { return true; }
        i += 1;
    }
    false
}

fn vec_contains_pair_u64_usize(v: &[(u64, usize)], a: u64, b: usize) -> (found: bool) {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].0 == a && v[i].1 == b { return true; }
        i += 1;
    }
    false
}

} // verus!
