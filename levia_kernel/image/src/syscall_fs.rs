// SPDX-License-Identifier: Apache-2.0
//! Filesystem, descriptor, stat/statx, mount, ioctl, and xattr syscall handlers.
extern crate alloc;
#[allow(unused_imports)]
use crate::process::{
    self, current_process, Fd, File, Kind, O_ACCMODE, O_APPEND, O_ASYNC, O_CLOEXEC, O_CREAT,
    O_DIRECT, O_DIRECTORY, O_EXCL, O_NOFOLLOW, O_NONBLOCK, O_PATH, O_RDONLY, O_TRUNC, O_WRONLY,
};
use crate::signal::{self, ERESTARTSYS};
use crate::syscall::*;
use crate::uaccess::{copy_from_user, copy_to_user, read_cstr, read_val, write_val};
use crate::usermm::{self, PROT_WRITE};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::{Loc, Vfs};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub(crate) exec static CHROOT_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
pub(crate) exec static INODE_FLAGS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
pub(crate) exec static INODE_FLAGS_MAP_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
pub(crate) exec static IMMUTABLE_APPEND_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static XATTRS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
/// Set once any security.capability has been set: from then on a write or a
/// chown removes it (file_remove_privs(), chown_common()).
exec static FCAPS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static APPEND_LOCK_CLASS: LockClass = LockClass::new("append_write");
exec static APPEND_LOCK_0: sync::mutex::Mutex<()> = sync::mutex::Mutex::new(&APPEND_LOCK_CLASS, ());
exec static APPEND_LOCK_1: sync::mutex::Mutex<()> = sync::mutex::Mutex::new(&APPEND_LOCK_CLASS, ());
exec static APPEND_LOCK_2: sync::mutex::Mutex<()> = sync::mutex::Mutex::new(&APPEND_LOCK_CLASS, ());
exec static APPEND_LOCK_3: sync::mutex::Mutex<()> = sync::mutex::Mutex::new(&APPEND_LOCK_CLASS, ());
exec static DEFAULT_ACL_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
pub(crate) exec static ZERO_4K: [u8; 4096] = [0u8; 4096];

fn fs_read_u32_le(s: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= s.len(),
{
    vfs::vops::u32_from_le([s[off], s[off + 1], s[off + 2], s[off + 3]])
}

fn fs_read_u64_le(s: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= s.len(),
{
    vfs::vops::u64_from_le([
        s[off], s[off + 1], s[off + 2], s[off + 3],
        s[off + 4], s[off + 5], s[off + 6], s[off + 7],
    ])
}

fn fs_put_u16_le(b: &mut [u8], off: usize, v: u16)
    requires off + 2 <= old(b).len(),
    ensures final(b)@.len() == old(b)@.len(),
{
    let le = vfs::vops::u16_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
}

fn fs_put_u32_le(b: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(b).len(),
    ensures final(b)@.len() == old(b)@.len(),
{
    let le = vfs::vops::u32_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
    b[off + 2] = le[2];
    b[off + 3] = le[3];
}

fn fs_put_u64_le(b: &mut [u8], off: usize, v: u64)
    requires off + 8 <= old(b).len(),
    ensures final(b)@.len() == old(b)@.len(),
{
    let le = vfs::vops::u64_to_le(v);
    let _blen = b.len();
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            _blen == old(b)@.len(),
            b@.len() == _blen,
            off + 8 <= _blen,
        decreases 8usize - i,
    {
        b[off + i] = le[i];
        i += 1;
    }
}

/// A name that is its own resolved path once its directory's is known: not
/// empty, no trailing `/`, no empty component (`//`), and no `.` or `..`
/// component. A leading `/` is allowed.
pub open spec fn spec_path_bytes_plain(b: Seq<u8>) -> bool {
    &&& b.len() > 0
    &&& b[b.len() - 1] != b'/'
    &&& forall|j: int| 0 <= j < b.len() - 1 && #[trigger] b[j] == b'/' ==> b[j + 1] != b'/'
    &&& forall|j: int| 0 <= j < b.len() && #[trigger] b[j] == b'.' && (j == 0 || b[j - 1] == b'/') ==> (
        j + 1 < b.len() && b[j + 1] != b'/' && !(b[j + 1] == b'.' && (j + 2 == b.len() || b[j + 2] == b'/'))
    )
}

fn path_bytes_plain(b: &[u8]) -> (res: bool)
    ensures
        res ==> spec_path_bytes_plain(b@),
{
    let n = b.len();
    if n == 0 || b[n - 1] == b'/' {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == b@.len(),
            n > 0,
            b@[n - 1] != b'/',
            0 <= i <= n,
            forall|j: int| 0 <= j < i && j < n - 1 && #[trigger] b@[j] == b'/' ==> b@[j + 1] != b'/',
            forall|j: int| 0 <= j < i && #[trigger] b@[j] == b'.' && (j == 0 || b@[j - 1] == b'/') ==> (
                j + 1 < n && b@[j + 1] != b'/' && !(b@[j + 1] == b'.' && (j + 2 == n || b@[j + 2] == b'/'))
            ),
        decreases n - i,
    {
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'/' {
            return false;
        }
        if b[i] == b'.' && (i == 0 || b[i - 1] == b'/') {
            if i + 1 == n || b[i + 1] == b'/' {
                return false;
            }
            if b[i + 1] == b'.' && (i + 2 == n || b[i + 2] == b'/') {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// `/proc/self/<file>` with `self` replaced by the pid it reads as: the path
/// that name resolves to. None when the second component from the end is not
/// `self`.
fn proc_self_resolved(name: &str, pid: u32) -> Option<String> {
    let b = name.as_bytes();
    let n = b.len();
    let mut i: usize = n;
    while i > 0 && b[i - 1] != b'/'
        invariant 0 <= i <= n, n == b@.len(),
        decreases i,
    {
        i -= 1;
    }
    // b[i - 1] is the last `/`
    if i < 5 || b[i - 5] != b's' || b[i - 4] != b'e' || b[i - 3] != b'l' || b[i - 2] != b'f' {
        return None;
    }
    if i > 5 && b[i - 6] != b'/' {
        return None;
    }
    let head = vfs::vops::str_subslice(name, 0, i - 5)?;
    let tail = vfs::vops::str_subslice(name, i - 1, n)?;
    let mut s = vfs::vops::string_with_capacity(n.saturating_add(10));
    s.push_str(head);
    vfs::vops::push_dec_u64(&mut s, pid as u64);
    s.push_str(tail);
    Some(s)
}

fn join_slash_path(dir: &str, name: &str) -> String {
    let mut s = String::from(dir);
    if !vfs::vops::str_eq(dir, "/") {
        s.push('/');
    }
    s.push_str(name);
    s
}

fn split_parent_dir_name(fp: &str) -> Option<(String, String)> {
    let b = fp.as_bytes();
    let mut end = b.len();
    while end > 0 && b[end - 1] == b'/'
        invariant
            0 <= end <= b@.len(),
        decreases end,
    {
        end -= 1;
    }
    let mut slash: Option<usize> = None;
    let mut i: usize = end;
    while i > 0
        invariant
            0 <= i <= end,
            end <= b@.len(),
        decreases i,
    {
        i -= 1;
        if b[i] == b'/' {
            slash = Some(i);
            break;
        }
    }
    let si = match slash {
        Some(idx) => idx,
        None => return None,
    };
    if end <= 1 || si >= end - 1 {
        return None;
    }
    let dir = if si == 0 {
        String::from("/")
    } else {
        match vfs::vops::bytes_slice_to_utf8_string(&b[..si]) {
            Ok(s) => s,
            Err(_) => return None,
        }
    };
    let name = match vfs::vops::bytes_slice_to_utf8_string(&b[si + 1..end]) {
        Ok(s) => s,
        Err(_) => return None,
    };
    Some((dir, name))
}

fn fs_is_mem_name(name: &str) -> bool {
    vfs::vops::str_eq(name, "tmpfs")
        || vfs::vops::str_eq(name, "ramfs")
        || vfs::vops::str_eq(name, "memfd")
}

fn fs_is_tmp_or_ram(name: &str) -> bool {
    vfs::vops::str_eq(name, "tmpfs") || vfs::vops::str_eq(name, "ramfs")
}

fn fs_is_cacheable(name: &str) -> bool {
    vfs::vops::str_eq(name, "ext4")
        || vfs::vops::str_eq(name, "erofs")
        || vfs::vops::str_eq(name, "ramfs")
        || vfs::vops::str_eq(name, "tmpfs")
        || vfs::vops::str_eq(name, "overlay")
}

// ---- stat ---------------------------------------------------------------------------

pub(crate) fn to_stat(v: &Vfs, l: Loc, a: &vfs::Attr) -> uapi::Stat {
    let fs_opt = v.try_fs(l);
    let is_nsfs = match &fs_opt {
        Some(fs) => crate::procfs::is_ns_inode(fs.name(), l.ino),
        None => false,
    };
    let ext_res = match fs_opt {
        Some(fs) => fs.fs_ctl(l.ino, vfs::FsOp::GetAttrExt),
        None => Err(ENOTTY),
    };
    let (at_ns, mt_ns, ct_ns) = match ext_res {
        Ok(vfs::FsOpReply::Attr(ae)) => (ae.atime_ns as u64, ae.mtime_ns as u64, ae.ctime_ns as u64),
        _ => (0, 0, 0),
    };
    let st_dev = if is_nsfs { crate::procfs::NSFS_DEV } else { v.mount_dev(l) };
    let st_uid = crate::nsproxy::uid_to_ns(a.uid);
    let st_gid = crate::nsproxy::gid_to_ns(a.gid);
    uapi::Stat {
        st_dev, st_ino: a.ino, st_mode: a.mode, st_nlink: a.nlink, st_uid, st_gid,
        st_rdev: a.rdev as u64, __pad1: 0, st_size: a.size as i64, st_blksize: a.blksize as i32, __pad2: 0,
        st_blocks: a.blocks as i64, st_atime: a.atime as i64, st_atime_nsec: at_ns, st_mtime: a.mtime as i64,
        st_mtime_nsec: mt_ns, st_ctime: a.ctime as i64, st_ctime_nsec: ct_ns, __unused4: 0, __unused5: 0,
    }
}

pub(crate) fn stat_of_file(f: &File) -> Result<(Loc, vfs::Attr), i32> {
    match &f.kind {
        Kind::Inode { ns, loc, .. } | Kind::Chr { ns, loc, .. } => Ok((*loc, ns.stat(*loc)?)),
        Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => Ok((Loc { mnt: 0x100003, ino: p.ino },
            vfs::Attr { ino: p.ino, mode: vfs::S_IFIFO | 0o600, nlink: 1, blksize: 4096,
                uid: if p.fifo_key.is_none() { p.owner_uid.load() } else { 0 },
                gid: if p.fifo_key.is_none() { p.owner_gid.load() } else { 0 }, ..Default::default() })),
        Kind::Anon(a) => {
            if let Some(pf) = a.as_pidfd() {
                Ok((Loc { mnt: vfs::PIDFS_MNT, ino: pf.pidfd_id },
                    vfs::Attr { ino: pf.pidfd_id, mode: crate::anon::PIDFS_MODE, nlink: 1, blksize: 4096, ..Default::default() }))
            } else {
                let ino = a.anon_id() & 0xffff_ffff;
                Ok((Loc { mnt: 0x100001, ino }, vfs::Attr { ino, mode: 0o600, nlink: 1, blksize: 4096, ..Default::default() }))
            }
        }
        Kind::Socket(s) => {
            let ino = s.0.common().cookie & 0xffff_ffff;
            let c = crate::perm::current();
            Ok((Loc { mnt: 0x100002, ino }, vfs::Attr { ino, mode: vfs::S_IFSOCK | 0o777, nlink: 1, uid: c.euid, gid: c.egid, blksize: 4096, ..Default::default() }))
        }
    }
}

pub(crate) fn lookup_at(dirfd: i32, path: u64, flags: u32) -> Result<(Loc, vfs::Attr), i32> {
    let (l, a, _) = lookup_at_with_parent(dirfd, path, flags)?;
    Ok((l, a))
}

pub(crate) fn lookup_at_with_parent(dirfd: i32, path: u64, flags: u32) -> Result<(Loc, vfs::Attr, Option<(Loc, String)>), i32> {
    crate::trace::on_func("vfs_statx");
    let p = read_cstr(path, PATH_MAX)?;
    if p.is_empty() {
        if flags & AT_EMPTY_PATH != 0 {
            if dirfd == AT_FDCWD {
                let v = ns();
                let l = base(dirfd)?;
                return Ok((l, v.stat(l)?, None));
            }
            let f = file(dirfd)?;
            let (l, a) = stat_of_file(&*f)?;
            let parent = if !vfs::is_dir(a.mode) {
                match &f.path {
                    Some(fp) => match split_parent_dir_name(fp) {
                        Some((dir, name)) => {
                            let v = match &f.kind {
                                Kind::Inode { ns, .. } | Kind::Chr { ns, .. } => ns.clone(),
                                _ => ns(),
                            };
                            match v.resolve(v.root(), &dir, true) {
                                Ok(dir_loc) => Some((dir_loc, name)),
                                Err(_) => None,
                            }
                        }
                        None => None,
                    },
                    None => None,
                }
            } else {
                None
            };
            return Ok((l, a, parent));
        }
        return Err(ENOENT);
    }
    let v = ns();
    let (l, parent) = v.resolve_with_parent(base_for(dirfd, &p)?, &p, flags & AT_SYMLINK_NOFOLLOW == 0)?;
    Ok((l, v.stat(l)?, parent))
}

pub(crate) fn statx_buf(v: &Vfs, l: Loc, a: &vfs::Attr, req_mask: u32) -> [u8; STATX_STRUCT_SIZE] {
    let is_mount_root = match v.mount_root(l.mnt) {
        Some(ino) => ino == l.ino,
        None => false,
    };
    let fs_opt = v.try_fs(l);
    let is_nsfs = match &fs_opt {
        Some(f) => crate::procfs::is_ns_inode(f.name(), l.ino),
        None => false,
    };
    let is_mem_fs = match &fs_opt {
        Some(f) => fs_is_mem_name(f.name()),
        None => false,
    };
    #[verifier::truncate]
    let ifl = inode_flags(v, l) as u64;
    #[verifier::truncate]
    let sdev = if is_nsfs { crate::procfs::NSFS_DEV as u32 } else { v.mount_dev(l) as u32 };
    let mnt_id = if req_mask & 0x4000 != 0 { v.mount_unique_id(l.mnt) } else { (l.mnt as u64).saturating_add(1) };
    let mut mapped_a = *a;
    mapped_a.uid = crate::nsproxy::uid_to_ns(a.uid);
    mapped_a.gid = crate::nsproxy::gid_to_ns(a.gid);
    let mut b = statx_encode_raw(&mapped_a, req_mask, is_mount_root, is_mem_fs, ifl, sdev, mnt_id);
    if let Some(ref fs) = fs_opt {
        if let Ok(vfs::FsOpReply::Attr(ae)) = fs.fs_ctl(l.ino, vfs::FsOp::GetAttrExt) {
            fs_put_u32_le(&mut b, 72, ae.atime_ns);
            fs_put_u32_le(&mut b, 104, ae.ctime_ns);
            fs_put_u32_le(&mut b, 120, ae.mtime_ns);
            if ae.btime != 0 || ae.btime_ns != 0 {
                fs_put_u64_le(&mut b, 80, ae.btime);
                fs_put_u32_le(&mut b, 88, ae.btime_ns);
                let cur_mask = fs_read_u32_le(&b, 0) | 0x800; // STATX_BTIME
                fs_put_u32_le(&mut b, 0, cur_mask);
            }
        }
        if (req_mask & 0x2000) != 0 && (a.mode & vfs::S_IFMT) == vfs::S_IFREG && vfs::vops::str_eq(fs.name(), "ext4") {
            let cur_mask = fs_read_u32_le(&b, 0) | 0x2000; // STATX_DIOALIGN
            fs_put_u32_le(&mut b, 0, cur_mask);
            fs_put_u32_le(&mut b, 152, 512u32);
            fs_put_u32_le(&mut b, 156, 512u32);
        }
    }
    b
}

exec static INOTIFY_COOKIE: AtomicU32Cell = AtomicU32Cell::new(1);

/// fs.protected_hardlinks (0 by default, as in the stock kernel).
pub exec static PROTECTED_HARDLINKS: AtomicU32Cell = AtomicU32Cell::new(0);

/// Linux may_linkat(): with fs.protected_hardlinks set, only the owner of the
/// source inode (or a CAP_FOWNER holder) may hard-link anything; others may
/// link only a "safe" source: a regular file that is not setuid, not
/// setgid-executable, and that they can both read and write.
/// Linux safe_hardlink_source() mode test: a regular file that is neither
/// setuid nor setgid-executable (S_IFMT 0o170000, S_IFREG 0o100000,
/// S_ISUID 0o4000, S_ISGID 0o2000, S_IXGRP 0o010).
fn safe_hardlink_mode(mode: u32) -> (ok: bool)
    ensures
        ok == ((mode & 0o170000u32) == 0o100000u32
            && (mode & 0o4000u32) == 0u32
            && (mode & 0o2010u32) != 0o2010u32),
{
    (mode & 0o170000u32) == 0o100000u32 && (mode & 0o4000u32) == 0u32 && (mode & 0o2010u32) != 0o2010u32
}

fn may_linkat(v: &Arc<Vfs>, l: Loc) -> Result<(), i32> {
    if PROTECTED_HARDLINKS.load() == 0 {
        return Ok(());
    }
    let a = v.stat(l)?;
    if a.uid == crate::perm::current().fsuid || crate::perm::capable_wrt_inode(&a, crate::perm::CAP_FOWNER) {
        return Ok(());
    }
    let safe = safe_hardlink_mode(a.mode)
        && crate::perm::check_loc(&v.fs(l), l.ino, &a, vfs::MAY_READ | vfs::MAY_WRITE).is_ok();
    if safe { Ok(()) } else { Err(EPERM) }
}

pub(crate) fn parent_key_from_path(v: &Vfs, path: &str) -> Option<((usize, u64), String)> {
    let (dir, name) = split_parent_dir_name(path)?;
    match v.resolve(v.root(), &dir, true) {
        Ok(dl) => Some(((v.fs_id(dl), dl.ino), name)),
        Err(_) => None,
    }
}

pub(crate) fn notify_parent(v: &Arc<Vfs>, b: Loc, p: &str, mask: u32) {
    let want_in = crate::anon::has_inotify_watches();
    let want_dn = crate::anon::has_dnotify_watches();
    let want_fan = crate::fanotify::has_marks();
    if !want_in && !want_dn && !want_fan { return; }
    if let Ok((dl, name)) = v.resolve_parent(b, p) {
        if !vfs::vops::str_eq(&name, ".") && !vfs::vops::str_eq(&name, "..") {
            let dk = (v.fs_id(dl), dl.ino);
            if want_in { crate::anon::inotify_notify_loc(dk, &name, mask); }
            if want_dn && (mask & 0x100 != 0) {
                crate::anon::dnotify_notify(dk, crate::anon::DN_CREATE);
            }
            if want_fan && (mask & 0x100 != 0) {
                let is_dir = mask & 0x4000_0000 != 0;
                let child_ino = match v.resolve(b, p, false) {
                    Ok(cl) => cl.ino,
                    Err(_) => 0,
                };
                if child_ino != 0 {
                    crate::fanotify::record_live_name(v.fs_id(dl), child_ino, dl.ino, &name);
                }
                crate::fanotify::notify_dirent(v, dl, child_ino, &name, crate::fanotify::FAN_CREATE, is_dir);
            }
        }
    }
}

pub(crate) fn notify_attrib(v: &Arc<Vfs>, par: &Option<(Loc, String)>, l: Loc, is_dir: bool, ev: u32) {
    let want_dn = crate::anon::has_dnotify_watches();
    let want_fan = crate::fanotify::has_marks();
    if !want_dn && !want_fan { return; }
    let tk = (v.fs_id(l), l.ino);
    if want_dn {
        if let Some((dl, _)) = par {
            let dk = (v.fs_id(*dl), dl.ino);
            crate::anon::dnotify_notify(dk, ev);
            if is_dir && tk != dk {
                crate::anon::dnotify_notify(tk, ev);
            }
        } else if is_dir {
            crate::anon::dnotify_notify(tk, ev);
        }
    }
    if want_fan {
        let fan_mask = if ev & crate::anon::DN_MODIFY != 0 {
            crate::fanotify::FAN_MODIFY
        } else {
            crate::fanotify::FAN_ATTRIB
        };
        let fan_par = match par {
            Some((d, nm)) => Some((d.ino, nm.clone())),
            None => crate::fanotify::lookup_live_name(v.fs_id(l), l.ino),
        };
        crate::fanotify::notify_file(v, l, fan_par, fan_mask, is_dir);
    }
}

pub(crate) fn notify_file_event(f: &File, mask: u32) {
    let mut in_gen = 0u64;
    let want_in = if crate::anon::has_inotify_mask(mask) {
        in_gen = crate::anon::INOTIFY_GEN.load();
        f.inotify_clean_gen.load_relaxed() != in_gen
    } else {
        false
    };
    let want_dn = crate::anon::has_dnotify_watches();
    let want_fan = crate::fanotify::has_marks() && !f.no_fanotify.load_relaxed();
    if (!want_in && !want_dn && !want_fan) || f.is_path() {
        return;
    }
    if let Kind::Inode { ns, fs, loc } = &f.kind {
        let mut parent_key: Option<(usize, u64)> = {
            let g = f.parent_inotify.lock_irqsave();
            match &*g {
                Some((k, _, _)) => Some(*k),
                None => None,
            }
        };
        if parent_key.is_none() {
            if let Some(p) = &f.path {
                if let Some((dk, name)) = parent_key_from_path(ns, p) {
                    let is_d = match ns.stat(*loc) {
                        Ok(a) => vfs::is_dir(a.mode),
                        Err(_) => false,
                    };
                    *f.parent_inotify.lock_irqsave() = Some((dk, name, is_d));
                    parent_key = Some(dk);
                }
            }
        }
        let fs_id = fs.sb_id();
        let tkey = (fs_id, loc.ino);
        let match_in = want_in && crate::anon::inotify_may_match(tkey, parent_key, mask);
        if !match_in && !want_dn && !want_fan {
            if want_in && !crate::anon::inotify_may_match(tkey, parent_key, 0x0fff_ffffu32) {
                f.inotify_clean_gen.store_relaxed(in_gen);
            }
            return;
        }
        let parent = f.parent_inotify.lock_irqsave().clone();
        let is_dir = match &parent {
            Some(x) => x.2,
            None => match fs.getattr(loc.ino) {
                Ok(a) => vfs::is_dir(a.mode),
                Err(_) => false,
            },
        };
        if want_dn {
            let mut dn = 0u32;
            if mask & 0x1 != 0 { dn |= crate::anon::DN_ACCESS; }
            if mask & 0x2 != 0 { dn |= crate::anon::DN_MODIFY; }
            if mask & 0x4 != 0 { dn |= crate::anon::DN_ATTRIB; }
            if dn != 0 {
                if let Some((dk, _, _)) = &parent {
                    crate::anon::dnotify_notify(*dk, dn);
                }
                if is_dir && (dn & crate::anon::DN_ATTRIB != 0) {
                    crate::anon::dnotify_notify(tkey, crate::anon::DN_ATTRIB);
                }
            }
        }
        if match_in {
            let unlinked = match fs.getattr(loc.ino) {
                Ok(a) => a.nlink == 0,
                Err(_) => true,
            };
            let par_nm: &str = match &parent {
                Some((_, n, _)) => n.as_str(),
                None => "",
            };
            crate::anon::inotify_notify_pair_unlinked(
                parent_key,
                tkey,
                par_nm,
                mask,
                is_dir,
                0,
                unlinked,
            );
        }
        if want_fan {
            let mut fan_mask = 0u64;
            if mask & 0x1 != 0 { fan_mask |= crate::fanotify::FAN_ACCESS; }
            if mask & 0x2 != 0 { fan_mask |= crate::fanotify::FAN_MODIFY; }
            if (mask & 0x4 != 0) && (mask & 0x2 == 0) { fan_mask |= crate::fanotify::FAN_ATTRIB; }
            if fan_mask != 0 {
                let par_opt = match crate::fanotify::lookup_live_name(fs_id, loc.ino) {
                    Some(v) => Some(v),
                    None => match &parent {
                        Some(((_, dino), nm, _)) => Some((*dino, nm.clone())),
                        None => None,
                    },
                };
                crate::fanotify::notify_file(ns, *loc, par_opt, fan_mask, is_dir);
            }
        }
    }
}

pub(crate) fn ll_path_resolved(v: &Vfs, b: Loc, p: &str, follow_last: bool) -> Option<String> {
    if !crate::landlock::has_rules() { return None; }
    if let Ok(loc) = v.resolve(b, p, follow_last) {
        if let Ok(canon) = v.path_of(loc) {
            return Some(canon);
        }
    }
    let mut cur_b = b;
    let mut cur_p = String::from(p);
    if follow_last {
        let mut depth: usize = 0;
        while depth < 40
            decreases 40usize - depth,
        {
            if let Ok(loc) = v.resolve(cur_b, &cur_p, true) {
                if let Ok(canon) = v.path_of(loc) {
                    return Some(canon);
                }
            }
            if let Ok(sl) = v.resolve(cur_b, &cur_p, false) {
                if let Ok(st) = v.stat(sl) {
                    if vfs::is_lnk(st.mode) {
                        if let Ok(target) = v.fs(sl).readlink(sl.ino) {
                            if vfs::vops::str_starts_with(&target, "/") {
                                cur_b = v.root();
                                cur_p = target;
                            } else if let Ok((pdir, _)) = v.resolve_parent(cur_b, &cur_p) {
                                cur_b = pdir;
                                cur_p = target;
                            } else {
                                break;
                            }
                            depth += 1;
                            continue;
                        }
                    }
                }
            }
            break;
        }
    }
    let (eff_b, eff_p): (Loc, &str) = if follow_last { (cur_b, &cur_p) } else { (b, p) };
    if let Ok((pdir, leaf)) = v.resolve_parent(eff_b, eff_p) {
        if !leaf.is_empty() && !vfs::vops::str_eq(&leaf, ".") && !vfs::vops::str_eq(&leaf, "..") {
            if let Ok(pd) = v.path_of(pdir) {
                let raw = join_slash_path(&pd, &leaf);
                return Some(crate::landlock::normalize_abs_path(&raw));
            }
        }
    }
    let raw = if vfs::vops::str_starts_with(eff_p, "/") {
        String::from(eff_p)
    } else {
        let bp = match v.path_of(eff_b) {
            Ok(s) => s,
            Err(_) => String::from("/"),
        };
        join_slash_path(&bp, eff_p)
    };
    Some(crate::landlock::normalize_abs_path(&raw))
}

pub(crate) fn open_ll_access(flags: u32, with_create: bool) -> u64 {
    if flags & O_PATH != 0 { return 0; }
    let mut acc = 0u64;
    if with_create { acc |= crate::landlock::LANDLOCK_ACCESS_FS_MAKE_REG; }
    if flags & O_DIRECTORY != 0 {
        acc |= crate::landlock::LANDLOCK_ACCESS_FS_READ_DIR;
    } else {
        let rm = flags & O_ACCMODE;
        if rm == O_RDONLY || rm == process::O_RDWR { acc |= crate::landlock::LANDLOCK_ACCESS_FS_READ_FILE; }
        if rm == O_WRONLY || rm == process::O_RDWR { acc |= crate::landlock::LANDLOCK_ACCESS_FS_WRITE_FILE; }
        if flags & O_TRUNC != 0 { acc |= crate::landlock::LANDLOCK_ACCESS_FS_TRUNCATE; }
    }
    acc
}

pub(crate) fn ll_make_bit(mode: u32) -> u64 {
    match mode & vfs::S_IFMT {
        vfs::S_IFDIR => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_DIR,
        vfs::S_IFCHR => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_CHAR,
        vfs::S_IFBLK => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_BLOCK,
        vfs::S_IFIFO => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_FIFO,
        vfs::S_IFSOCK => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_SOCK,
        vfs::S_IFLNK => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_SYM,
        vfs::S_IFREG => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_REG,
        _ => 0,
    }
}

pub(crate) fn ll_remove_bit(mode: u32) -> u64 {
    if vfs::is_dir(mode) {
        crate::landlock::LANDLOCK_ACCESS_FS_REMOVE_DIR
    } else {
        crate::landlock::LANDLOCK_ACCESS_FS_REMOVE_FILE
    }
}

// ---- open, read, write ------------------------------------------------------------

pub(crate) fn sys_openat(dirfd: i32, path: u64, flags: u32, mode: u32) -> (res: R)
    ensures
        (crate::uaccess::spec_untagged_user_va(path) == 0u64 || crate::uaccess::spec_untagged_user_va(path) >= crate::uaccess::USER_TOP) ==> res.is_err(),
{
    // build_open_how(): O_PATH beats everything else but O_PATH_FLAGS.
    let flags = if flags & O_PATH != 0 { flags & (O_PATH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC) } else { flags };
    sys_openat_ex(dirfd, path, flags, mode, 0)
}

pub(crate) fn sys_openat_ex(dirfd: i32, path: u64, flags: u32, mode: u32, resolve: u64) -> (res: R)
    ensures
        (crate::uaccess::spec_untagged_user_va(path) == 0u64 || crate::uaccess::spec_untagged_user_va(path) >= crate::uaccess::USER_TOP) ==> res.is_err(),
{
    const O_NOATIME_FAST: u32 = 0o1000000;
    if resolve == 0
        && ((flags & O_CREAT) == 0 || (flags & (O_EXCL | O_DIRECTORY)) == 0)
        && (flags & (ABI_O_TMPFILE_BIT | O_TRUNC | O_PATH | O_NOATIME_FAST)) == 0
        && crate::sched::current_can_walk_same_fs()
        && !crate::landlock::is_active()
        && !crate::selinux::is_enforcing()
        && crate::selinux::current_fscreate().is_none()
        && !crate::anon::has_dnotify_watches()
        && !crate::fanotify::has_marks()
    {
        let mut pbuf = [0u8; 256];
        if let Some(p_str) = crate::uaccess::read_cstr_buf(path, &mut pbuf, PATH_MAX)? {
            if p_str.is_empty() {
                return Err(ENOENT);
            }
            let is_abs = vfs::vops::str_starts_with(p_str, "/");
            let mut dir_path_opt: Option<String> = None;
            let start_loc_opt: Option<Option<Loc>> = if is_abs {
                Some(None)
            } else if dirfd == AT_FDCWD {
                match crate::sched::current_cwd_fast() {
                    Some(cwd) => Some(Some(cwd)),
                    None => None,
                }
            } else if dirfd >= 0 {
                match crate::sched::current_file_fast(dirfd) {
                    Some(Ok(f)) => match &f.kind {
                        Kind::Inode { loc, .. } => {
                            dir_path_opt = f.path.clone();
                            Some(Some(*loc))
                        }
                        _ => None,
                    },
                    _ => None,
                }
            } else {
                None
            };
            if let Some(start_loc) = start_loc_opt {
                if let Some(v) = crate::sched::init_vfs_ref() {
                    let follow_final = (flags & O_NOFOLLOW) == 0;
                    match v.walk_same_fs_try(start_loc, p_str, true, follow_final) {
                        Some(Err(e)) => {
                            if (flags & O_CREAT) == 0 || e != ENOENT {
                                crate::trace::on_openat(dirfd, p_str, flags, mode);
                                return Err(e);
                            }
                        }
                        Some(Ok((loc, hit, fs, fs_id, is_ro, _dev))) => {
                            let in_gen = crate::anon::INOTIFY_GEN.load();
                            let want_inotify = crate::anon::has_inotify_watches()
                                && crate::anon::inotify_may_match(
                                    (fs_id, loc.ino),
                                    if hit.parent_ino != 0 { Some((fs_id, hit.parent_ino)) } else { None },
                                    0x3f,
                                );
                            // The fast path keeps the name as written for
                            // /proc/<pid>/fd, so it is taken only when that
                            // is the resolved path: no symlink followed and
                            // no `.`, `..` or empty component. Otherwise the
                            // slow path resolves the name.
                            // /proc/self/<file> is resolved right here: its one
                            // symlink reads as the caller's pid.
                            let self_name = if hit.self_pid != 0 && !want_inotify && path_bytes_plain(p_str.as_bytes()) {
                                proc_self_resolved(p_str, hit.self_pid)
                            } else {
                                None
                            };
                            let name_plain = self_name.is_some() || (!hit.symlinks_followed
                                && (vfs::vops::str_eq(p_str, ".") || path_bytes_plain(p_str.as_bytes())));
                            if (want_inotify && hit.symlinks_followed) || !name_plain {
                                fs.release(loc.ino);
                            } else {
                                crate::trace::on_openat(dirfd, p_str, flags, mode);
                                let a = hit.attr;
                                if flags & O_DIRECTORY != 0 && !vfs::is_dir(a.mode) {
                                    fs.release(loc.ino);
                                    return Err(ENOTDIR);
                                }
                                if !follow_final && vfs::is_lnk(a.mode) {
                                    fs.release(loc.ino);
                                    return Err(ELOOP);
                                }
                                if vfs::is_dir(a.mode) && ((flags & O_ACCMODE != O_RDONLY) || (flags & O_CREAT != 0)) {
                                    fs.release(loc.ino);
                                    return Err(EISDIR);
                                }
                                if vfs::is_dir(a.mode) && (flags & O_DIRECT) != 0 {
                                    fs.release(loc.ino);
                                    return Err(EINVAL);
                                }
                                let mask = open_perm_mask(flags);
                                let fmt = a.mode & vfs::S_IFMT;
                                if mask & vfs::MAY_WRITE != 0 && is_ro && (fmt == vfs::S_IFREG || fmt == vfs::S_IFDIR) {
                                    fs.release(loc.ino);
                                    return Err(EROFS);
                                }
                                let ifl = if hit.iflags != 0 {
                                    hit.iflags
                                } else if FSVERITY_ACTIVE.load_relaxed() || INODE_FLAGS_MAP_ACTIVE.load_relaxed() {
                                    inode_flags(v, loc)
                                } else {
                                    0
                                };
                                if (ifl & (FS_IMMUTABLE_FL | FS_VERITY_FL)) != 0 && (flags & O_ACCMODE != O_RDONLY) {
                                    fs.release(loc.ino);
                                    return Err(if ifl & FS_VERITY_FL != 0 { EACCES } else { EPERM });
                                }
                                if ifl & FS_APPEND_FL != 0 && (flags & O_ACCMODE != O_RDONLY && flags & O_APPEND == 0) {
                                    fs.release(loc.ino);
                                    return Err(EPERM);
                                }
                                if mask & vfs::MAY_WRITE != 0 && fmt == vfs::S_IFREG && usermm::text_busy(&fs, loc.ino) {
                                    fs.release(loc.ino);
                                    return Err(ETXTBSY);
                                }
                                let perm_res = if !fs.default_permissions() {
                                    Ok(())
                                } else if hit.has_xattrs {
                                    crate::perm::check_loc(&fs, loc.ino, &a, mask)
                                } else {
                                    crate::perm::check_fast_current(&a, mask)
                                };
                                if let Err(e) = perm_res {
                                    fs.release(loc.ino);
                                    return Err(e);
                                }
                                if fmt == vfs::S_IFREG && crate::locks::LEASES_ACTIVE.load_relaxed() {
                                    let want_write = flags & O_ACCMODE != O_RDONLY;
                                    if let Err(e) = crate::locks::break_leases((fs_id, loc.ino), want_write, flags & O_NONBLOCK != 0) {
                                        fs.release(loc.ino);
                                        return Err(e);
                                    }
                                }
                                let res_name: &str = match &self_name {
                                    Some(s) => s.as_str(),
                                    None => p_str,
                                };
                                let fast_path_str = if is_abs {
                                    Some(String::from(res_name))
                                } else if let Some(dp) = dir_path_opt {
                                    if vfs::vops::str_eq(p_str, ".") {
                                        Some(dp)
                                    } else {
                                        Some(join_slash_path(&dp, res_name))
                                    }
                                } else {
                                    // Relative to the working directory (or
                                    // to a descriptor with no recorded path).
                                    match start_loc {
                                        Some(dir) => match v.path_of(dir) {
                                            Ok(dp) => {
                                                if vfs::vops::str_eq(p_str, ".") {
                                                    Some(dp)
                                                } else {
                                                    Some(join_slash_path(&dp, res_name))
                                                }
                                            }
                                            Err(_) => None,
                                        },
                                        None => None,
                                    }
                                };
                                let parent_inotify = if want_inotify {
                                    let pb = p_str.as_bytes();
                                    let mut bstart = pb.len();
                                    while bstart > 0 && pb[bstart - 1] != b'/'
                                        invariant 0 <= bstart <= pb@.len(),
                                        decreases bstart,
                                    {
                                        bstart -= 1;
                                    }
                                    let base_name = match vfs::vops::str_subslice(p_str, bstart, pb.len()) {
                                        Some(s) => s,
                                        None => "",
                                    };
                                    let par_k = (fs_id, hit.parent_ino);
                                    let is_d = vfs::is_dir(a.mode);
                                    crate::anon::inotify_notify_pair(Some(par_k), (fs_id, loc.ino), base_name, 0x20, is_d, 0);
                                    Some((par_k, String::from(base_name), is_d))
                                } else {
                                    None
                                };
                                let f = File::new_fast_inode(
                                    crate::storage::init_ns(),
                                    loc,
                                    fs,
                                    open_f_flags(open_keep_flags(flags, false)),
                                    fast_path_str,
                                    true,
                                    parent_inotify,
                                    false,
                                );
                                if !want_inotify
                                    && hit.parent_ino != 0
                                    && (!crate::anon::has_inotify_watches()
                                        || !crate::anon::inotify_may_match((fs_id, loc.ino), Some((fs_id, hit.parent_ino)), 0x0fff_ffffu32))
                                {
                                    f.inotify_clean_gen.store_relaxed(in_gen);
                                }
                                return install_fast(f, flags & O_CLOEXEC != 0);
                            }
                        }
                        None => {}
                    }
                }
            }
        }
    }
    if resolve == 0
        && (flags & O_CREAT) != 0
        && (flags & (ABI_O_TMPFILE_BIT | O_PATH | O_NOATIME_FAST | O_DIRECTORY)) == 0
        && crate::sched::current_can_walk_same_fs()
        && !crate::landlock::is_active()
        && !crate::selinux::is_enforcing()
        && crate::selinux::current_fscreate().is_none()
        && !crate::anon::has_dnotify_watches()
        && !crate::fanotify::has_marks()
        && !crate::pstore_quota::QUOTA_ACTIVE.load_relaxed()
        && !DEFAULT_ACL_ACTIVE.load_relaxed()
        && !INODE_FLAGS_MAP_ACTIVE.load_relaxed()
        && !FSVERITY_ACTIVE.load_relaxed()
        && !TMPFILE_EXCL_ACTIVE.load_relaxed()
        && !vfs::HAS_ANY_IDMAP.load_relaxed()
    {
        let mut pbuf = [0u8; 256];
        if let Some(p_str) = crate::uaccess::read_cstr_buf(path, &mut pbuf, PATH_MAX)? {
            let pb = p_str.as_bytes();
            let plen = pb.len();
            if plen > 0 && pb[plen - 1] != b'/' {
                let mut bstart = plen;
                while bstart > 0 && pb[bstart - 1] != b'/'
                    invariant 0 <= bstart <= plen == pb@.len(),
                    decreases bstart,
                {
                    bstart -= 1;
                }
                let base_name = match vfs::vops::str_subslice(p_str, bstart, plen) {
                    Some(s) => s,
                    None => "",
                };
                let is_abs = pb[0] == b'/';
                if (!is_abs || bstart > 0)
                    && !base_name.is_empty()
                    && base_name.len() <= 255
                    && !vfs::vops::str_eq(base_name, ".")
                    && !vfs::vops::str_eq(base_name, "..")
                {
                    let parent_str = if bstart == 0 {
                        "."
                    } else if is_abs && bstart == 1 {
                        "/"
                    } else {
                        match vfs::vops::str_subslice(p_str, 0, bstart - 1) {
                            Some(s) => s,
                            None => "",
                        }
                    };
                    if !parent_str.is_empty() {
                        let mut dir_path_opt: Option<String> = None;
                        let start_loc_opt: Option<Option<Loc>> = if is_abs {
                            Some(None)
                        } else if dirfd == AT_FDCWD {
                            match crate::sched::current_cwd_fast() {
                                Some(cwd) => Some(Some(cwd)),
                                None => None,
                            }
                        } else if dirfd >= 0 {
                            match crate::sched::current_file_fast(dirfd) {
                                Some(Ok(f)) => match &f.kind {
                                    Kind::Inode { loc, .. } => {
                                        dir_path_opt = f.path.clone();
                                        Some(Some(*loc))
                                    }
                                    _ => None,
                                },
                                _ => None,
                            }
                        } else {
                            None
                        };
                        if let Some(start_loc) = start_loc_opt {
                            if let Some(v) = crate::sched::init_vfs_ref() {
                                match v.walk_same_fs_try(start_loc, parent_str, false, true) {
                                    Some(Err(e)) => {
                                        crate::trace::on_openat(dirfd, p_str, flags, mode);
                                        return Err(e);
                                    }
                                    Some(Ok((dir_loc, dir_hit, fs, fs_id, is_ro, _dev))) => {
                                        let in_gen = crate::anon::INOTIFY_GEN.load();
                                        if !is_ro
                                            && vfs::is_dir(dir_hit.attr.mode)
                                            && !dir_hit.has_xattrs
                                            && (dir_hit.attr.mode & vfs::S_ISGID) == 0
                                            && (dir_hit.iflags & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL)) == 0
                                            && !(crate::anon::has_inotify_watches()
                                                && crate::anon::inotify_may_match((fs_id, dir_loc.ino), None, 0x100 | 0x20))
                                        {
                                            if fs.default_permissions() {
                                                if let Err(e) = crate::perm::check_fast_current(&dir_hit.attr, vfs::MAY_WRITE | vfs::MAY_EXEC) {
                                                    crate::trace::on_openat(dirfd, p_str, flags, mode);
                                                    return Err(e);
                                                }
                                            }
                                            let umask = crate::sched::current_umask_fast();
                                            let new_mode = open_masked_mode(mode, umask);
                                            if (new_mode & vfs::S_ISGID) == 0 {
                                                match fs.create_open(dir_loc.ino, base_name, vfs::S_IFREG | new_mode, 0) {
                                                    Ok(ino) => {
                                                        let loc = Loc { mnt: dir_loc.mnt, ino };
                                                        let fsuid = crate::sched::current_cred_fsuid_fast();
                                                        let fsgid = crate::sched::current_cred_fsgid_fast();
                                                        if fs.default_permissions() && (fsuid != 0 || fsgid != 0) {
                                                            let _ = fs.setattr(
                                                                ino,
                                                                &vfs::SetAttr {
                                                                    uid: Some(fsuid),
                                                                    gid: Some(fsgid),
                                                                    ..Default::default()
                                                                },
                                                            );
                                                        }
                                                        if XATTRS_ACTIVE.load_relaxed() && !vfs::vops::str_eq(fs.name(), "ext4") {
                                                            clear_xattrs_key((fs_id, ino));
                                                        }
                                                        v.invalidate_dcache_if_nonempty(fs_id, dir_loc.ino, base_name);
                                                        if usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0
                                                            && usermm::pc_inode_maybe_cached(fs_id, ino)
                                                        {
                                                            usermm::page_cache_truncate(&fs, ino, 0);
                                                        }
                                                        crate::trace::on_openat(dirfd, p_str, flags, mode);
                                                        // The name as written when it is the resolved
                                                        // path, else the directory's path and the name.
                                                        let written_ok = !dir_hit.symlinks_followed
                                                            && path_bytes_plain(p_str.as_bytes());
                                                        let joined = if !written_ok {
                                                            None
                                                        } else if is_abs {
                                                            Some(String::from(p_str))
                                                        } else {
                                                            match dir_path_opt {
                                                                Some(dp) => Some(join_slash_path(&dp, p_str)),
                                                                None => None,
                                                            }
                                                        };
                                                        let fast_path_str = if joined.is_some() {
                                                            joined
                                                        } else {
                                                            match v.path_of(dir_loc) {
                                                                Ok(dp) => Some(join_slash_path(&dp, base_name)),
                                                                Err(_) => None,
                                                            }
                                                        };
                                                        let f = File::new_fast_inode(
                                                            crate::storage::init_ns(),
                                                            loc,
                                                            fs,
                                                            open_f_flags(open_keep_flags(flags, false)),
                                                            fast_path_str,
                                                            true,
                                                            None,
                                                            true,
                                                        );
                                                        if !crate::anon::has_inotify_watches()
                                                            || !crate::anon::inotify_may_match((fs_id, ino), Some((fs_id, dir_loc.ino)), 0x0fff_ffffu32)
                                                        {
                                                            f.inotify_clean_gen.store_relaxed(in_gen);
                                                        }
                                                        return install_fast(f, flags & O_CLOEXEC != 0);
                                                    }
                                                    Err(e) => {
                                                        if e != EEXIST || (flags & O_EXCL) != 0 {
                                                            crate::trace::on_openat(dirfd, p_str, flags, mode);
                                                            return Err(e);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    None => {}
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let p = path_arg(path)?;
    crate::trace::on_openat(dirfd, &p, flags, mode);
    let v = ns();
    let umask = match current_process() {
        Some(x) => x.fs.lock_irqsave().umask,
        None => 0o022,
    };
    let b = if resolve & (RESOLVE_BENEATH_FLAG | RESOLVE_IN_ROOT_FLAG) != 0 { base(dirfd)? } else { base_for(dirfd, &p)? };
    let f = do_open_path_file(&v, b, &p, flags, mode, resolve, umask)?;
    install(f, flags & O_CLOEXEC != 0)
}

pub(crate) fn do_open_path_file(
    v: &Arc<Vfs>,
    b: Loc,
    p: &str,
    flags: u32,
    mode: u32,
    resolve: u64,
    umask: u32,
) -> Result<Shared<File>, i32> {
    if flags & ABI_O_TMPFILE_BIT != 0 {
        validate_open_tmpfile_flags(flags)?;
        if resolve & (RESOLVE_BENEATH_FLAG | RESOLVE_IN_ROOT_FLAG) == 0 {
            if let Some(lp) = ll_path_resolved(v, b, p, flags & O_NOFOLLOW == 0) {
                crate::landlock::check_path(&lp, crate::landlock::LANDLOCK_ACCESS_FS_MAKE_REG)?;
            }
        }
        let (dir_loc, _, _) = v.open_with_info_resolve(b, p, None, false, flags & O_NOFOLLOW == 0, resolve)?;
        if crate::landlock::has_rules() {
            if let Ok(canon_dir) = v.path_of(dir_loc) {
                crate::landlock::check_path(&canon_dir, crate::landlock::LANDLOCK_ACCESS_FS_MAKE_REG)?;
            }
        }
        let dir_attr = v.stat(dir_loc)?;
        if !vfs::is_dir(dir_attr.mode) {
            return Err(ENOTDIR);
        }
        if v.is_ro(dir_loc) {
            return Err(EROFS);
        }
        if v.fs(dir_loc).default_permissions() {
            crate::perm::check_loc(&v.fs(dir_loc), dir_loc.ino, &dir_attr, vfs::MAY_WRITE | vfs::MAY_EXEC)?;
        }
        let mut new_mode = open_masked_mode(mode, umask);
        let ino = v.fs(dir_loc).create_tmpfile(dir_loc.ino, vfs::S_IFREG | new_mode)?;
        usermm::page_cache_truncate(&v.fs(dir_loc), ino, 0);
        let loc = Loc { mnt: dir_loc.mnt, ino };
        let c = crate::perm::current();
        let gid = if dir_attr.mode & vfs::S_ISGID != 0 { dir_attr.gid } else { c.fsgid };
        if new_mode & vfs::S_ISGID != 0 && !c.in_group(gid) {
            let tmp_a = vfs::Attr { uid: c.fsuid, gid, ..dir_attr };
            if !crate::perm::capable_wrt_inode(&tmp_a, crate::perm::CAP_FSETID) {
                new_mode &= !vfs::S_ISGID;
            }
        }
        let _ = v.fs(loc).setattr(ino, &vfs::SetAttr { uid: Some(c.fsuid), gid: Some(gid), mode: Some(new_mode), ..Default::default() });
        let key = (v.fs_id(loc), ino);
        clear_xattrs_key(key);
        clear_inode_flags(key);
        if flags & O_EXCL != 0 {
            TMPFILE_EXCL_ACTIVE.store(true);
            TMPFILE_EXCL.lock_irqsave().insert(key);
        } else if TMPFILE_EXCL_ACTIVE.load_relaxed() {
            TMPFILE_EXCL.lock_irqsave().remove(&key);
        }
        let mut nm = String::from("/#");
        vfs::vops::push_dec_u64(&mut nm, ino);
        nm.push_str(" (deleted)");
        // f_flags keeps O_TMPFILE (__O_TMPFILE|O_DIRECTORY) for F_GETFL; nothing
        // reads O_DIRECTORY back from a file's flags.
        let f = File::new_full(
            Kind::Inode { ns: v.clone(), loc, fs: v.fs(loc) },
            open_f_flags(open_keep_flags(flags, true)) | ABI_O_TMPFILE_BIT | O_DIRECTORY,
            Some(nm),
            true,
            None,
        );
        if flags & O_EXCL != 0 {
            f.tmpfile_excl.store(true);
        }
        return Ok(f);
    }
    let create = if flags & O_CREAT != 0 { Some(open_masked_mode(mode, umask)) } else { None };
    let mut ll_trunc_denied = false;
    let mut ll_ioctl_dev_denied = false;
    let follow_open = flags & O_NOFOLLOW == 0 && !(flags & O_CREAT != 0 && flags & O_EXCL != 0);
    if resolve & (RESOLVE_BENEATH_FLAG | RESOLVE_IN_ROOT_FLAG) == 0 {
        if let Some(lp) = ll_path_resolved(v, b, p, follow_open) {
            let acc = open_ll_access(flags, create.is_some());
            crate::landlock::check_path(&lp, acc)?;
        }
    }
    let want_path_open = true;
    let (l, resolved_path, open_parent, created) = {
        let mut attempts = 0u32;
        let open_res;
        loop
            invariant
                attempts <= 16u32,
            decreases 16u32 - attempts,
        {
            match v.open_with_info_parent_resolve_opt(b, p, create, flags & O_EXCL != 0, flags & O_NOFOLLOW == 0, resolve, want_path_open) {
                Ok(res) => {
                    open_res = res;
                    break;
                }
                Err(e) if e == EEXIST && create.is_some() && flags & O_EXCL == 0 && attempts < 16 => {
                    attempts += 1;
                }
                Err(e) => return Err(e),
            }
        }
        open_res
    };
    let existed = !created;
    let a = v.stat(l)?;
    let prev_size = a.size;
    let fs_arc = v.fs(l);
    let fs_id = v.fs_id(l);
    if crate::landlock::has_rules() && flags & O_PATH == 0 {
        let canon_l = match v.path_of(l) {
            Ok(cp) => cp,
            Err(_) => match &resolved_path {
                Some(rp) => crate::landlock::normalize_abs_path(rp),
                None => String::from("/"),
            },
        };
        let post_acc = open_ll_access(flags, created);
        crate::landlock::check_path(&canon_l, post_acc)?;
        if flags & O_DIRECTORY == 0 && flags & O_TRUNC == 0 {
            ll_trunc_denied = crate::landlock::check_path(&canon_l, crate::landlock::LANDLOCK_ACCESS_FS_TRUNCATE).is_err();
        }
        if matches!(a.mode & vfs::S_IFMT, vfs::S_IFCHR | vfs::S_IFBLK) {
            ll_ioctl_dev_denied = crate::landlock::check_path(&canon_l, crate::landlock::LANDLOCK_ACCESS_FS_IOCTL_DEV).is_err();
        }
    }
    // do_open(): LOOKUP_DIRECTORY (ENOTDIR) is checked before may_open()'s ELOOP.
    if flags & O_DIRECTORY != 0 && !vfs::is_dir(a.mode) { return Err(ENOTDIR); }
    if flags & O_NOFOLLOW != 0 && vfs::is_lnk(a.mode) && flags & O_PATH == 0 { return Err(ELOOP); }
    if vfs::is_dir(a.mode) && (flags & O_ACCMODE != O_RDONLY || (existed && flags & O_CREAT != 0) || flags & O_TRUNC != 0) { return Err(EISDIR); }
    if vfs::is_dir(a.mode) && flags & O_DIRECT != 0 && flags & O_PATH == 0 { return Err(EINVAL); }
    if existed && flags & O_PATH == 0 {
        const O_NOATIME: u32 = 0o1000000;
        if flags & O_NOATIME != 0 && crate::perm::owner_or_capable(&a).is_err() {
            return Err(EPERM);
        }
        let mask = open_perm_mask(flags);
        let fmt = a.mode & vfs::S_IFMT;
        if mask & vfs::MAY_WRITE != 0 && v.is_ro(l) && (fmt == vfs::S_IFREG || fmt == vfs::S_IFDIR || fmt == vfs::S_IFLNK) { return Err(EROFS); }
        let ifl = inode_flags(v, l);
        if (ifl & (FS_IMMUTABLE_FL | FS_VERITY_FL)) != 0 && (flags & O_ACCMODE != O_RDONLY || flags & O_TRUNC != 0) {
            return Err(if ifl & FS_VERITY_FL != 0 { EACCES } else { EPERM });
        }
        if ifl & FS_APPEND_FL != 0 && ((flags & O_ACCMODE != O_RDONLY && flags & O_APPEND == 0) || flags & O_TRUNC != 0) { return Err(EPERM); }
        if mask & vfs::MAY_WRITE != 0 && fmt == vfs::S_IFREG && usermm::text_busy(&fs_arc, l.ino) { return Err(ETXTBSY); }
        if !vfs::is_lnk(a.mode) && fs_arc.default_permissions() { crate::perm::check_loc(&fs_arc, l.ino, &a, mask)?; }
        crate::procfs::check_open_perm(fs_arc.name(), l.ino)?;
        if crate::selinux::is_enforcing() && !vfs::is_lnk(a.mode) && !vfs::vops::str_eq(fs_arc.name(), "selinuxfs") {
            let mut req_perm = crate::selinux::FILE_PERM_OPEN;
            if flags & O_ACCMODE != O_WRONLY {
                req_perm |= crate::selinux::FILE_PERM_READ;
            }
            if flags & O_ACCMODE != O_RDONLY {
                req_perm |= crate::selinux::FILE_PERM_WRITE;
            }
            let src_ctx = crate::selinux::current_proc_ctx();
            let dst_ctx = selinux_inode_ctx(v, l);
            let kclass = if crate::selinux::is_binary_policy_loaded() {
                match fmt {
                    vfs::S_IFDIR => crate::selinux::SECCLASS_DIR,
                    vfs::S_IFCHR => crate::selinux::SECCLASS_CHR_FILE,
                    vfs::S_IFBLK => crate::selinux::SECCLASS_BLK_FILE,
                    vfs::S_IFSOCK => crate::selinux::SECCLASS_SOCK_FILE,
                    vfs::S_IFIFO => crate::selinux::SECCLASS_FIFO_FILE,
                    _ => crate::selinux::SECCLASS_FILE,
                }
            } else {
                crate::selinux::SECCLASS_FILE
            };
            crate::selinux::check_access_ctx(src_ctx.as_str(), dst_ctx.as_str(), kclass, req_perm)?;
        }
    }
    if created {
        if crate::pstore_quota::QUOTA_ACTIVE.load_relaxed() {
            let cur = crate::perm::current();
            if let Err(e) = crate::pstore_quota::quota_check_inode(fs_id as u64, cur.uid, cur.gid) {
                if let Some((dl, ref nm)) = open_parent {
                    let _ = v.unlink(dl, nm.as_str());
                }
                return Err(e);
            }
        }
        if XATTRS_ACTIVE.load_relaxed() || INODE_FLAGS_ACTIVE.load_relaxed() || TMPFILE_EXCL_ACTIVE.load_relaxed() {
            let key = (fs_id, l.ino);
            clear_xattrs_key(key);
            clear_inode_flags(key);
            if TMPFILE_EXCL_ACTIVE.load_relaxed() {
                TMPFILE_EXCL.lock_irqsave().remove(&key);
            }
        }
        if usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0 && usermm::pc_inode_maybe_cached(fs_id, l.ino) {
            usermm::page_cache_truncate(&fs_arc, l.ino, 0);
        }
        let acl_applied = if XATTRS_ACTIVE.load_relaxed() || DEFAULT_ACL_ACTIVE.load_relaxed() {
            if let Some((dl, _)) = open_parent {
                if v.fs_id(dl) == fs_id {
                    crate::perm::apply_default_acl(
                        &fs_arc,
                        dl.ino,
                        l.ino,
                        vfs::S_IFREG | (mode & 0o777) | (a.mode & (vfs::S_ISUID | vfs::S_ISGID | vfs::S_ISVTX)),
                    )
                } else {
                    false
                }
            } else {
                false
            }
        } else {
            false
        };
        let cur_mode = if acl_applied {
            match v.stat(l) { Ok(st) => st.mode, Err(_) => a.mode }
        } else {
            a.mode
        };
        if cur_mode & vfs::S_ISGID != 0 && !vfs::is_dir(cur_mode) {
            let c = crate::perm::current();
            if !c.in_group(a.gid) && !crate::perm::capable_wrt_inode(&a, crate::perm::CAP_FSETID) {
                let nm = (cur_mode & 0o7777) & !vfs::S_ISGID;
                let _ = fs_arc.setattr(l.ino, &vfs::SetAttr { mode: Some(nm), ..Default::default() });
            }
        }
        apply_fscreate_xattr(v, l);
    }
    if existed && flags & O_PATH == 0 && (a.mode & vfs::S_IFMT == vfs::S_IFREG) && crate::locks::LEASES_ACTIVE.load_relaxed() {
        let want_write = (flags & O_ACCMODE != O_RDONLY) || (flags & O_TRUNC != 0);
        crate::locks::break_leases((fs_id, l.ino), want_write, flags & O_NONBLOCK != 0)?;
    }
    let fmt = a.mode & vfs::S_IFMT;
    if flags & O_PATH == 0 {
        if let Some((tpid, tfd)) = crate::procfs::proc_fd_target(fs_arc.name(), l.ino) {
            return open_proc_fd_file(tpid, tfd, flags);
        }
        // A mount of a pidfd (pidfd_bind_mount): a new pidfd for the task.
        if vfs::vops::str_eq(fs_arc.name(), "pidfs") {
            let sb = fs_arc.sb_id();
            let mut held: Option<Arc<crate::anon::PidFd>> = None;
            {
                let g = crate::anon::PIDFS_PINS.lock_irqsave();
                let g_v = &*g;
                let mut i: usize = 0;
                while i < g_v.len()
                    invariant 0 <= i <= g_v@.len(),
                    decreases g_v@.len() - i,
                {
                    if let Some(pin) = g_v[i].upgrade() {
                        if pin.sb_id == sb {
                            held = Some(pin.pidfd.clone());
                            break;
                        }
                    }
                    i += 1;
                }
            }
            let pf = match held {
                Some(pf) => pf,
                None => return Err(ENOENT),
            };
            // O_EXCL is PIDFD_THREAD.
            let extra = if pf.is_thread { O_EXCL } else { 0 };
            return Ok(File::new(Kind::Anon(crate::anon::AnonHandle::PidFd(pf)), (flags & (O_ACCMODE | O_NONBLOCK)) | extra));
        }
    }
    let kind = if (fmt == vfs::S_IFCHR || fmt == vfs::S_IFBLK) && flags & O_PATH == 0 {
        if v.mount_flags(l) & vfs::MNT_NODEV != 0 { return Err(EACCES); }
        crate::cgroup::check_device_allowed(fmt == vfs::S_IFBLK, vfs::dev_major(a.rdev), vfs::dev_minor(a.rdev), flags)?;
        let base_dev = if fmt == vfs::S_IFCHR && vfs::dev_major(a.rdev) == 136 {
            match crate::tty::devpts_slave_node(vfs::dev_minor(a.rdev)) { Some(bd) => bd, None => return Err(ENXIO) }
        } else {
            let dev_key = if fmt == vfs::S_IFBLK { a.rdev | 0x8000_0000 } else { a.rdev };
            match v.chrdev(dev_key) { Some(bd) => bd, None => return Err(ENXIO) }
        };
        let dev = base_dev.open_dev(flags)?;
        Kind::Chr { dev, ns: v.clone(), loc: l }
    } else if fmt == vfs::S_IFIFO && flags & O_PATH == 0 {
        return open_fifo_file(fs_id, l.ino, flags);
    } else if fmt == vfs::S_IFSOCK && flags & O_PATH == 0 {
        return Err(ENXIO);
    } else {
        if flags & O_PATH == 0 && crate::procfs::is_proc_kmsg(fs_arc.name(), l.ino) {
            Kind::Chr { dev: crate::procfs::open_proc_kmsg_dev(), ns: v.clone(), loc: l }
        } else if flags & O_PATH == 0 && vfs::vops::str_eq(fs_arc.name(), "selinuxfs") {
            if let Some(tx) = crate::selinux::open_tx_ino(l.ino) {
                Kind::Anon(crate::anon::AnonHandle::SelinuxTx(tx))
            } else {
                Kind::Inode { ns: v.clone(), loc: l, fs: fs_arc.clone() }
            }
        } else {
            Kind::Inode { ns: v.clone(), loc: l, fs: fs_arc.clone() }
        }
    };
    let want_inotify = crate::anon::has_inotify_watches();
    let want_dnotify = crate::anon::has_dnotify_watches();
    let want_fanotify = crate::fanotify::has_marks();
    let open_parent = match open_parent {
        Some((dl, nm)) if !vfs::vops::str_eq(&nm, ".") && !vfs::vops::str_eq(&nm, "..") => Some((dl, nm)),
        _ => None,
    };
    let parent_inotify = if want_inotify || want_dnotify || want_fanotify {
        match &open_parent {
            Some((dl, nm)) => Some(((v.fs_id(*dl), dl.ino), nm.clone(), vfs::is_dir(a.mode))),
            None => match &resolved_path {
                Some(rp) if !vfs::vops::str_eq(rp, "/") => match parent_key_from_path(v, rp) {
                    Some((dk, nm)) => Some((dk, nm, vfs::is_dir(a.mode))),
                    None => None,
                },
                _ => None,
            },
        }
    } else {
        None
    };
    let fan_dir_loc = if want_fanotify
        && (vfs::is_dir(a.mode) || (a.mode & vfs::S_IFMT == vfs::S_IFREG) || vfs::is_lnk(a.mode))
    {
        open_parent
    } else {
        None
    };
    if let Some((dl, ref nm)) = fan_dir_loc {
        crate::fanotify::record_live_name(fs_id, l.ino, dl.ino, nm);
    }
    let fan_par = if want_fanotify {
        match &parent_inotify {
            Some(((_, dino), nm, _)) => Some((*dino, nm.clone())),
            None => match &fan_dir_loc {
                Some((dl, nm)) => Some((dl.ino, nm.clone())),
                None => None,
            },
        }
    } else {
        None
    };
    if created && (want_inotify || want_dnotify || want_fanotify) {
        if let Some((dk, ref nm, _)) = parent_inotify {
            crate::anon::inotify_notify_loc(dk, nm, 0x100); // IN_CREATE
            crate::anon::dnotify_notify(dk, crate::anon::DN_CREATE);
        } else {
            notify_parent(v, b, p, 0x100);
        }
        if want_fanotify {
            if let Some((dl, ref nm)) = fan_dir_loc {
                crate::fanotify::notify_dirent(v, dl, l.ino, nm, crate::fanotify::FAN_CREATE, false);
            }
        }
    }
    if flags & O_PATH == 0
        && matches!(kind, Kind::Inode { .. })
        && (vfs::is_dir(a.mode) || (a.mode & vfs::S_IFMT == vfs::S_IFREG))
        && crate::fanotify::has_perm_marks()
    {
        crate::fanotify::notify_perm(v, l, vfs::is_dir(a.mode), crate::fanotify::FAN_OPEN_PERM)?;
    }
    if flags & O_TRUNC != 0 && !(created && prev_size == 0) && a.mode & vfs::S_IFMT == vfs::S_IFREG {
        let seals = memfd_seals(&fs_arc, l.ino);
        // shmem_setattr(): only F_SEAL_SHRINK refuses truncating to 0. A write
        // seal does not stop a size change (fcntl(2)), as in ftruncate below.
        if prev_size > 0 && seals & F_SEAL_SHRINK != 0 {
            return Err(EPERM);
        }
        fs_arc.setattr(l.ino, &vfs::SetAttr { size: Some(0), ..Default::default() })?;
        usermm::page_cache_truncate(&fs_arc, l.ino, 0);
        if fs_is_tmp_or_ram(fs_arc.name()) {
            crate::cgroup::uncharge_tmpfs(fs_id, l.ino, 0);
        }
        if !created && prev_size > 0 {
            let par_k = match &parent_inotify { Some((k, _, _)) => Some(*k), None => None };
            let par_n: &str = match &parent_inotify { Some((_, n, _)) => n.as_str(), None => "" };
            if want_inotify {
                crate::anon::inotify_notify_pair(par_k, (fs_id, l.ino), par_n, 0x2, false, 0);
            }
            if want_fanotify {
                crate::fanotify::notify_file(v, l, fan_par.clone(), crate::fanotify::FAN_MODIFY, false);
            }
        }
    }
    if flags & O_PATH == 0 && matches!(kind, Kind::Inode { .. }) {
        let par_k = match &parent_inotify { Some((k, _, _)) => Some(*k), None => None };
        let par_n: &str = match &parent_inotify { Some((_, n, _)) => n.as_str(), None => "" };
        if want_inotify {
            crate::anon::inotify_notify_pair(par_k, (fs_id, l.ino), par_n, 0x20, vfs::is_dir(a.mode), 0);
        }
        if want_fanotify {
            crate::fanotify::notify_file(v, l, fan_par, crate::fanotify::FAN_OPEN, vfs::is_dir(a.mode));
        }
    }
    let f = File::new_full(kind, open_f_flags(open_keep_flags(flags, false)), resolved_path, created, parent_inotify);
    if ll_trunc_denied {
        f.ll_trunc_denied.store(true);
    }
    if ll_ioctl_dev_denied {
        f.ll_ioctl_dev_denied.store(true);
    }
    Ok(f)
}

fn open_proc_fd_file(tpid: u32, tfd: i32, flags: u32) -> Result<Shared<File>, i32> {
    let target_proc = match crate::process::find_process(tpid) {
        Some(p) => p,
        None => return Err(ENOENT),
    };
    if let Some(me) = current_process() {
        crate::ptrace::ptrace_may_access_mode(
            &me,
            &target_proc,
            crate::perm::PTRACE_MODE_READ | crate::perm::PTRACE_MODE_FSCREDS,
        )?;
    }
    let tf = {
        let ft = target_proc.files.lock_irqsave().clone();
        match ft.get_fd(tfd) {
            Ok(f) => f,
            Err(_) => return Err(ENOENT),
        }
    };
    let keep = open_f_flags(open_keep_flags(flags, false));
    let acc = flags & O_ACCMODE;
    match &tf.kind {
        Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => {
            {
                let _g = p.buf.lock();
                match acc {
                    O_RDONLY => {
                        let _ = p.readers.fetch_add(1);
                        let _ = p.r_counter.fetch_add(1);
                    }
                    O_WRONLY => {
                        let _ = p.writers.fetch_add(1);
                        let _ = p.w_counter.fetch_add(1);
                    }
                    _ => {
                        let _ = p.readers.fetch_add(1);
                        let _ = p.r_counter.fetch_add(1);
                        let _ = p.writers.fetch_add(1);
                        let _ = p.w_counter.fetch_add(1);
                    }
                }
            }
            let kind = match acc {
                O_RDONLY => Kind::PipeRead(p.clone()),
                O_WRONLY => Kind::PipeWrite(p.clone()),
                _ => Kind::PipeRW(p.clone()),
            };
            let _ = p.edge_gen.fetch_add(1);
            p.wq.wake_all();
            Ok(File::new(kind, keep))
        }
        Kind::Socket(_) => Err(ENXIO),
        Kind::Anon(a) => Ok(File::new(Kind::Anon(a.clone()), keep)),
        _ => Err(ENOENT),
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub(crate) fn open_fifo_file(fs_id: usize, ino: u64, flags: u32) -> Result<Shared<File>, i32> {
    let p = process::Pipe::fifo(fs_id, ino);
    let nb = flags & O_NONBLOCK != 0;
    let keep = open_f_flags(open_keep_flags(flags, false));
    let acc = flags & O_ACCMODE;
    let wait_for = {
        let _g = p.buf.lock();
        match acc {
            O_RDONLY => {
                let _ = p.readers.fetch_add(1);
                let _ = p.r_counter.fetch_add(1);
                if !nb && p.writers.load() == 0 {
                    Some((false, p.w_counter.load()))
                } else {
                    None
                }
            }
            O_WRONLY => {
                if nb && p.readers.load() == 0 { return Err(ENXIO); }
                let _ = p.writers.fetch_add(1);
                let _ = p.w_counter.fetch_add(1);
                if !nb && p.readers.load() == 0 {
                    Some((true, p.r_counter.load()))
                } else {
                    None
                }
            }
            _ => {
                let _ = p.readers.fetch_add(1);
                let _ = p.r_counter.fetch_add(1);
                let _ = p.writers.fetch_add(1);
                let _ = p.w_counter.fetch_add(1);
                None
            }
        }
    };
    let f = match acc {
        O_RDONLY => File::new(Kind::PipeRead(p.clone()), keep),
        O_WRONLY => File::new(Kind::PipeWrite(p.clone()), keep),
        _ => File::new(Kind::PipeRW(p.clone()), keep),
    };
    let _ = p.edge_gen.fetch_add(1);
    p.wq.wake_all();
    if let Some((wait_reader, start_cnt)) = wait_for {
        let ctr = if wait_reader { &p.r_counter } else { &p.w_counter };
        while ctr.load() == start_cnt {
            if signal::pending_for_current() { return Err(ERESTARTSYS); }
            p.wq.wait_until_interruptible(|| ctr.load() != start_cnt || signal::pending_for_current());
        }
    }
    Ok(f)
}

pub(crate) fn touch_atime(f_ns: &Vfs, fs: &vfs::FsHandle, loc: Loc, open_flags: u32, is_dir: bool) {
    const O_NOATIME: u32 = 0o1000000;
    if open_flags & O_NOATIME != 0 || f_ns.is_ro(loc) { return; }
    let mf = f_ns.mount_flags(loc);
    if mf & vfs::MNT_NOATIME != 0 { return; }
    if is_dir && mf & vfs::MNT_NODIRATIME != 0 { return; }
    let a = match fs.getattr(loc.ino) {
        Ok(attr) => attr,
        Err(_) => return,
    };
    let now = crate::time::realtime_ns() / 1_000_000_000;
    if a.atime != now && (mf & vfs::MNT_RELATIME == 0 || a.atime <= a.mtime || a.atime <= a.ctime || now.saturating_sub(a.atime) >= 86400) {
        let _ = fs.setattr(loc.ino, &vfs::SetAttr { atime: Some(now), ..Default::default() });
    }
}

pub(crate) fn is_direct_ext4_reg(f: &File) -> Option<(&vfs::FsHandle, Loc)> {
    if f.flags.load() & O_DIRECT == 0 {
        return None;
    }
    match &f.kind {
        Kind::Inode { fs, loc, .. } if vfs::vops::str_eq(fs.name(), "ext4") => {
            let st = match fs.getattr(loc.ino) { Ok(s) => s, Err(_) => return None };
            if (st.mode & vfs::S_IFMT) == vfs::S_IFREG { Some((fs, *loc)) } else { None }
        }
        _ => None,
    }
}

pub(crate) fn direct_io_start_off(
    f: &File,
    fs: &vfs::FsHandle,
    loc: Loc,
    at: Option<u64>,
    is_write: bool,
    noappend: bool,
) -> Result<u64, i32> {
    if let Some(p) = at {
        Ok(p)
    } else if is_write && !noappend && f.flags.load() & O_APPEND != 0 {
        Ok(fs.getattr(loc.ino)?.size)
    } else {
        Ok(f.off.load())
    }
}

pub(crate) fn check_direct_io(
    f: &File,
    ubuf: u64,
    count: usize,
    at: Option<u64>,
    is_write: bool,
    noappend: bool,
) -> Result<(), i32> {
    if count == 0 {
        return Ok(());
    }
    let (fs, loc) = match is_direct_ext4_reg(f) {
        Some(pair) => pair,
        None => return Ok(()),
    };
    let off = direct_io_start_off(f, fs, loc, at, is_write, noappend)?;
    check_direct_io_align(off, ubuf, count)
}

pub(crate) fn do_read(f: &File, buf: &mut [u8], at: Option<u64>) -> R {
    do_read_with_nb(f, buf, at, f.nonblock(), false)
}

pub(crate) fn do_read_with_nb(f: &File, buf: &mut [u8], at: Option<u64>, nb: bool, skip_pos_lock: bool) -> R {
    crate::trace::on_func("vfs_read");
    if !f.readable() { return Err(EBADF); }
    match &f.kind {
        Kind::Inode { ns: f_ns, fs, loc } => {
            let fs_name = fs.name();
            // memfd is shmem like tmpfs: a shared mapping's stores land in the
            // page cache, which read() must see.
            let is_memfd = vfs::vops::str_eq(fs_name, "memfd");
            let cacheable_fs = (fs_is_cacheable(fs_name) || is_memfd)
                && (!(fs_is_tmp_or_ram(fs_name) || is_memfd) || usermm::is_memfs_inode_cached(fs.sb_id(), loc.ino))
                && (!vfs::vops::str_eq(fs_name, "ext4") || buf.len() > 4096 || usermm::is_ext4_inode_cached(fs.sb_id(), loc.ino));
            let want_perm = !f.no_fanotify.load_relaxed() && crate::fanotify::has_perm_marks();
            let (n, attr) = if !cacheable_fs && !want_perm {
                let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
                let pos = match at {
                    Some(p) => p,
                    None => f.off.load_relaxed(),
                };
                let (n, attr) = fs.read_with_attr(loc.ino, pos, buf)?;
                if n > 0 { verify_fsverity_read(fs, loc.ino, pos, n)?; }
                if at.is_none() { f.off.store_relaxed(pos.saturating_add(n as u64)); }
                vfs::vops::drop_val(_pos_guard);
                (n, attr)
            } else {
                let attr = fs.getattr(loc.ino)?;
                if vfs::is_dir(attr.mode) { return Err(EISDIR); }
                if want_perm {
                    crate::fanotify::notify_perm(f_ns, *loc, false, crate::fanotify::FAN_ACCESS_PERM)?;
                }
                let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
                let pos = match at {
                    Some(p) => p,
                    None => f.off.load_relaxed(),
                };
                let cacheable = (attr.mode & vfs::S_IFMT) == vfs::S_IFREG && cacheable_fs;
                let is_direct = (f.flags.load_relaxed() & O_DIRECT) != 0;
                let n = if cacheable && is_direct {
                    let _ = usermm::page_cache_fsync(fs, loc.ino);
                    usermm::evict_file_cache(fs, loc.ino, pos, pos.saturating_add(buf.len() as u64));
                    let r = fs.read(loc.ino, pos, buf)?;
                    if r > 0 { verify_fsverity_read(fs, loc.ino, pos, r)?; }
                    r
                } else if cacheable {
                    usermm::page_cache_read_sized(fs, loc.ino, attr.size, pos, buf)?
                } else {
                    let r = fs.read(loc.ino, pos, buf)?;
                    if r > 0 { verify_fsverity_read(fs, loc.ino, pos, r)?; }
                    r
                };
                if at.is_none() { f.off.store_relaxed(pos.saturating_add(n as u64)); }
                vfs::vops::drop_val(_pos_guard);
                (n, attr)
            };
            let rf = f.flags.load_relaxed();
            if rf & 0o1000000 == 0 && fs.has_atime() {
                let fast_now = crate::time::realtime_sec_fast();
                if attr.atime != fast_now && !f_ns.is_ro(*loc) {
                    let now = crate::time::realtime_ns() / 1_000_000_000;
                    if attr.atime != now {
                        let mf = f_ns.mount_flags(*loc);
                        if mf & vfs::MNT_NOATIME == 0
                            && (mf & vfs::MNT_RELATIME == 0
                                || attr.atime <= attr.mtime
                                || attr.atime <= attr.ctime
                                || now.saturating_sub(attr.atime) >= 86400)
                        {
                            let _ = fs.setattr(loc.ino, &vfs::SetAttr { atime: Some(now), ..Default::default() });
                        }
                    }
                }
            }
            notify_file_event(f, 0x1);
            Ok(n as i64)
        }
        Kind::Chr { dev, .. } => {
            if at.is_some() && !dev.seekable() { return Err(ESPIPE); }
            let pos = match at { Some(p) => p, None => f.off.load() };
            let n = dev.read(pos, buf, nb)?;
            if at.is_none() && dev.seekable() {
                f.off.store(pos.saturating_add(n as u64));
            }
            Ok(n as i64)
        }
        Kind::PipeRead(p) | Kind::PipeRW(p) => {
            if at.is_some() { return Err(ESPIPE); }
            match p.read(buf, nb) { Ok(n) => Ok(n as i64), Err(e) => Err(e) }
        }
        Kind::PipeWrite(_) => Err(EBADF),
        Kind::Socket(_) => { if at.is_some() { return Err(ESPIPE); } crate::net::file_read(f, buf) }
        Kind::Anon(a) => {
            if let Some(tx) = a.as_selinux_tx() {
                let pos = match at { Some(p) => p, None => f.off.load() };
                let n = tx.eval_read(pos, buf);
                if at.is_none() {
                    f.off.store(pos.saturating_add(n as u64));
                }
                return Ok(n as i64);
            }
            if at.is_some() { return Err(ESPIPE); }
            a.read(buf, nb)
        }
    }
}

pub(crate) fn do_write(f: &File, buf: &[u8], at: Option<u64>) -> R {
    do_write_at(f, buf, at, false, false)
}

pub(crate) fn do_write_at(f: &File, buf: &[u8], at: Option<u64>, noappend: bool, skip_pos_lock: bool) -> R {
    if f.atime_skip_sec.load_relaxed() != 0 {
        f.atime_skip_sec.store_relaxed(0);
    }
    do_write_with_nb(f, buf, at, noappend, f.nonblock(), skip_pos_lock)
}

pub(crate) fn do_write_with_nb(f: &File, buf: &[u8], at: Option<u64>, noappend: bool, nb: bool, skip_pos_lock: bool) -> R {
    crate::trace::on_func("vfs_write");
    if !f.writable() { return Err(EBADF); }
    match &f.kind {
        Kind::Inode { ns: f_ns, fs, loc } => {
            if let Some(ref psi_st) = f.psi {
                let n = crate::psi::PsiTriggerState::write_trigger(psi_st, buf)?;
                return Ok(n as i64);
            }
            let fs_name = fs.name();
            if vfs::vops::str_eq(fs_name, "hugetlbfs") { return Err(EINVAL); }
            if FSVERITY_ACTIVE.load_relaxed() && is_fsverity_enabled(fs.sb_id(), loc.ino) { return Err(EACCES); }
            let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
            let f_flags = f.flags.load_relaxed();
            let local_fs = vfs::vops::str_eq(fs_name, "tmpfs") || vfs::vops::str_eq(fs_name, "rootfs")
                || vfs::vops::str_eq(fs_name, "shmem") || vfs::vops::str_eq(fs_name, "memfd")
                || vfs::vops::str_eq(fs_name, "ext4");
            let _append_guard = if local_fs && !noappend && f_flags & O_APPEND != 0 {
                Some(match (loc.ino ^ (fs.sb_id() as u64)) & 3u64 {
                    0u64 => APPEND_LOCK_0.lock(),
                    1u64 => APPEND_LOCK_1.lock(),
                    2u64 => APPEND_LOCK_2.lock(),
                    _ => APPEND_LOCK_3.lock(),
                })
            } else {
                None
            };
            let pos = if !noappend && f_flags & O_APPEND != 0 {
                fs.getattr(loc.ino)?.size
            } else {
                match at {
                    Some(p) => p,
                    None => f.off.load_relaxed(),
                }
            };
            if vfs::vops::str_eq(fs_name, "memfd") {
                let seals = memfd_seals(fs, loc.ino);
                // generic_write_checks() returns 0 for an empty write before
                // shmem_write_begin() would refuse a sealed file.
                if seals & (F_SEAL_WRITE | F_SEAL_FUTURE_WRITE) != 0 && !buf.is_empty() { return Err(EPERM); }
                if seals & F_SEAL_GROW != 0 && pos.saturating_add(buf.len() as u64) > fs.getattr(loc.ino)?.size {
                    return Err(EPERM);
                }
            }
            let fsize_lim = crate::sched::current_rlimit_fsize_fast();
            let buf = if fsize_lim != u64::MAX {
                if buf.is_empty() { return Ok(0); }
                if pos >= fsize_lim {
                    if let Some(xt) = crate::process::current_thread() { crate::signal::send_thread_info(&xt, 25, crate::signal::info_from_current(25, crate::signal::SI_USER)); }
                    return Err(EFBIG);
                }
                let take = ((fsize_lim - pos) as usize).min(buf.len());
                &buf[..take]
            } else {
                buf
            };
            if fs_is_tmp_or_ram(fs_name) {
                crate::cgroup::charge_tmpfs(fs.sb_id(), loc.ino, pos.saturating_add(buf.len() as u64))?;
            }
            let cacheable = fs_is_cacheable(fs_name);
            let is_direct = (f_flags & O_DIRECT) != 0;
            if cacheable && is_direct {
                let _ = usermm::page_cache_fsync(fs, loc.ino);
            }
            if crate::pstore_quota::QUOTA_ACTIVE.load() {
                let cur = crate::perm::current();
                crate::pstore_quota::quota_check_write(fs.sb_id() as u64, cur.uid, cur.gid, buf.len() as u64)?;
            }
            // file_remove_privs(): a write by a caller without CAP_FSETID
            // clears S_ISUID, and S_ISGID when group execute is set, on a
            // regular file (Linux fs/inode.c should_remove_suid).
            if !crate::perm::has(crate::perm::CAP_FSETID) {
                let ka = fs.getattr(loc.ino)?;
                let mut kill: u32 = 0;
                if vfs::is_reg(ka.mode) {
                    if ka.mode & vfs::S_ISUID != 0 { kill |= vfs::S_ISUID; }
                    if ka.mode & (vfs::S_ISGID | 0o010) == (vfs::S_ISGID | 0o010) { kill |= vfs::S_ISGID; }
                }
                if kill != 0 && !crate::perm::capable_wrt_inode(&ka, crate::perm::CAP_FSETID) {
                    fs.setattr(loc.ino, &vfs::SetAttr { mode: Some(ka.mode & 0o7777 & !kill), ..Default::default() })?;
                }
            }
            // security_inode_killpriv(): a write drops security.capability,
            // whoever writes: the filesystem's own copy (tmpfs, ext4) and the
            // one this file keeps for filesystems without xattrs.
            if FCAPS_ACTIVE.load_relaxed() {
                let _ = fs.fs_ctl(loc.ino, vfs::FsOp::RemoveXattr("security.capability"));
                if XATTRS_ACTIVE.load_relaxed() && !vfs::vops::str_eq(fs_name, "ext4") {
                    let key = (f_ns.fs_id(*loc), loc.ino);
                    let mut map = XATTRS.lock_irqsave();
                    if let Some(attrs) = map.get_mut(&key) {
                        let _ = attrs.remove(&String::from("security.capability"));
                    }
                }
            }
            let n = fs.write(loc.ino, pos, buf)?;
            if n > 0 {
                if cacheable && is_direct {
                    usermm::evict_file_cache(fs, loc.ino, pos, pos.saturating_add(n as u64));
                } else {
                    usermm::sync_write_to_page_cache(fs, loc.ino, pos, &buf[..n.min(buf.len())]);
                }
                let want_sync = (f_flags & (O_DSYNC | O_SYNC)) != 0
                    || (f_ns.has_sync_mounts() && (f_ns.mount_flags(*loc) & vfs::MNT_SYNCHRONOUS) != 0);
                if want_sync {
                    let mnt_sync = (f_ns.mount_flags(*loc) & vfs::MNT_SYNCHRONOUS) != 0;
                    let _ = usermm::page_cache_fsync(fs, loc.ino);
                    let data_only = (f_flags & O_SYNC) == 0 && !mnt_sync;
                    let _ = fs.fs_ctl(loc.ino, vfs::FsOp::FsyncFile(data_only));
                }
            }
            if at.is_none() { f.off.store_relaxed(pos.saturating_add(n as u64)); }
            vfs::vops::drop_val(_pos_guard);
            notify_file_event(f, 0x2);
            Ok(n as i64)
        }
        Kind::Chr { dev, .. } => {
            if at.is_some() && !dev.seekable() { return Err(ESPIPE); }
            let pos = match at { Some(p) => p, None => f.off.load() };
            let n = vfs::CharDevice::write_nb(dev, pos, buf, nb)?;
            if at.is_none() && dev.seekable() {
                f.off.store(pos.saturating_add(n as u64));
            }
            Ok(n as i64)
        }
        Kind::PipeWrite(p) | Kind::PipeRW(p) => {
            if at.is_some() { return Err(ESPIPE); }
            match p.write(buf, nb) { Ok(n) => Ok(n as i64), Err(e) => Err(e) }
        }
        Kind::PipeRead(_) => Err(EBADF),
        Kind::Socket(_) => { if at.is_some() { return Err(ESPIPE); } crate::net::file_write(f, buf) }
        Kind::Anon(a) => {
            if let Some(tx) = a.as_selinux_tx() {
                if at.is_some() { return Err(ESPIPE); }
                f.off.store(0);
                return Ok(tx.eval_write(buf)? as i64);
            }
            if at.is_some() { return Err(ESPIPE); }
            a.write(buf, nb)
        }
    }
}

exec static TMPFS_SCRATCH_CLASS: LockClass = LockClass::new("tmpfs_page_scratch");
exec static TMPFS_PAGE_SCRATCH: crate::percpu::PerCpu<SpinLock<Vec<Arc<Vec<u8>>>>> =
    crate::percpu::PerCpu::new(
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
        SpinLock::new(&TMPFS_SCRATCH_CLASS, Vec::new()),
    );

exec static TMPFS_PAGE_SCRATCH_LEN: crate::percpu::PerCpu<AtomicUsizeCell> =
    crate::percpu::PerCpu::new(
        AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
        AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    );

#[derive(Clone, Copy)]
pub(crate) struct RamStatEntry {
    valid: bool,
    mount_gen: u64,
    ram_gen: u64,
    ext4_gen: u64,
    ns_id: u64,
    follow: bool,
    plen: u8,
    path: [u8; 64],
    st_dev: u64,
    attr: vfs::Attr,
    atime_ns: u32,
    mtime_ns: u32,
    ctime_ns: u32,
}

const EMPTY_RAM_STAT_ENTRY: RamStatEntry = RamStatEntry {
    valid: false,
    mount_gen: 0,
    ram_gen: 0,
    ext4_gen: 0,
    ns_id: 0,
    follow: false,
    plen: 0,
    path: [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
    ],
    st_dev: 0,
    attr: vfs::Attr {
        ino: 0, mode: 0, nlink: 0, uid: 0, gid: 0, rdev: 0,
        size: 0, blocks: 0, blksize: 0, atime: 0, mtime: 0, ctime: 0,
    },
    atime_ns: 0,
    mtime_ns: 0,
    ctime_ns: 0,
};

const EMPTY_RAM_STAT_BUCKET: [RamStatEntry; 16] = [
    EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY,
    EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY,
    EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY,
    EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY, EMPTY_RAM_STAT_ENTRY,
];
exec static RAM_STAT_CLASS: LockClass = LockClass::new("ram_stat_cache");
exec static PER_CPU_RAM_STAT: crate::percpu::PerCpu<SpinLock<[RamStatEntry; 16]>> =
    crate::percpu::PerCpu::new(
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
        SpinLock::new(&RAM_STAT_CLASS, EMPTY_RAM_STAT_BUCKET),
    );

#[cfg_attr(not(verus_keep_ghost), inline)]
fn hash_ram_stat_path(p: &[u8]) -> (idx: usize)
    ensures idx < 16usize,
{
    let n = p.len();
    let b0 = if n > 0 { p[0] as usize } else { 0usize };
    let b1 = if n > 1 { p[n - 1] as usize } else { 0usize };
    let b2 = if n > 2 { p[n / 2usize] as usize } else { 0usize };
    let h = n ^ b0 ^ (b1.wrapping_mul(31usize)) ^ (b2.wrapping_mul(131usize));
    #[verifier::truncate]
    let idx = h & 15usize;
    proof {
        assert((h & 15usize) < 16usize) by (bit_vector);
    }
    idx
}

pub(crate) fn ram_stat_try_get(
    ns_id: u64,
    mount_gen: u64,
    ram_gen: u64,
    ext4_gen: u64,
    follow: bool,
    path: &[u8],
) -> Option<(u64, vfs::Attr, u32, u32, u32)> {
    let plen = path.len();
    if plen == 0 || plen > 64 {
        return None;
    }
    let idx = hash_ram_stat_path(path);
    let g = PER_CPU_RAM_STAT.this().lock();
    let e = &g[idx];
    if e.valid
        && e.mount_gen == mount_gen
        && e.ram_gen == ram_gen
        && e.ext4_gen == ext4_gen
        && e.ns_id == ns_id
        && e.follow == follow
        && (e.plen as usize) == plen
        && vfs::vops::bytes_eq(&e.path[..plen], path)
    {
        return Some((e.st_dev, e.attr, e.atime_ns, e.mtime_ns, e.ctime_ns));
    }
    None
}

pub(crate) fn ram_stat_put(
    ns_id: u64,
    mount_gen: u64,
    ram_gen: u64,
    ext4_gen: u64,
    follow: bool,
    path: &[u8],
    st_dev: u64,
    attr: vfs::Attr,
    atime_ns: u32,
    mtime_ns: u32,
    ctime_ns: u32,
) {
    let plen = path.len();
    if plen == 0 || plen > 64 {
        return;
    }
    let idx = hash_ram_stat_path(path);
    let mut g = PER_CPU_RAM_STAT.this().lock();
    let e = &mut g[idx];
    e.valid = true;
    e.mount_gen = mount_gen;
    e.ram_gen = ram_gen;
    e.ext4_gen = ext4_gen;
    e.ns_id = ns_id;
    e.follow = follow;
    e.plen = plen as u8;
    vfs::vops::slice_copy(&mut e.path[..plen], path);
    e.st_dev = st_dev;
    e.attr = attr;
    e.atime_ns = atime_ns;
    e.mtime_ns = mtime_ns;
    e.ctime_ns = ctime_ns;
}

struct NoFaultUserCopier;
impl vfs::UserCopyFrom for NoFaultUserCopier {
    fn copy_from_user_nofault(&self, dst: &mut [u8], ubuf: u64) -> bool {
        crate::sched::preempt_disable();
        let ok = copy_from_user(dst, ubuf).is_ok();
        crate::sched::preempt_enable();
        ok
    }
}
exec static NOFAULT_USER_COPIER: NoFaultUserCopier = NoFaultUserCopier;

pub(crate) fn take_tmpfs_page() -> Arc<Vec<u8>> {
    if TMPFS_PAGE_SCRATCH_LEN.this().load_relaxed() != 0 {
        let mut g = TMPFS_PAGE_SCRATCH.this().lock();
        let pop_opt = g.pop();
        TMPFS_PAGE_SCRATCH_LEN.this().store_relaxed(g.len());
        if let Some(p) = pop_opt {
            return p;
        }
    }
    Arc::new(vfs::vops::vec_zeroed(4096))
}

pub(crate) fn take_tmpfs_page_from_user(ubuf: u64) -> (res: Result<Arc<Vec<u8>>, ()>)
    ensures
        !crate::uaccess::spec_access_ok(ubuf, 4096usize) ==> res.is_err(),
{
    if !crate::uaccess::access_ok(ubuf, 4096usize) {
        return Err(());
    }
    if TMPFS_PAGE_SCRATCH_LEN.this().load_relaxed() != 0 {
        let pop_opt = {
            let mut g = TMPFS_PAGE_SCRATCH.this().lock();
            let p = g.pop();
            TMPFS_PAGE_SCRATCH_LEN.this().store_relaxed(g.len());
            p
        };
        if let Some(mut p) = pop_opt {
            let copy_ok = vfs::vops::arc_vec_with_mut(&mut p, |s: &mut [u8]| -> bool {
                s.len() >= 4096 && copy_from_user(&mut s[..4096], ubuf).is_ok()
            });
            if copy_ok {
                return Ok(p);
            }
            put_tmpfs_page(p);
            return Err(());
        }
    }
    crate::uaccess::copy_from_user_new_page_4k(ubuf)
}

pub(crate) fn put_tmpfs_page(p: Arc<Vec<u8>>) {
    if p.len() == 4096 && vfs::vops::arc_is_unique(&p) {
        let mut g = TMPFS_PAGE_SCRATCH.this().lock();
        if g.len() < 1024 {
            g.push(p);
            TMPFS_PAGE_SCRATCH_LEN.this().store_relaxed(g.len());
        }
    }
}

pub(crate) fn take_tmpfs_pages_from_scratch_only(out: &mut [Option<Arc<Vec<u8>>>]) {
    if TMPFS_PAGE_SCRATCH_LEN.this().load_relaxed() == 0 {
        return;
    }
    let n = out.len();
    let mut i: usize = 0;
    let mut g = TMPFS_PAGE_SCRATCH.this().lock();
    while i < n
        invariant 0 <= i <= n, n == out@.len(),
        decreases n - i,
    {
        match g.pop() {
            Some(p) => {
                out[i] = Some(p);
                i += 1;
            }
            None => break,
        }
    }
    TMPFS_PAGE_SCRATCH_LEN.this().store_relaxed(g.len());
}

pub(crate) fn take_tmpfs_pages_into(out: &mut [Option<Arc<Vec<u8>>>]) {
    let n = out.len();
    let mut i: usize = 0;
    if TMPFS_PAGE_SCRATCH_LEN.this().load_relaxed() != 0 {
        let mut g = TMPFS_PAGE_SCRATCH.this().lock();
        while i < n
            invariant 0 <= i <= n, n == out@.len(),
            decreases n - i,
        {
            match g.pop() {
                Some(p) => {
                    out[i] = Some(p);
                    i += 1;
                }
                None => break,
            }
        }
        TMPFS_PAGE_SCRATCH_LEN.this().store_relaxed(g.len());
    }
    while i < n
        invariant 0 <= i <= n, n == out@.len(),
        decreases n - i,
    {
        out[i] = Some(Arc::new(vfs::vops::vec_zeroed(4096)));
        i += 1;
    }
}

pub(crate) fn put_tmpfs_pages_from(pages: &mut [Option<Arc<Vec<u8>>>]) {
    let n = pages.len();
    if n == 0 {
        return;
    }
    let mut g = TMPFS_PAGE_SCRATCH.this().lock();
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i <= n, n == pages@.len(),
        decreases n - i,
    {
        if let Some(p) = pages[i].take() {
            if g.len() < 1024 && p.len() == 4096 && vfs::vops::arc_is_unique(&p) {
                g.push(p);
            }
        }
        i += 1;
    }
    TMPFS_PAGE_SCRATCH_LEN.this().store_relaxed(g.len());
}

pub(crate) fn sys_read(fd: i32, ubuf: u64, count: usize, at: Option<u64>) -> (res: R)
    ensures
        (count > 0usize
            && !crate::uaccess::spec_access_ok(ubuf, count))
            ==> res.is_err(),
{
    if count == 1usize && at.is_none() && crate::uaccess::access_ok(ubuf, 1usize) {
        let (done_opt, slow_opt) = crate::sched::current_pipe_read_1byte(fd, ubuf);
        if let Some(Ok(1usize)) = done_opt {
            crate::trace::on_func("vfs_read");
            crate::cgroup::account_io_char_current(false, 1);
            return Ok(1);
        }
        if let Some((pipe, nonblock)) = slow_opt {
            crate::trace::on_func("vfs_read");
            let n = pipe.read_to_user(ubuf, 1usize, nonblock)?;
            crate::cgroup::account_io_char_current(false, n as u64);
            return Ok(n as i64);
        }
    }
    let f = match crate::sched::current_file_fast(fd) {
        Some(r) => r?,
        None => file(fd)?,
    };
    let skip_pos_lock = at.is_some()
        || (sync::shared::Shared::strong_count(&f) <= 2usize
            && (crate::sched::current_syscall_fast_flags() & crate::sched::SFLAG_MULTI_THREADED) == 0u64);
    sys_read_file(&f, ubuf, count, at, skip_pos_lock)
}

fn sys_read_file(f: &File, ubuf: u64, count: usize, at: Option<u64>, skip_pos_lock: bool) -> (res: R)
    ensures
        (count > 0usize
            && !crate::uaccess::spec_access_ok(ubuf, count))
            ==> res.is_err(),
{
    check_rw_at(f, at)?;
    if !f.readable() { return Err(EBADF); }
    if count > 0 && !crate::uaccess::access_ok(ubuf, count) { return Err(EFAULT); }
    // rw_verify_area(): pos + count must not pass LLONG_MAX.
    if let Some(pos) = at {
        if pos > (i64::MAX as u64) || (count as u64) > (i64::MAX as u64) - pos { return Err(EINVAL); }
    }
    if at.is_none() {
        if let Kind::PipeRead(p) | Kind::PipeRW(p) = &f.kind {
            crate::trace::on_func("vfs_read");
            let n = p.read_to_user(ubuf, count, f.nonblock())?;
            if n > 0 {
                crate::cgroup::account_io_char_current(false, n as u64);
            }
            return Ok(n as i64);
        }
        if let Kind::Anon(a) = &f.kind {
            if let Some(efd) = a.as_eventfd() {
                if count < 8 { return Err(EINVAL); }
                let v = efd.read_u64(f.nonblock())?;
                if write_val(ubuf, &v).is_err() { return Err(EFAULT); }
                crate::cgroup::account_io_char_current(false, 8);
                return Ok(8);
            }
        }
        if count > 256 {
            if let Kind::Socket(sk) = &f.kind {
                if let crate::net::SocketHandle::Tcp(t) = &sk.0 {
                    // recv_to_user declines when an ingress program applies,
                    // so the kernel-buffer path below filters before copying.
                    if let Some(r) = t.get().recv_to_user(ubuf, count, 0, f.nonblock()) {
                        let n = r?;
                        if n > 0 {
                            crate::cgroup::account_io_current(false, n as u64);
                        }
                        return Ok(n as i64);
                    }
                } else if let crate::net::SocketHandle::Unix(u) = &sk.0 {
                    if let Some(r) = u.get().recv_to_user(ubuf, count, 0) {
                        let n = r?;
                        if n > 0 {
                            crate::cgroup::account_io_current(false, n as u64);
                        }
                        return Ok(n as i64);
                    }
                }
            }
        }
    }
    if count > 0 && count <= 4096 {
        if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
            let fs_name = fs.name();
            let is_ext4 = vfs::vops::str_eq(fs_name, "ext4");
            if ((is_ext4 && !usermm::is_ext4_inode_cached(fs.sb_id(), loc.ino))
                || (!is_ext4 && fs_is_mem_name(fs_name) && !usermm::is_memfs_inode_cached(fs.sb_id(), loc.ino)))
                && (f.flags.load_relaxed() & O_DIRECT) == 0
                && !FSVERITY_ACTIVE.load_relaxed()
                && (f.no_fanotify.load_relaxed() || !crate::fanotify::has_perm_marks())
            {
                let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
                let pos = match at {
                    Some(p) => p,
                    None => f.off.load_relaxed(),
                };
                let o = (pos & 4095u64) as usize;
                proof {
                    assert(((pos & 4095u64) as usize) <= 4095usize) by (bit_vector);
                }
                if o + count <= 4096 && pos <= (usize::MAX as u64) {
                    let pg = (pos >> 12u64) as usize;
                    if let Some((page_opt, file_len, atime_sec)) = fs.read_page_arc_fast(loc.ino, pg)? {
                        crate::trace::on_func("vfs_read");
                        let avail = file_len.saturating_sub(pos as usize);
                        let n = count.min(avail);
                        if n > 0 {
                            match page_opt {
                                Some(p) if o + n <= p.len() => {
                                    if copy_to_user(ubuf, &p.as_slice()[o..o + n]).is_err() {
                                        return Err(EFAULT);
                                    }
                                }
                                _ => {
                                    if copy_to_user(ubuf, &ZERO_4K[..n]).is_err() {
                                        return Err(EFAULT);
                                    }
                                }
                            }
                        }
                        if at.is_none() { f.off.store_relaxed(pos.saturating_add(n as u64)); }
                        vfs::vops::drop_val(_pos_guard);
                        let rf = f.flags.load_relaxed();
                        if rf & 0o1000000 == 0 && fs.has_atime() {
                            let fast_now = crate::time::realtime_sec_fast();
                            if atime_sec != fast_now && f.atime_skip_sec.load_relaxed() != fast_now && !f_ns.is_ro(*loc) {
                                let now = crate::time::realtime_ns() / 1_000_000_000;
                                if atime_sec != now {
                                    let mf = f_ns.mount_flags(*loc);
                                    if mf & vfs::MNT_NOATIME != 0 {
                                        f.atime_skip_sec.store_relaxed(fast_now);
                                    } else {
                                        let need_update = if mf & vfs::MNT_RELATIME == 0 {
                                            true
                                        } else if let Ok(attr) = fs.getattr(loc.ino) {
                                            attr.atime <= attr.mtime
                                                || attr.atime <= attr.ctime
                                                || now.saturating_sub(attr.atime) >= 86400
                                        } else {
                                            false
                                        };
                                        if need_update {
                                            let _ = fs.setattr(loc.ino, &vfs::SetAttr { atime: Some(now), ..Default::default() });
                                        } else {
                                            f.atime_skip_sec.store_relaxed(fast_now);
                                        }
                                    }
                                }
                            }
                        }
                        notify_file_event(f, 0x1);
                        if n > 0 {
                            crate::cgroup::account_io_current(false, n as u64);
                        }
                        return Ok(n as i64);
                    }
                }
            }
        }
    }
    if count > 0 && count <= MAX_IO {
        if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
            let fs_name = fs.name();
            let is_ext4 = vfs::vops::str_eq(fs_name, "ext4");
            if ((is_ext4 && !usermm::is_ext4_inode_cached(fs.sb_id(), loc.ino))
                || (!is_ext4 && fs_is_mem_name(fs_name) && !usermm::is_memfs_inode_cached(fs.sb_id(), loc.ino)))
                && (f.flags.load_relaxed() & O_DIRECT) == 0
                && !FSVERITY_ACTIVE.load_relaxed()
                && (f.no_fanotify.load_relaxed() || !crate::fanotify::has_perm_marks())
            {
                let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
                let pos = match at {
                    Some(p) => p,
                    None => f.off.load_relaxed(),
                };
                if (count > 4096 || ((pos & 4095u64) as usize) > 4096usize - count)
                    && pos <= (usize::MAX as u64).saturating_sub(count as u64)
                {
                    let start_pg = (pos >> 12u64) as usize;
                    let end_pg = ((pos.saturating_add(count as u64).saturating_add(4095u64)) >> 12u64) as usize;
                    let n_pages = end_pg.saturating_sub(start_pg);
                    let req_pages = if n_pages <= 33usize { n_pages } else { 33usize };
                    if req_pages > 0 {
                        let mut pages: [Option<Arc<Vec<u8>>>; 33] = [
                            None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None, None,
                        ];
                        if let Some((filled, file_len, atime_sec)) = fs.read_pages_arc_fast(loc.ino, start_pg, &mut pages[..req_pages])? {
                            let avail = file_len.saturating_sub(pos as usize);
                            let n = count.min(avail);
                            let filled_c = filled.min(req_pages);
                            let max_fit = filled_c.saturating_mul(4096usize).saturating_sub((pos & 4095u64) as usize);
                            if n <= max_fit {
                                crate::trace::on_func("vfs_read");
                                let mut slices: [(Option<Arc<Vec<u8>>>, usize, usize); 33] = [
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                                    (None, 0, 0),
                                ];
                                let mut copied: usize = 0;
                                let mut pi: usize = 0;
                                while copied < n && pi < filled_c
                                    invariant
                                        0 <= copied <= n <= count,
                                        0 <= pi <= filled_c <= req_pages <= 33usize,
                                    decreases n - copied,
                                {
                                    let cur_pos = (pos as usize).saturating_add(copied);
                                    let o = cur_pos & 4095usize;
                                    proof {
                                        assert((cur_pos & 4095usize) < 4096usize) by (bit_vector);
                                    }
                                    let step = (4096usize - o).min(n - copied);
                                    let pg_opt = vfs::vops::mem_replace(&mut pages[pi], None);
                                    slices[pi] = (pg_opt, o, step);
                                    copied += step;
                                    pi += 1;
                                }
                                if copied > 0 {
                                    if crate::uaccess::copy_to_user_arc_slices(ubuf, &slices[..pi], copied).is_err() {
                                        return Err(EFAULT);
                                    }
                                }
                                if at.is_none() { f.off.store_relaxed(pos.saturating_add(copied as u64)); }
                                vfs::vops::drop_val(_pos_guard);
                                let rf = f.flags.load_relaxed();
                                if rf & 0o1000000 == 0 && fs.has_atime() {
                                    let fast_now = crate::time::realtime_sec_fast();
                                    if atime_sec != fast_now && f.atime_skip_sec.load_relaxed() != fast_now && !f_ns.is_ro(*loc) {
                                        let now = crate::time::realtime_ns() / 1_000_000_000;
                                        if atime_sec != now {
                                            let mf = f_ns.mount_flags(*loc);
                                            if mf & vfs::MNT_NOATIME != 0 {
                                                f.atime_skip_sec.store_relaxed(fast_now);
                                            } else {
                                                let need_update = if mf & vfs::MNT_RELATIME == 0 {
                                                    true
                                                } else if let Ok(attr) = fs.getattr(loc.ino) {
                                                    attr.atime <= attr.mtime
                                                        || attr.atime <= attr.ctime
                                                        || now.saturating_sub(attr.atime) >= 86400
                                                } else {
                                                    false
                                                };
                                                if need_update {
                                                    let _ = fs.setattr(loc.ino, &vfs::SetAttr { atime: Some(now), ..Default::default() });
                                                } else {
                                                    f.atime_skip_sec.store_relaxed(fast_now);
                                                }
                                            }
                                        }
                                    }
                                }
                                notify_file_event(f, 0x1);
                                if copied > 0 {
                                    if is_ext4 {
                                        crate::cgroup::account_io_current(false, copied as u64);
                                    } else {
                                        crate::cgroup::account_io_char_current(false, copied as u64);
                                    }
                                }
                                return Ok(copied as i64);
                            }
                        }
                    }
                }
            }
        }
    }
    check_direct_io(f, ubuf, count, at, false, true)?;
    if count <= 64 {
        let mut sb = [0u8; 64];
        let n_raw = do_read(f, &mut sb[..count], at)?;
        if n_raw < 0 { return Err(EINVAL); }
        #[verifier::truncate]
        let n = (n_raw as usize).min(count);
        if copy_to_user(ubuf, &sb[..n]).is_err() { return Err(EFAULT); }
        if n > 0 {
            crate::cgroup::account_io_current(false, n as u64);
        }
        return Ok(n as i64);
    }
    if count <= 256 {
        let mut sb = [0u8; 256];
        let n_raw = do_read(f, &mut sb[..count], at)?;
        if n_raw < 0 { return Err(EINVAL); }
        #[verifier::truncate]
        let n = (n_raw as usize).min(count);
        if copy_to_user(ubuf, &sb[..n]).is_err() { return Err(EFAULT); }
        if n > 0 {
            crate::cgroup::account_io_current(false, n as u64);
        }
        return Ok(n as i64);
    }
    if count <= 1024 {
        let mut sb = [0u8; 1024];
        let n_raw = do_read(f, &mut sb[..count], at)?;
        if n_raw < 0 { return Err(EINVAL); }
        #[verifier::truncate]
        let n = (n_raw as usize).min(count);
        if copy_to_user(ubuf, &sb[..n]).is_err() { return Err(EFAULT); }
        if n > 0 {
            crate::cgroup::account_io_current(false, n as u64);
        }
        return Ok(n as i64);
    }
    if count <= 4096 {
        let mut page = take_tmpfs_page();
        let res = vfs::vops::arc_vec_with_mut(&mut page, |s: &mut [u8]| -> R {
            if s.len() < count { return Err(ENOMEM); }
            let n_raw = do_read(f, &mut s[..count], at)?;
            if n_raw < 0 { return Err(EINVAL); }
            #[verifier::truncate]
            let n = (n_raw as usize).min(count);
            if copy_to_user(ubuf, &s[..n]).is_err() { return Err(EFAULT); }
            Ok(n as i64)
        });
        put_tmpfs_page(page);
        let n = res?;
        if n > 0 {
            crate::cgroup::account_io_current(false, n as u64);
        }
        return Ok(n);
    }
    // One transfer for a socket or a device. A file or a pipe takes several, when
    // the data is longer than MAX_IO or no buffer of its size is free.
    let is_inode = matches!(f.kind, Kind::Inode { .. });
    let may_split = is_inode || matches!(f.kind, Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_));
    let want = count.min(MAX_IO);
    let whole = if !may_split || count <= MAX_IO { take_io_buf(want, may_split) } else { None };
    if whole.is_none() && !may_split { return Err(ENOMEM); }
    if let Some(mut k) = whole {
        let n_raw = match do_read(f, &mut k.as_mut_slice()[..want], at) {
            Ok(v) => v,
            Err(e) => {
                put_io_buf(k);
                return Err(e);
            }
        };
        if n_raw < 0 {
            put_io_buf(k);
            return Err(EINVAL);
        }
        #[verifier::truncate]
        let n = (n_raw as usize).min(want).min(k.len());
        let ok = copy_to_user(ubuf, &k.as_slice()[..n]).is_ok();
        put_io_buf(k);
        if !ok { return Err(EFAULT); }
        if n > 0 {
            crate::cgroup::account_io_current(false, n as u64);
        }
        return Ok(n as i64);
    }
    let total = clamp_rw_count(count);
    let mut k = crate::usermm::io_buffer(want);
    let mut done = 0usize;
    while done < total
        invariant
            0 <= done <= total,
            count > 0usize ==> crate::uaccess::spec_access_ok(ubuf, count),
        decreases total - done,
    {
        let chunk = rw_chunk_len(total, done).min(k.len()).min(total - done);
        if chunk == 0 { break; }
        let off = checked_rw_at_offset(at, done);
        match do_read(f, &mut k[..chunk], off) {
            Ok(0) => break,
            Ok(n_raw) => {
                if n_raw <= 0 { break; }
                #[verifier::truncate]
                let n = (n_raw as usize).min(chunk).min(k.len());
                if n == 0 { break; }
                if copy_to_user(ubuf.saturating_add(done as u64), &k[..n]).is_err() {
                    return if done > 0 { Ok(done as i64) } else { Err(EFAULT) };
                }
                done += n;
                // a pipe read returns what it has: another could block
                if n < chunk || !is_inode { break; }
            }
            Err(e) => return if done > 0 { Ok(done as i64) } else { Err(e) },
        }
    }
    if done > 0 {
        if let Some(p) = current_process() {
            let _ = crate::cgroup::account_io(p.pid, false, done as u64);
        }
    }
    Ok(done as i64)
}

pub(crate) fn sys_write(fd: i32, ubuf: u64, count: usize, at: Option<u64>) -> (res: R)
    ensures
        (count > 0usize
            && !crate::uaccess::spec_access_ok(ubuf, count))
            ==> res.is_err(),
{
    sys_write_opt(fd, ubuf, count, at, false)
}

pub(crate) fn sys_write_opt(fd: i32, ubuf: u64, count: usize, at: Option<u64>, noappend: bool) -> (res: R)
    ensures
        (count > 0usize
            && !crate::uaccess::spec_access_ok(ubuf, count))
            ==> res.is_err(),
{
    if count == 1usize && at.is_none() {
        if let Ok(ch) = read_val::<u8>(ubuf) {
            if let Some(Ok(1usize)) = crate::sched::current_pipe_write_1byte(fd, ch) {
                crate::trace::on_func("vfs_write");
                crate::cgroup::account_io_char_current(true, 1);
                return Ok(1);
            }
        }
    }
    let f = match crate::sched::current_file_fast(fd) {
        Some(r) => r?,
        None => file(fd)?,
    };
    let skip_pos_lock = at.is_some()
        || (sync::shared::Shared::strong_count(&f) <= 2usize
            && (crate::sched::current_syscall_fast_flags() & crate::sched::SFLAG_MULTI_THREADED) == 0u64);
    sys_write_file(&f, ubuf, count, at, noappend, skip_pos_lock)
}

fn sys_write_file(f: &File, ubuf: u64, count: usize, at: Option<u64>, noappend: bool, skip_pos_lock: bool) -> (res: R)
    ensures
        (count > 0usize
            && !crate::uaccess::spec_access_ok(ubuf, count))
            ==> res.is_err(),
{
    check_rw_at(f, at)?;
    if !f.writable() { return Err(EBADF); }
    if count > 0 && !crate::uaccess::access_ok(ubuf, count) { return Err(EFAULT); }
    // rw_verify_area(): pos + count must not pass LLONG_MAX.
    if let Some(pos) = at {
        if pos > (i64::MAX as u64) || (count as u64) > (i64::MAX as u64) - pos { return Err(EINVAL); }
    }
    if let Kind::Chr { dev, .. } = &f.kind {
        if dev.is_null_dev() {
            let n = clamp_rw_count(count);
            crate::trace::on_func("vfs_write");
            if n > 0 {
                crate::cgroup::account_io_char_current(true, n as u64);
            }
            return Ok(n as i64);
        }
    }
    if at.is_none() {
        if let Kind::PipeWrite(p) | Kind::PipeRW(p) = &f.kind {
            crate::trace::on_func("vfs_write");
            let n = p.write_from_user(ubuf, count, f.nonblock())?;
            if n > 0 {
                crate::cgroup::account_io_char_current(true, n as u64);
            }
            return Ok(n as i64);
        }
        if let Kind::Anon(a) = &f.kind {
            if let Some(efd) = a.as_eventfd() {
                if count != 8 { return Err(EINVAL); }
                let v: u64 = match read_val(ubuf) { Ok(x) => x, Err(_) => return Err(EFAULT) };
                let res = efd.write_u64(v, f.nonblock())?;
                crate::cgroup::account_io_char_current(true, 8);
                return Ok(res);
            }
        }
        if count > 256 {
            if let Kind::Socket(sk) = &f.kind {
                if let crate::net::SocketHandle::Tcp(t) = &sk.0 {
                    if !crate::net::cgroup_skb_allow(crate::net::Socket::family(t.get()), 1, count)? {
                        return Err(EPERM);
                    }
                    if let Some(r) = t.get().send_from_user(ubuf, count, 0, f.nonblock()) {
                        let n = match r {
                            Ok(k) => k,
                            Err(e) => {
                                if e == EPIPE {
                                    crate::signal::send_current_thread(crate::signal::SIGPIPE);
                                }
                                return Err(e);
                            }
                        };
                        if n > 0 {
                            crate::cgroup::account_io_char_current(true, n as u64);
                        }
                        return Ok(n as i64);
                    }
                } else if let crate::net::SocketHandle::Unix(u) = &sk.0 {
                    if let Some(r) = u.get().send_from_user(ubuf, count, 0) {
                        let n = match r {
                            Ok(k) => k,
                            Err(e) => {
                                if e == EPIPE {
                                    crate::signal::send_current_thread(crate::signal::SIGPIPE);
                                }
                                return Err(e);
                            }
                        };
                        if n > 0 {
                            crate::cgroup::account_io_char_current(true, n as u64);
                        }
                        return Ok(n as i64);
                    }
                }
            }
        }
    }
    if (f.flags.load_relaxed() & O_DIRECT) != 0 {
        check_direct_io(f, ubuf, count, at, true, noappend)?;
    }
    if count <= 64 {
        let mut sb = [0u8; 64];
        if copy_from_user(&mut sb[..count], ubuf).is_err() { return Err(EFAULT); }
        let res = do_write_at(f, &sb[..count], at, noappend, skip_pos_lock)?;
        if res > 0 {
            crate::cgroup::account_io_current(true, res as u64);
        }
        return Ok(res);
    }
    if count <= 256 {
        let mut sb = [0u8; 256];
        if copy_from_user(&mut sb[..count], ubuf).is_err() { return Err(EFAULT); }
        let res = do_write_at(f, &sb[..count], at, noappend, skip_pos_lock)?;
        if res > 0 {
            crate::cgroup::account_io_current(true, res as u64);
        }
        return Ok(res);
    }
    if count == 4096 {
        if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
            let fs_name = fs.name();
            let f_flags = f.flags.load_relaxed();
            let is_append = !noappend && (f_flags & O_APPEND) != 0;
            let is_ext4_fast = vfs::vops::str_eq(fs_name, "ext4")
                && !usermm::is_ext4_inode_cached(fs.sb_id(), loc.ino);
            if !is_append
                && (is_ext4_fast
                    || (fs_is_mem_name(fs_name)
                        && !usermm::is_memfs_inode_cached(fs.sb_id(), loc.ino)
                        && !usermm::ro_run_inode_maybe_mapped(fs.sb_id(), loc.ino)
                        && (!vfs::vops::str_eq(fs_name, "memfd") || memfd_seals(fs, loc.ino) == 0)))
                && (f_flags & (O_DSYNC | O_SYNC | O_DIRECT)) == 0
                && !FSVERITY_ACTIVE.load_relaxed()
                && !f_ns.is_ro(*loc)
                && !crate::pstore_quota::QUOTA_ACTIVE.load_relaxed()
            {
                let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
                let pos = match at {
                    Some(p) => p,
                    None => f.off.load_relaxed(),
                };
                if (pos & 4095u64) == 0 && pos <= (usize::MAX as u64 - 4096u64) {
                    let fsize_lim = crate::sched::current_rlimit_fsize_fast();
                    if fsize_lim == u64::MAX || pos.saturating_add(4096) <= fsize_lim {
                        if !is_ext4_fast && fs_is_tmp_or_ram(fs_name) {
                            crate::cgroup::charge_tmpfs(fs.sb_id(), loc.ino, pos.saturating_add(4096))?;
                        }
                        let Ok(page) = take_tmpfs_page_from_user(ubuf) else {
                            return Err(EFAULT);
                        };
                        match fs.swap_page_arc(loc.ino, (pos >> 12u64) as usize, page)? {
                            Some(old_opt) => {
                                crate::trace::on_func("vfs_write");
                                if let Some(old) = old_opt {
                                    put_tmpfs_page(old);
                                }
                                if f_ns.has_sync_mounts() && (f_ns.mount_flags(*loc) & vfs::MNT_SYNCHRONOUS) != 0 {
                                    let _ = fs.fs_ctl(loc.ino, vfs::FsOp::FsyncFile(false));
                                }
                                if at.is_none() { f.off.store_relaxed(pos.saturating_add(4096)); }
                                if f.atime_skip_sec.load_relaxed() != 0 {
                                    f.atime_skip_sec.store_relaxed(0);
                                }
                                vfs::vops::drop_val(_pos_guard);
                                notify_file_event(f, 0x2);
                                if is_ext4_fast {
                                    crate::cgroup::account_io_current(true, 4096);
                                } else {
                                    crate::cgroup::account_io_char_current(true, 4096);
                                }
                                return Ok(4096);
                            }
                            None => {}
                        }
                    }
                }
            }
        }
    }
    if count <= 4096 {
        if count > 0 {
            if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
                let fs_name = fs.name();
                let is_tmp_ram = fs_is_tmp_or_ram(fs_name);
                let is_mem_fast = is_tmp_ram
                    || (vfs::vops::str_eq(fs_name, "memfd") && memfd_seals(fs, loc.ino) == 0);
                let f_flags = f.flags.load_relaxed();
                let is_append = !noappend && (f_flags & O_APPEND) != 0;
                if !is_append
                    && is_mem_fast
                    && !usermm::is_memfs_inode_cached(fs.sb_id(), loc.ino)
                    && !usermm::ro_run_inode_maybe_mapped(fs.sb_id(), loc.ino)
                    && (f_flags & (O_DSYNC | O_SYNC | O_DIRECT)) == 0
                    && !FSVERITY_ACTIVE.load_relaxed()
                    && !f_ns.is_ro(*loc)
                    && !crate::pstore_quota::QUOTA_ACTIVE.load_relaxed()
                {
                    let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
                    let pos = match at {
                        Some(p) => p,
                        None => f.off.load_relaxed(),
                    };
                    let fsize_lim = crate::sched::current_rlimit_fsize_fast();
                    if fsize_lim == u64::MAX || pos.saturating_add(count as u64) <= fsize_lim {
                        if is_tmp_ram {
                            crate::cgroup::charge_tmpfs(fs.sb_id(), loc.ino, pos.saturating_add(count as u64))?;
                        }
                        let direct_n = fs.write_direct_from_user_with(loc.ino, pos, count, ubuf, &NOFAULT_USER_COPIER)?;
                        let n = match direct_n {
                            Some(dn) => dn,
                            None => if count <= 1024 {
                                let mut sb = [0u8; 1024];
                                if copy_from_user(&mut sb[..count], ubuf).is_err() { return Err(EFAULT); }
                                fs.write(loc.ino, pos, &sb[..count])?
                            } else {
                                let mut page = take_tmpfs_page();
                                let wr_res = vfs::vops::arc_vec_with_mut(&mut page, |s: &mut [u8]| -> Result<usize, i32> {
                                    if s.len() < count { return Err(ENOMEM); }
                                    if copy_from_user(&mut s[..count], ubuf).is_err() { return Err(EFAULT); }
                                    fs.write(loc.ino, pos, &s[..count])
                                });
                                put_tmpfs_page(page);
                                wr_res?
                            },
                        };
                        crate::trace::on_func("vfs_write");
                        if n > 0 && f_ns.has_sync_mounts() && (f_ns.mount_flags(*loc) & vfs::MNT_SYNCHRONOUS) != 0 {
                            let _ = fs.fs_ctl(loc.ino, vfs::FsOp::FsyncFile(false));
                        }
                        if at.is_none() { f.off.store_relaxed(pos.saturating_add(n as u64)); }
                        vfs::vops::drop_val(_pos_guard);
                        notify_file_event(f, 0x2);
                        if n > 0 {
                            crate::cgroup::account_io_char_current(true, n as u64);
                        }
                        return Ok(n as i64);
                    }
                }
            }
        }
        let mut page = take_tmpfs_page();
        let res = vfs::vops::arc_vec_with_mut(&mut page, |s: &mut [u8]| -> R {
            if s.len() < count { return Err(ENOMEM); }
            if copy_from_user(&mut s[..count], ubuf).is_err() { return Err(EFAULT); }
            do_write_at(f, &s[..count], at, noappend, skip_pos_lock)
        });
        put_tmpfs_page(page);
        let n = res?;
        if n > 0 {
            crate::cgroup::account_io_current(true, n as u64);
        }
        return Ok(n);
    }
    if count > 4096 && count <= MAX_IO && (count & 4095usize) == 0 {
        if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
            let fs_name = fs.name();
            let f_flags = f.flags.load_relaxed();
            let is_append = !noappend && (f_flags & O_APPEND) != 0;
            let is_ext4_fast = vfs::vops::str_eq(fs_name, "ext4")
                && !usermm::is_ext4_inode_cached(fs.sb_id(), loc.ino);
            if !is_append
                && ((fs_is_mem_name(fs_name)
                    && !usermm::is_memfs_inode_cached(fs.sb_id(), loc.ino)
                    && !usermm::ro_run_inode_maybe_mapped(fs.sb_id(), loc.ino))
                    || is_ext4_fast)
                && (f_flags & (O_DSYNC | O_SYNC | O_DIRECT)) == 0
                && !crate::pstore_quota::QUOTA_ACTIVE.load_relaxed()
                && (!vfs::vops::str_eq(fs_name, "memfd") || memfd_seals(fs, loc.ino) == 0)
            {
                let _pos_guard = if at.is_none() && !skip_pos_lock { Some(f.pos_lock.lock()) } else { None };
                let pos = match at {
                    Some(p) => p,
                    None => f.off.load_relaxed(),
                };
                if (pos & 4095u64) == 0 && pos <= (usize::MAX as u64).saturating_sub(count as u64) {
                    let fsize_lim = crate::sched::current_rlimit_fsize_fast();
                    if fsize_lim == u64::MAX || pos.saturating_add(count as u64) <= fsize_lim {
                        if fs_is_tmp_or_ram(fs_name) {
                            crate::cgroup::charge_tmpfs(fs.sb_id(), loc.ino, pos.saturating_add(count as u64))?;
                        }
                        let n_pages = count >> 12usize;
                        if n_pages > 0 && n_pages <= 16usize {
                            let mut pages: [Option<Arc<Vec<u8>>>; 16] = [
                                None, None, None, None, None, None, None, None,
                                None, None, None, None, None, None, None, None,
                            ];
                            take_tmpfs_pages_from_scratch_only(&mut pages[..n_pages]);
                            if crate::uaccess::copy_from_user_arc_pages(&mut pages[..n_pages], ubuf, count).is_err() {
                                put_tmpfs_pages_from(&mut pages[..n_pages]);
                                return Err(EFAULT);
                            }
                            let swapped = fs.swap_pages_arc_slice(loc.ino, (pos >> 12u64) as usize, &mut pages[..n_pages])?;
                            put_tmpfs_pages_from(&mut pages[..n_pages]);
                            if swapped {
                                crate::trace::on_func("vfs_write");
                                if f_ns.has_sync_mounts() && (f_ns.mount_flags(*loc) & vfs::MNT_SYNCHRONOUS) != 0 {
                                    let _ = fs.fs_ctl(loc.ino, vfs::FsOp::FsyncFile(false));
                                }
                                if at.is_none() { f.off.store_relaxed(pos.saturating_add(count as u64)); }
                                if f.atime_skip_sec.load_relaxed() != 0 {
                                    f.atime_skip_sec.store_relaxed(0);
                                }
                                vfs::vops::drop_val(_pos_guard);
                                notify_file_event(f, 0x2);
                                crate::cgroup::account_io_current(true, count as u64);
                                return Ok(count as i64);
                            }
                        }
                    }
                }
            }
        }
    }
    let may_split = matches!(f.kind, Kind::Inode { .. }) || matches!(f.kind, Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_));
    let want = count.min(MAX_IO);
    let whole = if !may_split || count <= MAX_IO { take_io_buf(want, may_split) } else { None };
    if whole.is_none() && !may_split { return Err(ENOMEM); }
    if let Some(mut k) = whole {
        if copy_from_user(&mut k.as_mut_slice()[..want], ubuf).is_err() {
            put_io_buf(k);
            return Err(EFAULT);
        }
        let r = do_write_at(f, &k.as_slice()[..want], at, noappend, skip_pos_lock);
        put_io_buf(k);
        let res = r?;
        if res > 0 {
            crate::cgroup::account_io_current(true, res as u64);
        }
        return Ok(res);
    }
    let total = clamp_rw_count(count);
    let mut k = crate::usermm::io_buffer(want);
    let mut done = 0usize;
    while done < total
        invariant
            0 <= done <= total,
            count > 0usize ==> crate::uaccess::spec_access_ok(ubuf, count),
        decreases total - done,
    {
        let chunk = rw_chunk_len(total, done).min(k.len()).min(total - done);
        if chunk == 0 { break; }
        let off = checked_rw_at_offset(at, done);
        if copy_from_user(&mut k.as_mut_slice()[..chunk], ubuf.saturating_add(done as u64)).is_err() {
            return if done > 0 { Ok(done as i64) } else { Err(EFAULT) };
        }
        match do_write_at(f, &k[..chunk], off, noappend, skip_pos_lock) {
            Ok(0) => break,
            Ok(n_raw) => {
                if n_raw <= 0 { break; }
                #[verifier::truncate]
                let n = (n_raw as usize).min(chunk);
                if n == 0 { break; }
                done += n;
                if n < chunk { break; }
            }
            Err(e) => return if done > 0 { Ok(done as i64) } else { Err(e) },
        }
    }
    if done > 0 {
        if let Some(p) = current_process() {
            let _ = crate::cgroup::account_io(p.pid, true, done as u64);
        }
    }
    Ok(done as i64)
}

// ---- splice, tee, vmsplice (fs/splice.c) ------------------------------------------------

const SPLICE_F_NONBLOCK: u32 = 2;
const SPLICE_F_MORE: u32 = 4;
const SPLICE_F_ALL: u32 = 0xf;

pub(crate) fn pipe_of(f: &File) -> Option<Arc<process::Pipe>> {
    match &f.kind { Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => Some(p.clone()), _ => None }
}

pub(crate) fn splice_off(f: &File, offp: u64) -> Result<Option<u64>, i32> {
    if offp == 0 { return Ok(None); }
    if !matches!(f.kind, Kind::Inode { .. }) { return Err(EINVAL); }
    let v: i64 = match read_val(offp) { Ok(x) => x, Err(_) => return Err(EFAULT) };
    if v < 0 { return Err(EINVAL); }
    Ok(Some(v as u64))
}

pub(crate) fn splice_can_read(f: &File) -> bool {
    match &f.kind {
        Kind::PipeRead(_) | Kind::PipeRW(_) => true,
        Kind::Inode { fs, loc, .. } => match fs.getattr(loc.ino) {
            Ok(a) => !vfs::is_dir(a.mode),
            Err(_) => false,
        },
        Kind::Chr { dev, ns, loc, .. } => {
            if dev.fuse_conn_id().is_some() {
                true
            } else {
                match ns.stat(*loc) {
                    Ok(a) => matches!((vfs::dev_major(a.rdev), vfs::dev_minor(a.rdev)), (1, 3) | (1, 5) | (1, 7)),
                    Err(_) => false,
                }
            }
        }
        Kind::Socket(sk) => {
            (matches!(sk.0.family(), crate::net::AF_INET | crate::net::AF_INET6)
                && sk.0.sock_type() == crate::net::SOCK_STREAM)
                || (sk.0.family() == crate::net::AF_UNIX
                    && sk.0.sock_type() == crate::net::SOCK_STREAM
                    && sk.0.peername().is_ok())
        }
        _ => false,
    }
}

pub(crate) fn splice_can_write(f: &File) -> bool {
    match &f.kind {
        Kind::PipeWrite(_) | Kind::PipeRW(_) => true,
        Kind::Inode { fs, loc, .. } => match fs.getattr(loc.ino) {
            Ok(a) => !vfs::is_dir(a.mode),
            Err(_) => false,
        },
        Kind::Chr { dev, ns, loc, .. } => {
            if dev.fuse_conn_id().is_some() {
                true
            } else {
                match ns.stat(*loc) {
                    Ok(a) => matches!((vfs::dev_major(a.rdev), vfs::dev_minor(a.rdev)), (1, 3) | (1, 5)),
                    Err(_) => false,
                }
            }
        }
        Kind::Socket(_) => true,
        _ => false,
    }
}

/// The result of writing `data`, read from pipe `a`, somewhere else. What was
/// not taken stays in the pipe, as splice_from_pipe() leaves it.
pub(crate) fn splice_took(a: &process::Pipe, data: &[u8], r: R) -> (res: R)
    ensures
        res == r,
{
    #[verifier::truncate]
    let w = match r { Ok(w) if w > 0 => (w as usize).min(data.len()), _ => 0usize };
    a.unread(&data[w..]);
    r
}

/// Write `data`, just read from `fi`, to pipe `b`. A file read at its own
/// position moves back over what the pipe did not take.
pub(crate) fn splice_into_pipe(fi: &File, b: &process::Pipe, data: &[u8], own_pos: bool, nonblock: bool) -> (res: Result<usize, i32>)
    ensures
        res matches Ok(w) ==> w <= data@.len(),
{
    let is_file = matches!(&fi.kind, Kind::Inode { .. });
    // only another writer can have filled the pipe since wait_room(); data that
    // cannot be put back waits for it
    let r = b.write(data, nonblock && is_file);
    let w = match r { Ok(w) => w.min(data.len()), Err(_) => 0usize };
    if w < data.len() && own_pos && is_file {
        let cur = fi.off.load();
        fi.off.store(cur.saturating_sub((data.len() - w) as u64));
    }
    match r { Ok(_) => Ok(w), Err(e) => Err(e) }
}

pub(crate) fn sys_splice(fd_in: i32, off_in: u64, fd_out: i32, off_out: u64, len: usize, flags: u32) -> R {
    if flags & !SPLICE_F_ALL != 0 { return Err(EINVAL); }
    let fi = file(fd_in)?;
    let fo = file(fd_out)?;
    if !fi.readable() || !fo.writable() { return Err(EBADF); }
    if !splice_can_read(&fi) || !splice_can_write(&fo) { return Err(EINVAL); }
    if pipe_of(&fi).is_none() && pipe_of(&fo).is_none() { return Err(EINVAL); }
    if len == 0 { return Ok(0); }
    let nb = flags & SPLICE_F_NONBLOCK != 0;
    let len = len.min(MAX_IO);
    match (pipe_of(&fi), pipe_of(&fo)) {
        (Some(a), Some(b)) => {
            if off_in != 0 || off_out != 0 { return Err(ESPIPE); }
            if a.ino == b.ino { return Err(EINVAL); }
            b.wait_room(nb || fo.nonblock())?;
            let mut k = crate::usermm::io_buffer(len.min(b.room().max(1)));
            let n = a.read(&mut k, nb || fi.nonblock())?.min(k.len());
            if n == 0 { return Ok(0); }
            splice_took(&a, &k[..n], match b.write(&k[..n], nb || fo.nonblock()) {
                Ok(x) => Ok(x as i64),
                Err(e) => Err(e),
            })
        }
        (Some(a), None) => {
            if off_in != 0 { return Err(ESPIPE); }
            let at = splice_off(&fo, off_out)?;
            if fo.flags.load() & O_APPEND != 0 { return Err(EINVAL); }
            let mut k = match vfs::vops::try_vec_zeroed(len.min(MAX_IO)) {
                Some(v) => v,
                None => return Err(ENOMEM),
            };
            let n = a.read(&mut k, nb || fi.nonblock())?.min(k.len());
            if n == 0 { return Ok(0); }
            let w = splice_took(&a, &k[..n], if matches!(fo.kind, Kind::Socket(_)) {
                crate::net::file_send(&fo, &k[..n], if flags & SPLICE_F_MORE != 0 { crate::net::MSG_MORE } else { 0 })
            } else {
                do_write(&fo, &k[..n], at)
            })?;
            if let Some(o) = at {
                #[verifier::truncate]
                let w_u = if w >= 0 { w as u64 } else { 0 };
                #[verifier::truncate]
                let next_o = o.saturating_add(w_u) as i64;
                if write_val(off_out, &next_o).is_err() { return Err(EFAULT); }
            }
            Ok(w)
        }
        (None, Some(b)) => {
            if off_out != 0 { return Err(ESPIPE); }
            let at = splice_off(&fi, off_in)?;
            let is_fuse_in = match &fi.kind {
                Kind::Chr { dev, .. } => dev.fuse_conn_id().is_some(),
                _ => false,
            };
            b.wait_room(nb || fo.nonblock())?;
            let buf_len = (if is_fuse_in { len } else { len.min(b.room().max(1)) }).min(1024 * 1024);
            let mut k = match vfs::vops::try_vec_zeroed(buf_len) {
                Some(v) => v,
                None => return Err(ENOMEM),
            };
            let n_raw = do_read_with_nb(&fi, &mut k, at, nb || fi.nonblock(), false)?;
            if n_raw <= 0 { return Ok(0); }
            #[verifier::truncate]
            let n = (n_raw as usize).min(k.len());
            if n == 0 { return Ok(0); }
            let w = splice_into_pipe(&fi, &b, &k[..n], at.is_none(), nb || fo.nonblock())?;
            if let Some(o) = at {
                #[verifier::truncate]
                let next_o = o.saturating_add(w as u64) as i64;
                if write_val(off_in, &next_o).is_err() { return Err(EFAULT); }
            }
            Ok(w as i64)
        }
        (None, None) => Err(EINVAL),
    }
}

pub(crate) fn sys_tee(fd_in: i32, fd_out: i32, len: usize, flags: u32) -> R {
    if flags & !SPLICE_F_ALL != 0 { return Err(EINVAL); }
    if len == 0 { return Ok(0); }
    let fi = file(fd_in)?;
    let fo = file(fd_out)?;
    if !fi.readable() || !fo.writable() { return Err(EBADF); }
    let (a, b) = match (pipe_of(&fi), pipe_of(&fo)) {
        (Some(x), Some(y)) => (x, y),
        _ => return Err(EINVAL),
    };
    if a.ino == b.ino { return Err(EINVAL); }
    let nb = flags & SPLICE_F_NONBLOCK != 0;
    let k = a.peek(len.min(b.room().max(1)), nb || fi.nonblock())?;
    if k.is_empty() { return Ok(0); }
    match b.write(&k, nb || fo.nonblock()) {
        Ok(x) => Ok(x as i64),
        Err(e) => Err(e),
    }
}

pub(crate) fn sys_vmsplice(fd: i32, iov: u64, cnt: usize, flags: u32) -> R {
    if flags & !SPLICE_F_ALL != 0 { return Err(EINVAL); }
    let f = file(fd)?;
    let p = match pipe_of(&f) { Some(x) => x, None => return Err(EBADF) };
    let nb = flags & SPLICE_F_NONBLOCK != 0 || f.nonblock();
    let iovs = iovecs(iov, cnt)?;
    let mut total = 0usize;
    let mut ii: usize = 0;
    while ii < iovs.len()
        invariant
            0 <= ii <= iovs@.len(),
        decreases iovs.len() - ii,
    {
        let (b, l) = iovs[ii];
        ii += 1;
        if l == 0 { continue; }
        // vmsplice_to_pipe() / vmsplice_to_user(): only the first wait may block;
        // after that the pipe takes (or gives) what it can, so an iovec longer
        // than MAX_IO goes in MAX_IO chunks until it is done or the pipe is full
        // (or empty). CRIU's parasite vmsplices up to 1,024 pages in one iovec.
        let mut off: usize = 0;
        let mut stop = false;
        if f.writable() {
            while off < l
                invariant
                    0 <= off <= l,
                decreases l - off,
            {
                let avail = p.room();
                if total > 0 && avail == 0 { stop = true; break; }
                let cap = p.capacity();
                let mut want = l - off;
                if avail > 0 && want > avail { want = avail; }
                if avail == 0 && want > cap { want = cap; }
                if want > MAX_IO { want = MAX_IO; }
                if want == 0 { stop = true; break; }
                let src = match b.checked_add(off as u64) { Some(a) => a, None => return Err(EFAULT) };
                let mut k = crate::usermm::io_buffer(want);
                want = k.len();
                if copy_from_user(&mut k, src).is_err() {
                    return if total > 0 { Ok(total as i64) } else { Err(EFAULT) };
                }
                match p.write_some(&k, nb || total > 0) {
                    Ok(n_raw) => {
                        let n = if n_raw < want { n_raw } else { want };
                        total = total.saturating_add(n);
                        off += n;
                        if n < want || p.room() == 0 { stop = true; break; }
                    }
                    Err(e) => return if total > 0 { Ok(total as i64) } else { Err(e) },
                }
            }
        } else if f.readable() {
            while off < l
                invariant
                    0 <= off <= l,
                decreases l - off,
            {
                let mut want = l - off;
                if want > MAX_IO { want = MAX_IO; }
                let mut k = crate::usermm::io_buffer(want);
                want = k.len();
                match p.read(&mut k, nb || total > 0) {
                    Ok(n_raw) => {
                        let mut n = if n_raw < want { n_raw } else { want };
                        if n > k.len() { n = k.len(); }
                        let dst = match b.checked_add(off as u64) { Some(a) => a, None => return Err(EFAULT) };
                        if copy_to_user(dst, &k[..n]).is_err() {
                            return if total > 0 { Ok(total as i64) } else { Err(EFAULT) };
                        }
                        total = total.saturating_add(n);
                        off += n;
                        if n < want { stop = true; break; }
                    }
                    Err(e) => return if total > 0 { Ok(total as i64) } else { Err(e) },
                }
            }
        } else { return Err(EBADF); }
        if stop { break; }
    }
    Ok(total as i64)
}

pub(crate) fn iovecs(iov: u64, cnt: usize) -> Result<Vec<(u64, usize)>, i32> {
    validate_iovec_cnt(cnt)?;
    let mut v = Vec::new();
    let mut total = 0usize;
    let mut i: usize = 0;
    while i < cnt
        invariant
            0 <= i <= cnt,
            total <= isize::MAX as usize,
        decreases cnt - i,
    {
        let base_addr = match iov.checked_add(16u64.saturating_mul(i as u64)) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        let len_addr = match base_addr.checked_add(8) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        let base: u64 = match read_val(base_addr) { Ok(x) => x, Err(_) => return Err(EFAULT) };
        let len: u64 = match read_val(len_addr) { Ok(x) => x, Err(_) => return Err(EFAULT) };
        let (nt, seg) = iovec_accumulate_len(total, len)?;
        total = nt;
        v.push((base, seg));
        i += 1;
    }
    Ok(v)
}

pub(crate) fn check_rw_at(f: &File, at: Option<u64>) -> Result<(), i32> {
    if at.is_some() {
        match &f.kind {
            Kind::Inode { .. } => {}
            Kind::Chr { dev, .. } if dev.seekable() => {}
            _ => return Err(ESPIPE),
        }
    }
    Ok(())
}

spec fn iov_cur_rem(iovs: Seq<(u64, usize)>, i: usize, off: usize) -> int {
    if (i as int) < iovs.len() && (off as int) <= iovs[i as int].1 {
        iovs[i as int].1 - (off as int)
    } else {
        0
    }
}

pub(crate) fn sys_readv(fd: i32, iov: u64, cnt: usize, at: Option<u64>) -> R {
    let f = file(fd)?;
    check_rw_at(&f, at)?;
    if !f.readable() { return Err(EBADF); }
    if cnt == 1 {
        let raw: [u64; 2] = match read_val(iov) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        let l = raw[1] as usize;
        if l > isize::MAX as usize { return Err(EINVAL); }
        if l == 0 { return Ok(0); }
        return sys_read_file(&f, raw[0], l, at, false);
    }
    let iovs = iovecs(iov, cnt)?;
    if let Some((fs, loc)) = is_direct_ext4_reg(&f) {
        let mut cur_off = direct_io_start_off(&f, fs, loc, at, false, true)?;
        let mut ii: usize = 0;
        while ii < iovs.len()
            decreases iovs.len() - ii,
        {
            let (b, l) = iovs[ii];
            ii += 1;
            if l == 0 { continue; }
            check_direct_io_align(cur_off, b, l)?;
            cur_off = cur_off.saturating_add(l as u64);
        }
    }
    if matches!(&f.kind, Kind::Inode { .. }) && iovs.len() > 1 {
        const IOV_BATCH: usize = 524_288;
        let mut sum_len = 0usize;
        let mut ii: usize = 0;
        while ii < iovs.len()
            decreases iovs.len() - ii,
        {
            let (b, l) = iovs[ii];
            if l > 0 {
                if !crate::uaccess::access_ok(b, l) { return Err(EFAULT); }
                sum_len = sum_len.saturating_add(l);
            }
            ii += 1;
        }
        if sum_len == 0 { return Ok(0); }
        let mut k = crate::usermm::io_buffer(sum_len.min(IOV_BATCH));
        let mut plan: Vec<(u64, usize)> = Vec::new();
        let mut seg_i = 0usize;
        let mut seg_off = 0usize;
        let mut total = 0usize;
        while seg_i < iovs.len()
            invariant
                0 <= seg_i <= iovs@.len(),
                seg_i < iovs@.len() ==> 0 <= seg_off <= iovs@[seg_i as int].1,
            decreases (iovs@.len() - seg_i) as int, iov_cur_rem(iovs@, seg_i, seg_off),
        {
            let _si_outer = seg_i;
            let _so_outer = seg_off;
            while seg_i < iovs.len() && iovs[seg_i].1 == 0
                invariant
                    0 <= seg_i <= iovs@.len(),
                    seg_i >= _si_outer,
                    seg_i == _si_outer ==> seg_off == _so_outer,
                    seg_i < iovs@.len() ==> 0 <= seg_off <= iovs@[seg_i as int].1,
                decreases iovs.len() - seg_i,
            {
                seg_i += 1;
                seg_off = 0;
            }
            if seg_i >= iovs.len() || k.is_empty() { break; }
            plan.clear();
            let mut chunk_len = 0usize;
            let _si0 = seg_i;
            let _so0 = seg_off;
            while seg_i < iovs.len() && chunk_len < k.len()
                invariant
                    0 <= seg_i <= iovs@.len(),
                    0 <= chunk_len <= k@.len(),
                    seg_i >= _si0,
                    seg_i == _si0 ==> seg_off >= _so0,
                    seg_i < iovs@.len() ==> 0 <= seg_off <= iovs@[seg_i as int].1,
                    chunk_len > 0 ==> (seg_i > _si0 || (seg_i == _si0 && seg_off > _so0)),
                decreases iovs@.len() - seg_i, k@.len() - chunk_len,
            {
                let (b, l) = iovs[seg_i];
                if l == 0 || seg_off >= l { seg_i += 1; seg_off = 0; continue; }
                let rem = l - seg_off;
                let take = rem.min(k.len() - chunk_len);
                if take == 0 { break; }
                plan.push((b.wrapping_add(seg_off as u64), take));
                chunk_len += take;
                if seg_off + take == l { seg_i += 1; seg_off = 0; } else { seg_off += take; }
            }
            if chunk_len == 0 { break; }
            let n = match do_read(&f, &mut k[..chunk_len], checked_rw_at_offset(at, total)) {
                Ok(0) => break,
                Ok(n_raw) => {
                    if n_raw <= 0 { break; }
                    #[verifier::truncate]
                    let n = (n_raw as usize).min(chunk_len).min(k.len());
                    if n == 0 { break; }
                    n
                }
                Err(e) => {
                    if total > 0 {
                        if let Some(p) = current_process() {
                            let _ = crate::cgroup::account_io(p.pid, false, total as u64);
                        }
                        return Ok(total as i64);
                    }
                    return Err(e);
                }
            };
            let mut off_k = 0usize;
            let mut faulted = false;
            let mut pi: usize = 0;
            while pi < plan.len()
                invariant
                    0 <= pi <= plan@.len(),
                    0 <= off_k <= n,
                    n <= k@.len(),
                decreases plan.len() - pi,
            {
                let (ub, ul) = plan[pi];
                if off_k >= n { break; }
                let copy_n = ul.min(n - off_k);
                if copy_to_user(ub, &k[off_k..off_k + copy_n]).is_err() {
                    faulted = true;
                    break;
                }
                off_k += copy_n;
                pi += 1;
            }
            total = total.saturating_add(off_k);
            if faulted {
                if at.is_none() && n > off_k {
                    let cur = f.off.load();
                    f.off.store(cur.saturating_sub((n - off_k) as u64));
                }
                if total > 0 {
                    if let Some(p) = current_process() {
                        let _ = crate::cgroup::account_io(p.pid, false, total as u64);
                    }
                    return Ok(total as i64);
                }
                return Err(EFAULT);
            }
            if n < chunk_len { break; }
        }
        if total > 0 {
            if let Some(p) = current_process() {
                let _ = crate::cgroup::account_io(p.pid, false, total as u64);
            }
        }
        return Ok(total as i64);
    }
    if at.is_none() && matches!(&f.kind, Kind::Socket(_)) {
        return socket_readv(&f, &iovs);
    }
    let pipe = if at.is_none() { pipe_of(&f) } else { None };
    let mut total = 0i64;
    let mut ii: usize = 0;
    while ii < iovs.len()
        invariant
            0 <= ii <= iovs@.len(),
            total >= 0,
        decreases iovs.len() - ii,
    {
        let (b, l) = iovs[ii];
        ii += 1;
        if l == 0 { continue; }
        let r = match &pipe {
            // pipe_read() returns once it has something: only the first buffer waits
            Some(p) => {
                if !crate::uaccess::access_ok(b, l) {
                    Err(EFAULT)
                } else {
                    match p.read_to_user(b, l, total > 0 || f.nonblock()) {
                        Ok(k) => {
                            if k > 0 { crate::cgroup::account_io_char_current(false, k as u64); }
                            Ok(k as i64)
                        }
                        Err(e) => Err(e),
                    }
                }
            }
            None => sys_read(fd, b, l, checked_rw_at_offset(at, total as usize)),
        };
        // what the earlier buffers took is reported, not lost
        let n = match r {
            Ok(n) => n,
            Err(e) => return if total > 0 { Ok(total) } else { Err(e) },
        };
        if n > 0 {
            if total <= i64::MAX - n { total += n; } else { total = i64::MAX; }
        }
        #[verifier::truncate]
        let nu = if n >= 0 { n as usize } else { 0usize };
        if nu < l { break; }
    }
    Ok(total)
}

/// readv() on a socket: one receive over all the buffers, as sock_read_iter().
fn socket_readv(f: &File, iovs: &Vec<(u64, usize)>) -> (res: R)
    ensures
        res matches Ok(n) ==> 0 <= n <= MAX_IO,
{
    let mut sum: usize = 0;
    let mut i: usize = 0;
    while i < iovs.len()
        invariant
            i <= iovs@.len(),
        decreases iovs@.len() - i,
    {
        let (b, l) = iovs[i];
        if l > 0 && !crate::uaccess::access_ok(b, l) { return Err(EFAULT); }
        sum = sum.saturating_add(l);
        i += 1;
    }
    let want = sum.min(MAX_IO);
    if want == 0 { return Ok(0); }
    let Some(mut k) = take_io_buf(want, false) else { return Err(ENOMEM); };
    let r = do_read(f, &mut k.as_mut_slice()[..want], None);
    #[verifier::truncate]
    let n = match r { Ok(n) if n > 0 => (n as usize).min(want), _ => 0usize };
    let mut done: usize = 0;
    let mut i: usize = 0;
    while i < iovs.len() && done < n
        invariant
            i <= iovs@.len(),
            done <= n <= want <= k@.len(),
        decreases iovs@.len() - i,
    {
        let (b, l) = iovs[i];
        i += 1;
        let step = l.min(n - done);
        if step > 0 && copy_to_user(b, &k.as_slice()[done..done + step]).is_err() {
            break;
        }
        done += step;
    }
    put_io_buf(k);
    if done > 0 {
        crate::cgroup::account_io_current(false, done as u64);
    } else if n > 0 {
        return Err(EFAULT);
    }
    match r { Ok(_) => Ok(done as i64), Err(e) => Err(e) }
}

pub(crate) fn sys_writev(fd: i32, iov: u64, cnt: usize, at: Option<u64>) -> R {
    sys_writev_opt(fd, iov, cnt, at, false)
}

pub(crate) fn sys_writev_opt(fd: i32, iov: u64, cnt: usize, at: Option<u64>, noappend: bool) -> R {
    let f = file(fd)?;
    check_rw_at(&f, at)?;
    if !f.writable() { return Err(EBADF); }
    if cnt == 1 {
        let raw: [u64; 2] = match read_val(iov) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        let l = raw[1] as usize;
        if l > isize::MAX as usize { return Err(EINVAL); }
        if l == 0 { return Ok(0); }
        return sys_write_file(&f, raw[0], l, at, noappend, false);
    }
    let iovs = iovecs(iov, cnt)?;
    if at.is_none() {
        if matches!(&f.kind, Kind::Socket(_) | Kind::Chr { .. }) {
            let mut combined = Vec::new();
            let mut ii: usize = 0;
            while ii < iovs.len()
                decreases iovs.len() - ii,
            {
                let (b, l) = iovs[ii];
                ii += 1;
                if l == 0 { continue; }
                let take = l.min(MAX_IO.saturating_sub(combined.len()));
                if take == 0 { break; }
                let off = combined.len();
                vfs::vops::vec_resize(&mut combined, off + take, 0u8);
                if copy_from_user(&mut combined[off..], b).is_err() { return Err(EFAULT); }
            }
            if combined.is_empty() { return Ok(0); }
            return do_write_at(&f, &combined, None, noappend, false);
        }
    }
    if let Some((fs, loc)) = is_direct_ext4_reg(&f) {
        let mut cur_off = direct_io_start_off(&f, fs, loc, at, true, noappend)?;
        let mut ii: usize = 0;
        while ii < iovs.len()
            decreases iovs.len() - ii,
        {
            let (b, l) = iovs[ii];
            ii += 1;
            if l == 0 { continue; }
            check_direct_io_align(cur_off, b, l)?;
            cur_off = cur_off.saturating_add(l as u64);
        }
    }
    if matches!(&f.kind, Kind::Inode { .. }) && iovs.len() > 1 {
        const IOV_BATCH: usize = 524_288;
        let mut sum_len = 0usize;
        let mut ii: usize = 0;
        while ii < iovs.len()
            decreases iovs.len() - ii,
        {
            let (b, l) = iovs[ii];
            if l > 0 {
                if !crate::uaccess::access_ok(b, l) { return Err(EFAULT); }
                sum_len = sum_len.saturating_add(l);
            }
            ii += 1;
        }
        if sum_len == 0 { return Ok(0); }
        let mut k = crate::usermm::io_buffer(sum_len.min(IOV_BATCH));
        let mut seg_i = 0usize;
        let mut seg_off = 0usize;
        let mut total = 0usize;
        while seg_i < iovs.len()
            invariant
                0 <= seg_i <= iovs@.len(),
                seg_i < iovs@.len() ==> 0 <= seg_off <= iovs@[seg_i as int].1,
                k@.len() > 0,
            decreases (iovs@.len() - seg_i) as int, iov_cur_rem(iovs@, seg_i, seg_off),
        {
            let _si_outer = seg_i;
            let _so_outer = seg_off;
            while seg_i < iovs.len() && iovs[seg_i].1 == 0
                invariant
                    0 <= seg_i <= iovs@.len(),
                    seg_i >= _si_outer,
                    seg_i == _si_outer ==> seg_off == _so_outer,
                    seg_i < iovs@.len() ==> 0 <= seg_off <= iovs@[seg_i as int].1,
                decreases iovs.len() - seg_i,
            {
                seg_i += 1;
                seg_off = 0;
            }
            if seg_i >= iovs.len() { break; }
            let mut chunk_len = 0usize;
            let mut faulted = false;
            let _si0 = seg_i;
            let _so0 = seg_off;
            while seg_i < iovs.len() && chunk_len < k.len()
                invariant
                    0 <= seg_i <= iovs@.len(),
                    0 <= chunk_len <= k@.len(),
                    seg_i >= _si0,
                    seg_i == _si0 ==> seg_off >= _so0,
                    seg_i < iovs@.len() ==> 0 <= seg_off <= iovs@[seg_i as int].1,
                    chunk_len > 0 ==> (seg_i > _si0 || (seg_i == _si0 && seg_off > _so0)),
                decreases iovs@.len() - seg_i, k@.len() - chunk_len,
            {
                let (b, l) = iovs[seg_i];
                if l == 0 || seg_off >= l { seg_i += 1; seg_off = 0; continue; }
                let rem = l - seg_off;
                let take = rem.min(k.len() - chunk_len);
                if take == 0 { break; }
                let _old_klen = k.len();
                let mut got = take;
                if copy_from_user(&mut k.as_mut_slice()[chunk_len..chunk_len + take], b.wrapping_add(seg_off as u64)).is_err() {
                    got = 0;
                    let src0 = b.wrapping_add(seg_off as u64);
                    while got < take
                        invariant
                            0 <= got <= take,
                            chunk_len + take <= k@.len(),
                            k@.len() == _old_klen,
                        decreases take - got,
                    {
                        let addr = src0.wrapping_add(got as u64);
                        let to_pg = (4096u64 - (addr % 4096u64)) as usize;
                        let step = if take - got < to_pg { take - got } else { to_pg };
                        let at_k = chunk_len + got;
                        if copy_from_user(&mut k.as_mut_slice()[at_k..at_k + step], addr).is_err() {
                            break;
                        }
                        got += step;
                    }
                    faulted = true;
                }
                chunk_len += got;
                if seg_off + got == l { seg_i += 1; seg_off = 0; } else { seg_off += got; }
                if faulted {
                    break;
                }
            }
            if chunk_len == 0 {
                if total > 0 {
                    if let Some(p) = current_process() {
                        let _ = crate::cgroup::account_io(p.pid, true, total as u64);
                    }
                    return Ok(total as i64);
                }
                return Err(EFAULT);
            }
            match do_write_at(&f, &k[..chunk_len], checked_rw_at_offset(at, total), noappend, false) {
                Ok(n_raw) => {
                    #[verifier::truncate]
                    let n = if n_raw >= 0 { (n_raw as usize).min(chunk_len) } else { 0usize };
                    total = total.saturating_add(n);
                    if faulted || n < chunk_len { break; }
                }
                Err(e) => {
                    if total > 0 {
                        if let Some(p) = current_process() {
                            let _ = crate::cgroup::account_io(p.pid, true, total as u64);
                        }
                        return Ok(total as i64);
                    }
                    return Err(e);
                }
            }
        }
        if total > 0 {
            if let Some(p) = current_process() {
                let _ = crate::cgroup::account_io(p.pid, true, total as u64);
            }
        }
        return Ok(total as i64);
    }
    let mut total = 0i64;
    let mut ii: usize = 0;
    while ii < iovs.len()
        invariant
            0 <= ii <= iovs@.len(),
            total >= 0,
        decreases iovs.len() - ii,
    {
        let (b, l) = iovs[ii];
        ii += 1;
        if l == 0 { continue; }
        match sys_write_opt(fd, b, l, checked_rw_at_offset(at, total as usize), noappend) {
            Ok(n) => {
                if n > 0 {
                    if total <= i64::MAX - n { total += n; } else { total = i64::MAX; }
                }
                #[verifier::truncate]
                let nu = if n >= 0 { n as usize } else { 0usize };
                if nu < l { break; }
            }
            Err(e) => return if total > 0 { Ok(total) } else { Err(e) },
        }
    }
    Ok(total)
}

pub(crate) fn sys_preadv2(fd: i32, iov: u64, cnt: usize, off: i64, flags: u32) -> R {
    let at = validate_rwv2_args(off, flags)?;
    let start_pos = if (flags & RWF_DONTCACHE_BIT) != 0 {
        match at {
            Some(p) => Some(p),
            None => match file(fd) {
                Ok(f) => Some(f.off.load()),
                Err(_) => None,
            },
        }
    } else {
        None
    };
    let n = sys_readv(fd, iov, cnt, at)?;
    if n > 0 && (flags & RWF_DONTCACHE_BIT) != 0 {
        if let Some(p0) = start_pos {
            if let Ok(f) = file(fd) {
                if let Kind::Inode { fs, loc, .. } = &f.kind {
                    let end = p0.saturating_add(n as u64);
                    usermm::evict_file_cache(fs, loc.ino, p0, end);
                }
            }
        }
    }
    Ok(n)
}

pub(crate) fn sys_pwritev2(fd: i32, iov: u64, cnt: usize, off: i64, flags: u32) -> R {
    let at = validate_rwv2_args(off, flags)?;
    let start_pos = if (flags & RWF_DONTCACHE_BIT) != 0 {
        match at {
            Some(p) => Some(p),
            None => match file(fd) {
                Ok(f) => Some(f.off.load()),
                Err(_) => None,
            },
        }
    } else {
        None
    };
    let wrote = if flags & RWF_APPEND_BIT != 0 {
        let f = file(fd)?;
        check_rw_at(&f, at)?;
        if !f.writable() { return Err(EBADF); }
        if let Kind::Inode { fs, loc, .. } = &f.kind {
            let sz = fs.getattr(loc.ino)?.size;
            sys_writev_opt(fd, iov, cnt, Some(sz), false)?
        } else {
            sys_writev_opt(fd, iov, cnt, at, flags & RWF_NOAPPEND_BIT != 0)?
        }
    } else {
        sys_writev_opt(fd, iov, cnt, at, flags & RWF_NOAPPEND_BIT != 0)?
    };
    if wrote > 0 && (flags & (RWF_DSYNC_BIT | RWF_SYNC_BIT)) != 0 {
        if let Ok(f) = file(fd) {
            if let Kind::Inode { fs, loc, .. } = &f.kind {
                usermm::page_cache_fsync(fs, loc.ino)?;
                fs.fs_ctl(loc.ino, vfs::FsOp::FsyncFile((flags & RWF_SYNC_BIT) == 0))?;
            }
        }
    }
    if wrote > 0 && (flags & RWF_DONTCACHE_BIT) != 0 {
        if let Some(p0) = start_pos {
            if let Ok(f) = file(fd) {
                if let Kind::Inode { fs, loc, .. } = &f.kind {
                    let _ = usermm::page_cache_fsync(fs, loc.ino);
                    let end = p0.saturating_add(wrote as u64);
                    usermm::evict_file_cache(fs, loc.ino, p0, end);
                }
            }
        }
    }
    Ok(wrote)
}

pub(crate) fn sys_lseek(fd: i32, off: i64, whence: u32) -> R {
    let f = file(fd)?;
    if f.is_path() { return Err(EBADF); }
    let _pos_guard = if matches!(f.kind, Kind::Inode { .. }) { Some(f.pos_lock.lock()) } else { None };
    if whence == SEEK_DATA || whence == SEEK_HOLE {
        let uoff = validate_lseek_data_off(off)?;
        let new = match &f.kind {
            Kind::Inode { fs, loc, .. } => {
                if whence == SEEK_DATA { fs.seek_data(loc.ino, uoff)? } else { fs.seek_hole(loc.ino, uoff)? }
            }
            Kind::Chr { dev, .. } if dev.seekable() => {
                let sz = match dev.seek_size() { Some(s) => s, None => 0 };
                if uoff >= sz { return Err(ENXIO); }
                if whence == SEEK_DATA { uoff } else { sz }
            }
            Kind::Anon(a) => match a.seek_size() {
                Some(sz) => {
                    if uoff >= sz { return Err(ENXIO); }
                    if whence == SEEK_DATA { uoff } else { sz }
                }
                None => return Err(ESPIPE),
            },
            _ => return Err(ESPIPE),
        };
        let mut d = f.dir.lock_irqsave();
        f.off.store(new);
        if new == 0 {
            *d = None;
            f.has_dir_cache.store_relaxed(false);
        }
        return Ok(new as i64);
    }
    if whence == crate::syscall::SEEK_END {
        if let Kind::Inode { fs, loc, .. } = &f.kind {
            let sa = fs.getattr(loc.ino)?;
            // dcache_dir_lseek() (tmpfs, ramfs, the initramfs rootfs) takes
            // only SEEK_SET and SEEK_CUR.
            if vfs::is_dir(sa.mode) && (fs_is_tmp_or_ram(fs.name()) || vfs::vops::str_eq(fs.name(), "rootfs")) {
                return Err(EINVAL);
            }
            if sa.mode & vfs::S_IFMT == vfs::S_IFREG && vfs::vops::str_eq(fs.name(), "proc") {
                if let Some(ref pp) = f.path {
                    let pb = pp.as_str().as_bytes();
                    if pb.len() > 6 && vfs::vops::str_starts_with(pp, "/proc/") {
                        // a file directly in /proc, not under a pid or a subdirectory
                        let mut top = pb[6] < b'0' || pb[6] > b'9';
                        let mut bi: usize = 6;
                        while bi < pb.len() && top
                            invariant
                                6 <= bi <= pb@.len(),
                            decreases pb@.len() - bi,
                        {
                            if pb[bi] == b'/' {
                                top = false;
                            }
                            bi += 1;
                        }
                        // the ones that are not seq_file: kcore, kmsg, sysrq-trigger, kpage*, config.gz
                        if top
                            && !vfs::vops::str_eq(pp, "/proc/kcore")
                            && !vfs::vops::str_eq(pp, "/proc/kmsg")
                            && !vfs::vops::str_eq(pp, "/proc/sysrq-trigger")
                            && !vfs::vops::str_eq(pp, "/proc/config.gz")
                            && !vfs::vops::str_starts_with(pp, "/proc/kpage")
                        {
                            return Err(EINVAL);
                        }
                    }
                }
            }
        }
    }
    let size = match &f.kind {
        Kind::Inode { fs, loc, .. } => fs.getattr(loc.ino)?.size,
        Kind::Chr { dev, .. } if dev.seekable() => match dev.seek_size() { Some(s) => s, None => 0 },
        Kind::Anon(a) => match a.seek_size() { Some(sz) => sz, None => return Err(ESPIPE) },
        _ => return Err(ESPIPE),
    };
    let mut d = f.dir.lock_irqsave();
    let new = lseek_compute(f.off.load(), size, off, whence)?;
    f.off.store(new);
    if new == 0 { *d = None; }
    Ok(new as i64)
}

/// filldir64(): entries go out one at a time, and a fault after the first ends
/// the call with what was copied. Returns the bytes copied and the d_off of the
/// last entry copied (where the next call starts).
fn copy_dirents_partial(ubuf: u64, src: &[u8], written: usize) -> (r: Result<(usize, u64), i32>)
    ensures
        r.is_ok() ==> 0 < r.unwrap().0 && r.unwrap().0 <= written,
        r.is_err() ==> r.unwrap_err() == EFAULT,
{
    if written > src.len() { return Err(EFAULT); }
    let mut pos: usize = 0;
    let mut last_off: u64 = 0;
    while pos < written
        invariant
            pos <= written,
            written <= src@.len(),
        decreases written - pos,
    {
        if written - pos < 24 { break; }
        let reclen = (src[pos + 16] as usize) + (src[pos + 17] as usize) * 256;
        if reclen < 24 || reclen > written - pos { break; }
        let dst = match ubuf.checked_add(pos as u64) {
            Some(d) => d,
            None => break,
        };
        if copy_to_user(dst, &src[pos..pos + reclen]).is_err() { break; }
        last_off = vfs::vops::u64_from_le([
            src[pos + 8], src[pos + 9], src[pos + 10], src[pos + 11],
            src[pos + 12], src[pos + 13], src[pos + 14], src[pos + 15],
        ]);
        pos += reclen;
    }
    if pos == 0 { return Err(EFAULT); }
    Ok((pos, last_off))
}

fn finish_getdents64_fast(
    f: &process::File,
    f_ns: &Vfs,
    fs: &vfs::FsHandle,
    loc: Loc,
    i_init: usize,
    ubuf: u64,
    written: usize,
    dir_attr: &vfs::Attr,
    src: &[u8],
) -> R {
    if i_init == 0 && (f.flags.load_relaxed() & 0o1000000) == 0 {
        let now = crate::time::realtime_ns() / 1_000_000_000;
        if dir_attr.atime != now && !f_ns.is_ro(loc) {
            let mf = f_ns.mount_flags(loc);
            if mf & (vfs::MNT_NOATIME | vfs::MNT_NODIRATIME) == 0
                && (mf & vfs::MNT_RELATIME == 0
                    || dir_attr.atime <= dir_attr.mtime
                    || dir_attr.atime <= dir_attr.ctime
                    || now.saturating_sub(dir_attr.atime) >= 86400)
            {
                let _ = fs.setattr(loc.ino, &vfs::SetAttr { atime: Some(now), ..Default::default() });
            }
        }
    }
    if written > 0 && written <= src.len() && copy_to_user(ubuf, &src[..written]).is_err() {
        let (n, next) = copy_dirents_partial(ubuf, src, written)?;
        f.off.store(next);
        return Ok(n as i64);
    }
    Ok(written as i64)
}

pub(crate) fn sys_getdents64(fd: i32, ubuf: u64, count: usize) -> R {
    crate::trace::on_func("vfs_readdir");
    let f = file(fd)?;
    if f.is_path() { return Err(EBADF); }
    let (f_ns, fs, loc) = match &f.kind {
        Kind::Inode { ns: f_ns, fs, loc } => (f_ns, fs, loc),
        _ => return Err(ENOTDIR),
    };
    if count == 0 || count > 0x7fff_ffffusize { return Err(EINVAL); }
    if !crate::uaccess::access_ok(ubuf, count) { return Err(EFAULT); }
    {
        let _pos_guard = f.pos_lock.lock();
        if !f.has_dir_cache.load_relaxed() {
            let i_init = f.off.load() as usize;
            if i_init > 0 && fs.dir_is_eof(loc.ino, i_init) {
                return Ok(0);
            }
            if count <= 4096 {
                let mut sbuf = [0u8; 4096];
                if let Some((written, next_idx, dir_attr)) = fs.getdents64_into(loc.ino, i_init, &mut sbuf[..count])? {
                    f.off.store(next_idx as u64);
                    vfs::vops::drop_val(_pos_guard);
                    return finish_getdents64_fast(&f, f_ns, fs, *loc, i_init, ubuf, written, &dir_attr, &sbuf);
                }
            } else {
                let cap = if count > 32768 { 32768 } else { count };
                let mut hbuf = vfs::vops::vec_zeroed(cap);
                if let Some((written, next_idx, dir_attr)) = fs.getdents64_into(loc.ino, i_init, &mut hbuf.as_mut_slice()[..cap])? {
                    f.off.store(next_idx as u64);
                    vfs::vops::drop_val(_pos_guard);
                    return finish_getdents64_fast(&f, f_ns, fs, *loc, i_init, ubuf, written, &dir_attr, hbuf.as_slice());
                }
            }
        }
    }
    if fs.getattr(loc.ino)?.nlink == 0 { return Err(ENOENT); }
    if f.dir.lock_irqsave().is_none() {
        let list = fs.readdir(loc.ino)?;
        let mut c = f.dir.lock_irqsave();
        if c.is_none() {
            *c = Some(list);
            f.has_dir_cache.store_relaxed(true);
        }
    }
    if f.off.load() == 0 {
        touch_atime(f_ns, fs, *loc, f.flags.load(), true);
    }
    let cache = f.dir.lock_irqsave();
    let ents = match &*cache {
        Some(v) => v,
        None => return Err(EBADF),
    };
    let mut out = Vec::new();
    let i_init = f.off.load() as usize;
    if i_init >= ents.len() { return Ok(0); }
    let mut i = i_init;
    while i < ents.len()
        invariant
            0 <= i <= ents@.len(),
            out@.len() <= count,
        decreases ents.len() - i,
    {
        let e = &ents[i];
        let nb = e.name.as_str().as_bytes();
        let nblen = nb.len();
        if nblen > 4096 { break; }
        let reclen = (nblen + 27) & !7;
        proof {
            assert((nblen <= 4096usize) ==> (
                ((add(nblen, 27usize) & !7usize) >= add(19usize, nblen))
                && ((add(nblen, 27usize) & !7usize) <= 4128usize)
            )) by (bit_vector);
        }
        if reclen > count - out.len() { break; }
        let start = out.len();
        if start > usize::MAX - reclen { break; }
        vfs::vops::vec_resize(&mut out, start + reclen, 0u8);
        fs_put_u64_le(&mut out, start, e.ino);
        #[verifier::truncate]
        let next_off_v = (i + 1) as i64 as u64;
        fs_put_u64_le(&mut out, start + 8, next_off_v);
        #[verifier::truncate]
        let reclen_u16 = reclen as u16;
        fs_put_u16_le(&mut out, start + 16, reclen_u16);
        out[start + 18] = e.dtype;
        let _out_len = out.len();
        let mut ci: usize = 0;
        while ci < nblen
            invariant
                0 <= ci <= nblen,
                nblen == nb@.len(),
                out@.len() == _out_len,
                _out_len <= count,
                start + 19 + nblen <= _out_len,
            decreases nblen - ci,
        {
            out[start + 19 + ci] = nb[ci];
            ci += 1;
        }
        i += 1;
    }
    if out.is_empty() && i < ents.len() { return Err(EINVAL); }
    f.off.store(i as u64);
    vfs::vops::drop_val(cache);
    if copy_to_user(ubuf, &out).is_err() {
        let (n, next) = copy_dirents_partial(ubuf, &out, out.len())?;
        f.off.store(next);
        return Ok(n as i64);
    }
    Ok(out.len() as i64)
}

pub(crate) fn sys_pipe2(fds: u64, flags: u32) -> R {
    const ENOPKG: i32 = 65;
    // __do_pipe_flags(): unknown flags are EINVAL; O_NOTIFICATION_PIPE
    // (== O_EXCL) needs CONFIG_WATCH_QUEUE, which this kernel lacks.
    if flags & !(O_CLOEXEC | O_NONBLOCK | O_DIRECT | O_EXCL) != 0 {
        return Err(EINVAL);
    }
    if flags & O_EXCL != 0 {
        return Err(ENOPKG);
    }
    let p = process::Pipe::new();
    let r = File::new(Kind::PipeRead(p.clone()), O_RDONLY | (flags & O_NONBLOCK));
    let w = File::new(Kind::PipeWrite(p), O_WRONLY | (flags & O_NONBLOCK));
    let t = files()?;
    let (a, b) = t.alloc_pair(
        Fd { file: r, cloexec: flags & O_CLOEXEC != 0 },
        Fd { file: w, cloexec: flags & O_CLOEXEC != 0 },
    )?;
    if write_val(fds, &[a, b]).is_err() {
        let _ = t.close(a);
        let _ = t.close(b);
        return Err(EFAULT);
    }
    Ok(0)
}

pub(crate) fn sys_dup3(old: i32, new: i32, flags: u32) -> R {
    let cloexec = validate_dup3_pre(old, new, flags)?;
    let lim = rlimit_nofile();
    let new_idx = validate_dup3_newfd(new, lim)?;
    let t = files()?;
    let f = t.get_fd(old)?;
    let prev = t.set(new_idx, Fd { file: f, cloexec })?;
    if let Some(pfile) = prev {
        if let Some(proc_) = current_process() {
            if proc_.posix_lock_bloom.load_relaxed() != 0 && crate::locks::has_any_locks() {
                if let Some(key) = crate::locks::inode_key(&pfile) {
                    crate::locks::release_posix_locks_for_proc(&proc_, key);
                }
            }
        }
    }
    Ok(new as i64)
}

/// find_vpid(): whether `vpid` names a thread, a process, or a process group or session
/// in use, in the caller's pid namespace.
fn vpid_in_use(vpid: i32) -> (yes: bool)
    ensures
        vpid <= 0i32 ==> !yes,
{
    if vpid <= 0 {
        return false;
    }
    let hp = match crate::nsproxy::host_pid_for_current(vpid as u32) {
        Some(x) => x,
        None => return false,
    };
    if process::find_thread(hp).is_some() || process::find_process(hp).is_some() {
        return true;
    }
    let tbl = process::PROCS.lock_irqsave();
    let pids = vfs::vops::btree_keys(&*tbl);
    let mut i: usize = 0;
    while i < pids.len()
        invariant
            0 <= i <= pids@.len(),
            vpid > 0i32,
        decreases pids@.len() - i,
    {
        if let Some(p) = tbl.get(&pids[i]) {
            if p.pgid.load() == hp || p.sid.load() == hp {
                return true;
            }
        }
        i += 1;
    }
    false
}

pub(crate) fn sys_fcntl(fd: i32, cmd: u32, arg: u64) -> R {
    const F_DUPFD: u32 = 0;
    const F_GETFD: u32 = 1;
    const F_SETFD: u32 = 2;
    const F_GETFL: u32 = 3;
    const F_SETFL: u32 = 4;
    const F_GETLK: u32 = 5;
    const F_SETLK: u32 = 6;
    const F_SETLKW: u32 = 7;
    const F_SETOWN: u32 = 8;
    const F_GETOWN: u32 = 9;
    const F_SETSIG: u32 = 10;
    const F_GETSIG: u32 = 11;
    const F_SETOWN_EX: u32 = 15;
    const F_GETOWN_EX: u32 = 16;
    const F_OFD_GETLK: u32 = 36;
    const F_OFD_SETLK: u32 = 37;
    const F_OFD_SETLKW: u32 = 38;
    const F_SETLEASE: u32 = 1024;
    const F_GETLEASE: u32 = 1025;
    const F_NOTIFY: u32 = 1026;
    const F_DUPFD_QUERY: u32 = 1027;
    const F_CREATED_QUERY: u32 = 1028;
    const F_DUPFD_CLOEXEC: u32 = 1030;
    const F_SETPIPE_SZ: u32 = 1031;
    const F_GETPIPE_SZ: u32 = 1032;
    const F_ADD_SEALS: u32 = 1033;
    const F_GET_SEALS: u32 = 1034;
    let f = file(fd)?;
    // check_fcntl_cmd(): an O_PATH fd takes only these.
    if f.is_path()
        && !(cmd == F_DUPFD || cmd == F_DUPFD_CLOEXEC || cmd == F_DUPFD_QUERY || cmd == F_GETFD
            || cmd == F_SETFD || cmd == F_GETFL || cmd == F_CREATED_QUERY)
    {
        return Err(EBADF);
    }
    match cmd {
        F_DUPFD | F_DUPFD_CLOEXEC => {
            #[verifier::truncate]
            let min_fd = arg as usize;
            let t = files()?;
            match t.alloc(min_fd, Fd { file: f, cloexec: cmd == F_DUPFD_CLOEXEC }) {
                Ok(x) => Ok(x as i64),
                Err(e) => Err(e),
            }
        }
        F_GETFD => {
            let t = files()?;
            let ce = t.get_cloexec(fd)?;
            Ok(fcntl_fd_cloexec_flag(ce))
        }
        F_SETFD => {
            let t = files()?;
            t.set_cloexec(fd, fcntl_decode_fd_cloexec(arg))?;
            Ok(0)
        }
        F_GETFL => Ok(f.flags.load() as i64),
        F_SETFL => {
            let cur = f.flags.load();
            let next = fcntl_apply_setfl(cur, arg);
            // fasync_helper() records the fd that turns O_ASYNC on (fa_fd): si_fd.
            if (cur & O_ASYNC) == 0 && (next & O_ASYNC) != 0 {
                f.async_fd.store(fd);
            }
            f.flags.store(next);
            if (cur ^ next) & O_NONBLOCK != 0 {
                if let Kind::Chr { dev, .. } = &f.kind {
                    let _ = dev.ioctl(DEV_FIONBIO, if next & O_NONBLOCK != 0 { 1 } else { 0 });
                }
            }
            if next & O_ASYNC != 0 {
                if let Kind::PipeRead(p) | Kind::PipeRW(p) = &f.kind {
                    let fid = Shared::id(&f);
                    let mut af = p.async_files.lock_irqsave();
                    let af_ref = &mut *af;
                    let af_len = af_ref.len();
                    let mut seen = false;
                    let mut wi: usize = 0;
                    while wi < af_len
                        invariant
                            0 <= wi <= af_len,
                            af_len == af_ref@.len(),
                        decreases af_len - wi,
                    {
                        if af_ref[wi].id() == fid {
                            seen = true;
                            break;
                        }
                        wi += 1;
                    }
                    if !seen {
                        af_ref.push(Shared::downgrade(&f));
                    }
                    p.has_async.store(true);
                }
            }
            Ok(0)
        }
        F_SETOWN => {
            let (oty, pid) = fcntl_encode_setown(arg)?;
            if pid != 0 && !vpid_in_use(pid) {
                return Err(ESRCH);
            }
            let sc = crate::perm::current();
            f.owner_type.store(oty);
            f.owner_pid.store(pid);
            f.owner_uid.store(sc.uid);
            f.owner_euid.store(sc.euid);
            f.owner_userns.store(sc.userns);
            f.owner_cred_set.store(true);
            Ok(0)
        }
        F_GETOWN => {
            let p = f.owner_pid.load() as i64;
            let ty = f.owner_type.load();
            Ok(if ty == 2 { -p } else { p })
        }
        F_SETSIG => {
            let sig = fcntl_validate_setsig(arg)?;
            f.f_sig.store(sig);
            Ok(0)
        }
        F_GETSIG => Ok(f.f_sig.load() as i64),
        F_SETOWN_EX => {
            let ex: [i32; 2] = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            let (oty, pid) = fcntl_validate_setown_ex(ex[0], ex[1])?;
            if pid != 0 && !vpid_in_use(pid) {
                return Err(ESRCH);
            }
            let sc = crate::perm::current();
            f.owner_type.store(oty);
            f.owner_pid.store(pid);
            f.owner_uid.store(sc.uid);
            f.owner_euid.store(sc.euid);
            f.owner_userns.store(sc.userns);
            f.owner_cred_set.store(true);
            Ok(0)
        }
        F_GETOWN_EX => {
            let ex = [f.owner_type.load() as i32, f.owner_pid.load()];
            if write_val(arg, &ex).is_err() { return Err(EFAULT); }
            Ok(0)
        }
        F_GETLK | F_OFD_GETLK => {
            let mut fl: crate::locks::FlockArg = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            crate::locks::fcntl_getlk(&f, &mut fl, cmd == F_OFD_GETLK)?;
            if write_val(arg, &fl).is_err() { return Err(EFAULT); }
            Ok(0)
        }
        F_SETLK | F_SETLKW | F_OFD_SETLK | F_OFD_SETLKW => {
            let fl: crate::locks::FlockArg = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            crate::locks::fcntl_setlk(
                &f,
                &fl,
                cmd >= F_OFD_GETLK,
                cmd == F_SETLKW || cmd == F_OFD_SETLKW,
            )?;
            Ok(0)
        }
        F_SETLEASE => {
            crate::locks::fcntl_setlease(&f, arg as i64)
        }
        F_GETLEASE => {
            crate::locks::fcntl_getlease(&f)
        }
        F_NOTIFY => {
            crate::anon::dnotify_set(&f, fd, arg)
        }
        F_CREATED_QUERY => Ok(i64::from(f.created)),
        F_GETPIPE_SZ | F_SETPIPE_SZ => {
            let p = match &f.kind { Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => p.clone(), _ => return Err(EBADF) };
            if cmd == F_GETPIPE_SZ {
                Ok(p.capacity() as i64)
            } else {
                match p.set_capacity(arg as u32 as usize) { Ok(n) => Ok(n as i64), Err(e) => Err(e) }
            }
        }
        F_ADD_SEALS | F_GET_SEALS => {
            memfd_fcntl(&f, cmd == F_ADD_SEALS, arg as u32)
        }
        _ => Err(EINVAL),
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct ProcmapQuery {
    size: u64,
    query_flags: u64,
    query_addr: u64,
    vma_start: u64,
    vma_end: u64,
    vma_flags: u64,
    vma_page_size: u64,
    vma_offset: u64,
    inode: u64,
    dev_major: u32,
    dev_minor: u32,
    vma_name_size: u32,
    build_id_size: u32,
    vma_name_addr: u64,
    build_id_addr: u64,
}

impl crate::uaccess::UserBytes for ProcmapQuery {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 104];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(ProcmapQuery {
            size: crate::uaccess::ub_get_u64(&b, 0),
            query_flags: crate::uaccess::ub_get_u64(&b, 8),
            query_addr: crate::uaccess::ub_get_u64(&b, 16),
            vma_start: crate::uaccess::ub_get_u64(&b, 24),
            vma_end: crate::uaccess::ub_get_u64(&b, 32),
            vma_flags: crate::uaccess::ub_get_u64(&b, 40),
            vma_page_size: crate::uaccess::ub_get_u64(&b, 48),
            vma_offset: crate::uaccess::ub_get_u64(&b, 56),
            inode: crate::uaccess::ub_get_u64(&b, 64),
            dev_major: crate::uaccess::ub_get_u32(&b, 72),
            dev_minor: crate::uaccess::ub_get_u32(&b, 76),
            vma_name_size: crate::uaccess::ub_get_u32(&b, 80),
            build_id_size: crate::uaccess::ub_get_u32(&b, 84),
            vma_name_addr: crate::uaccess::ub_get_u64(&b, 88),
            build_id_addr: crate::uaccess::ub_get_u64(&b, 96),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 104];
        crate::uaccess::ub_put_u64(&mut b, 0, self.size);
        crate::uaccess::ub_put_u64(&mut b, 8, self.query_flags);
        crate::uaccess::ub_put_u64(&mut b, 16, self.query_addr);
        crate::uaccess::ub_put_u64(&mut b, 24, self.vma_start);
        crate::uaccess::ub_put_u64(&mut b, 32, self.vma_end);
        crate::uaccess::ub_put_u64(&mut b, 40, self.vma_flags);
        crate::uaccess::ub_put_u64(&mut b, 48, self.vma_page_size);
        crate::uaccess::ub_put_u64(&mut b, 56, self.vma_offset);
        crate::uaccess::ub_put_u64(&mut b, 64, self.inode);
        crate::uaccess::ub_put_u32(&mut b, 72, self.dev_major);
        crate::uaccess::ub_put_u32(&mut b, 76, self.dev_minor);
        crate::uaccess::ub_put_u32(&mut b, 80, self.vma_name_size);
        crate::uaccess::ub_put_u32(&mut b, 84, self.build_id_size);
        crate::uaccess::ub_put_u64(&mut b, 88, self.vma_name_addr);
        crate::uaccess::ub_put_u64(&mut b, 96, self.build_id_addr);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

/// FIONBIO as a device sees it: the file's O_NONBLOCK is now `arg != 0`, a value
/// and not an address. sys_ioctl() handles a program's own FIONBIO itself.
pub(crate) const DEV_FIONBIO: u32 = 0x5421;

fn ioctl_ficlone_check_file(kf: &File) -> Result<(), i32> {
    match &kf.kind {
        Kind::Inode { ns, loc, .. } => {
            let a = ns.stat(*loc)?;
            if vfs::is_dir(a.mode) { return Err(EISDIR); }
            if (a.mode & vfs::S_IFMT) != vfs::S_IFREG { return Err(EINVAL); }
            Ok(())
        }
        _ => Err(EINVAL),
    }
}

pub(crate) fn sys_ioctl(fd: i32, cmd: u32, arg: u64) -> R {
    let f = match crate::sched::current_file_fast(fd) {
        Some(r) => r?,
        None => file(fd)?,
    };
    if f.is_path() { return Err(EBADF); }
    if cmd == 0x5451 || cmd == 0x5450 {
        let t = files()?;
        t.set_cloexec(fd, cmd == 0x5451)?;
        return Ok(0);
    }
    if cmd == 0x5421 {
        let on: i32 = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        if on != 0 { let _ = f.flags.fetch_or(O_NONBLOCK); } else { let _ = f.flags.fetch_and(!O_NONBLOCK); }
        if let Kind::Chr { dev, .. } = &f.kind {
            let _ = dev.ioctl(DEV_FIONBIO, if on != 0 { 1 } else { 0 });
        }
        return Ok(0);
    }
    if cmd == 0x5452 {
        const O_ASYNC: u32 = 0o20000;
        let on: i32 = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        if on != 0 { let _ = f.flags.fetch_or(O_ASYNC); } else { let _ = f.flags.fetch_and(!O_ASYNC); }
        return Ok(0);
    }
    if cmd == 0x4004_9409 || cmd == 0x4020_940d {
        if !f.writable() { return Err(EBADF); }
        let (src_fd, src_off, src_len, dst_off) = if cmd == 0x4004_9409 {
            (arg as i32, 0u64, 0u64, 0u64)
        } else {
            let r: [u64; 4] = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            (r[0] as i64 as i32, r[1], r[2], r[3])
        };
        let sf = file(src_fd)?;
        if !sf.readable() { return Err(EBADF); }
        ioctl_ficlone_check_file(&f)?;
        ioctl_ficlone_check_file(&sf)?;
        let _ = (src_off, src_len, dst_off);
        return Err(EOPNOTSUPP);
    }
    match &f.kind {
        Kind::Chr { dev, ns, loc } => {
            if f.ll_ioctl_dev_denied.load() {
                return Err(EACCES);
            }
            if crate::landlock::has_rules() {
                let p_str = match ns.path_of(*loc) {
                    Ok(s) => s,
                    Err(_) => String::new(),
                };
                crate::landlock::landlock_may_ioctl(&p_str, true, cmd)?;
            }
            if cmd == 0x5441 { return crate::tty::tiocgptpeer(dev, arg as u32, ns); }
            if let Some(res) = crate::drm::try_ioctl_create_lease(dev, cmd, arg, ns, *loc) { return res; }
            dev.ioctl(cmd, arg)
        }
        Kind::Socket(sk) => sk.0.ioctl(cmd, arg),
        Kind::Anon(a) if cmd != 0x541b => a.ioctl(cmd, arg),
        Kind::Inode { ns: _, fs, loc: _ } if cmd == 0x8004_587d => {
            // EXT4_IOC_SHUTDOWN (_IOR('X', 125, __u32)): cleanly checkpoint & flush FS on shutdown.
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(EPERM);
            }
            let _ = fs.unmount();
            Ok(0)
        }
        Kind::Inode { ns, fs, loc } if cmd == FS_IOC_GETFLAGS || cmd == FS_IOC_SETFLAGS => {
            let key = (fs.sb_id(), loc.ino);
            if cmd == FS_IOC_GETFLAGS {
                let fl = inode_flags(ns, *loc);
                match write_val(arg, &fl) {
                    Ok(_) => return Ok(0),
                    Err(e) => return Err(efault(e)),
                }
            }
            if ns.is_ro(*loc) { return Err(EROFS); }
            let fl: u32 = match read_val(arg) {
                Ok(v) => v,
                Err(e) => return Err(efault(e)),
            };
            let st = ns.stat(*loc)?;
            crate::perm::owner_or_capable(&st)?;
            let cur = inode_flags(ns, *loc);
            if ((cur ^ fl) & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0 && !crate::perm::has(CAP_LINUX_IMMUTABLE) {
                return Err(EPERM);
            }
            match fs.fs_ctl(loc.ino, vfs::FsOp::SetIflags(fl)) {
                Ok(_) => {
                    if fl != 0 { INODE_FLAGS_ACTIVE.store(true); }
                    if (fl & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL)) != 0 {
                        IMMUTABLE_APPEND_ACTIVE.store(true);
                    }
                    clear_inode_flags(key);
                }
                Err(e) => {
                    if e == ENOTTY || e == EOPNOTSUPP {
                        let mut g = INODE_FLAGS.lock_irqsave();
                        if fl == 0 { g.remove(&key); } else {
                            g.insert(key, fl);
                            INODE_FLAGS_ACTIVE.store(true);
                            INODE_FLAGS_MAP_ACTIVE.store(true);
                            if (fl & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL)) != 0 {
                                IMMUTABLE_APPEND_ACTIVE.store(true);
                            }
                        }
                    } else {
                        return Err(e);
                    }
                }
            }
            Ok(0)
        }
        Kind::Inode { ns, fs, loc } if cmd == FS_IOC_ENABLE_VERITY => fsverity_ioctl_enable(&f, ns, fs, *loc, arg),
        Kind::Inode { fs, loc, .. } if cmd == FS_IOC_MEASURE_VERITY => fsverity_ioctl_measure(fs, *loc, arg),
        Kind::Inode { fs, loc, .. } if cmd == FS_IOC_READ_VERITY_METADATA => fsverity_ioctl_read_metadata(fs, *loc, arg),
        Kind::Inode { fs, loc, .. } if vfs::vops::str_eq(fs.name(), "proc") && cmd == 0xc068_6611 => { // PROCMAP_QUERY
            let pid = match crate::procfs::maps_inode_pid(loc.ino) {
                Some(v) => v,
                None => return Err(ENOTTY),
            };
            let mut q: ProcmapQuery = match read_val(arg) {
                Ok(v) => v,
                Err(e) => return Err(efault(e)),
            };
            if q.size < 104 { return Err(EINVAL); }
            if q.size > 4096 { return Err(E2BIG); }
            if q.query_flags & !0x3f != 0 { return Err(EINVAL); }
            if (q.vma_name_size == 0) != (q.vma_name_addr == 0) || (q.build_id_size == 0) != (q.build_id_addr == 0) {
                return Err(EINVAL);
            }
            let proc_obj = match process::find_process(pid) {
                Some(v) => v,
                None => return Err(ESRCH),
            };
            let mm = proc_obj.mm.lock_irqsave().clone();
            let req_perms = q.query_flags & 0x0f;
            let want_file = q.query_flags & 0x20 != 0;
            let cover_or_next = q.query_flags & 0x10 != 0;
            let matched = {
                let g = mm.lock();
                let mut hit: Option<(u64, u64, u64, u64, u64, u32, String)> = None;
                let vkeys = vfs::vops::btree_keys(&g.vmas);
                let mut vki: usize = 0;
                while vki < vkeys.len()
                    invariant
                        0 <= vki <= vkeys@.len(),
                    decreases vkeys@.len() - vki,
                {
                    let vk = vkeys[vki];
                    vki += 1;
                    let Some(v) = g.vmas.get(&vk) else { continue; };
                    if !cover_or_next {
                        if q.query_addr < v.start { break; }
                        if q.query_addr >= v.end { continue; }
                    } else if v.end <= q.query_addr {
                        continue;
                    }
                    let vf = (if v.prot & 1 != 0 { 1u64 } else { 0 })
                        | (if v.prot & 2 != 0 { 2u64 } else { 0 })
                        | (if v.prot & 4 != 0 { 4u64 } else { 0 })
                        | (if v.shared && v.special.is_none() { 8u64 } else { 0 });
                    if (vf & req_perms) != req_perms || (want_file && v.file.is_none()) {
                        if !cover_or_next { break; }
                        continue;
                    }
                    let (voff, ino, dev_min, name) = match (&v.file, &v.special) {
                        (Some((rf, o)), _) => (*o, rf.ino, rf.dev as u32, rf.path.clone()),
                        (None, Some((nm, _, pgoff))) => ((*pgoff as u64).saturating_mul(4096), 0, 0, String::from(*nm)),
                        (None, None) => (0, 0, 0, String::from(if v.grows_down { "[stack]" } else if v.is_brk { "[heap]" } else { "" })),
                    };
                    hit = Some((v.start, v.end, vf, voff, ino, dev_min, name));
                    break;
                }
                hit
            };
            let (vs, ve, vf, voff, ino, dev_min, name) = match matched {
                Some(v) => v,
                None => return Err(ENOENT),
            };
            q.vma_start = vs;
            q.vma_end = ve;
            q.vma_flags = vf;
            q.vma_page_size = 4096;
            q.vma_offset = voff;
            q.inode = ino;
            q.dev_major = 0;
            q.dev_minor = dev_min;
            if q.vma_name_size > 0 {
                if name.is_empty() {
                    q.vma_name_size = 0;
                } else {
                    let nlen = name.as_str().len();
                    if nlen >= usize::MAX { return Err(E2BIG); }
                    let need = nlen + 1;
                    if (q.vma_name_size as usize) < need { return Err(E2BIG); }
                    let mut bytes: Vec<u8> = Vec::new(); vfs::vops::vec_extend_from_slice(&mut bytes, name.as_str().as_bytes());
                    bytes.push(0);
                    match copy_to_user(q.vma_name_addr, &bytes) {
                        Ok(_) => {}
                        Err(e) => return Err(efault(e)),
                    }
                    q.vma_name_size = need as u32;
                }
            }
            if q.build_id_size > 0 {
                q.build_id_size = 0;
            }
            match write_val(arg, &q) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        Kind::Inode { ns: f_ns, fs, loc } if vfs::vops::str_eq(fs.name(), "proc") && ((cmd >> 8) & 0xff) == 0xb7 => {
            let (kind, id) = match crate::procfs::ns_inode_info(loc.ino) {
                Some(v) => v,
                None => return Err(ENOTTY),
            };
            match cmd {
                0xb701 => {
                    let owner_opt = match &f.pinned_ns {
                        Some(crate::nsproxy::PinnedNs::Mnt(m)) => {
                            let u = match m.as_ref() {
                                Some(x) => x.owner.clone(),
                                None => crate::nsproxy::NsProxy::init().user,
                            };
                            Some(u)
                        }
                        Some(crate::nsproxy::PinnedNs::Uts(u)) => Some(u.owner.clone()),
                        Some(crate::nsproxy::PinnedNs::Ipc(ic)) => Some(ic.owner.clone()),
                        Some(crate::nsproxy::PinnedNs::Net(n)) => Some(n.owner.clone()),
                        Some(crate::nsproxy::PinnedNs::User(u)) => u.parent.clone(),
                        Some(crate::nsproxy::PinnedNs::Cgroup(cg)) => Some(cg.owner.clone()),
                        Some(crate::nsproxy::PinnedNs::Pid(p)) => Some(p.owner.clone()),
                        Some(crate::nsproxy::PinnedNs::Time(t)) => Some(t.owner.clone()),
                        None => crate::nsproxy::owner_of_ns(kind, id),
                    };
                    let owner = match owner_opt {
                        Some(o) => o,
                        None => return Err(EPERM),
                    };
                    if !owner.descends_from(&crate::nsproxy::current().user) {
                        return Err(EPERM);
                    }
                    let ino = match crate::procfs::encode_ns_inode("user", owner.id) {
                        Some(i) => i,
                        None => return Err(EINVAL),
                    };
                    let nf = File::new(Kind::Inode { ns: f_ns.clone(), loc: Loc { mnt: loc.mnt, ino }, fs: fs.clone() }, O_RDONLY);
                    install(nf, true)
                }
                0xb702 => {
                    if vfs::vops::str_eq(kind, "user") {
                        let u = match &f.pinned_ns {
                            Some(crate::nsproxy::PinnedNs::User(u)) => u.clone(),
                            _ => match crate::nsproxy::find_user_ns(id) {
                                Some(u) => u,
                                None => return Err(EPERM),
                            },
                        };
                        let parent = match u.parent.clone() {
                            Some(p) => p,
                            None => return Err(EPERM),
                        };
                        if !parent.descends_from(&crate::nsproxy::current().user) {
                            return Err(EPERM);
                        }
                        let ino = match crate::procfs::encode_ns_inode("user", parent.id) {
                            Some(i) => i,
                            None => return Err(EINVAL),
                        };
                        let nf = File::new(Kind::Inode { ns: f_ns.clone(), loc: Loc { mnt: loc.mnt, ino }, fs: fs.clone() }, O_RDONLY);
                        install(nf, true)
                    } else if vfs::vops::str_eq(kind, "pid") || vfs::vops::str_eq(kind, "pid_for_children") {
                        let p = match &f.pinned_ns {
                            Some(crate::nsproxy::PinnedNs::Pid(p)) => p.clone(),
                            _ => match crate::nsproxy::find_pid_ns(id) {
                                Some(p) => p,
                                None => return Err(EPERM),
                            },
                        };
                        let parent = match p.parent.clone() {
                            Some(par) => par,
                            None => return Err(EPERM),
                        };
                        if !parent.descends_from(&crate::nsproxy::current().pid) {
                            return Err(EPERM);
                        }
                        let ino = match crate::procfs::encode_ns_inode("pid", parent.id) {
                            Some(i) => i,
                            None => return Err(EINVAL),
                        };
                        let nf = File::new(Kind::Inode { ns: f_ns.clone(), loc: Loc { mnt: loc.mnt, ino }, fs: fs.clone() }, O_RDONLY);
                        install(nf, true)
                    } else {
                        Err(EINVAL)
                    }
                }
                0xb704 => {
                    if !vfs::vops::str_eq(kind, "user") { return Err(EINVAL); }
                    let u = match &f.pinned_ns {
                        Some(crate::nsproxy::PinnedNs::User(u)) => u.clone(),
                        _ => match crate::nsproxy::find_user_ns(id) {
                            Some(u) => u,
                            None => return Err(EINVAL),
                        },
                    };
                    let uid = crate::nsproxy::uid_to_ns(u.owner);
                    match write_val(arg, &uid) {
                        Ok(_) => Ok(0),
                        Err(e) => Err(efault(e)),
                    }
                }
                0x8008_b705 => {
                    if !vfs::vops::str_eq(kind, "mnt") { return Err(EINVAL); }
                    match write_val(arg, &((id as u64) + 1)) {
                        Ok(_) => Ok(0),
                        Err(e) => Err(efault(e)),
                    }
                }
                0x8008_b70d => {
                    match write_val(arg, &((id as u64) + 1)) {
                        Ok(_) => Ok(0),
                        Err(e) => Err(efault(e)),
                    }
                }
                0xb703 => {
                    let clone_flag = if vfs::vops::str_eq(kind, "mnt") {
                        crate::nsproxy::CLONE_NEWNS
                    } else if vfs::vops::str_eq(kind, "uts") {
                        crate::nsproxy::CLONE_NEWUTS
                    } else if vfs::vops::str_eq(kind, "ipc") {
                        crate::nsproxy::CLONE_NEWIPC
                    } else if vfs::vops::str_eq(kind, "net") {
                        crate::nsproxy::CLONE_NEWNET
                    } else if vfs::vops::str_eq(kind, "user") {
                        crate::nsproxy::CLONE_NEWUSER
                    } else if vfs::vops::str_eq(kind, "pid") || vfs::vops::str_eq(kind, "pid_for_children") {
                        crate::nsproxy::CLONE_NEWPID
                    } else if vfs::vops::str_eq(kind, "time") || vfs::vops::str_eq(kind, "time_for_children") {
                        crate::nsproxy::CLONE_NEWTIME
                    } else {
                        0
                    };
                    Ok(clone_flag as i64)
                }
                _ => Err(ENOTTY),
            }
        }
        _ => {
            if cmd == 0x541b { // FIONREAD
                let n = match &f.kind {
                    Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => p.buf_len.load_relaxed() as i32,
                    Kind::Anon(a) => match a.as_inotify() {
                        Some(i) => i.queued_bytes(),
                        None => 0,
                    },
                    _ => 0,
                };
                match write_val(arg, &n) {
                    Ok(_) => return Ok(0),
                    Err(e) => return Err(efault(e)),
                }
            }
            Err(ENOTTY)
        }
    }
}

struct IoScratch {
    a: Option<Vec<u8>>,
    b: Option<Vec<u8>>,
}

exec static IO_SCRATCH_CLASS: LockClass = LockClass::new("io_scratch");
exec static IO_SCRATCH: crate::percpu::PerCpu<SpinLock<IoScratch>> =
    crate::percpu::PerCpu::new(
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
        SpinLock::new(&IO_SCRATCH_CLASS, IoScratch { a: None, b: None }),
    );

/// A buffer of at least `cap` bytes, or none when memory is too fragmented.
/// `may_split`: the caller can do with a smaller one from `io_buffer`, so do not
/// evict the page cache to make room.
fn take_io_buf(cap: usize, may_split: bool) -> (res: Option<Vec<u8>>)
    ensures
        res matches Some(v) ==> v@.len() >= cap,
{
    if cap <= 65536 {
        let mut g = IO_SCRATCH.this().lock();
        let s = &mut *g;
        if let Some(v) = s.a.take() {
            if v.len() >= cap {
                return Some(v);
            }
            s.a = Some(v);
        }
        if let Some(v) = s.b.take() {
            if v.len() >= cap {
                return Some(v);
            }
            s.b = Some(v);
        }
        vfs::vops::drop_val(g);
    }
    let size = if cap <= 65536 { 65536 } else { cap };
    if may_split {
        let v = crate::usermm::io_buffer(size);
        return if v.len() >= cap { Some(v) } else { None };
    }
    match vfs::vops::try_vec_zeroed(size) {
        Some(v) => Some(v),
        None if cap < size => vfs::vops::try_vec_zeroed(cap),
        None => None,
    }
}

fn put_io_buf(v: Vec<u8>) {
    if v.len() == 65536 {
        let mut g = IO_SCRATCH.this().lock();
        let s = &mut *g;
        if s.a.is_none() {
            s.a = Some(v);
        } else if s.b.is_none() {
            s.b = Some(v);
        }
    }
}

pub(crate) fn sys_sendfile(out: i32, inp: i32, offp: u64, count: usize) -> R {
    let fi = file(inp)?;
    let fo = file(out)?;
    if !fi.readable() || !fo.writable() { return Err(EBADF); }
    let mut off: Option<u64> = if offp != 0 {
        let v: i64 = match read_val(offp) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        if v < 0 { return Err(EINVAL); }
        Some(v as u64)
    } else {
        None
    };
    // Direct memfs -> pipe fast path: copy directly from RamFs page Arcs into the pipe ring
    // under one lock (zero 64 KiB heap alloc, zero intermediate buffer).
    if count > 0 {
        if let (Kind::Inode { ns: f_ns, fs, loc }, Kind::PipeWrite(pipe) | Kind::PipeRW(pipe)) = (&fi.kind, &fo.kind) {
            let fs_name = fs.name();
            if fs_is_mem_name(fs_name)
                && !usermm::is_memfs_inode_cached(fs.sb_id(), loc.ino)
                && (fi.flags.load_relaxed() & O_DIRECT) == 0
                && !FSVERITY_ACTIVE.load_relaxed()
                && (fi.no_fanotify.load_relaxed() || !crate::fanotify::has_perm_marks())
            {
                let nb = fo.nonblock();
                let mut total: usize = 0;
                let mut fast_ok = true;
                let _pos_guard = if off.is_none() { Some(fi.pos_lock.lock()) } else { None };
                let mut cur_pos = match off {
                    Some(p) => p,
                    None => fi.off.load(),
                };
                let mut last_atime: Option<u64> = None;
                while total < count
                    invariant 0 <= total <= count,
                    decreases count - total,
                {
                    let rem = count - total;
                    let chunk_want = if rem > 65536 { 65536usize } else { rem };
                    if cur_pos > (usize::MAX as u64).saturating_sub(chunk_want as u64) {
                        fast_ok = total > 0;
                        break;
                    }
                    let start_pg = (cur_pos >> 12u64) as usize;
                    let end_pg = ((cur_pos.saturating_add(chunk_want as u64).saturating_add(4095u64)) >> 12u64) as usize;
                    let n_pages = end_pg.saturating_sub(start_pg);
                    if n_pages == 0 {
                        break;
                    }
                    let mut pages_buf: [Option<Arc<Vec<u8>>>; 16] = [
                        None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None,
                    ];
                    let n_req = n_pages.min(16usize);
                    match fs.read_pages_arc_fast(loc.ino, start_pg, &mut pages_buf[..n_req])? {
                        Some((filled, file_len, atime_sec)) => {
                            last_atime = Some(atime_sec);
                            let avail = file_len.saturating_sub(cur_pos as usize);
                            let first_off = (cur_pos as usize) & 4095usize;
                            let filled_c = filled.min(n_req);
                            let avail_buf = filled_c.saturating_mul(4096usize).saturating_sub(first_off);
                            let take = chunk_want.min(avail).min(avail_buf);
                            if take == 0 {
                                break;
                            }
                            let wrote_raw = match pipe.write_pages(&mut pages_buf[..filled_c], first_off, take, nb) {
                                Ok(k) => k,
                                // what already went is reported, and the position kept
                                Err(e) => { if total == 0 { return Err(e); } 0 }
                            };
                            let wrote = wrote_raw.min(take);
                            if wrote == 0 {
                                break;
                            }
                            cur_pos = cur_pos.saturating_add(wrote as u64);
                            total += wrote;
                            if wrote < take {
                                break;
                            }
                        }
                        None => {
                            fast_ok = total > 0;
                            break;
                        }
                    }
                }
                if fast_ok {
                    if off.is_none() {
                        fi.off.store(cur_pos);
                    }
                    vfs::vops::drop_val(_pos_guard);
                    if let Some(atime_sec) = last_atime {
                        let rf = fi.flags.load_relaxed();
                        if rf & 0o1000000 == 0 && fs.has_atime() {
                            let fast_now = crate::time::realtime_sec_fast();
                            if atime_sec != fast_now && !f_ns.is_ro(*loc) {
                                let now = crate::time::realtime_ns() / 1_000_000_000;
                                if atime_sec != now {
                                    let mf = f_ns.mount_flags(*loc);
                                    if mf & vfs::MNT_NOATIME == 0 {
                                        let need_update = if mf & vfs::MNT_RELATIME == 0 {
                                            true
                                        } else if let Ok(attr) = fs.getattr(loc.ino) {
                                            attr.atime <= attr.mtime
                                                || attr.atime <= attr.ctime
                                                || now.saturating_sub(attr.atime) >= 86400
                                        } else {
                                            false
                                        };
                                        if need_update {
                                            let _ = fs.setattr(loc.ino, &vfs::SetAttr { atime: Some(now), ..Default::default() });
                                        }
                                    }
                                }
                            }
                        }
                    }
                    notify_file_event(&fi, 0x1);
                    if off.is_some() {
                        match write_val(offp, &cur_pos) {
                            Ok(_) => {}
                            Err(e) => return Err(efault(e)),
                        }
                    }
                    return Ok(total as i64);
                }
                vfs::vops::drop_val(_pos_guard);
            }
        }
    }
    // The input is read at an explicit position, which moves only over what the
    // output took: a short write must not skip bytes (splice_direct_to_actor()).
    let seekable = match &fi.kind {
        Kind::Inode { .. } => true,
        Kind::Chr { dev, .. } => dev.seekable(),
        Kind::Anon(a) => a.seek_size().is_some(),
        _ => false,
    };
    if !seekable && pipe_of(&fo).is_none() { return Err(EINVAL); }
    let own_pos = off.is_none() && seekable;
    if own_pos { off = Some(fi.off.load()); }
    let mut total = 0usize;
    let buf_cap = if count > 65536 { 65536usize } else if count == 0 { 1usize } else { count };
    let mut buf = match take_io_buf(buf_cap, true) {
        Some(v) => v,
        None => crate::usermm::io_buffer(buf_cap),
    };
    let buf_cap = buf_cap.min(buf.len());
    let mut err_out: Option<i32> = None;
    while total < count
        invariant
            0 <= total <= count,
            buf@.len() >= buf_cap,
        decreases count - total,
    {
        let rem = count - total;
        let want = if rem < buf_cap { rem } else { buf_cap };
        if want == 0 { break; }
        let n_raw = match do_read(&fi, &mut buf.as_mut_slice()[..want], off) {
            Ok(v) => v,
            Err(e) => { err_out = Some(e); break; }
        };
        if n_raw <= 0 { break; }
        #[verifier::truncate]
        let n = (n_raw as usize).min(want).min(buf.len());
        if n == 0 { break; }
        let w_raw = match do_write(&fo, &buf[..n], None) {
            Ok(v) => v,
            Err(e) => { err_out = Some(e); break; }
        };
        if w_raw <= 0 { break; }
        #[verifier::truncate]
        let w = (w_raw as usize).min(n);
        if w == 0 { break; }
        off = match off {
            Some(o) => Some(o.saturating_add(w as u64)),
            None => None,
        };
        total += w;
        if w < n { break; }
    }
    put_io_buf(buf);
    if let Some(e) = err_out {
        if total == 0 { return Err(e); }
    }
    if let (true, Some(o)) = (own_pos, off) {
        if total > 0 { fi.off.store(o); }
    } else if let Some(o) = off {
        match write_val(offp, &o) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(total as i64)
}

// ---- the namespace by path --------------------------------------------------------

pub(crate) fn sys_mkdirat(dirfd: i32, path: u64, mode: u32) -> R {
    let p = path_arg(path)?;
    let umask = match current_process() {
        Some(x) => x.fs.lock_irqsave().umask,
        None => 0o022,
    };
    let v = ns();
    let b = base_for(dirfd, &p)?;
    do_mkdirat_path(&v, b, &p, mode, umask)
}

pub(crate) fn do_mkdirat_path(v: &Arc<Vfs>, b: Loc, p: &str, mode: u32, umask: u32) -> R {
    if let Some(lp) = ll_path_resolved(v, b, p, false) {
        crate::landlock::check_path(&lp, crate::landlock::LANDLOCK_ACCESS_FS_MAKE_DIR)?;
    }
    if crate::pstore_quota::QUOTA_ACTIVE.load() {
        let cur = crate::perm::current();
        crate::pstore_quota::quota_check_inode(v.fs_id(b) as u64, cur.uid, cur.gid)?;
    }
    v.mkdir(b, p, vfs::S_IFDIR | (mode & 0o7777 & !umask))?;
    if let Ok((l, par)) = v.resolve_with_parent(b, p, false) {
        clear_xattrs_key((v.fs_id(l), l.ino));
        clear_inode_flags((v.fs_id(l), l.ino));
        if let Some((dl, _)) = par {
            if v.fs_id(dl) == v.fs_id(l) {
                let am = match v.stat(l) {
                    Ok(st) => st.mode,
                    Err(_) => mode,
                };
                crate::perm::apply_default_acl(&v.fs(l), dl.ino, l.ino, vfs::S_IFDIR | (am & 0o7000) | (mode & 0o777));
            }
        }
        apply_fscreate_xattr(v, l);
    }
    notify_parent(v, b, p, 0x4000_0100); // IN_CREATE | IN_ISDIR
    Ok(0)
}

pub(crate) fn sys_mknodat(dirfd: i32, path: u64, mode: u32, dev: u32) -> (res: R)
    ensures
        (crate::uaccess::spec_untagged_user_va(path) == 0u64 || crate::uaccess::spec_untagged_user_va(path) >= crate::uaccess::USER_TOP) ==> res.is_err(),
{
    let p = path_arg(path)?;
    let umask = match current_process() {
        Some(x) => x.fs.lock_irqsave().umask,
        None => 0o022,
    };
    let kind = if mode & vfs::S_IFMT == 0 { vfs::S_IFREG } else { mode & vfs::S_IFMT };
    if kind == vfs::S_IFCHR || kind == vfs::S_IFBLK {
        require_cap(crate::perm::has(crate::perm::CAP_MKNOD))?;
        let maj = (dev >> 8u32) & 0xfffu32;
        let min = (dev & 0xffu32) | ((dev >> 12u32) & 0xfff00u32);
        crate::cgroup::check_device_allowed(kind == vfs::S_IFBLK, maj, min, crate::cgroup::CHECK_DEV_MKNOD)?;
    }
    if kind != vfs::S_IFREG && kind != vfs::S_IFCHR && kind != vfs::S_IFBLK && kind != vfs::S_IFIFO && kind != vfs::S_IFSOCK { return Err(EINVAL); }
    let v = ns();
    let b = base_for(dirfd, &p)?;
    if let Some(lp) = ll_path_resolved(&v, b, &p, false) {
        let bit = match kind {
            vfs::S_IFCHR => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_CHAR,
            vfs::S_IFBLK => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_BLOCK,
            vfs::S_IFIFO => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_FIFO,
            vfs::S_IFSOCK => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_SOCK,
            _ => crate::landlock::LANDLOCK_ACCESS_FS_MAKE_REG,
        };
        crate::landlock::check_path(&lp, bit)?;
    }
    v.mknod(b, &p, kind | (mode & 0o7777 & !umask), dev)?;
    if let Ok((l, par)) = v.resolve_with_parent(b, &p, false) {
        clear_xattrs_key((v.fs_id(l), l.ino));
        clear_inode_flags((v.fs_id(l), l.ino));
        if let Some((dl, _)) = par {
            if v.fs_id(dl) == v.fs_id(l) {
                let am = match v.stat(l) {
                    Ok(st) => st.mode,
                    Err(_) => mode,
                };
                crate::perm::apply_default_acl(&v.fs(l), dl.ino, l.ino, kind | (am & 0o7000) | (mode & 0o777));
            }
        }
        apply_fscreate_xattr(&v, l);
    }
    notify_parent(&v, b, &p, 0x100); // IN_CREATE
    Ok(0)
}

pub(crate) fn sys_unlinkat(dirfd: i32, path: u64, flags: u32) -> R {
    if flags & !AT_REMOVEDIR != 0 { return Err(EINVAL); }
    if flags == 0
        && crate::sched::current_can_walk_same_fs()
        && !crate::landlock::is_active()
        && !crate::selinux::is_enforcing()
        && !IMMUTABLE_APPEND_ACTIVE.load_relaxed()
        && !INODE_FLAGS_MAP_ACTIVE.load_relaxed()
        && !FSVERITY_ACTIVE.load_relaxed()
        && !crate::pstore_quota::QUOTA_ACTIVE.load_relaxed()
        && !crate::anon::has_dnotify_watches()
        && !crate::fanotify::has_marks()
        && !vfs::HAS_ANY_IDMAP.load_relaxed()
        && !vfs::HAS_NONDIR_MOUNTS.load_relaxed()
    {
        let mut pbuf = [0u8; 256];
        if let Some(p_str) = crate::uaccess::read_cstr_buf(path, &mut pbuf, PATH_MAX)? {
            let pb = p_str.as_bytes();
            let plen = pb.len();
            if plen > 0 && pb[plen - 1] != b'/' {
                let mut bstart = plen;
                while bstart > 0 && pb[bstart - 1] != b'/'
                    invariant 0 <= bstart <= plen == pb@.len(),
                    decreases bstart,
                {
                    bstart -= 1;
                }
                let base_name = match vfs::vops::str_subslice(p_str, bstart, plen) {
                    Some(s) => s,
                    None => "",
                };
                let is_abs = pb[0] == b'/';
                if (!is_abs || bstart > 0)
                    && !base_name.is_empty()
                    && base_name.len() <= 255
                    && !vfs::vops::str_eq(base_name, ".")
                    && !vfs::vops::str_eq(base_name, "..")
                {
                    let parent_str = if bstart == 0 {
                        "."
                    } else if is_abs && bstart == 1 {
                        "/"
                    } else {
                        match vfs::vops::str_subslice(p_str, 0, bstart - 1) {
                            Some(s) => s,
                            None => "",
                        }
                    };
                    if !parent_str.is_empty() {
                        let start_loc_opt: Option<Option<Loc>> = if is_abs {
                            Some(None)
                        } else if dirfd == AT_FDCWD {
                            match crate::sched::current_cwd_fast() {
                                Some(cwd) => Some(Some(cwd)),
                                None => None,
                            }
                        } else if dirfd >= 0 {
                            match crate::sched::current_file_fast(dirfd) {
                                Some(Ok(f)) => match &f.kind {
                                    Kind::Inode { loc, .. } => Some(Some(*loc)),
                                    _ => None,
                                },
                                _ => None,
                            }
                        } else {
                            None
                        };
                        if let Some(start_loc) = start_loc_opt {
                            if let Some(v) = crate::sched::init_vfs_ref() {
                                match v.walk_same_fs_try(start_loc, parent_str, false, true) {
                                    Some(Err(e)) => return Err(e),
                                    Some(Ok((dir_loc, dir_hit, fs, fs_id, is_ro, _dev))) => {
                                        if !is_ro
                                            && vfs::is_dir(dir_hit.attr.mode)
                                            && !dir_hit.has_xattrs
                                            && (dir_hit.iflags & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL)) == 0
                                            && ((dir_hit.attr.mode & vfs::S_ISVTX) == 0 || crate::perm::has(crate::perm::CAP_FOWNER))
                                            && !(crate::anon::has_inotify_watches()
                                                && (crate::anon::has_inotify_mask(0x400 | 0x4)
                                                    || crate::anon::inotify_may_match((fs_id, dir_loc.ino), None, 0x200)))
                                        {
                                            if fs.default_permissions() {
                                                crate::perm::check_fast_current(&dir_hit.attr, vfs::MAY_WRITE | vfs::MAY_EXEC)?;
                                            }
                                            let victim_opt = fs.unlink_ino(dir_loc.ino, base_name)?;
                                            if dir_loc.mnt == 0 && dir_loc.ino == fs.root() {
                                                let _ = vfs::TOP_MOUNT_GEN.fetch_add(1);
                                            }
                                            v.invalidate_dcache_if_nonempty(fs_id, dir_loc.ino, base_name);
                                            if let Some(victim_ino) = victim_opt {
                                                if crate::cgroup::tmpfs_charged_any() && fs_is_tmp_or_ram(fs.name()) {
                                                    crate::cgroup::uncharge_tmpfs(fs_id, victim_ino, 0);
                                                }
                                                let victim_gone = (XATTRS_ACTIVE.load_relaxed() && !vfs::vops::str_eq(fs.name(), "ext4"))
                                                    || (usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0
                                                        && usermm::pc_inode_maybe_cached(fs_id, victim_ino)
                                                        && usermm::fs_may_have_page_cache(fs.name()));
                                                if victim_gone && fs.getattr(victim_ino).is_err() {
                                                    if XATTRS_ACTIVE.load_relaxed() && !vfs::vops::str_eq(fs.name(), "ext4") {
                                                        clear_xattrs_key((fs_id, victim_ino));
                                                    }
                                                    if usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0
                                                        && usermm::pc_inode_maybe_cached(fs_id, victim_ino)
                                                        && usermm::fs_may_have_page_cache(fs.name())
                                                    {
                                                        usermm::evict_file_cache(&fs, victim_ino, 0, u64::MAX);
                                                    }
                                                }
                                            }
                                            return Ok(0);
                                        }
                                    }
                                    None => {}
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let p = path_arg(path)?;
    let v = ns();
    let b = base_for(dirfd, &p)?;
    do_unlinkat_path(&v, b, &p, flags)
}

pub(crate) fn do_unlinkat_path(v: &Arc<Vfs>, b: Loc, p: &str, flags: u32) -> R {
    // do_rmdir()/do_unlinkat(): a path naming the root (LAST_ROOT) is EBUSY
    // for rmdir and EISDIR for unlink; for unlink, a trailing slash after the
    // last component is ENOTDIR on a non-directory and EISDIR on a directory
    // (the "slashes" exit), never a successful unlink.
    {
        let pb = p.as_bytes();
        let plen = pb.len();
        let mut end = plen;
        while end > 0 && pb[end - 1] == b'/'
            invariant 0 <= end <= plen == pb@.len(),
            decreases end,
        {
            end -= 1;
        }
        if plen > 0 && end == 0 {
            return Err(if flags & AT_REMOVEDIR != 0 { EBUSY } else { EISDIR });
        }
        if end < plen && flags & AT_REMOVEDIR == 0 {
            let stem = match vfs::vops::str_subslice(p, 0, end) {
                Some(s) => s,
                None => return Err(ENOENT),
            };
            let l = v.resolve(b, stem, false)?;
            let a = v.stat(l)?;
            return Err(if vfs::is_dir(a.mode) { EISDIR } else { ENOTDIR });
        }
    }
    if let Some(lp) = ll_path_resolved(v, b, p, false) {
        let bit = if flags & AT_REMOVEDIR != 0 {
            crate::landlock::LANDLOCK_ACCESS_FS_REMOVE_DIR
        } else {
            crate::landlock::LANDLOCK_ACCESS_FS_REMOVE_FILE
        };
        crate::landlock::check_path(&lp, bit)?;
    }
    let is_rmdir = (flags & AT_REMOVEDIR) != 0;
    let need_pre = if is_rmdir {
        INODE_FLAGS_ACTIVE.load_relaxed()
            || XATTRS_ACTIVE.load_relaxed()
            || crate::pstore_quota::QUOTA_ACTIVE.load_relaxed()
            || crate::anon::has_dnotify_watches()
            || crate::anon::has_inotify_watches()
            || crate::fanotify::has_marks()
    } else {
        INODE_FLAGS_ACTIVE.load_relaxed()
            || crate::anon::has_inotify_watches()
            || crate::fanotify::has_marks()
    };
    let pre = if need_pre {
        match v.resolve_with_parent(b, p, false) {
            Ok((l, par)) => match v.stat(l) {
                Ok(st) => Some((l, par, st)),
                Err(_) => None,
            },
            Err(_) => None,
        }
    } else {
        None
    };
    if INODE_FLAGS_ACTIVE.load_relaxed() {
        if let Some((tl, ref par, _)) = pre {
            if inode_flags(v, tl) & (FS_IMMUTABLE_FL | FS_APPEND_FL) != 0 {
                return Err(EPERM);
            }
            if let Some((dl, _)) = par {
                if inode_flags(v, *dl) & (FS_IMMUTABLE_FL | FS_APPEND_FL) != 0 {
                    return Err(EPERM);
                }
            }
        }
    }
    if is_rmdir {
        // A directory removed while still in use (a cwd, an open fd) keeps
        // the path it had, for /proc/<pid>/cwd and fd links (DeadNames).
        let victim = match v.resolve_with_parent(b, p, false) {
            Ok((tl, Some((dl, name)))) => Some((tl, dl, name)),
            _ => None,
        };
        v.rmdir(b, p)?;
        if let Some((tl, dl, name)) = victim {
            let alive = match v.try_fs(tl) {
                Some(fs) => fs.getattr(tl.ino).is_ok(),
                None => false,
            };
            if alive {
                if let Ok(mut full) = v.path_of(dl) {
                    if !vfs::vops::str_ends_with(full.as_str(), "/") {
                        full.push('/');
                    }
                    full.push_str(name.as_str());
                    let ns_id = v.id();
                    let fid = v.fs_id(tl);
                    let mut g = DEAD_NAMES.lock_irqsave_inv();
                    g.borrow_mut().note(ns_id, fid, tl.ino, full);
                    g.unlock();
                }
            }
        }
        if let Some((tl, par, st)) = pre {
            if crate::pstore_quota::QUOTA_ACTIVE.load() {
                crate::pstore_quota::quota_on_unlink_truncate(v.fs_id(tl) as u64, st.uid, st.gid, 0, 1);
            }
            clear_xattrs_key((v.fs_id(tl), tl.ino));
            clear_inode_flags((v.fs_id(tl), tl.ino));
            if let Some((dl, ref _nm)) = par {
                crate::anon::dnotify_notify((v.fs_id(dl), dl.ino), crate::anon::DN_DELETE);
            }
            if crate::anon::has_inotify_watches() {
                if let Some((dl, ref name)) = par {
                    crate::anon::inotify_notify_loc((v.fs_id(dl), dl.ino), name, 0x4000_0200);
                }
                crate::anon::inotify_notify_delete_self((v.fs_id(tl), tl.ino));
            }
            if crate::fanotify::has_marks() {
                crate::fanotify::remove_live_name(v.fs_id(tl), tl.ino);
                if let Some((dl, ref name)) = par {
                    crate::fanotify::notify_dirent(v, dl, tl.ino, name, crate::fanotify::FAN_DELETE, true);
                }
                crate::fanotify::notify_self(v, tl, crate::fanotify::FAN_DELETE_SELF, true);
            }
        }
    } else {
        let (tl, dl, st) = v.unlink_info(b, p)?;
        if st.nlink <= 1 {
            // The last name of a file still open: keep it for fd links.
            let pb = p.as_bytes();
            let plen = pb.len();
            let mut k = plen;
            while k > 0 && pb[k - 1] != b'/'
                invariant 0 <= k <= plen == pb@.len(),
                decreases k,
            {
                k -= 1;
            }
            if let Some(base) = vfs::vops::str_subslice(p, k, plen) {
                let alive = match v.try_fs(tl) {
                    Some(fs) => fs.getattr(tl.ino).is_ok(),
                    None => false,
                };
                if alive {
                    if let Ok(mut full) = v.path_of(dl) {
                        if !vfs::vops::str_ends_with(full.as_str(), "/") {
                            full.push('/');
                        }
                        full.push_str(base);
                        let ns_id = v.id();
                        let fid = v.fs_id(tl);
                        let mut g = DEAD_NAMES.lock_irqsave_inv();
                        g.borrow_mut().note(ns_id, fid, tl.ino, full);
                        g.unlock();
                    }
                }
            }
        }
        let need_tmpfs_uncharge = crate::cgroup::tmpfs_charged_any();
        let need_pc_check = st.nlink <= 1 && usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0;
        let tl_fs_id = if need_tmpfs_uncharge
            || (st.nlink <= 1 && (crate::pstore_quota::QUOTA_ACTIVE.load_relaxed() || XATTRS_ACTIVE.load_relaxed() || INODE_FLAGS_ACTIVE.load_relaxed()))
        {
            v.fs_id(tl)
        } else {
            0
        };
        if need_tmpfs_uncharge || need_pc_check {
            if let Some(fs) = v.try_fs(tl) {
                let fs_name = fs.name();
                if need_tmpfs_uncharge && fs_is_tmp_or_ram(fs_name) {
                    crate::cgroup::uncharge_tmpfs(tl_fs_id, tl.ino, 0);
                }
                if need_pc_check && usermm::fs_may_have_page_cache(fs_name) {
                    if fs.getattr(tl.ino).is_err() {
                        usermm::evict_file_cache(&fs, tl.ino, 0, u64::MAX);
                    }
                }
            }
        }
        if st.nlink <= 1 {
            if crate::pstore_quota::QUOTA_ACTIVE.load_relaxed() {
                crate::pstore_quota::quota_on_unlink_truncate(tl_fs_id as u64, st.uid, st.gid, st.size, 1);
            }
            if XATTRS_ACTIVE.load_relaxed() {
                clear_xattrs_key((tl_fs_id, tl.ino));
            }
            if INODE_FLAGS_ACTIVE.load_relaxed() {
                clear_inode_flags((tl_fs_id, tl.ino));
            }
        }
        if crate::anon::has_dnotify_watches() {
            crate::anon::dnotify_notify((v.fs_id(dl), dl.ino), crate::anon::DN_DELETE);
        }
        if let Some((ptl, par, pst)) = pre {
            if crate::anon::has_inotify_watches() {
                if let Some((pdl, ref name)) = par {
                    crate::anon::inotify_notify_loc((v.fs_id(pdl), pdl.ino), name, 0x200);
                }
                let tkey = (v.fs_id(ptl), ptl.ino);
                if pst.nlink <= 1 {
                    crate::anon::inotify_notify_pair(None, tkey, "", 0x4, false, 0); // IN_ATTRIB
                    crate::anon::inotify_notify_delete_self(tkey);
                } else {
                    crate::anon::inotify_notify_pair(None, tkey, "", 0x4, false, 0);
                }
            }
            if crate::fanotify::has_marks() {
                crate::fanotify::remove_live_name(v.fs_id(ptl), ptl.ino);
                if let Some((pdl, ref name)) = par {
                    crate::fanotify::notify_dirent(v, pdl, ptl.ino, name, crate::fanotify::FAN_DELETE, false);
                }
                if pst.nlink <= 1 {
                    crate::fanotify::notify_self(v, ptl, crate::fanotify::FAN_DELETE_SELF, false);
                } else {
                    crate::fanotify::notify_self(v, ptl, crate::fanotify::FAN_ATTRIB, false);
                }
            }
        }
    }
    Ok(0)
}

pub(crate) fn sys_symlinkat(target: u64, dirfd: i32, path: u64) -> R {
    let t = read_cstr(target, PATH_MAX)?;
    let p = path_arg(path)?;
    let v = ns();
    let b = base_for(dirfd, &p)?;
    do_symlinkat_path(&v, b, &t, &p)
}

pub(crate) fn do_symlinkat_path(v: &Arc<Vfs>, b: Loc, t: &str, p: &str) -> R {
    // getname(oldname): an empty target is ENOENT.
    if t.is_empty() {
        return Err(ENOENT);
    }
    if let Some(lp) = ll_path_resolved(v, b, p, false) {
        crate::landlock::check_path(&lp, crate::landlock::LANDLOCK_ACCESS_FS_MAKE_SYM)?;
    }
    v.symlink(b, t, p)?;
    let has_x = !XATTRS.lock_irqsave().is_empty();
    let has_f = !INODE_FLAGS.lock_irqsave().is_empty();
    if has_x || has_f {
        if let Ok(l) = v.resolve(b, p, false) {
            clear_xattrs_key((v.fs_id(l), l.ino));
            clear_inode_flags((v.fs_id(l), l.ino));
        }
    }
    notify_parent(v, b, p, 0x100);
    Ok(0)
}

pub(crate) fn sys_linkat(od: i32, op: u64, nd: i32, np: u64, flags: u32) -> R {
    const AT_SYMLINK_FOLLOW: u32 = 0x400;
    if flags & !(AT_SYMLINK_FOLLOW | AT_EMPTY_PATH) != 0 { return Err(EINVAL); }
    let o = read_cstr(op, PATH_MAX)?;
    if o.is_empty() && (flags & AT_EMPTY_PATH == 0 || od == AT_FDCWD || od < 0) {
        return Err(ENOENT);
    }
    let n = path_arg(np)?;
    if flags & AT_EMPTY_PATH != 0 && od != AT_FDCWD && !vfs::vops::str_starts_with(&o, "/") {
        // do_linkat() with AT_EMPTY_PATH (LOOKUP_LINKAT_EMPTY, Linux 6.10+):
        // path_init() checks the dirfd of any relative old name, empty or not.
        // A caller whose credentials are not the opener's (another struct
        // cred: after any commit, in a forked child) needs CAP_DAC_READ_SEARCH
        // in the opener's user namespace, else ENOENT.
        let f = file(od)?;
        let mut tk: Option<&'static crate::sched::Task> = None;
        let mut th: Option<&'static crate::process::Thread> = None;
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
        let ovr = match tk {
            Some(t) => t.override_cred_active.load(),
            None => false,
        };
        let my_gen = if ovr {
            0u64
        } else {
            match th {
                Some(x) => if x.own_cred_active.load() { x.own_cred_gen.load() } else { x.process.cred_gen.load() },
                None => 0u64,
            }
        };
        if f.opener_cred_gen == 0 || f.opener_cred_gen != my_gen {
            let capable = match crate::nsproxy::find_user_ns(f.opener_userns) {
                Some(u) => crate::nsproxy::ns_capable(&u, crate::perm::CAP_DAC_READ_SEARCH),
                // No task is left in it: an init-namespace caller still holds
                // its capabilities over every namespace below.
                None => crate::sched::current_cred_userns_fast() == 0 && crate::perm::has(crate::perm::CAP_DAC_READ_SEARCH),
            };
            if !capable {
                return Err(ENOENT);
            }
        }
    }
    let v = ns();
    let nb = base_for(nd, &n)?;
    if n.as_str().as_bytes().len() > 1 && vfs::vops::str_ends_with(&n, "/") {
        // filename_create(): the old name is looked up first; then a trailing
        // slash on a name that is not a directory to make is EEXIST if it
        // exists and ENOENT if not.
        if o.is_empty() {
            let _ = file(od)?;
        } else {
            let ob = base_for(od, &o)?;
            let _ = v.resolve(ob, &o, flags & AT_SYMLINK_FOLLOW != 0)?;
        }
        return match v.resolve(nb, &n, false) {
            Ok(_) => Err(EEXIST),
            Err(e) => Err(e),
        };
    }
    if o.is_empty() {
        let f = file(od)?;
        do_linkat_path(&v, Some(&f), Loc { mnt: 0, ino: 0 }, &o, nb, &n, flags)
    } else {
        let ob = base_for(od, &o)?;
        do_linkat_path(&v, None, ob, &o, nb, &n, flags)
    }
}

pub(crate) fn do_linkat_path(
    v: &Arc<Vfs>,
    o_file: Option<&File>,
    ob: Loc,
    o: &str,
    nb: Loc,
    n: &str,
    flags: u32,
) -> R {
    const AT_SYMLINK_FOLLOW: u32 = 0x400;
    let follow = flags & AT_SYMLINK_FOLLOW != 0;
    if crate::landlock::has_rules() {
        let dst_parent = match v.resolve_parent(nb, n) {
            Ok((l, _)) => Some(l),
            Err(_) => None,
        };
        let mut cross_dir = false;
        let mut dst_make_bit = 0u64;
        if o.is_empty() {
            let f = o_file.ok_or(ENOENT)?;
            if let Some((_, l)) = f.loc() {
                if let Ok(a) = v.stat(l) {
                    dst_make_bit = ll_make_bit(a.mode);
                }
                if let Ok(sp) = v.path_of(l) {
                    let src_parent = match v.resolve_parent(v.root(), &sp) {
                        Ok((pl, _)) => Some(pl),
                        Err(_) => None,
                    };
                    cross_dir = dst_parent != src_parent;
                    if let Err(e) = crate::landlock::check_path(&sp, crate::landlock::LANDLOCK_ACCESS_FS_REFER) {
                        return Err(if e == EACCES && cross_dir { EXDEV } else { e });
                    }
                } else if let Some(ref fp) = f.path {
                    if !vfs::vops::str_starts_with(fp, "/#") {
                        let norm = crate::landlock::normalize_abs_path(fp);
                        let src_parent = match v.resolve_parent(v.root(), &norm) {
                            Ok((pl, _)) => Some(pl),
                            Err(_) => None,
                        };
                        cross_dir = dst_parent != src_parent;
                        if let Err(e) = crate::landlock::check_path(&norm, crate::landlock::LANDLOCK_ACCESS_FS_REFER) {
                            return Err(if e == EACCES && cross_dir { EXDEV } else { e });
                        }
                    }
                }
            }
        } else {
            let src_parent = match v.resolve_parent(ob, o) {
                Ok((l, _)) => Some(l),
                Err(_) => None,
            };
            cross_dir = dst_parent != src_parent;
            if let Ok(tl) = v.resolve(ob, o, follow) {
                if let Ok(a) = v.stat(tl) {
                    dst_make_bit = ll_make_bit(a.mode);
                }
            }
            if let Some(lp) = ll_path_resolved(v, ob, o, follow) {
                if let Err(e) = crate::landlock::check_path(&lp, crate::landlock::LANDLOCK_ACCESS_FS_REFER) {
                    return Err(if e == EACCES && cross_dir { EXDEV } else { e });
                }
            }
        }
        if let Some(lp) = ll_path_resolved(v, nb, n, false) {
            if let Err(e) = crate::landlock::check_path(&lp, crate::landlock::LANDLOCK_ACCESS_FS_REFER) {
                return Err(if e == EACCES && cross_dir { EXDEV } else { e });
            }
            if dst_make_bit != 0 {
                crate::landlock::check_path(&lp, dst_make_bit)?;
            }
        }
    }
    let target_loc = if o.is_empty() {
        let f = o_file.ok_or(ENOENT)?;
        let (_, l) = match f.loc() {
            Some(x) => x,
            None => return Err(ENOENT),
        };
        let key = (v.fs_id(l), l.ino);
        if f.tmpfile_excl.load() || is_tmpfile_excl(key) {
            return Err(ENOENT);
        }
        if inode_flags(v, l) & (FS_IMMUTABLE_FL | FS_APPEND_FL) != 0 {
            return Err(EPERM);
        }
        may_linkat(v, l)?;
        v.link_loc(l, nb, n)?;
        Some(l)
    } else {
        let tl = match v.resolve(ob, o, follow) {
            Ok(x) => Some(x),
            Err(_) => None,
        };
        if let Some(l) = tl {
            let key = (v.fs_id(l), l.ino);
            if is_tmpfile_excl(key) {
                return Err(ENOENT);
            }
            if inode_flags(v, l) & (FS_IMMUTABLE_FL | FS_APPEND_FL) != 0 {
                return Err(EPERM);
            }
            may_linkat(v, l)?;
        }
        if follow {
            let l = match tl {
                Some(l) => l,
                None => v.resolve(ob, o, true)?,
            };
            let key = (v.fs_id(l), l.ino);
            if is_tmpfile_excl(key) {
                return Err(ENOENT);
            }
            may_linkat(v, l)?;
            v.link_loc(l, nb, n)?;
        } else if ob == nb {
            v.link(ob, o, n)?;
        } else {
            let abs = if vfs::vops::str_starts_with(o, "/") { String::from(o) } else { join_slash_path(&v.path_of(ob)?, o) };
            v.link(nb, &abs, n)?;
        }
        tl
    };
    if let Some(tl) = target_loc {
        let is_d = match v.stat(tl) {
            Ok(a) => vfs::is_dir(a.mode),
            Err(_) => false,
        };
        crate::anon::inotify_notify_pair(None, (v.fs_id(tl), tl.ino), "", 0x4, is_d, 0);
        if crate::fanotify::has_marks() {
            crate::fanotify::notify_self(v, tl, crate::fanotify::FAN_ATTRIB, is_d);
        }
    }
    notify_parent(v, nb, n, 0x100);
    Ok(0)
}

pub(crate) fn sys_renameat2(od: i32, op: u64, nd: i32, np: u64, flags: u32) -> R {
    if flags & !3 != 0 || (flags & 3 == 3) { return Err(EINVAL); } // 0, RENAME_NOREPLACE (1), RENAME_EXCHANGE (2)
    let o = path_arg(op)?;
    let n = path_arg(np)?;
    let v = ns();
    let ob = base_for(od, &o)?;
    let nb = base_for(nd, &n)?;
    do_renameat2_path(&v, ob, &o, nb, &n, flags)
}

pub(crate) fn do_renameat2_path(v: &Arc<Vfs>, ob: Loc, o: &str, nb: Loc, n: &str, flags: u32) -> R {
    // do_renameat2(): after filename_parentat() of both names, an old last
    // component that is ".", ".." or the root itself (resolve_parent's EEXIST) is
    // EBUSY; such a new one is EEXIST with RENAME_NOREPLACE, else EBUSY.
    {
        let mut odd_old = false;
        let mut odd_new = false;
        let mut first_err: Option<i32> = None;
        let rename_names = [(ob, o), (nb, n)];
        let mut ri: usize = 0;
        while ri < 2
            decreases 2usize - ri,
        {
            let (rb, rp) = rename_names[ri];
            match v.resolve_parent(rb, rp) {
                Ok((_, nm)) => {
                    if vfs::vops::str_eq(&nm, ".") || vfs::vops::str_eq(&nm, "..") {
                        if ri == 0 { odd_old = true; } else { odd_new = true; }
                    }
                }
                Err(e) => {
                    if e == EEXIST {
                        if ri == 0 { odd_old = true; } else { odd_new = true; }
                    } else if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
            ri += 1;
        }
        if odd_old || odd_new {
            if let Some(e) = first_err {
                return Err(e);
            }
            if odd_old || flags & 1 == 0 {
                return Err(EBUSY);
            }
            return Err(EEXIST);
        }
    }
    let opar_cmp = match v.resolve_parent(ob, o) {
        Ok((l, _)) => Some(l),
        Err(_) => None,
    };
    let npar_cmp = match v.resolve_parent(nb, n) {
        Ok((l, _)) => Some(l),
        Err(_) => None,
    };
    let cross_dir = opar_cmp != npar_cmp;
    // start_renaming(): each last-component lookup needs MAY_EXEC on its
    // parent, and both come before either name is looked up.
    if let Some(pd) = opar_cmp { crate::perm::check(&v.stat(pd)?, vfs::MAY_EXEC)?; }
    if let Some(pd) = npar_cmp { crate::perm::check(&v.stat(pd)?, vfs::MAY_EXEC)?; }
    if crate::landlock::has_rules() {
        let old_canon = ll_path_resolved(v, ob, o, false);
        let new_canon = ll_path_resolved(v, nb, n, false);
        let src_mode = match v.resolve(ob, o, false) {
            Ok(l) => match v.stat(l) {
                Ok(a) => Some(a.mode),
                Err(_) => None,
            },
            Err(_) => None,
        };
        let dst_mode = match v.resolve(nb, n, false) {
            Ok(l) => match v.stat(l) {
                Ok(a) => Some(a.mode),
                Err(_) => None,
            },
            Err(_) => None,
        };
        if cross_dir {
            if let Some(ref lp) = old_canon {
                if let Err(e) = crate::landlock::check_path(lp, crate::landlock::LANDLOCK_ACCESS_FS_REFER) {
                    return Err(if e == EACCES { EXDEV } else { e });
                }
            }
            if let Some(ref lp) = new_canon {
                if let Err(e) = crate::landlock::check_path(lp, crate::landlock::LANDLOCK_ACCESS_FS_REFER) {
                    return Err(if e == EACCES { EXDEV } else { e });
                }
            }
        }
        if let Some(sm) = src_mode {
            if let Some(ref lp) = old_canon {
                crate::landlock::check_path(lp, ll_remove_bit(sm))?;
            }
            if let Some(ref lp) = new_canon {
                crate::landlock::check_path(lp, ll_make_bit(sm))?;
            }
        }
        if let Some(dm) = dst_mode {
            if let Some(ref lp) = new_canon {
                crate::landlock::check_path(lp, ll_remove_bit(dm))?;
            }
            if flags & 2 != 0 {
                if let Some(ref lp) = old_canon {
                    crate::landlock::check_path(lp, ll_make_bit(dm))?;
                }
            }
        }
    }
    let check_dirs = [(ob, o), (nb, n)];
    let mut di: usize = 0;
    while di < 2
        decreases 2usize - di,
    {
        let (b_dir, p_str) = check_dirs[di];
        if let Ok(l) = v.resolve(b_dir, p_str, false) {
            if inode_flags(v, l) & (FS_IMMUTABLE_FL | FS_APPEND_FL) != 0 { return Err(EPERM); }
        }
        if let Ok((dl, _)) = v.resolve_parent(b_dir, p_str) {
            if inode_flags(v, dl) & (FS_IMMUTABLE_FL | FS_APPEND_FL) != 0 { return Err(EPERM); }
        }
        di += 1;
    }
    let n_abs = if vfs::vops::str_starts_with(n, "/") || nb == ob {
        String::from(n)
    } else {
        join_slash_path(&v.path_of(nb)?, n)
    };
    if flags & 1 != 0 && v.resolve(ob, &n_abs, false).is_ok() { return Err(EEXIST); }
    // vfs_rename(): the same inode under both names is a no-op. do_renameat2():
    // a source that is an ancestor of the target is EINVAL, a target that is an
    // ancestor of the source ENOTEMPTY (EINVAL with RENAME_EXCHANGE), before
    // any permission check.
    if let (Ok(ol), Ok(nl)) = (v.resolve(ob, o, false), v.resolve(nb, n, false)) {
        if ol == nl { return Ok(0); }
        if ol.mnt == nl.mnt {
            // Vfs::path_of() walks "..", which only a directory has: name
            // each side by its parent's path and its last component.
            let op_r = match v.resolve_parent(ob, o) {
                Ok((dl, nm)) => match v.path_of(dl) {
                    Ok(pp) => Ok(join_slash_path(&pp, &nm)),
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            };
            let np_r = match v.resolve_parent(nb, n) {
                Ok((dl, nm)) => match v.path_of(dl) {
                    Ok(pp) => Ok(join_slash_path(&pp, &nm)),
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            };
            if let (Ok(op), Ok(np)) = (op_r, np_r) {
                let op_b = op.as_str().as_bytes();
                let np_b = np.as_str().as_bytes();
                let new_above = np_b.len() < op_b.len() && vfs::vops::str_starts_with(&op, &np)
                    && (np_b.len() == 1 || op_b[np_b.len()] == b'/');
                let old_above = op_b.len() < np_b.len() && vfs::vops::str_starts_with(&np, &op)
                    && (op_b.len() == 1 || np_b[op_b.len()] == b'/');
                if new_above { return Err(if flags & 2 != 0 { EINVAL } else { ENOTEMPTY }); }
                if old_above { return Err(EINVAL); }
            }
        }
    }
    let pre = if crate::anon::has_inotify_watches()
        || crate::anon::has_dnotify_watches()
        || crate::fanotify::has_marks()
    {
        let old_info = match v.resolve_with_parent(ob, o, false) {
            Ok((l, par)) => match v.stat(l) {
                Ok(st) => Some((l, par, vfs::is_dir(st.mode))),
                Err(_) => None,
            },
            Err(_) => None,
        };
        let new_par_loc = match v.resolve_parent(nb, n) {
            Ok((dl, nm)) => {
                if !vfs::vops::str_eq(&nm, ".") && !vfs::vops::str_eq(&nm, "..") {
                    Some((dl, nm))
                } else {
                    None
                }
            }
            Err(_) => None,
        };
        Some((old_info, new_par_loc))
    } else {
        None
    };
    // Non-directories the rename moves, and both names, to record where
    // they went.
    let moved_src = match v.resolve(ob, o, false) {
        Ok(l) => match v.stat(l) {
            Ok(a) => if vfs::is_dir(a.mode) { None } else { Some(l) },
            Err(_) => None,
        },
        Err(_) => None,
    };
    let moved_dst = if flags & 2 != 0 {
        match v.resolve(nb, n, false) {
            Ok(l) => match v.stat(l) {
                Ok(a) => if vfs::is_dir(a.mode) { None } else { Some(l) },
                Err(_) => None,
            },
            Err(_) => None,
        }
    } else {
        None
    };
    let mut src_full: Option<String> = None;
    let mut dst_full: Option<String> = None;
    if moved_src.is_some() || moved_dst.is_some() {
        let names = [(ob, o), (nb, n)];
        let mut ni: usize = 0;
        while ni < 2
            decreases 2usize - ni,
        {
            let (b0, p0) = names[ni];
            let full = match v.resolve_parent(b0, p0) {
                Ok((dl, nm)) => match v.path_of(dl) {
                    Ok(pp) => Some(join_slash_path(&pp, &nm)),
                    Err(_) => None,
                },
                Err(_) => None,
            };
            if ni == 0 { src_full = full; } else { dst_full = full; }
            ni += 1;
        }
    }
    let mark = crate::process::NEXT_FILE_ID.load();
    if flags & 2 != 0 {
        v.rename_exchange(ob, o, &n_abs)?;
    } else {
        v.rename(ob, o, &n_abs)?;
    }
    if let (Some(sf), Some(df)) = (src_full, dst_full) {
        // Vfs::id() and fs_id() can sleep: take them before the spinlock.
        let ns_id = v.id();
        if let Some(l) = moved_src {
            let fid = v.fs_id(l);
            let mut g = MOVED_NAMES.lock_irqsave_inv();
            g.borrow_mut().note(ns_id, fid, l.ino, mark, sf.clone(), df.clone());
            g.unlock();
        }
        if let Some(l) = moved_dst {
            let fid = v.fs_id(l);
            let mut g = MOVED_NAMES.lock_irqsave_inv();
            g.borrow_mut().note(ns_id, fid, l.ino, mark, df, sf);
            g.unlock();
        }
    }
    if let Some((old_info, new_par_loc)) = pre {
        let new_par = match &new_par_loc {
            Some((dl, nm)) => Some(((v.fs_id(*dl), dl.ino), nm.clone())),
            None => None,
        };
        if crate::anon::has_dnotify_watches() {
            let old_dk = match &old_info {
                Some((_, Some((odl, _)), _)) => Some((v.fs_id(*odl), odl.ino)),
                _ => None,
            };
            let new_dk = match &new_par {
                Some((ndk, _)) => Some(*ndk),
                None => None,
            };
            if old_dk == new_dk {
                if let Some(dk) = old_dk {
                    crate::anon::dnotify_notify(dk, crate::anon::DN_RENAME);
                }
            } else {
                if let Some(dk) = old_dk { crate::anon::dnotify_notify(dk, crate::anon::DN_DELETE); }
                if let Some(dk) = new_dk { crate::anon::dnotify_notify(dk, crate::anon::DN_CREATE); }
            }
        }
        if crate::anon::has_inotify_watches() {
            let cookie = {
                let c = INOTIFY_COOKIE.fetch_add(1);
                if c == 0 { INOTIFY_COOKIE.fetch_add(1) } else { c }
            };
            let is_dir = match &old_info {
                Some(x) => x.2,
                None => false,
            };
            let dir_flag = if is_dir { 0x4000_0000 } else { 0 };
            if let Some((ol, ref opar, _)) = old_info {
                if let Some((odl, oname)) = opar {
                    crate::anon::inotify_notify_loc_cookie((v.fs_id(*odl), odl.ino), oname, 0x40 | dir_flag, cookie);
                }
                if let Some((ndk, nname)) = &new_par {
                    crate::anon::inotify_notify_loc_cookie(*ndk, nname, 0x80 | dir_flag, cookie);
                }
                crate::anon::inotify_notify_move_self((v.fs_id(ol), ol.ino));
            }
        }
        if crate::fanotify::has_marks() {
            if let (Some((ol, opar, is_dir)), Some((ndl, nname))) = (old_info, new_par_loc) {
                if let Some((odl, oname)) = opar {
                    crate::fanotify::record_live_name(v.fs_id(ndl), ol.ino, ndl.ino, &nname);
                    crate::fanotify::notify_rename(v, odl, &oname, ndl, &nname, ol.ino, is_dir);
                    crate::fanotify::notify_dirent(v, odl, ol.ino, &oname, crate::fanotify::FAN_MOVED_FROM, is_dir);
                    crate::fanotify::notify_dirent(v, ndl, ol.ino, &nname, crate::fanotify::FAN_MOVED_TO, is_dir);
                    crate::fanotify::notify_self(v, ol, crate::fanotify::FAN_MOVE_SELF, is_dir);
                }
            }
        }
    }
    Ok(0)
}

pub(crate) fn sys_readlinkat(dirfd: i32, path: u64, buf: u64, size: usize) -> R {
    // do_readlinkat(): bufsiz is an int, and bufsiz <= 0 is EINVAL before the lookup.
    #[verifier::truncate]
    let bufsiz = size as i32;
    if bufsiz <= 0 {
        return Err(EINVAL);
    }
    let size = bufsiz as usize;
    let p = read_cstr(path, PATH_MAX)?;
    let s = if p.is_empty() {
        if dirfd == AT_FDCWD || dirfd < 0 { return Err(ENOENT); }
        let f = file(dirfd)?;
        let (v, l) = match f.loc() {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        if !vfs::is_lnk(v.stat(l)?.mode) { return Err(EINVAL); }
        v.fs(l).readlink(l.ino)?
    } else {
        ns().readlink(base_for(dirfd, &p)?, &p)?
    };
    let n = if s.as_str().len() < size { s.as_str().len() } else { size };
    match copy_to_user(buf, &s.as_str().as_bytes()[..n]) {
        Ok(_) => Ok(n as i64),
        Err(e) => Err(efault(e)),
    }
}

pub(crate) fn sys_faccessat(dirfd: i32, path: u64, mode: u32, flags: u32) -> R {
    const AT_EACCESS: u32 = 0x200;
    if mode & !7 != 0 { return Err(EINVAL); }
    if flags & !(AT_SYMLINK_NOFOLLOW | AT_EACCESS | AT_EMPTY_PATH) != 0 { return Err(EINVAL); }
    let (l, a) = lookup_at(dirfd, path, flags & (AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH))?;
    if mode == 0 { return Ok(0); } // F_OK: it exists
    let fmt = a.mode & vfs::S_IFMT;
    if mode & 2 != 0 && ns().is_ro(l) && (fmt == vfs::S_IFREG || fmt == vfs::S_IFDIR || fmt == vfs::S_IFLNK) { return Err(EROFS); }
    if mode & vfs::MAY_EXEC != 0 && fmt == vfs::S_IFREG && (ns().mount_flags(l) & vfs::MNT_NOEXEC != 0) {
        return Err(EACCES);
    }
    if let Some(fs) = ns().try_fs(l) {
        if !fs.default_permissions() {
            return Ok(0);
        }
        if let Ok(vfs::FsOpReply::Bytes(acl_bytes)) = fs.fs_ctl(l.ino, vfs::FsOp::GetXattr("system.posix_acl_access")) {
            if !acl_bytes.is_empty() {
                let mut c = crate::perm::cred_for_inode(&a);
                let (uid, gid) = if flags & AT_EACCESS != 0 {
                    (c.fsuid, c.fsgid)
                } else {
                    const CAP_FS_MASK: u64 = (1u64 << crate::perm::CAP_DAC_OVERRIDE) | (1u64 << crate::perm::CAP_DAC_READ_SEARCH);
                    if c.uid != 0 { c.cap_eff &= !CAP_FS_MASK; } else { c.cap_eff |= c.cap_prm & CAP_FS_MASK; }
                    (c.uid, c.gid)
                };
                if c.ngroups <= c.groups.len() {
                    if let Ok(allowed) = image_sec::perm::posix_acl_check(
                        uid, gid, &c.groups[..c.ngroups], a.uid, a.gid, &acl_bytes, mode,
                    ) {
                        if allowed { return Ok(0); }
                        let isdir = (a.mode & vfs::S_IFMT) == vfs::S_IFDIR;
                        if c.has(crate::perm::CAP_DAC_OVERRIDE) && ((mode & vfs::MAY_EXEC) == 0 || isdir || (a.mode & 0o111) != 0) {
                            return Ok(0);
                        }
                        if c.has(crate::perm::CAP_DAC_READ_SEARCH) && (mode == vfs::MAY_READ || (isdir && (mode & vfs::MAY_WRITE) == 0)) {
                            return Ok(0);
                        }
                        return Err(EACCES);
                    }
                }
            }
        }
    }
    crate::perm::check_real(&a, mode, flags & AT_EACCESS != 0)?;
    Ok(0)
}

pub(crate) fn setattr_at(dirfd: i32, path: u64, flags: u32, s: vfs::SetAttr) -> R {
    let v = ns();
    let (l, a, par) = lookup_at_with_parent(dirfd, path, flags)?;
    if v.is_ro(l) { return Err(EROFS); }
    let fs = match v.try_fs(l) {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    fs.setattr(l.ino, &s)?;
    if let Some(sz) = s.size {
        if fs_is_tmp_or_ram(fs.name()) {
            crate::cgroup::uncharge_tmpfs(v.fs_id(l), l.ino, sz);
        }
    }
    notify_attrib(&v, &par, l, vfs::is_dir(a.mode), crate::anon::DN_ATTRIB | if s.size.is_some() { crate::anon::DN_MODIFY } else { 0 });
    if crate::anon::has_inotify_watches() {
        let mask = if s.size.is_some() { 0x6 } else { 0x4 }; // IN_MODIFY | IN_ATTRIB or IN_ATTRIB
        let (par_k, par_name) = match &par {
            Some((d, n)) => (Some((v.fs_id(*d), d.ino)), n.as_str()),
            None => (None, ""),
        };
        crate::anon::inotify_notify_pair(
            par_k,
            (v.fs_id(l), l.ino),
            par_name,
            mask,
            vfs::is_dir(a.mode),
            0,
        );
    }
    Ok(0)
}

pub(crate) fn setattr_fd(fd: i32, s: vfs::SetAttr) -> R {
    let f = file(fd)?;
    let (v, l) = match f.loc() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let a = v.stat(l)?;
    v.fs(l).setattr(l.ino, &s)?;
    if let Some(sz) = s.size {
        if fs_is_tmp_or_ram(v.fs(l).name()) {
            crate::cgroup::uncharge_tmpfs(v.fs_id(l), l.ino, sz);
        }
    }
    notify_file_event(&f, if s.size.is_some() { 0x6 } else { 0x4 });
    let _ = a;
    Ok(0)
}

/// chmod_common(): the owner or CAP_FOWNER; a non-member loses S_ISGID.
pub(crate) fn do_chmod_loc(v: &Arc<Vfs>, l: Loc, par: Option<(Loc, String)>, mode: u32) -> R {
    let a = v.stat(l)?;
    if vfs::is_lnk(a.mode) { return Err(EOPNOTSUPP); }
    if v.is_ro(l) { return Err(EROFS); }
    crate::perm::owner_or_capable(&a)?;
    let mut m = mode & 0o7777;
    let c = crate::perm::current();
    if !c.in_group(a.gid) && !crate::perm::capable_wrt_inode(&a, crate::perm::CAP_FSETID) { m &= !vfs::S_ISGID; }
    v.fs(l).setattr(l.ino, &vfs::SetAttr { mode: Some(m), ..Default::default() })?;
    notify_attrib(v, &par, l, vfs::is_dir(a.mode), crate::anon::DN_ATTRIB);
    if crate::anon::has_inotify_watches() {
        let (par_k, par_name) = match &par {
            Some((d, n)) => (Some((v.fs_id(*d), d.ino)), n.as_str()),
            None => (None, ""),
        };
        crate::anon::inotify_notify_pair(
            par_k,
            (v.fs_id(l), l.ino),
            par_name,
            0x4, // IN_ATTRIB
            vfs::is_dir(a.mode),
            0,
        );
    }
    Ok(0)
}

/// chown_common(): a new owner needs CAP_CHOWN; the owner may give the file
/// to a group it is in. A regular file loses set-user-ID, and set-group-ID
/// with group execute, whoever changes its ownership.
pub(crate) fn do_chown_loc(v: &Arc<Vfs>, l: Loc, par: Option<(Loc, String)>, uid: u32, gid: u32) -> R {
    let a = v.stat(l)?;
    if v.is_ro(l) { return Err(EROFS); }
    let c = crate::perm::current();
    let uns = crate::nsproxy::current().user;
    let uid_opt = if uid != u32::MAX {
        if uns.id != 0 {
            Some(uns.to_host(uid, false).ok_or(EINVAL)?)
        } else {
            Some(uid)
        }
    } else {
        None
    };
    let gid_opt = if gid != u32::MAX {
        if uns.id != 0 {
            Some(uns.to_host(gid, true).ok_or(EINVAL)?)
        } else {
            Some(gid)
        }
    } else {
        None
    };
    if !crate::perm::capable_wrt_inode(&a, crate::perm::CAP_CHOWN) {
        if let Some(u) = uid_opt {
            if u != a.uid { return Err(EPERM); }
        }
        if let Some(g) = gid_opt {
            if c.fsuid != a.uid || (g != a.gid && !c.in_group(g)) { return Err(EPERM); }
        }
        if uid_opt.is_some() && c.fsuid != a.uid { return Err(EPERM); }
    }
    let mut mode = None;
    if a.mode & vfs::S_IFMT == vfs::S_IFREG && (uid_opt.is_some() || gid_opt.is_some()) {
        let mut m = a.mode & 0o7777;
        m &= !vfs::S_ISUID;
        if m & 0o010 != 0 { m &= !vfs::S_ISGID; }
        if m != a.mode & 0o7777 { mode = Some(m); }
    }
    let (fs_uid, fs_gid) = v.map_ugid_from_user(l, uid_opt, gid_opt)?;
    v.fs(l).setattr(l.ino, &vfs::SetAttr { uid: fs_uid, gid: fs_gid, mode, ..Default::default() })?;
    // chown_common(): ATTR_KILL_PRIV on a non-directory, so
    // security_inode_killpriv() drops security.capability.
    if FCAPS_ACTIVE.load_relaxed() && !vfs::is_dir(a.mode) {
        let _ = v.fs(l).fs_ctl(l.ino, vfs::FsOp::RemoveXattr("security.capability"));
        if XATTRS_ACTIVE.load_relaxed() {
            let key = (v.fs_id(l), l.ino);
            let mut map = XATTRS.lock_irqsave();
            if let Some(attrs) = map.get_mut(&key) {
                let _ = attrs.remove(&String::from("security.capability"));
            }
        }
    }
    notify_attrib(v, &par, l, vfs::is_dir(a.mode), crate::anon::DN_ATTRIB);
    if crate::anon::has_inotify_watches() {
        let (par_k, par_name) = match &par {
            Some((d, n)) => (Some((v.fs_id(*d), d.ino)), n.as_str()),
            None => (None, ""),
        };
        crate::anon::inotify_notify_pair(
            par_k,
            (v.fs_id(l), l.ino),
            par_name,
            0x4, // IN_ATTRIB
            vfs::is_dir(a.mode),
            0,
        );
    }
    Ok(0)
}

pub(crate) fn sys_utimensat(dirfd: i32, path: u64, times: u64, flags: u32) -> R {
    validate_utimensat_flags(flags, false)?;
    let now_total = crate::time::realtime_ns();
    let now = now_total / 1_000_000_000;
    let now_sub = (now_total % 1_000_000_000) as u32;
    let (at, mt, at_ns_sub, mt_ns_sub, now_only, both_omit) = if times == 0 {
        (Some(now), Some(now), Some(now_sub), Some(now_sub), true, false)
    } else {
        let t: [i64; 4] = match read_val(times) {
            Ok(v) => v,
            Err(e) => return Err(efault(e)),
        };
        let (at, mt, now_only, both_omit) = validate_utimensat_times(t[0], t[1], t[2], t[3], now)?;
        let ans = if t[1] == UTIME_OMIT { None } else if t[1] == UTIME_NOW { Some(now_sub) } else { Some(t[1] as u32) };
        let mns = if t[3] == UTIME_OMIT { None } else if t[3] == UTIME_NOW { Some(now_sub) } else { Some(t[3] as u32) };
        (at, mt, ans, mns, now_only, both_omit)
    };
    let s = vfs::SetAttr { atime: at, mtime: mt, ..Default::default() };
    let se = vfs::SetAttrExt { base: s, atime_ns: at_ns_sub, mtime_ns: mt_ns_sub };
    if path == 0 && dirfd != AT_FDCWD {
        validate_utimensat_flags(flags, true)?;
        let f = file(dirfd)?;
        if f.is_path() { return Err(EBADF); }
        let (v, l) = match f.loc() {
            Some(x) => x,
            None => return Err(EBADF),
        };
        if v.is_ro(l) { return Err(EROFS); }
        if both_omit { return Ok(0); }
        let a = v.stat(l)?;
        if crate::perm::owner_or_capable(&a).is_err() {
            if !now_only { return Err(EPERM); }
            crate::perm::check(&a, vfs::MAY_WRITE)?;
        }
        let fs = match v.try_fs(l) {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        fs.fs_ctl(l.ino, vfs::FsOp::SetAttrExt(se))?;
        notify_file_event(&f, 0x4);
        return Ok(0);
    }
    let v = ns();
    let (l, a, par) = lookup_at_with_parent(dirfd, path, flags)?;
    if v.is_ro(l) { return Err(EROFS); }
    if both_omit { return Ok(0); }
    // explicit times: the owner or CAP_FOWNER; "now": write permission will do
    if crate::perm::owner_or_capable(&a).is_err() {
        if !now_only { return Err(EPERM); }
        crate::perm::check(&a, vfs::MAY_WRITE)?;
    }
    let m_mode = a.mode;
    let fs = match v.try_fs(l) {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    fs.fs_ctl(l.ino, vfs::FsOp::SetAttrExt(se))?;
    notify_attrib(&v, &par, l, vfs::is_dir(m_mode), crate::anon::DN_ATTRIB);
    if crate::anon::has_inotify_watches() {
        let (par_k, par_name) = match &par {
            Some((d, n)) => (Some((v.fs_id(*d), d.ino)), n.as_str()),
            None => (None, ""),
        };
        crate::anon::inotify_notify_pair(
            par_k,
            (v.fs_id(l), l.ino),
            par_name,
            0x4, // IN_ATTRIB
            vfs::is_dir(m_mode),
            0,
        );
    }
    Ok(0)
}

pub(crate) fn sys_truncate(path: u64, len: i64) -> R {
    if len < 0 { return Err(EINVAL); }
    if crate::landlock::has_rules() {
        let p = path_arg(path)?;
        let b = base_for(AT_FDCWD, &p)?;
        if let Some(lp) = ll_path_resolved(&ns(), b, &p, true) {
            crate::landlock::check_path(&lp, crate::landlock::LANDLOCK_ACCESS_FS_TRUNCATE)?;
        }
    }
    let (l, a) = lookup_at(AT_FDCWD, path, 0)?;
    if vfs::is_dir(a.mode) { return Err(EISDIR); }
    let v = ns();
    if inode_flags(&v, l) & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL) != 0 { return Err(EPERM); }
    crate::perm::check_loc(&v.fs(l), l.ino, &a, vfs::MAY_WRITE)?;
    if a.mode & vfs::S_IFMT == vfs::S_IFREG {
        crate::locks::break_leases((v.fs_id(l), l.ino), true, false)?;
    }
    let fsize_lim = match current_process() {
        Some(p) => p.rlimits.lock_irqsave()[1][0],
        None => u64::MAX,
    };
    if (len as u64) > fsize_lim {
        if let Some(xt) = crate::process::current_thread() { crate::signal::send_thread_info(&xt, 25, crate::signal::info_from_current(25, crate::signal::SI_USER)); }
        return Err(EFBIG);
    }
    if vfs::is_reg(a.mode) && !crate::perm::has(crate::perm::CAP_FSETID) {
        let mut kill: u32 = 0;
        if a.mode & vfs::S_ISUID != 0 { kill |= vfs::S_ISUID; }
        if a.mode & (vfs::S_ISGID | 0o010) == (vfs::S_ISGID | 0o010) { kill |= vfs::S_ISGID; }
        if kill != 0 && !crate::perm::capable_wrt_inode(&a, crate::perm::CAP_FSETID) {
            v.fs(l).setattr(l.ino, &vfs::SetAttr { mode: Some(a.mode & 0o7777 & !kill), ..Default::default() })?;
        }
    }
    let r = setattr_at(AT_FDCWD, path, 0, vfs::SetAttr { size: Some(len as u64), ..Default::default() })?;
    if (len as u64) < a.size {
        if crate::pstore_quota::QUOTA_ACTIVE.load() {
            crate::pstore_quota::quota_on_unlink_truncate(v.fs_id(l) as u64, a.uid, a.gid, a.size - (len as u64), 0);
        }
        usermm::page_cache_truncate(&v.fs(l), l.ino, len as u64);
    }
    Ok(r)
}

pub(crate) fn sys_ftruncate(fd: i32, len: i64) -> R {
    if len < 0 { return Err(EINVAL); }
    let f = file(fd)?;
    if !f.writable() { return Err(EINVAL); }
    if f.ll_trunc_denied.load() { return Err(EACCES); }
    if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
        if inode_flags(f_ns, *loc) & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL) != 0 { return Err(EPERM); }
        // file_remove_privs(): a truncate by a caller without CAP_FSETID
        // clears S_ISUID, and S_ISGID when group execute is set, on a
        // regular file (Linux fs/inode.c should_remove_suid).
        if !crate::perm::has(crate::perm::CAP_FSETID) {
            let ka = fs.getattr(loc.ino)?;
            let mut kill: u32 = 0;
            if vfs::is_reg(ka.mode) {
                if ka.mode & vfs::S_ISUID != 0 { kill |= vfs::S_ISUID; }
                if ka.mode & (vfs::S_ISGID | 0o010) == (vfs::S_ISGID | 0o010) { kill |= vfs::S_ISGID; }
            }
            if kill != 0 && !crate::perm::capable_wrt_inode(&ka, crate::perm::CAP_FSETID) {
                fs.setattr(loc.ino, &vfs::SetAttr { mode: Some(ka.mode & 0o7777 & !kill), ..Default::default() })?;
            }
        }
        let seals = memfd_seals(fs, loc.ino);
        if seals != 0 {
            let old = fs.getattr(loc.ino)?.size;
            let new_sz = len as u64;
            if new_sz < old && seals & F_SEAL_SHRINK != 0 { return Err(EPERM); }
            if new_sz > old && seals & F_SEAL_GROW != 0 { return Err(EPERM); }
        }
    }
    let fsize_lim = match current_process() {
        Some(p) => p.rlimits.lock_irqsave()[1][0],
        None => u64::MAX,
    };
    if (len as u64) > fsize_lim {
        if let Some(xt) = crate::process::current_thread() { crate::signal::send_thread_info(&xt, 25, crate::signal::info_from_current(25, crate::signal::SI_USER)); }
        return Err(EFBIG);
    }
    let trunc_quota_info = if crate::pstore_quota::QUOTA_ACTIVE.load() {
        if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
            match fs.getattr(loc.ino) {
                Ok(a) if (len as u64) < a.size => Some((f_ns.fs_id(*loc) as u64, a.uid, a.gid, a.size - (len as u64))),
                _ => None,
            }
        } else {
            None
        }
    } else {
        None
    };
    let r = setattr_fd(fd, vfs::SetAttr { size: Some(len as u64), ..Default::default() })?;
    if let Some((sb_id, uid, gid, freed)) = trunc_quota_info {
        crate::pstore_quota::quota_on_unlink_truncate(sb_id, uid, gid, freed, 0);
    }
    if let Kind::Inode { fs, loc, .. } = &f.kind {
        usermm::page_cache_truncate(fs, loc.ino, len as u64);
    }
    Ok(r)
}

pub(crate) fn sys_fallocate(fd: i32, mode: u32, off: i64, len: i64) -> R {
    let f = file(fd)?;
    do_fallocate_file(&f, mode, off, len)
}

pub(crate) fn do_fallocate_file(f: &File, mode: u32, off: i64, len: i64) -> R {
    if off < 0 || len <= 0 { return Err(EINVAL); }
    let end_i64 = match off.checked_add(len) {
        Some(v) => v,
        None => return Err(EFBIG),
    };
    if !f.writable() { return Err(EBADF); }
    let (f_ns, fs, loc) = match &f.kind {
        Kind::Inode { ns: f_ns, fs, loc } => (f_ns, fs, loc),
        Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_) => return Err(ESPIPE),
        _ => return Err(ENODEV),
    };
    if f_ns.is_ro(*loc) { return Err(EROFS); }
    let a = fs.getattr(loc.ino)?;
    if vfs::is_dir(a.mode) { return Err(EISDIR); }
    if a.mode & vfs::S_IFMT != vfs::S_IFREG { return Err(ENODEV); }
    if inode_flags(f_ns, *loc) & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL) != 0 { return Err(EPERM); }
    let seals = memfd_seals(fs, loc.ino);
    if seals != 0 {
        if mode & 2 != 0 && seals & (F_SEAL_WRITE | F_SEAL_FUTURE_WRITE) != 0 { return Err(EPERM); }
        if mode == 0 && (end_i64 as u64) > a.size && seals & F_SEAL_GROW != 0 { return Err(EPERM); }
    }
    if mode & 0x01 == 0 && mode & 0x02 == 0 && (end_i64 as u64) > a.size {
        let fsize_lim = match current_process() {
            Some(p) => p.rlimits.lock_irqsave()[1][0],
            None => u64::MAX,
        };
        if (end_i64 as u64) > fsize_lim {
            if let Some(xt) = crate::process::current_thread() { crate::signal::send_thread_info(&xt, 25, crate::signal::info_from_current(25, crate::signal::SI_USER)); }
            return Err(EFBIG);
        }
    }
    fs.fs_ctl(loc.ino, vfs::FsOp::Fallocate { mode, off: off as u64, len: len as u64 })?;
    {
        let now_total = crate::time::realtime_ns();
        let se = vfs::SetAttrExt {
            base: vfs::SetAttr { mtime: Some(now_total / 1_000_000_000), ..Default::default() },
            atime_ns: None,
            mtime_ns: Some((now_total % 1_000_000_000) as u32),
        };
        let _ = fs.fs_ctl(loc.ino, vfs::FsOp::SetAttrExt(se));
    }
    if mode & 0x08 != 0 {
        usermm::punch_file_cache_and_unmap(fs, loc.ino, off as u64, u64::MAX);
        if let Ok(na) = fs.getattr(loc.ino) {
            usermm::page_cache_truncate(fs, loc.ino, na.size);
        }
    } else if mode & 0x20 != 0 {
        usermm::punch_file_cache_and_unmap(fs, loc.ino, off as u64, u64::MAX);
    } else if mode & (0x02 | 0x10) != 0 {
        usermm::punch_file_cache_and_unmap(fs, loc.ino, off as u64, end_i64 as u64);
    } else if (mode & 0x01) == 0 {
        usermm::page_cache_clear_cached_size(fs, loc.ino);
    }
    Ok(0)
}

/// Verified Linux 7.3 `fchroot(FD_FAILFS_ROOT, 0)` privilege/sandboxing validator (`fs/open.c:629-639`).
pub const fn validate_fchroot_failfs(
    has_cap_sys_chroot: bool,
    no_new_privs: bool,
    fs_shared: bool,
    already_chrooted: bool,
) -> (res: Result<(), i32>)
    ensures
        has_cap_sys_chroot ==> res.is_ok(),
        (!has_cap_sys_chroot && !no_new_privs) ==> res == Err::<(), i32>(EPERM),
        (!has_cap_sys_chroot && no_new_privs && fs_shared) ==> res == Err::<(), i32>(EINVAL),
        (!has_cap_sys_chroot && no_new_privs && !fs_shared && already_chrooted) ==> res == Err::<(), i32>(EPERM),
        (!has_cap_sys_chroot && no_new_privs && !fs_shared && !already_chrooted) ==> res.is_ok(),
{
    if has_cap_sys_chroot {
        return Ok(());
    }
    if !no_new_privs {
        return Err(EPERM);
    }
    if fs_shared {
        return Err(EINVAL);
    }
    if already_chrooted {
        return Err(EPERM);
    }
    Ok(())
}

pub(crate) fn sys_chroot(path: u64) -> (res: R)
    ensures
        (crate::uaccess::spec_untagged_user_va(path) == 0u64 || crate::uaccess::spec_untagged_user_va(path) >= crate::uaccess::USER_TOP) ==> res.is_err(),
{
    let p = path_arg(path)?;
    let v = ns();
    let l = v.resolve(base(AT_FDCWD)?, &p, true)?;
    let a = v.stat(l)?;
    if !vfs::is_dir(a.mode) { return Err(ENOTDIR); }
    crate::perm::check(&a, vfs::MAY_EXEC)?;
    require_cap(crate::nsproxy::ns_capable(&crate::nsproxy::current().user, crate::perm::CAP_SYS_CHROOT))?;
    let cur = match current_process() {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    process::set_proc_root(&cur, &v, l);
    cur.has_chroot.store(true);
    CHROOT_ACTIVE.store(true);
    Ok(0)
}

/// Linux 7.3 `fchroot(2)` (syscall 472): FD-based chroot with `FD_FAILFS_ROOT` (`-10004`) support.
pub(crate) fn sys_fchroot(fd: i32, flags: u32) -> (res: R)
    ensures
        flags != 0u32 ==> res == Err::<i64, i32>(EINVAL),
{
    if flags != 0 {
        return Err(EINVAL);
    }
    let cur = match current_process() {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    if fd == FD_FAILFS_ROOT {
        let has_cap = crate::nsproxy::ns_capable(&crate::nsproxy::current().user, crate::perm::CAP_SYS_CHROOT);
        let nnp = match cur.prctl.lock_irqsave().get(&crate::syscall::PR_SET_NO_NEW_PRIVS) {
            Some(&v) => v != 0,
            None => false,
        };
        let fs_shared = cur.threads.lock_irqsave().len() > 1;
        let cur_root = cur.fs.lock_irqsave().root;
        let ns_root = ns().root();
        let already_chrooted = cur_root != ns_root;
        validate_fchroot_failfs(has_cap, nnp, fs_shared, already_chrooted)?;
        cur.fs.lock_irqsave().failfs_root = true;
        cur.has_chroot.store(true);
        CHROOT_ACTIVE.store(true);
        return Ok(0);
    }
    let f = file(fd)?;
    let (v, l) = match f.loc() {
        Some(x) => x,
        None => return Err(ENOTDIR),
    };
    let a = v.stat(l)?;
    if !vfs::is_dir(a.mode) { return Err(ENOTDIR); }
    crate::perm::check(&a, vfs::MAY_EXEC)?;
    require_cap(crate::nsproxy::ns_capable(&crate::nsproxy::current().user, crate::perm::CAP_SYS_CHROOT))?;
    process::set_proc_root(&cur, &v, l);
    cur.has_chroot.store(true);
    CHROOT_ACTIVE.store(true);
    Ok(0)
}

/// Linux 7.3 `fchdir(FD_FAILFS_ROOT)`: detach current working directory into `failfs`.
pub(crate) fn sys_fchdir_failfs() -> R {
    let cur = match current_process() {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    cur.fs.lock_irqsave().failfs_cwd = true;
    Ok(0)
}

/// close_range(2): CLOSE_RANGE_CLOEXEC marks instead of closing;
/// CLOSE_RANGE_UNSHARE is implied (tables are not shared here across it).
pub(crate) fn sys_close_range(first: u32, last: u32, flags: u32) -> R {
    validate_close_range_args(first, last, flags, 0)?;
    if flags & CLOSE_RANGE_UNSHARE != 0 {
        let cur = match current_process() {
            Some(c) => c,
            None => return Err(EINVAL),
        };
        process::unshare_files(&cur)?;
    }
    let t = files()?;
    let dropped = t.close_range_apply(first, last, flags, (flags & CLOSE_RANGE_CLOEXEC) != 0)?;
    let mut dropped_keys = Vec::new();
    let mut di: usize = 0;
    while di < dropped.len()
        decreases dropped.len() - di,
    {
        if let Some(k) = crate::locks::inode_key(&dropped[di]) {
            dropped_keys.push(k);
        }
        di += 1;
    }
    vfs::vops::drop_val(dropped);
    if let Some(proc_) = current_process() {
        if proc_.posix_lock_bloom.load_relaxed() != 0 && crate::locks::has_any_locks() {
            let mut ki: usize = 0;
            while ki < dropped_keys.len()
                decreases dropped_keys.len() - ki,
            {
                crate::locks::release_posix_locks_for_proc(&proc_, dropped_keys[ki]);
                ki += 1;
            }
        }
    }
    Ok(0)
}

/// copy_file_range(2) by reading and writing.
pub(crate) fn sys_copy_file_range(fin: i32, offin: u64, fout: i32, offout: u64, len: usize, flags: u32) -> R {
    if flags != 0 { return Err(EINVAL); }
    let (a, b) = (file(fin)?, file(fout)?);
    if !a.readable() || !b.writable() || b.flags.load() & O_APPEND != 0 { return Err(EBADF); }
    let (ia, ib) = (stat_of_file(&a)?.1, stat_of_file(&b)?.1);
    if vfs::is_dir(ia.mode) || vfs::is_dir(ib.mode) { return Err(EISDIR); }
    if ia.mode & vfs::S_IFMT != vfs::S_IFREG || ib.mode & vfs::S_IFMT != vfs::S_IFREG { return Err(EINVAL); }
    let raw_in: Option<i64> = if offin != 0 {
        let v: i64 = match read_val(offin) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        Some(v)
    } else {
        None
    };
    let raw_out: Option<i64> = if offout != 0 {
        let v: i64 = match read_val(offout) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        Some(v)
    } else {
        None
    };
    // generic_copy_file_checks(): an offset that wraps when len is added
    // (unsigned, as C promotes loff_t + size_t) is EOVERFLOW; any other
    // negative offset then fails rw_verify_area() with EINVAL.
    if let Some(v) = raw_in {
        if (v as u64) > u64::MAX - (len as u64) { return Err(EOVERFLOW_); }
    }
    if let Some(v) = raw_out {
        if (v as u64) > u64::MAX - (len as u64) { return Err(EOVERFLOW_); }
    }
    let mut pi: Option<u64> = match raw_in {
        Some(v) => {
            if v < 0 { return Err(EINVAL); }
            Some(v as u64)
        }
        None => None,
    };
    let mut po: Option<u64> = match raw_out {
        Some(v) => {
            if v < 0 { return Err(EINVAL); }
            Some(v as u64)
        }
        None => None,
    };
    let same = match (a.loc(), b.loc()) {
        (Some((_, x)), Some((_, y))) => x == y,
        _ => false,
    };
    if same {
        let s0 = match pi { Some(x) => x, None => a.off.load() };
        let d0 = match po { Some(x) => x, None => b.off.load() };
        if (s0 as u128) < (d0 as u128) + (len as u128) && (d0 as u128) < (s0 as u128) + (len as u128) { return Err(EINVAL); }
    }
    let pi_base = match pi { Some(x) => x, None => 0 };
    let po_base = match po { Some(x) => x, None => 0 };
    if (pi_base as u128 + len as u128) > i64::MAX as u128 || (po_base as u128 + len as u128) > i64::MAX as u128 { return Err(EOVERFLOW_); }
    let mut done = 0usize;
    // Direct memfs -> memfs fast path: zero intermediate 64 KiB buffer, direct page-to-page copy.
    if len > 0 {
        if let (
            Kind::Inode { ns: ns_a, fs: fs_a, loc: loc_a },
            Kind::Inode { ns: ns_b, fs: fs_b, loc: loc_b },
        ) = (&a.kind, &b.kind) {
            let fn_a = fs_a.name();
            let fn_b = fs_b.name();
            let fa_flags = a.flags.load_relaxed();
            let fb_flags = b.flags.load_relaxed();
            if fs_is_mem_name(fn_a)
                && fs_is_mem_name(fn_b)
                && !usermm::is_memfs_inode_cached(fs_a.sb_id(), loc_a.ino)
                && !usermm::is_memfs_inode_cached(fs_b.sb_id(), loc_b.ino)
                && !usermm::ro_run_inode_maybe_mapped(fs_b.sb_id(), loc_b.ino)
                && (fa_flags & O_DIRECT) == 0
                && (fb_flags & (O_DSYNC | O_SYNC | O_DIRECT)) == 0
                && (a.no_fanotify.load_relaxed() || !crate::fanotify::has_perm_marks())
                && !crate::pstore_quota::QUOTA_ACTIVE.load_relaxed()
                && !FSVERITY_ACTIVE.load_relaxed()
                && !ns_b.is_ro(*loc_b)
                && (!vfs::vops::str_eq(fn_b, "memfd") || memfd_seals(fs_b, loc_b.ino) == 0)
            {
                let mut cur_pi = match pi { Some(x) => x, None => a.off.load() };
                let mut cur_po = match po { Some(x) => x, None => b.off.load() };
                let fsize_lim = crate::sched::current_rlimit_fsize_fast();
                let aligned = (cur_pi & 4095u64) == 0 && (cur_po & 4095u64) == 0 && (len & 4095usize) == 0;
                if aligned
                    && cur_pi <= (usize::MAX as u64).saturating_sub(len as u64)
                    && cur_po <= (usize::MAX as u64).saturating_sub(len as u64)
                    && (fsize_lim == u64::MAX || cur_po.saturating_add(len as u64) <= fsize_lim)
                {
                    let mut fast_done: usize = 0;
                    let mut fast_ok = true;
                    while fast_done < len
                        invariant 0 <= fast_done <= len,
                        decreases len - fast_done,
                    {
                        let rem = len - fast_done;
                        let chunk = if rem > 65536 { 65536usize } else { rem };
                        let n_req = (chunk >> 12usize).min(16usize);
                        if n_req == 0 { break; }
                        let start_pg = (cur_pi >> 12u64) as usize;
                        let mut pages_buf: [Option<Arc<Vec<u8>>>; 16] = [
                            None, None, None, None, None, None, None, None,
                            None, None, None, None, None, None, None, None,
                        ];
                        match fs_a.read_pages_arc_fast(loc_a.ino, start_pg, &mut pages_buf[..n_req])? {
                            Some((filled, file_len, _)) => {
                                let avail = file_len.saturating_sub(cur_pi as usize);
                                let take = chunk.min(avail);
                                if take == 0 { break; }
                                if (take & 4095usize) != 0 || filled < (take >> 12usize) {
                                    fast_ok = false;
                                    break;
                                }
                                let n_copy_pgs = (take >> 12usize).min(16usize);
                                if fs_is_tmp_or_ram(fn_b) {
                                    crate::cgroup::charge_tmpfs(fs_b.sb_id(), loc_b.ino, cur_po.saturating_add(take as u64))?;
                                }
                                match fs_b.write_pages_from_arcs(loc_b.ino, cur_po, &pages_buf[..n_copy_pgs], 0, take)? {
                                    Some(w) => {
                                        let w_c = w.min(take);
                                        if w_c == 0 { break; }
                                        cur_pi = cur_pi.saturating_add(w_c as u64);
                                        cur_po = cur_po.saturating_add(w_c as u64);
                                        fast_done += w_c;
                                        if w_c < take { break; }
                                    }
                                    None => {
                                        fast_ok = false;
                                        break;
                                    }
                                }
                            }
                            None => {
                                fast_ok = false;
                                break;
                            }
                        }
                    }
                    if fast_ok {
                        if pi.is_none() { a.off.store(cur_pi); }
                        if po.is_none() { b.off.store(cur_po); }
                        if ns_b.has_sync_mounts() && (ns_b.mount_flags(*loc_b) & vfs::MNT_SYNCHRONOUS) != 0 {
                            let _ = fs_b.fs_ctl(loc_b.ino, vfs::FsOp::FsyncFile(false));
                        }
                        let _ = ns_a;
                        notify_file_event(&a, 0x1);
                        notify_file_event(&b, 0x2);
                        if pi.is_some() {
                            match write_val(offin, &(cur_pi as i64)) {
                                Ok(_) => {}
                                Err(e) => return Err(efault(e)),
                            }
                        }
                        if po.is_some() {
                            match write_val(offout, &(cur_po as i64)) {
                                Ok(_) => {}
                                Err(e) => return Err(efault(e)),
                            }
                        }
                        return Ok(fast_done as i64);
                    } else if fast_done > 0 {
                        // Advance offsets past already-copied prefix before falling through.
                        if pi.is_some() { pi = Some(cur_pi); } else { a.off.store(cur_pi); }
                        if po.is_some() { po = Some(cur_po); } else { b.off.store(cur_po); }
                        done = fast_done;
                    }
                }
            }
        }
    }
    let buf_cap = if len > 65536 { 65536usize } else if len == 0 { 1usize } else { len };
    let mut buf = match take_io_buf(buf_cap, true) {
        Some(v) => v,
        None => crate::usermm::io_buffer(buf_cap),
    };
    let buf_cap = buf_cap.min(buf.len());
    let mut err_out: Option<i32> = None;
    while done < len
        invariant
            0 <= done <= len,
            buf@.len() >= buf_cap,
        decreases len - done,
    {
        let rem = len - done;
        let want = if rem < buf_cap { rem } else { buf_cap };
        if want == 0 { break; }
        let n_raw = match do_read(&a, &mut buf.as_mut_slice()[..want], pi) {
            Ok(v) => v,
            Err(e) => { err_out = Some(e); break; }
        };
        if n_raw <= 0 { break; }
        #[verifier::truncate]
        let n = (n_raw as usize).min(want).min(buf.len());
        if n == 0 { break; }
        let w_raw = match do_write(&b, &buf[..n], po) {
            Ok(v) => v,
            Err(e) => { err_out = Some(e); break; }
        };
        if w_raw <= 0 { break; }
        #[verifier::truncate]
        let w = (w_raw as usize).min(n);
        pi = match pi { Some(x) => Some(x.saturating_add(w as u64)), None => None };
        po = match po { Some(x) => Some(x.saturating_add(w as u64)), None => None };
        if w == 0 { break; }
        done += w;
        if w < n { break; }
    }
    put_io_buf(buf);
    if let Some(e) = err_out {
        return Err(e);
    }
    if let Some(x) = pi {
        match write_val(offin, &(x as i64)) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    if let Some(x) = po {
        match write_val(offout, &(x as i64)) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(done as i64)
}

pub(crate) fn sys_chdir(l: Loc) -> R {
    let v = ns();
    let a = v.stat(l)?;
    if !vfs::is_dir(a.mode) { return Err(ENOTDIR); }
    crate::perm::check(&a, vfs::MAY_EXEC)?;
    let cur = match current_process() {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    process::set_proc_cwd(&cur, &v, l);
    Ok(0)
}

pub(crate) fn sys_getcwd(buf: u64, size: usize) -> R {
    let cur = match current_process() {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    let cwd = {
        let fs = cur.fs.lock_irqsave();
        if fs.failfs_cwd {
            return Err(EOPNOTSUPP);
        }
        fs.cwd
    };
    let (walked, reachable) = ns().path_of_walk(cwd, true)?;
    let mut s = if reachable {
        walked
    } else {
        let mut u = String::from("(unreachable)");
        u.push_str(walked.as_str());
        u
    };
    s.push('\0');
    if s.as_str().len() > size { return Err(ERANGE); }
    match copy_to_user(buf, s.as_str().as_bytes()) {
        Ok(_) => Ok(s.as_str().len() as i64),
        Err(e) => Err(efault(e)),
    }
}

pub(crate) fn statfs_out(st: vfs::StatFs, mnt_flags: u32, fsid: [i32; 2], buf: u64) -> R {
    let s = uapi::StatFs {
        f_type: st.fs_type as i64,
        f_bsize: st.bsize as i64,
        f_blocks: st.blocks as i64,
        f_bfree: st.bfree as i64,
        f_bavail: st.bfree as i64,
        f_files: st.files as i64,
        f_ffree: st.ffree as i64,
        f_fsid: fsid,
        f_namelen: st.namelen as i64,
        f_frsize: st.bsize as i64,
        f_flags: (0x0020 | (mnt_flags as u64)) as i64,
        f_spare: [0; 4],
    };
    match write_val(buf, &s) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

// ---- mount ---------------------------------------------------------------------------

pub(crate) fn parse_tmpfs_size_val(val: &str, total_bytes: u64) -> Result<u64, i32> {
    let vb = val.as_bytes();
    if vb.is_empty() { return Err(EINVAL); }
    let vlen = vb.len();
    if vb[vlen - 1] == b'%' {
        let pct = match vfs::vops::parse_u64_dec(&vb[..vlen - 1]) {
            Some(p) => p,
            None => return Err(EINVAL),
        };
        if pct > 100 { return Err(EINVAL); }
        return Ok(total_bytes.saturating_mul(pct) / 100);
    }
    let last = vb[vlen - 1];
    let (num_b, mult) = if last == b'k' || last == b'K' {
        (&vb[..vlen - 1], 1024u64)
    } else if last == b'm' || last == b'M' {
        (&vb[..vlen - 1], 1024u64 * 1024)
    } else if last == b'g' || last == b'G' {
        (&vb[..vlen - 1], 1024u64 * 1024 * 1024)
    } else {
        (vb, 1u64)
    };
    let n = match vfs::vops::parse_u64_dec(num_b) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    match n.checked_mul(mult) {
        Some(v) => Ok(v),
        None => Err(EINVAL),
    }
}

pub(crate) fn tmpfs_opts(opts: &str) -> Result<(u64, Option<u32>, Option<u32>, Option<u32>), i32> {
    let total = (crate::memory::total_kb() as u64).saturating_mul(1024);
    let half = total / 2;
    let min_lim = 16 * 1024 * 1024;
    let max_safe = if half > min_lim { half } else { min_lim };
    let mut limit = max_safe;
    let mut uid: Option<u32> = None;
    let mut gid: Option<u32> = None;
    let mut mode: Option<u32> = None;
    let ob = opts.as_bytes();
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i <= ob.len()
        invariant
            0 <= i <= ob@.len(),
            0 <= start <= i,
        decreases ob@.len() - i,
    {
        if i == ob.len() || ob[i] == b',' {
            let tok = vfs::vops::bytes_trim(&ob[start..i]);
            if vfs::vops::bytes_starts_with(tok, b"size=") {
                let vs = match vfs::vops::bytes_slice_to_utf8_string(&tok[5..]) {
                    Ok(s) => s,
                    Err(_) => return Err(EINVAL),
                };
                let parsed = parse_tmpfs_size_val(&vs, total)?;
                limit = if parsed == 0 { max_safe } else if parsed < max_safe { parsed } else { max_safe };
            } else if vfs::vops::bytes_starts_with(tok, b"mode=") {
                let m = match parse_u32_radix8(&tok[5..]) {
                    Some(v) => v,
                    None => return Err(EINVAL),
                };
                mode = Some(m & 0o7777);
            } else if vfs::vops::bytes_starts_with(tok, b"uid=") {
                let u64v = match vfs::vops::parse_u64_dec(&tok[4..]) {
                    Some(v) => v,
                    None => return Err(EINVAL),
                };
                if u64v > u32::MAX as u64 { return Err(EINVAL); }
                uid = Some(u64v as u32);
            } else if vfs::vops::bytes_starts_with(tok, b"gid=") {
                let g64v = match vfs::vops::parse_u64_dec(&tok[4..]) {
                    Some(v) => v,
                    None => return Err(EINVAL),
                };
                if g64v > u32::MAX as u64 { return Err(EINVAL); }
                gid = Some(g64v as u32);
            }
            if i == ob.len() { break; }
            start = i + 1;
        }
        i += 1;
    }
    Ok((limit, uid, gid, mode))
}

pub(crate) fn is_userns_mountable_fs(ty: &str) -> bool {
    !(vfs::vops::str_eq(ty, "devtmpfs")
        || vfs::vops::str_eq(ty, "securityfs")
        || vfs::vops::str_eq(ty, "selinuxfs")
        || vfs::vops::str_eq(ty, "tracefs")
        || vfs::vops::str_eq(ty, "debugfs")
        || vfs::vops::str_eq(ty, "bpf")
        || vfs::vops::str_eq(ty, "hugetlbfs")
        || vfs::vops::str_eq(ty, "fusectl")
        || vfs::vops::str_eq(ty, "configfs")
        || vfs::vops::str_eq(ty, "pstore")
        || vfs::vops::str_eq(ty, "virtiofs")
        || vfs::vops::str_eq(ty, "ext4")
        || vfs::vops::str_eq(ty, "erofs"))
}

pub(crate) fn make_fs(ty: &str, v: &Arc<Vfs>, opts: &str) -> Result<vfs::FsHandle, i32> {
    if !is_userns_mountable_fs(ty) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    if vfs::vops::str_eq(ty, "proc") {
        Ok(vfs::FsHandle::new(crate::storage::new_proc(v.clone())))
    } else if vfs::vops::str_eq(ty, "sysfs") {
        Ok(crate::storage::new_sys())
    } else if vfs::vops::str_eq(ty, "tmpfs") {
        let (lim, uid, gid, mode) = tmpfs_opts(opts)?;
        let fs = vfs::FsHandle::new(Arc::new(vfs::ramfs::RamFs::with_ns_clock_limit(
            "tmpfs",
            crate::storage::clock_ns,
            Some(lim),
        )));
        if mode.is_some() || uid.is_some() || gid.is_some() {
            fs.setattr(fs.root(), &vfs::SetAttr { uid, gid, mode, ..Default::default() })?;
        }
        Ok(fs)
    } else if vfs::vops::str_eq(ty, "ramfs") {
        Ok(vfs::FsHandle::new(Arc::new(vfs::ramfs::RamFs::with_ns_clock_limit("ramfs", crate::storage::clock_ns, None))))
    } else if vfs::vops::str_eq(ty, "devtmpfs") {
        let d = vfs::FsHandle::new(Arc::new(vfs::ramfs::RamFs::with_ns_clock_limit("devtmpfs", crate::storage::clock_ns, None)));
        crate::storage::populate_devtmpfs(&d);
        Ok(d)
    } else if vfs::vops::str_eq(ty, "devpts") {
        Ok(vfs::FsHandle::new(crate::tty::devpts_fs_opts(opts)?))
    } else if vfs::vops::str_eq(ty, "cgroup") {
        Ok(vfs::FsHandle::new(crate::cgroup::fs_v1(None, opts)?))
    } else if vfs::vops::str_eq(ty, "cgroup2") {
        Ok(vfs::FsHandle::new(crate::cgroup::fs()))
    } else if vfs::vops::str_eq(ty, "securityfs") {
        Ok(vfs::FsHandle::new(crate::landlock::new_securityfs()))
    } else if vfs::vops::str_eq(ty, "selinuxfs") {
        Ok(vfs::FsHandle::new(crate::selinux::new_selinuxfs()))
    } else if vfs::vops::str_eq(ty, "tracefs") {
        Ok(crate::trace::new_tracefs())
    } else if vfs::vops::str_eq(ty, "debugfs") {
        Ok(crate::trace::new_debugfs())
    } else if vfs::vops::str_eq(ty, "bpf") {
        Ok(crate::bpf::new_bpffs())
    } else if vfs::vops::str_eq(ty, "binder") {
        Ok(vfs::FsHandle::new(crate::binder::new_binderfs(v.clone())))
    } else if vfs::vops::str_eq(ty, "mqueue") {
        Ok(vfs::FsHandle::new(Arc::new(vfs::ramfs::RamFs::with_clock("mqueue", crate::storage::clock))))
    } else if vfs::vops::str_eq(ty, "hugetlbfs") {
        Ok(crate::storage::new_hugetlbfs())
    } else if vfs::vops::str_eq(ty, "fusectl") {
        Ok(vfs::FsHandle::new(Arc::new(vfs::synthfs::SynthFs::new("fusectl", crate::fuse::FUSECTL_SUPER_MAGIC))))
    } else if vfs::vops::str_eq(ty, "configfs") {
        Ok(vfs::FsHandle::new(Arc::new(vfs::synthfs::SynthFs::new("configfs", 0x6265_6570))))
    } else if vfs::vops::str_eq(ty, "pstore") {
        Ok(crate::pstore_quota::pstore_fs_handle())
    } else if vfs::vops::str_eq(ty, "virtiofs") {
        let tag = if opts.is_empty() { "avos_test" } else { opts };
        crate::virtio_fs::mount_virtiofs_handle(tag)
    } else {
        Err(ENODEV)
    }
}

pub(crate) fn sys_mount(src: u64, target: u64, fstype: u64, flags: u64, data: u64) -> R {
    crate::landlock::landlock_may_mount()?;
    let r = do_mount(src, target, fstype, flags, data)?;
    ns().bump_gen();
    crate::anon::global_poll_hub().notify();
    Ok(r)
}

pub(crate) fn ms_to_mnt_flags(flags: u64) -> u32 {
    const MS_RDONLY: u64 = 1;
    const MS_NOSUID: u64 = 2;
    const MS_NODEV: u64 = 4;
    const MS_NOEXEC: u64 = 8;
    const MS_SYNCHRONOUS: u64 = 16;
    const MS_NOSYMFOLLOW: u64 = 256;
    const MS_NOATIME: u64 = 1024;
    const MS_NODIRATIME: u64 = 2048;
    const MS_STRICTATIME: u64 = 1 << 24;
    let mut mf = 0u32;
    if flags & MS_RDONLY != 0 { mf |= vfs::MNT_RDONLY; }
    if flags & MS_NOSUID != 0 { mf |= vfs::MNT_NOSUID; }
    if flags & MS_NODEV != 0 { mf |= vfs::MNT_NODEV; }
    if flags & MS_NOEXEC != 0 { mf |= vfs::MNT_NOEXEC; }
    if flags & MS_SYNCHRONOUS != 0 { mf |= vfs::MNT_SYNCHRONOUS; }
    if flags & MS_NOSYMFOLLOW != 0 { mf |= vfs::MNT_NOSYMFOLLOW; }
    if flags & MS_NOATIME != 0 { mf |= vfs::MNT_NOATIME; }
    if flags & MS_NODIRATIME != 0 { mf |= vfs::MNT_NODIRATIME; }
    if flags & (MS_NOATIME | MS_STRICTATIME) == 0 { mf |= vfs::MNT_RELATIME; }
    mf
}

pub(crate) fn mount_attr_to_mnt_flags(attr_flags: u32) -> Result<u32, i32> {
    if attr_flags & !0x0020_00ff != 0 || (attr_flags & 0x70) > 0x20 {
        return Err(EINVAL);
    }
    let mut mf = 0u32;
    if attr_flags & 0x01 != 0 { mf |= vfs::MNT_RDONLY; }
    if attr_flags & 0x02 != 0 { mf |= vfs::MNT_NOSUID; }
    if attr_flags & 0x04 != 0 { mf |= vfs::MNT_NODEV; }
    if attr_flags & 0x08 != 0 { mf |= vfs::MNT_NOEXEC; }
    if attr_flags & 0x80 != 0 { mf |= vfs::MNT_NODIRATIME; }
    if attr_flags & 0x0020_0000 != 0 { mf |= vfs::MNT_NOSYMFOLLOW; }
    match attr_flags & 0x70 {
        0x10 => mf |= vfs::MNT_NOATIME,
        0x20 => {}
        _ => mf |= vfs::MNT_RELATIME,
    }
    Ok(mf)
}

pub(crate) fn reject_magic_mount_target(v: &Vfs, at: Loc) -> Result<(), i32> {
    if vfs::is_lnk(v.stat(at)?.mode) || v.fs(at).magic(at.ino).is_some() {
        return Err(ENOENT);
    }
    Ok(())
}

fn may_mount_ns() -> bool {
    let cur = crate::nsproxy::current();
    match &cur.mnt {
        Some(m) => crate::nsproxy::ns_capable(&m.owner, crate::perm::CAP_SYS_ADMIN),
        None => crate::perm::has(crate::perm::CAP_SYS_ADMIN),
    }
}

pub(crate) fn do_mount(src: u64, target: u64, fstype: u64, flags: u64, data: u64) -> R {
    const MS_REMOUNT: u64 = 32;
    const MS_BIND: u64 = 4096;
    const MS_MOVE: u64 = 1 << 13;
    const MS_REC: u64 = 16384;
    const MS_PROP: u64 = (1 << 17) | (1 << 18) | (1 << 19) | (1 << 20);
    if !may_mount_ns() { return Err(EPERM); }
    let t = path_arg(target)?;
    let mflags = ms_to_mnt_flags(flags);
    let ro = mflags & vfs::MNT_RDONLY != 0;
    if flags & MS_REMOUNT != 0 {
        let v = ns();
        let l = v.resolve(base(AT_FDCWD)?, &t, true)?;
        v.remount_flags(l, mflags)?;
        return Ok(0);
    }
    if flags & MS_MOVE != 0 {
        let v = ns();
        let sp = path_arg(src)?;
        let cwd = base(AT_FDCWD)?;
        let sl = v.resolve(cwd, &sp, true)?;
        let (at, at_parent) = v.resolve_with_parent(cwd, &t, true)?;
        reject_magic_mount_target(&v, at)?;
        v.move_mount_at(sl, at, at_parent)?;
        return Ok(0);
    }
    if flags & MS_BIND != 0 {
        let v = ns();
        let sp = path_arg(src)?;
        let cwd = base(AT_FDCWD)?;
        let sl = v.resolve(cwd, &sp, true)?;
        let (at, at_parent) = v.resolve_with_parent(cwd, &t, true)?;
        reject_magic_mount_target(&v, at)?;
        if flags & MS_REC != 0 {
            v.bind_recursive_at(sl, at, at_parent, v.is_ro(sl) || ro)?;
        } else {
            v.bind_at(sl, at, at_parent, v.is_ro(sl) || ro)?;
        }
        return Ok(0);
    }
    if flags & MS_PROP != 0 {
        let v = ns();
        let l = v.resolve_mountpoint(base(AT_FDCWD)?, &t, true)?;
        v.set_propagation(l, (flags & MS_PROP) as u32, flags & MS_REC != 0)?;
        return Ok(0);
    }
    let ty = if fstype != 0 { read_cstr(fstype, 64)? } else { String::new() };
    let source = if src != 0 { read_cstr(src, PATH_MAX)? } else { String::new() };
    let opts = if data != 0 { read_cstr(data, 4096)? } else { String::new() };
    let v = ns();
    let cwd = base(AT_FDCWD)?;
    let at = v.resolve(cwd, &t, true)?;
    reject_magic_mount_target(&v, at)?;
    if vfs::vops::str_eq(&ty, "ext4") || vfs::vops::str_eq(&ty, "erofs") {
        if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
        let sl = match v.resolve(cwd, &source, true) {
            Ok(x) => x,
            Err(_) => return Err(ENOENT),
        };
        let a = v.stat(sl)?;
        if a.mode & vfs::S_IFMT != vfs::S_IFBLK { return Err(ENOTBLK); }
        let maj = vfs::dev_major(a.rdev);
        if maj != 254 && maj != 7 && maj != 253 { return Err(ENXIO); }
        if vfs::vops::str_eq(&ty, "erofs") {
            let eff_flags = mflags | vfs::MNT_RDONLY;
            let fs = crate::storage::open_erofs_for_blockdev(a.rdev)?;
            v.mount_with_flags(at, fs, &source, eff_flags)?;
        } else {
            let fs = crate::storage::open_ext4_for_blockdev(a.rdev, mflags, &opts)?;
            v.mount_with_flags(at, fs, &source, mflags)?;
        }
        return Ok(0);
    }
    let (eff_flags, lock_flags) = if crate::nsproxy::current().user.id != 0 {
        (mflags | vfs::MNT_NODEV, vfs::MNT_LOCK_NODEV)
    } else {
        (mflags, 0)
    };
    let fs = if vfs::vops::str_eq(&ty, "overlay") {
        vfs::FsHandle::new(crate::overlayfs::mount_overlay(&v, cwd, &opts)?)
    } else if vfs::vops::str_eq(&ty, "fuse") || vfs::vops::str_starts_with(&ty, "fuse.") {
        crate::fuse::mount_fuse(&opts)?
    } else if vfs::vops::str_eq(&ty, "cgroup") {
        vfs::FsHandle::new(crate::cgroup::fs_v1(Some(&t), &opts)?)
    } else if vfs::vops::str_eq(&ty, "virtiofs") {
        if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
        let tag = if source.is_empty() { "avos_test" } else { source.as_str() };
        crate::virtio_fs::mount_virtiofs_handle(tag)?
    } else {
        make_fs(&ty, &v, &opts)?
    };
    v.mount_with_flags_locked(at, fs, if source.is_empty() { &ty } else { &source }, eff_flags, lock_flags)?;
    Ok(0)
}

fn is_supported_fsopen_type(ty: &str) -> bool {
    vfs::vops::str_eq(ty, "tmpfs")
        || vfs::vops::str_eq(ty, "ramfs")
        || vfs::vops::str_eq(ty, "proc")
        || vfs::vops::str_eq(ty, "sysfs")
        || vfs::vops::str_eq(ty, "devtmpfs")
        || vfs::vops::str_eq(ty, "devpts")
        || vfs::vops::str_eq(ty, "cgroup")
        || vfs::vops::str_eq(ty, "cgroup2")
        || vfs::vops::str_eq(ty, "securityfs")
        || vfs::vops::str_eq(ty, "selinuxfs")
        || vfs::vops::str_eq(ty, "tracefs")
        || vfs::vops::str_eq(ty, "debugfs")
        || vfs::vops::str_eq(ty, "bpf")
        || vfs::vops::str_eq(ty, "binder")
        || vfs::vops::str_eq(ty, "mqueue")
        || vfs::vops::str_eq(ty, "hugetlbfs")
        || vfs::vops::str_eq(ty, "fusectl")
        || vfs::vops::str_eq(ty, "configfs")
        || vfs::vops::str_eq(ty, "pstore")
        || vfs::vops::str_eq(ty, "virtiofs")
        || vfs::vops::str_eq(ty, "ext4")
        || vfs::vops::str_eq(ty, "erofs")
        || vfs::vops::str_eq(ty, "overlay")
}

fn is_forbidden_fsconfig_key(key: &str) -> bool {
    key.is_empty()
        || vfs::vops::str_eq(key, "memory_hugetlb_accounting")
}

fn parse_u32_radix8(b: &[u8]) -> Option<u32> {
    if b.is_empty() { return None; }
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < b.len()
        decreases b.len() - i,
    {
        let c = b[i];
        if c < b'0' || c > b'7' { return None; }
        let d = (c - b'0') as u32;
        acc = match acc.checked_mul(8) {
            Some(v) => match v.checked_add(d) {
                Some(w) => w,
                None => return None,
            },
            None => return None,
        };
        i += 1;
    }
    Some(acc)
}

pub(crate) fn sys_fsopen(fs_name: u64, flags: u32) -> R {
    if !may_mount_ns() { return Err(EPERM); }
    if flags & !1 != 0 { return Err(EINVAL); }
    let ty = read_cstr(fs_name, 64)?;
    if !is_userns_mountable_fs(&ty) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    if !is_supported_fsopen_type(&ty) {
        return Err(ENODEV);
    }
    crate::anon::install_anon(crate::anon::AnonHandle::FsContext(crate::anon::FsContext::new(ty)), if flags & 1 != 0 { O_CLOEXEC } else { 0 })
}

pub(crate) fn sys_fsconfig(fd: i32, cmd: u32, key_ptr: u64, val_ptr: u64, _aux: i32) -> R {
    let f = file(fd)?;
    let a = match &f.kind {
        Kind::Anon(x) => x,
        _ => return Err(EINVAL),
    };
    let ctx = match a.as_fsctx() {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    match cmd {
        0 => {
            if key_ptr == 0 { return Err(EINVAL); }
            let key = read_cstr(key_ptr, 256)?;
            if is_forbidden_fsconfig_key(&key) {
                return Err(EINVAL);
            }
            let mut st_lock = ctx.st.lock_irqsave();
            let st = &mut *st_lock;
            let klen = key.as_str().len();
            if klen > 4094 || st.param_bytes > 4096 - 2 - klen { return Err(EINVAL); }
            st.param_bytes += klen + 2;
            if vfs::vops::str_eq(&key, "ro") {
                st.ro = true;
            } else if vfs::vops::str_eq(&key, "rw") {
                st.ro = false;
            } else {
                if !st.opts.is_empty() { st.opts.push(','); }
                st.opts.push_str(&key);
            }
            Ok(0)
        }
        1 => {
            if key_ptr == 0 || val_ptr == 0 { return Err(EINVAL); }
            let key = read_cstr(key_ptr, 256)?;
            let val = read_cstr(val_ptr, 1024)?;
            if is_forbidden_fsconfig_key(&key) {
                return Err(EINVAL);
            }
            // Resolve VFS paths BEFORE taking ctx.st SpinLock (Vfs::resolve sleeps on dcache/fs Mutex).
            let resolved_loc = if vfs::vops::str_eq(&key, "lowerdir+")
                || vfs::vops::str_eq(&key, "datadir+")
                || vfs::vops::str_eq(&key, "upperdir")
                || vfs::vops::str_eq(&key, "workdir")
            {
                let cwd = base(AT_FDCWD)?;
                Some(ns().resolve(cwd, &val, true)?)
            } else {
                None
            };
            let mut st_lock = ctx.st.lock_irqsave();
            let st = &mut *st_lock;
            let kl = key.as_str().len();
            let vl = val.as_str().len();
            if kl > 4094 || vl > 4094 - kl || st.param_bytes > 4096 - 2 - kl - vl { return Err(EINVAL); }
            st.param_bytes += kl + vl + 2;
            if vfs::vops::str_eq(&key, "source") {
                st.source = val;
            } else if vfs::vops::str_eq(&key, "mode") {
                let m = match parse_u32_radix8(val.as_str().as_bytes()) {
                    Some(v) => v,
                    None => return Err(EINVAL),
                };
                st.mode = Some(m & 0o7777);
            } else if vfs::vops::str_eq(&key, "uid") {
                let u64v = match vfs::vops::parse_u64_dec(val.as_str().as_bytes()) {
                    Some(v) => v,
                    None => return Err(EINVAL),
                };
                if u64v > u32::MAX as u64 { return Err(EINVAL); }
                st.uid = Some(u64v as u32);
            } else if vfs::vops::str_eq(&key, "gid") {
                let g64v = match vfs::vops::parse_u64_dec(val.as_str().as_bytes()) {
                    Some(v) => v,
                    None => return Err(EINVAL),
                };
                if g64v > u32::MAX as u64 { return Err(EINVAL); }
                st.gid = Some(g64v as u32);
            } else if vfs::vops::str_eq(&key, "size") {
                st.size = Some(val);
            } else if vfs::vops::str_eq(&key, "ro") {
                st.ro = true;
            } else if vfs::vops::str_eq(&key, "rw") {
                st.ro = false;
            } else if let Some(loc) = resolved_loc {
                if vfs::vops::str_eq(&key, "lowerdir+") {
                    st.lower_locs.push(loc);
                } else if vfs::vops::str_eq(&key, "datadir+") {
                    st.data_locs.push(loc);
                } else if vfs::vops::str_eq(&key, "upperdir") {
                    st.upper_loc = Some(loc);
                } else if vfs::vops::str_eq(&key, "workdir") {
                    st.work_loc = Some(loc);
                }
            } else {
                if !st.opts.is_empty() { st.opts.push(','); }
                st.opts.push_str(&key);
                st.opts.push('=');
                st.opts.push_str(&val);
            }
            Ok(0)
        }
        2 => Ok(0),
        3 | 4 | 5 => {
            if key_ptr == 0 { return Err(EINVAL); }
            let key = read_cstr(key_ptr, 256)?;
            if is_forbidden_fsconfig_key(&key) {
                return Err(EINVAL);
            }
            let target_loc: Option<Loc> = if cmd == 5 {
                let ff = file(_aux)?;
                match &ff.kind {
                    Kind::Inode { loc, .. } => Some(*loc),
                    _ => return Err(EINVAL),
                }
            } else {
                let p = if val_ptr != 0 { read_cstr(val_ptr, 1024)? } else { String::new() };
                if cmd == 4 && p.is_empty() {
                    if _aux == AT_FDCWD {
                        Some(base(AT_FDCWD)?)
                    } else {
                        let ff = file(_aux)?;
                        match &ff.kind {
                            Kind::Inode { loc, .. } => Some(*loc),
                            _ => return Err(EINVAL),
                        }
                    }
                } else {
                    let b = base_for(_aux, &p)?;
                    Some(ns().resolve(b, &p, true)?)
                }
            };
            if let Some(loc) = target_loc {
                let source_path = if vfs::vops::str_eq(&key, "source") {
                    ns().path_of(loc).ok()
                } else {
                    None
                };
                let mut st_lock = ctx.st.lock_irqsave();
                let st = &mut *st_lock;
                if vfs::vops::str_eq(&key, "lowerdir+") {
                    st.lower_locs.push(loc);
                } else if vfs::vops::str_eq(&key, "datadir+") {
                    st.data_locs.push(loc);
                } else if vfs::vops::str_eq(&key, "upperdir") {
                    st.upper_loc = Some(loc);
                } else if vfs::vops::str_eq(&key, "workdir") {
                    st.work_loc = Some(loc);
                } else if let Some(sp) = source_path {
                    st.source = sp;
                }
            }
            Ok(0)
        }
        6 | 8 => {
            let (already, mode, uid, gid, source, size_opt, opts, ro, lower_locs, data_locs, upper_loc, work_loc) = {
                let st = ctx.st.lock_irqsave();
                let sz_opt = match &st.size {
                    Some(s) => {
                        let mut ss = String::from("size=");
                        ss.push_str(s);
                        Some(ss)
                    }
                    None => None,
                };
                (
                    st.created.is_some(), st.mode, st.uid, st.gid, st.source.clone(),
                    sz_opt, st.opts.clone(), st.ro,
                    st.lower_locs.clone(), st.data_locs.clone(), st.upper_loc, st.work_loc,
                )
            };
            if already { return Err(if cmd == 8 { EEXIST } else { EBUSY }); }
            let v = ns();
            let fs: vfs::FsHandle = if vfs::vops::str_eq(&ctx.fs_type, "ext4") {
                let cwd = base(AT_FDCWD)?;
                let sl = match v.resolve(cwd, &source, true) {
                    Ok(x) => x,
                    Err(_) => return Err(ENOENT),
                };
                let a = v.stat(sl)?;
                if a.mode & vfs::S_IFMT != vfs::S_IFBLK { return Err(ENOTBLK); }
                crate::storage::open_ext4_for_blockdev(a.rdev, if ro { vfs::MNT_RDONLY } else { 0 }, &opts)?
            } else if vfs::vops::str_eq(&ctx.fs_type, "erofs") {
                let cwd = base(AT_FDCWD)?;
                let sl = match v.resolve(cwd, &source, true) {
                    Ok(x) => x,
                    Err(_) => return Err(ENOENT),
                };
                let a = v.stat(sl)?;
                if a.mode & vfs::S_IFMT != vfs::S_IFBLK { return Err(ENOTBLK); }
                crate::storage::open_erofs_for_blockdev(a.rdev)?
            } else if vfs::vops::str_eq(&ctx.fs_type, "overlay") {
                let cwd = base(AT_FDCWD)?;
                vfs::FsHandle::new(crate::overlayfs::mount_overlay_with_locs(
                    &v,
                    cwd,
                    &opts,
                    lower_locs.as_slice(),
                    data_locs.as_slice(),
                    upper_loc,
                    work_loc,
                )?)
            } else if vfs::vops::str_eq(&ctx.fs_type, "virtiofs") {
                let tag = if !source.is_empty() {
                    source.as_str()
                } else if !opts.is_empty() {
                    opts.as_str()
                } else {
                    "avos_test"
                };
                crate::virtio_fs::mount_virtiofs_handle(tag)?
            } else {
                let mut combined = String::new();
                let eff_opts = match &size_opt {
                    Some(s) => {
                        if opts.is_empty() {
                            s.as_str()
                        } else {
                            combined.push_str(s.as_str());
                            combined.push(',');
                            combined.push_str(opts.as_str());
                            combined.as_str()
                        }
                    }
                    None => opts.as_str(),
                };
                make_fs(&ctx.fs_type, &v, eff_opts)?
            };
            if mode.is_some() || uid.is_some() || gid.is_some() {
                fs.setattr(fs.root(), &vfs::SetAttr { uid, gid, mode, ..Default::default() })?;
            }
            ctx.st.lock_irqsave().created = Some(fs);
            Ok(0)
        }
        7 => {
            let (reconf_loc, ro) = {
                let st = ctx.st.lock_irqsave();
                (st.reconf_loc, st.ro)
            };
            if let Some(loc) = reconf_loc {
                let v = ns();
                if ro {
                    v.modify_mount_flags(loc, 1, 0, false)?;
                } else {
                    v.modify_mount_flags(loc, 0, 1, false)?;
                }
                v.bump_gen();
    crate::anon::global_poll_hub().notify();
            }
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

pub(crate) fn sys_fspick(dfd: i32, path: u64, flags: u32) -> R {
    if !may_mount_ns() { return Err(EPERM); }
    if flags & !0xf != 0 { return Err(EINVAL); }
    let lk_flags = (if flags & 2 != 0 { AT_SYMLINK_NOFOLLOW } else { 0 }) | (if flags & 8 != 0 { AT_EMPTY_PATH } else { 0 });
    let (loc, _) = lookup_at(dfd, path, lk_flags)?;
    let v = ns();
    if v.mount_root(loc.mnt) != Some(loc.ino) { return Err(EINVAL); }
    let fs_type = String::from(v.fs(loc).name());
    let ctx = crate::anon::FsContext::new_reconf(fs_type, loc, v.is_ro(loc));
    crate::anon::install_anon(crate::anon::AnonHandle::FsContext(ctx), if flags & 1 != 0 { O_CLOEXEC } else { 0 })
}

pub(crate) fn sys_fsmount(fs_fd: i32, flags: u32, attr_flags: u32) -> R {
    if !may_mount_ns() { return Err(EPERM); }
    if flags & !1 != 0 { return Err(EINVAL); }
    let mut mflags = mount_attr_to_mnt_flags(attr_flags)?;
    let f = file(fs_fd)?;
    let a = match &f.kind {
        Kind::Anon(x) => x,
        _ => return Err(EINVAL),
    };
    let ctx = match a.as_fsctx() {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    let (fs, source, ro) = {
        let st = ctx.st.lock_irqsave();
        let fs = match st.created.clone() {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        (fs, st.source.clone(), st.ro)
    };
    if ro { mflags |= vfs::MNT_RDONLY; }
    let lock_flags = if crate::nsproxy::current().user.id != 0 {
        mflags |= vfs::MNT_NODEV;
        vfs::MNT_LOCK_NODEV
    } else {
        0
    };
    let v = ns();
    let src = if source.is_empty() { ctx.fs_type.as_str() } else { source.as_str() };
    let loc = v.mount_detached_flags_locked(fs.clone(), fs.root(), src, mflags, lock_flags);
    install(File::new(Kind::Inode { ns: v, loc, fs }, O_RDONLY | O_DIRECTORY), flags & 1 != 0)
}

pub(crate) fn do_open_tree(dfd: i32, path: u64, flags: u32) -> Result<(Loc, Option<String>, u32, Arc<Vfs>), i32> {
    const OPEN_TREE_CLONE: u32 = 1;
    const AT_NO_AUTOMOUNT: u32 = 0x800;
    const AT_RECURSIVE: u32 = 0x8000;
    if flags & !(OPEN_TREE_CLONE | O_CLOEXEC | AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW | AT_NO_AUTOMOUNT | AT_RECURSIVE) != 0 {
        return Err(EINVAL);
    }
    let p = read_cstr(path, PATH_MAX)?;
    let v = ns();
    let (loc, fpath, pidfs_src) = if p.is_empty() {
        if flags & AT_EMPTY_PATH == 0 { return Err(ENOENT); }
        if dfd == AT_FDCWD {
            let l = base(dfd)?;
            let _ = v.stat(l)?;
            (l, v.path_of(l).ok(), None)
        } else {
            let f = file(dfd)?;
            let (l, _) = stat_of_file(&*f)?;
            let pf: Option<Arc<crate::anon::PidFd>> = match &f.kind {
                Kind::Anon(crate::anon::AnonHandle::PidFd(x)) => Some(x.clone()),
                _ => None,
            };
            (l, f.path.clone(), pf)
        }
    } else {
        let (l, rp) = v.resolve_with_path(base_for(dfd, &p)?, &p, flags & AT_SYMLINK_NOFOLLOW == 0)?;
        let _ = v.stat(l)?;
        (l, rp, None)
    };
    let (loc, fflags) = if flags & OPEN_TREE_CLONE != 0 {
        if !may_mount_ns() { return Err(EPERM); }
        let cloned = match pidfs_src {
            // A pidfd: a mount of pidfs at its inode, holding the pidfd.
            Some(pf) => {
                let pin = Shared::new(crate::anon::PidFsPin { pidfd: pf, sb_id: vfs::alloc_sb_id() });
                {
                    let mut g = crate::anon::PIDFS_PINS.lock_irqsave();
                    let g_v = &mut *g;
                    let mut i: usize = 0;
                    while i < g_v.len()
                        decreases g_v.len() - i,
                    {
                        if g_v[i].strong_count() == 0 {
                            let _ = g_v.remove(i);
                        } else {
                            i += 1;
                        }
                    }
                    g_v.push(Shared::downgrade(&pin));
                }
                v.mount_detached(vfs::FsHandle::new(Arc::new(crate::anon::PidFs { pin })), loc.ino, "pidfs", false)
            }
            None => if flags & AT_RECURSIVE != 0 { v.clone_detached_recursive(loc) } else { v.clone_detached(loc) },
        };
        (cloned, O_RDONLY)
    } else {
        (loc, O_RDONLY | O_PATH)
    };
    Ok((loc, fpath, fflags, v))
}

pub(crate) fn sys_open_tree(dfd: i32, path: u64, flags: u32) -> R {
    let (loc, fpath, fflags, v) = do_open_tree(dfd, path, flags)?;
    let fs = v.fs(loc);
    install(File::new_with_path(Kind::Inode { ns: v, loc, fs }, fflags, fpath), flags & O_CLOEXEC != 0)
}

pub(crate) fn sys_open_tree_attr(dfd: i32, path: u64, flags: u32, uattr: u64, size: usize) -> R {
    if uattr != 0 {
        if !may_mount_ns() { return Err(EPERM); }
        crate::landlock::landlock_may_mount()?;
    }
    let (loc, fpath, fflags, v) = do_open_tree(dfd, path, flags)?;
    if uattr != 0 {
        mount_setattr_loc(&v, loc, flags & 0x8000 != 0, uattr, size)?;
    }
    let fs = v.fs(loc);
    install(File::new_with_path(Kind::Inode { ns: v, loc, fs }, fflags, fpath), flags & O_CLOEXEC != 0)
}

pub(crate) fn sys_move_mount(from_dfd: i32, from_path: u64, to_dfd: i32, to_path: u64, flags: u32) -> R {
    const MOVE_MOUNT_BENEATH: u32 = 0x200;
    if !may_mount_ns() { return Err(EPERM); }
    if flags & !0x377 != 0 { return Err(EINVAL); }
    if flags & 0x100 != 0 { return Ok(0); } // MOVE_MOUNT_SET_GROUP
    let f_lflags = (if flags & 0x1 == 0 { AT_SYMLINK_NOFOLLOW } else { 0 }) | (if flags & 0x4 != 0 { AT_EMPTY_PATH } else { 0 });
    let t_lflags = (if flags & 0x10 == 0 { AT_SYMLINK_NOFOLLOW } else { 0 }) | (if flags & 0x40 != 0 { AT_EMPTY_PATH } else { 0 });
    let (from, _) = lookup_at(from_dfd, from_path, f_lflags)?;
    let (to, _, to_parent) = lookup_at_with_parent(to_dfd, to_path, t_lflags)?;
    let v = ns();
    if flags & MOVE_MOUNT_BENEATH != 0 {
        if from.mnt == 0 || v.mount_root(from.mnt) != Some(from.ino) { return Err(EINVAL); }
        v.attach_mount_beneath(from.mnt, to)?;
    } else if from.mnt != 0 && v.mount_root(from.mnt) == Some(from.ino) {
        v.attach_mount_at(from.mnt, to, to_parent)?;
    } else {
        v.bind_at(from, to, to_parent, v.is_ro(from))?;
    }
    v.bump_gen();
    crate::anon::global_poll_hub().notify();
    Ok(0)
}

pub(crate) fn mount_setattr_loc(v: &Vfs, loc: Loc, recursive: bool, uattr: u64, size: usize) -> Result<(), i32> {
    if size < 32 || size > 4096 { return Err(EINVAL); }
    let attr: [u64; 4] = match read_val(uattr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    if size > 32 {
        let mut tail = vfs::vops::vec_zeroed(size - 32);
        match copy_from_user(&mut tail, uattr + 32) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        let mut ti: usize = 0;
        while ti < tail.len()
            decreases tail.len() - ti,
        {
            if tail[ti] != 0 { return Err(E2BIG); }
            ti += 1;
        }
    }
    const MOUNT_ATTR_IDMAP: u64 = 0x0010_0000;
    if (attr[0] & !(0x0020_00ff | MOUNT_ATTR_IDMAP)) != 0 || (attr[1] & !0x0020_00ff) != 0 || (attr[0] & 0x70) > 0x20 {
        return Err(EINVAL);
    }
    if attr[2] != 0 && attr[2] != 0x20000 && attr[2] != 0x40000 && attr[2] != 0x80000 && attr[2] != 0x100000 {
        return Err(EINVAL);
    }
    if attr[0] & MOUNT_ATTR_IDMAP != 0 {
        if attr[3] > i32::MAX as u64 { return Err(EBADF); }
        let userns_fd = attr[3] as i32;
        if userns_fd < 0 { return Err(EBADF); }
        let uf = file(userns_fd)?;
        let ns_id = match &uf.kind {
            Kind::Inode { fs, loc: uloc, .. } if vfs::vops::str_eq(fs.name(), "proc") => {
                match crate::procfs::ns_inode_info(uloc.ino) {
                    Some((k, id)) if vfs::vops::str_eq(k, "user") => id,
                    _ => return Err(EINVAL),
                }
            }
            _ => return Err(EINVAL),
        };
        let uns = match &uf.pinned_ns {
            Some(crate::nsproxy::PinnedNs::User(u)) => u.clone(),
            _ => match crate::nsproxy::find_user_ns(ns_id) {
                Some(u) => u,
                None => return Err(EINVAL),
            },
        };
        let uids = {
            let ug = uns.uid_map.lock_irqsave();
            let list = match ug.as_ref() {
                Some(l) => l,
                None => return Err(EINVAL),
            };
            let mut out = Vec::new();
            let mut ui: usize = 0;
            while ui < list.len()
                decreases list.len() - ui,
            {
                let e = &list[ui];
                out.push(vfs::IdMapRange { user_base: e.lower, fs_base: e.first, count: e.count });
                ui += 1;
            }
            out
        };
        let gids = {
            let gg = uns.gid_map.lock_irqsave();
            let list = match gg.as_ref() {
                Some(l) => l,
                None => return Err(EINVAL),
            };
            let mut out = Vec::new();
            let mut gi: usize = 0;
            while gi < list.len()
                decreases list.len() - gi,
            {
                let e = &list[gi];
                out.push(vfs::IdMapRange { user_base: e.lower, fs_base: e.first, count: e.count });
                gi += 1;
            }
            out
        };
        v.ctl(vfs::VfsCtl::SetMountIdmap { mnt_root: loc, map: vfs::IdMap { uids, gids } })?;
    }
    v.modify_mount_flags(loc, attr[0] & !MOUNT_ATTR_IDMAP, attr[1], recursive)?;
    if attr[2] != 0 {
        v.set_propagation(loc, attr[2] as u32, recursive)?;
    }
    v.bump_gen();
    crate::anon::global_poll_hub().notify();
    Ok(())
}

pub(crate) fn copy_mnt_id_req(req: u64, by_fd: bool) -> Result<(u32, u64, u64, u64), i32> {
    const MNT_ID_REQ_SIZE_VER0: u32 = 24;
    if req == 0 { return Err(EFAULT); }
    let size: u32 = match read_val(req) {
        Ok(v) => v,
        Err(e) => return Err(efault(e)),
    };
    if size > 4096 { return Err(E2BIG); }
    if size < MNT_ID_REQ_SIZE_VER0 { return Err(EINVAL); }
    let mut raw = [0u8; 32];
    let take = if (size as usize) < 32 { size as usize } else { 32usize };
    match copy_from_user(&mut raw[..take], req) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    if size > 32 {
        let mut tail = vfs::vops::vec_zeroed((size - 32) as usize);
        match copy_from_user(&mut tail, req + 32) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        let mut ti: usize = 0;
        while ti < tail.len()
            decreases tail.len() - ti,
        {
            if tail[ti] != 0 { return Err(E2BIG); }
            ti += 1;
        }
    }
    let mnt_ns_fd = fs_read_u32_le(&raw, 4);
    let mnt_id = fs_read_u64_le(&raw, 8);
    let param = fs_read_u64_le(&raw, 16);
    let mnt_ns_id = fs_read_u64_le(&raw, 24);
    if by_fd {
        if mnt_id != 0 || mnt_ns_id != 0 { return Err(EINVAL); }
    } else {
        if mnt_ns_fd != 0 && mnt_ns_id != 0 { return Err(EINVAL); }
        if mnt_id <= vfs::MNT_UNIQUE_ID_OFFSET { return Err(EINVAL); }
    }
    Ok((mnt_ns_fd, mnt_id, param, mnt_ns_id))
}

pub(crate) fn mnt_ns_by_id(id: u32) -> Result<(Arc<Vfs>, Arc<crate::nsproxy::UserNs>), i32> {
    if id == 0 {
        return Ok((crate::storage::init_ns(), crate::nsproxy::NsProxy::init().user));
    }
    let procs = process::all_processes();
    let mut i: usize = 0;
    while i < procs.len()
        decreases procs.len() - i,
    {
        let m = procs[i].ns.lock_irqsave().mnt.clone();
        if let Some(m) = m {
            if m.id == id {
                return Ok((m.vfs.clone(), m.owner.clone()));
            }
        }
        i += 1;
    }
    Err(ENOENT)
}

pub(crate) fn grab_mnt_ns(mnt_ns_fd: u32, mnt_ns_id: u64) -> Result<(Arc<Vfs>, u64, Arc<crate::nsproxy::UserNs>, bool), i32> {
    let cur = crate::nsproxy::current();
    let cur_id = match cur.mnt.as_ref() {
        Some(m) => m.id,
        None => 0,
    };
    if mnt_ns_fd != 0 {
        let f = file(mnt_ns_fd as i32)?;
        let (_, loc) = match f.loc() {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        let id = match crate::procfs::ns_inode_info(loc.ino) {
            Some((k, id)) if vfs::vops::str_eq(k, "mnt") => id,
            _ => return Err(EINVAL),
        };
        let (tv, owner) = mnt_ns_by_id(id)?;
        return Ok((tv, id as u64 + 1, owner, id == cur_id));
    }
    if mnt_ns_id != 0 {
        let sub = match mnt_ns_id.checked_sub(1) {
            Some(v) => v,
            None => return Err(ENOENT),
        };
        if sub > u32::MAX as u64 { return Err(ENOENT); }
        let id = sub as u32;
        let (tv, owner) = mnt_ns_by_id(id)?;
        return Ok((tv, mnt_ns_id, owner, id == cur_id));
    }
    let owner = match cur.mnt.as_ref() {
        Some(m) => m.owner.clone(),
        None => crate::nsproxy::NsProxy::init().user,
    };
    Ok((ns(), cur_id as u64 + 1, owner, true))
}

fn statmount_push_str(str_buf: &mut Vec<u8>, s: &str) -> u32 {
    let off = str_buf.len() as u32;
    vfs::vops::vec_extend_from_slice(str_buf, s.as_bytes());
    str_buf.push(0);
    off
}

pub(crate) fn sys_statmount(req: u64, buf: u64, bufsize: usize, flags: u32) -> R {
    const STATMOUNT_SB_BASIC: u64 = 0x0001;
    const STATMOUNT_MNT_BASIC: u64 = 0x0002;
    const STATMOUNT_PROPAGATE_FROM: u64 = 0x0004;
    const STATMOUNT_MNT_ROOT: u64 = 0x0008;
    const STATMOUNT_MNT_POINT: u64 = 0x0010;
    const STATMOUNT_FS_TYPE: u64 = 0x0020;
    const STATMOUNT_MNT_NS_ID: u64 = 0x0040;
    const STATMOUNT_SB_SOURCE: u64 = 0x0200;
    const STATMOUNT_SUPPORTED_MASK: u64 = 0x1000;
    const STATMOUNT_SUPPORTED: u64 = STATMOUNT_SB_BASIC
        | STATMOUNT_MNT_BASIC
        | STATMOUNT_PROPAGATE_FROM
        | STATMOUNT_MNT_ROOT
        | STATMOUNT_MNT_POINT
        | STATMOUNT_FS_TYPE
        | STATMOUNT_MNT_NS_ID
        | STATMOUNT_SB_SOURCE
        | STATMOUNT_SUPPORTED_MASK;
    const STATMOUNT_BY_FD: u32 = 1;
    const FIXED_SIZE: usize = 512;

    if flags & !STATMOUNT_BY_FD != 0 { return Err(EINVAL); }
    let by_fd = flags & STATMOUNT_BY_FD != 0;
    let (mnt_ns_fd, mnt_id, req_mask, mnt_ns_id) = copy_mnt_id_req(req, by_fd)?;
    if buf == 0 || (bufsize > 0 && !crate::uaccess::access_ok(buf, bufsize)) {
        return Err(EFAULT);
    }
    if bufsize < FIXED_SIZE { return Err(EOVERFLOW); }

    let (target_vfs, target_ns_id, owner, is_cur, mnt_idx) = if by_fd {
        let f = file(mnt_ns_fd as i32)?;
        let (fv, loc) = match f.loc() {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        let cur = crate::nsproxy::current();
        let cur_id = match cur.mnt.as_ref() {
            Some(m) => m.id,
            None => 0,
        };
        let owner = match cur.mnt.as_ref() {
            Some(m) => m.owner.clone(),
            None => crate::nsproxy::NsProxy::init().user,
        };
        (fv, cur_id as u64 + 1, owner, true, loc.mnt)
    } else {
        let (tv, nid, own, is_cur) = grab_mnt_ns(mnt_ns_fd, mnt_ns_id)?;
        let idx = match tv.find_mount_by_unique_id(mnt_id) {
            Some(v) => v,
            None => return Err(ENOENT),
        };
        (tv, nid, own, is_cur, idx)
    };

    let cur_proc = match current_process() {
        Some(p) => p,
        None => return Err(ESRCH),
    };
    let caller_root = cur_proc.fs.lock_irqsave().root;
    if !crate::nsproxy::ns_capable(&owner, crate::perm::CAP_SYS_ADMIN)
        && (!is_cur || !target_vfs.is_mount_reachable(mnt_idx, caller_root))
    {
        return Err(EPERM);
    }

    let ms = match target_vfs.stat_mount(mnt_idx) {
        Some(m) => m,
        None => return Err(ENOENT),
    };
    let mut hdr = [0u8; 512];
    let mut str_buf: Vec<u8> = Vec::new();
    let mut out_mask = 0u64;

    if req_mask & STATMOUNT_SB_BASIC != 0 {
        out_mask |= STATMOUNT_SB_BASIC;
        let dev32 = ms.dev as u32;
        fs_put_u32_le(&mut hdr, 16, vfs::dev_major(dev32));
        fs_put_u32_le(&mut hdr, 20, vfs::dev_minor(dev32));
        fs_put_u64_le(&mut hdr, 24, ms.sb_magic);
        let sb_flags = (if ms.flags & vfs::MNT_RDONLY != 0 { 1u32 } else { 0 })
            | (if ms.flags & vfs::MNT_SYNCHRONOUS != 0 { 16u32 } else { 0 });
        fs_put_u32_le(&mut hdr, 32, sb_flags);
    }
    if req_mask & STATMOUNT_MNT_BASIC != 0 {
        out_mask |= STATMOUNT_MNT_BASIC;
        fs_put_u64_le(&mut hdr, 40, ms.unique_id);
        fs_put_u64_le(&mut hdr, 48, ms.parent_unique_id);
        fs_put_u32_le(&mut hdr, 56, ms.id_old);
        fs_put_u32_le(&mut hdr, 60, ms.parent_id_old);
        let mut attr = 0u64;
        if ms.flags & vfs::MNT_RDONLY != 0 { attr |= 0x01; }
        if ms.flags & vfs::MNT_NOSUID != 0 { attr |= 0x02; }
        if ms.flags & vfs::MNT_NODEV != 0 { attr |= 0x04; }
        if ms.flags & vfs::MNT_NOEXEC != 0 { attr |= 0x08; }
        if ms.flags & vfs::MNT_NOATIME != 0 { attr |= 0x10; }
        else if ms.flags & vfs::MNT_RELATIME == 0 { attr |= 0x20; }
        if ms.flags & vfs::MNT_NODIRATIME != 0 { attr |= 0x80; }
        if ms.flags & vfs::MNT_NOSYMFOLLOW != 0 { attr |= 0x0020_0000; }
        fs_put_u64_le(&mut hdr, 64, attr);
        let mut prop = 0u64;
        if ms.shared_group != 0 { prop |= 1 << 20; }
        if ms.master_group != 0 { prop |= 1 << 19; }
        if ms.unbindable { prop |= 1 << 17; }
        if prop == 0 { prop = 1 << 18; }
        fs_put_u64_le(&mut hdr, 72, prop);
        fs_put_u64_le(&mut hdr, 80, ms.shared_group as u64);
        fs_put_u64_le(&mut hdr, 88, ms.master_group as u64);
    }
    if req_mask & STATMOUNT_PROPAGATE_FROM != 0 && ms.propagate_from != 0 {
        out_mask |= STATMOUNT_PROPAGATE_FROM;
        fs_put_u64_le(&mut hdr, 96, ms.propagate_from as u64);
    }
    if req_mask & STATMOUNT_MNT_ROOT != 0 {
        out_mask |= STATMOUNT_MNT_ROOT;
        let off = statmount_push_str(&mut str_buf, &ms.root_path);
        fs_put_u32_le(&mut hdr, 104, off);
    }
    if req_mask & STATMOUNT_MNT_POINT != 0 {
        out_mask |= STATMOUNT_MNT_POINT;
        let off = statmount_push_str(&mut str_buf, &ms.mountpoint);
        fs_put_u32_le(&mut hdr, 108, off);
    }
    if req_mask & STATMOUNT_FS_TYPE != 0 {
        out_mask |= STATMOUNT_FS_TYPE;
        let off = statmount_push_str(&mut str_buf, ms.fstype);
        fs_put_u32_le(&mut hdr, 36, off);
    }
    if req_mask & STATMOUNT_MNT_NS_ID != 0 {
        out_mask |= STATMOUNT_MNT_NS_ID;
        fs_put_u64_le(&mut hdr, 112, target_ns_id);
    }
    if req_mask & STATMOUNT_SB_SOURCE != 0 {
        out_mask |= STATMOUNT_SB_SOURCE;
        let off = statmount_push_str(&mut str_buf, &ms.source);
        fs_put_u32_le(&mut hdr, 124, off);
    }
    if req_mask & STATMOUNT_SUPPORTED_MASK != 0 {
        out_mask |= STATMOUNT_SUPPORTED_MASK;
        fs_put_u64_le(&mut hdr, 144, STATMOUNT_SUPPORTED);
    }

    let total = FIXED_SIZE.saturating_add(str_buf.len());
    if total > bufsize { return Err(EOVERFLOW); }
    #[verifier::truncate]
    let total_u32 = total as u32;
    fs_put_u32_le(&mut hdr, 0, total_u32);
    fs_put_u64_le(&mut hdr, 8, out_mask);
    match copy_to_user(buf, &hdr) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    if !str_buf.is_empty() {
        match copy_to_user(buf.saturating_add(FIXED_SIZE as u64), &str_buf) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

pub(crate) fn sys_listmount(req: u64, mnt_ids: u64, nr_mnt_ids: usize, flags: u32) -> R {
    const LISTMOUNT_REVERSE: u32 = 1;
    const LSMT_ROOT: u64 = u64::MAX;
    if flags & !LISTMOUNT_REVERSE != 0 { return Err(EINVAL); }
    if nr_mnt_ids > 1_000_000 { return Err(EOVERFLOW); }
    if nr_mnt_ids > 0 && (mnt_ids == 0 || !crate::uaccess::access_ok(mnt_ids, nr_mnt_ids * 8)) {
        return Err(EFAULT);
    }
    let (mnt_ns_fd, mnt_id, last_mnt_id, mnt_ns_id) = copy_mnt_id_req(req, false)?;
    if last_mnt_id != 0 && last_mnt_id <= vfs::MNT_UNIQUE_ID_OFFSET { return Err(EINVAL); }
    let (tv, _, owner, is_cur) = grab_mnt_ns(mnt_ns_fd, mnt_ns_id)?;
    let cur_proc = match current_process() {
        Some(p) => p,
        None => return Err(ESRCH),
    };
    let caller_root = cur_proc.fs.lock_irqsave().root;
    let parent_idx = if mnt_id == LSMT_ROOT {
        if is_cur { caller_root.mnt } else { 0 }
    } else {
        match tv.find_mount_by_unique_id(mnt_id) {
            Some(v) => v,
            None => return Err(ENOENT),
        }
    };
    if !crate::nsproxy::ns_capable(&owner, crate::perm::CAP_SYS_ADMIN)
        && (!is_cur || !tv.is_mount_reachable(parent_idx, caller_root))
    {
        return Err(EPERM);
    }
    let mut ids = tv.list_child_mounts(parent_idx, last_mnt_id, flags & LISTMOUNT_REVERSE != 0);
    while ids.len() > nr_mnt_ids
        decreases ids.len(),
    {
        let _ = ids.pop();
    }
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            0 <= i <= ids@.len(),
        decreases ids.len() - i,
    {
        match write_val(mnt_ids.saturating_add((i as u64).saturating_mul(8)), &ids[i]) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        i += 1;
    }
    Ok(ids.len() as i64)
}

pub(crate) fn sys_mount_setattr(dfd: i32, path: u64, flags: u32, uattr: u64, size: usize) -> R {
    if !may_mount_ns() { return Err(EPERM); }
    crate::landlock::landlock_may_mount()?;
    if flags & !(AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW | 0x800 | 0x8000) != 0 { return Err(EINVAL); }
    let (loc, _) = lookup_at(dfd, path, flags & (AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW))?;
    mount_setattr_loc(&ns(), loc, flags & 0x8000 != 0, uattr, size)?;
    Ok(0)
}

pub(crate) fn sys_pivot_root(new_root: u64, put_old: u64) -> R {
    if !may_mount_ns() { return Err(EPERM); }
    let np = path_arg(new_root)?;
    let op = path_arg(put_old)?;
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let v = ns();
    let (cwd, cur_root) = { let f = p.fs.lock_irqsave(); (f.cwd, f.root) };
    let new_l = v.resolve(cwd, &np, true)?;
    let old_l = v.resolve(cwd, &op, true)?;
    if !vfs::is_dir(v.stat(new_l)?.mode) || !vfs::is_dir(v.stat(old_l)?.mode) {
        return Err(ENOTDIR);
    }
    v.pivot_root(cur_root, new_l, old_l)?;
    process::set_proc_pivot_root(&p, &v, new_l, cur_root);
    p.has_chroot.store(true);
    CHROOT_ACTIVE.store(true);
    v.bump_gen();
    crate::anon::global_poll_hub().notify();
    Ok(0)
}

pub(crate) fn sys_openat2(dfd: i32, path: u64, how_ptr: u64, size: usize) -> R {
    validate_openat2_size(size)?;
    let how: [u64; 3] = match read_val(how_ptr) {
        Ok(v) => v,
        Err(e) => return Err(efault(e)),
    };
    if size > 24 {
        let mut tail = vfs::vops::vec_zeroed(size - 24);
        match copy_from_user(&mut tail, how_ptr + 24) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        let mut ti: usize = 0;
        while ti < tail.len()
            decreases tail.len() - ti,
        {
            if tail[ti] != 0 { return Err(E2BIG); }
            ti += 1;
        }
    }
    let (flags, mode, resolve) = (how[0], how[1], how[2]);
    validate_openat2_how(flags, mode, resolve)?;
    sys_openat_ex(dfd, path, flags as u32, mode as u32, resolve)
}

pub(crate) fn proc_vfs(p: &crate::process::Process) -> Arc<Vfs> {
    if p.ns_is_init_mnt.load_relaxed() {
        return crate::storage::init_ns();
    }
    if let Some(m) = p.ns.lock_irqsave().mnt.clone() {
        m.vfs.clone()
    } else {
        crate::storage::init_ns()
    }
}

pub(crate) fn mount_busy_by_procs(v: &Arc<Vfs>, mnt: usize, target_fs: &vfs::FsHandle) -> bool {
    let single_mnt = target_fs.mount_refs() <= 1;
    let procs = crate::process::all_processes();
    let v_id = v.id();
    let mut pi: usize = 0;
    while pi < procs.len()
        decreases procs.len() - pi,
    {
        let p = &procs[pi];
        pi += 1;
        if p.zombie.load() {
            continue;
        }
        if proc_vfs(p).id() == v_id {
            let fs_ctx = p.fs.lock_irqsave();
            if fs_ctx.cwd.mnt == mnt || fs_ctx.root.mnt == mnt {
                return true;
            }
        }
        let files_arc = p.files.lock_irqsave().clone();
        let snap = files_arc.snapshot_files();
        let found_fd = {
            let fds_len = snap.len();
            let mut found_match = false;
            let mut fi: usize = 0;
            while fi < fds_len
                invariant
                    0 <= fi <= fds_len,
                    fds_len == snap@.len(),
                decreases fds_len - fi,
            {
                match &snap[fi].kind {
                    Kind::Inode { ns, loc, .. } | Kind::Chr { ns, loc, .. } => {
                        if ns.id() == v_id && loc.mnt == mnt {
                            found_match = true;
                            break;
                        }
                    }
                    _ => {}
                }
                fi += 1;
            }
            found_match
        };
        vfs::vops::drop_val(files);
        if found_fd {
            return true;
        }
        if single_mnt {
            let mm = p.mm.lock_irqsave().clone();
            let mm_g = mm.lock();
            let vkeys = vfs::vops::btree_keys(&mm_g.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                invariant 0 <= vki <= vkeys@.len(),
                decreases vkeys@.len() - vki,
            {
                if let Some(vma) = mm_g.vmas.get(&vkeys[vki]) {
                    if let Some((fr, _)) = &vma.file {
                        if fr.fs.ptr_eq(target_fs) {
                            return true;
                        }
                    }
                }
                vki += 1;
            }
        }
    }
    false
}

pub(crate) fn sys_umount(target: u64, flags: u32) -> (res: R)
    ensures
        (crate::uaccess::spec_untagged_user_va(target) == 0u64 || crate::uaccess::spec_untagged_user_va(target) >= crate::uaccess::USER_TOP) ==> res.is_err(),
{
    require_cap(may_mount_ns())?;
    if flags & !0xf != 0 { return Err(EINVAL); }
    let t = path_arg(target)?;
    let v = ns();
    let l = v.resolve_mountpoint(base(AT_FDCWD)?, &t, flags & 8 == 0)?;
    let target_fs = v.fs(l);
    let target_fp = target_fs.sb_id();
    if flags & 2 == 0 {
        if mount_busy_by_procs(&v, l.mnt, &target_fs) {
            return Err(EBUSY);
        }
    }
    if flags & 2 != 0 { v.umount_detach(l)?; } else { v.umount(l)?; }
    if target_fs.mount_refs() == 0 && !target_fs.has_open_refs() {
        crate::usermm::page_cache_flush_evict_fs(target_fp, None, true);
    }
    vfs::vops::drop_val(target_fs);
    crate::fanotify::on_umount(l.mnt);
    v.bump_gen();
    crate::anon::global_poll_hub().notify();
    Ok(0)
}

// ---- File handles, memfd, xattrs -----------------------------------------------------

exec static HANDLE_CLASS: LockClass = LockClass::new("file_handles");
exec static HANDLES: SpinLock<BTreeMap<(usize, u64), String>> = SpinLock::new(&HANDLE_CLASS, BTreeMap::new());

pub(crate) fn sys_name_to_handle_at(dirfd: i32, path: u64, handle_ptr: u64, mnt_id_ptr: u64, flags: u32) -> R {
    const AT_SYMLINK_FOLLOW: u32 = 0x400;
    const AT_HANDLE_FID: u32 = 0x200;
    const AT_HANDLE_CONNECTABLE: u32 = 0x002;
    if flags & !(AT_SYMLINK_FOLLOW | AT_EMPTY_PATH | AT_HANDLE_FID | AT_HANDLE_CONNECTABLE) != 0 { return Err(EINVAL); }
    // AT_HANDLE_CONNECTABLE conflicts with AT_HANDLE_FID, and with AT_EMPTY_PATH
    // (the fd may be a disconnected non-directory whose parent is unknown).
    if (flags & AT_HANDLE_CONNECTABLE != 0) && (flags & (AT_HANDLE_FID | AT_EMPTY_PATH) != 0) { return Err(EINVAL); }
    // pidfs: a pidfd with an empty path encodes as FILEID_KERNFS with the pidfs
    // inode number (pidfs_encode_fh()); pidfs has no lookup.
    if flags & AT_EMPTY_PATH != 0 {
        if let Some(pino) = crate::anon::pidfd_handle_ino(dirfd) {
            let mut b0 = [0u8; 1];
            match copy_from_user(&mut b0, path) {
                Ok(_) => {}
                Err(e) => return Err(efault(e)),
            }
            if b0[0] == 0u8 {
                return pidfs_encode_handle(pino, handle_ptr, mnt_id_ptr);
            }
        }
    }
    let lk_flags = if flags & AT_SYMLINK_FOLLOW != 0 { 0 } else { AT_SYMLINK_NOFOLLOW } | (flags & AT_EMPTY_PATH);
    let (l, _, par) = lookup_at_with_parent(dirfd, path, lk_flags)?;
    let bytes: u32 = match read_val(handle_ptr) {
        Ok(v) => v,
        Err(e) => return Err(efault(e)),
    };
    if bytes > 128 { return Err(EINVAL); }
    if bytes < 8 {
        match write_val(handle_ptr, &8u32) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        #[verifier::truncate]
        let mnt_out = (l.mnt.min((i32::MAX - 1) as usize) as i32) + 1;
        match write_val(mnt_id_ptr, &mnt_out) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        return Err(EOVERFLOW);
    }
    let cur_v = ns();
    let vp = match cur_v.path_of(l) {
        Ok(p) => Some(p),
        Err(_) => match par {
            Some((dl, name)) => match cur_v.path_of(dl) {
                Ok(dp) => Some(join_slash_path(&dp, &name)),
                Err(_) => None,
            },
            None => {
                if flags & AT_EMPTY_PATH != 0 && dirfd != AT_FDCWD {
                    match file(dirfd) {
                        Ok(f) => f.path.clone(),
                        Err(_) => None,
                    }
                } else {
                    None
                }
            }
        },
    };
    if let Some(vp) = vp {
        HANDLES.lock_irqsave().insert((l.mnt, l.ino), vp);
    }
    match write_val(handle_ptr, &8u32) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    match write_val(handle_ptr.saturating_add(4), &1i32) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    let ino_bytes = vfs::vops::u64_to_le(l.ino);
    match copy_to_user(handle_ptr.saturating_add(8), &ino_bytes) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    #[verifier::truncate]
    let mnt_out = (l.mnt.min((i32::MAX - 1) as usize) as i32) + 1;
    match write_val(mnt_id_ptr, &mnt_out) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

/// The handle name_to_handle_at() writes for a pidfd: handle_bytes 8,
/// handle_type FILEID_KERNFS (0xfe), then the u64 pidfs inode number.
fn pidfs_encode_handle(pino: u64, handle_ptr: u64, mnt_id_ptr: u64) -> (r: R)
    ensures
        r.is_ok() ==> r.unwrap() == 0i64,
{
    let bytes: u32 = match read_val(handle_ptr) {
        Ok(v) => v,
        Err(e) => return Err(efault(e)),
    };
    if bytes > 128 { return Err(EINVAL); }
    // stat_of_file() puts pidfds on mount 0x100004; mount ids are index + 1.
    let mnt_out: i32 = 0x100005;
    if bytes < 8 {
        match write_val(handle_ptr, &8u32) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        match write_val(mnt_id_ptr, &mnt_out) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        return Err(EOVERFLOW);
    }
    let fh_type: i32 = 0xfe;
    match write_val(handle_ptr, &8u32) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    match write_val(handle_ptr.saturating_add(4), &fh_type) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    let ino_bytes = vfs::vops::u64_to_le(pino);
    match copy_to_user(handle_ptr.saturating_add(8), &ino_bytes) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    match write_val(mnt_id_ptr, &mnt_out) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

pub(crate) fn sys_open_by_handle_at(mount_fd: i32, handle_ptr: u64, flags: i32) -> R {
    const CAP_DAC_READ_SEARCH: u32 = 2;
    const ESTALE: i32 = 116;
    // pidfs (FD_PIDFS_ROOT, or a pidfd as the mount fd): its export ops decide
    // permission (pidfs_export_permission()), not CAP_DAC_READ_SEARCH.
    const FD_PIDFS_ROOT: i32 = -10002;
    if mount_fd == FD_PIDFS_ROOT || crate::anon::pidfd_handle_ino(mount_fd).is_some() {
        // open_by_handle_at() forces O_LARGEFILE on 64-bit.
        let oflags = (flags as u32) | 0o400000u32;
        if oflags & !0o2404203u32 != 0 { return Err(EINVAL); }
        let hbytes: u32 = match read_val(handle_ptr) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        let htype: i32 = match read_val(handle_ptr.saturating_add(4)) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        if hbytes == 0 || hbytes > 128 { return Err(EINVAL); }
        // FILEID_USER_FLAGS: only FILEID_IS_CONNECTABLE | FILEID_IS_DIR.
        if htype < 0 || ((htype as u32) & 0xfffc_0000u32) != 0 { return Err(EINVAL); }
        if hbytes != 8 || ((htype as u32) & 0xffffu32) != 0xfeu32 { return Err(ESTALE); }
        let pino: u64 = match read_val(handle_ptr.saturating_add(8)) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        return crate::anon::open_pidfd_by_handle(pino, oflags);
    }
    if !crate::perm::has(CAP_DAC_READ_SEARCH) { return Err(EPERM); }
    let flags = flags as u32;
    if flags & 0o2000_0000 != 0 { return Err(EOPNOTSUPP); }
    let (v, ml) = if mount_fd == AT_FDCWD {
        (ns(), base(AT_FDCWD)?)
    } else {
        let mf = file(mount_fd)?;
        match mf.loc() {
            Some(x) => x,
            None => return Err(EBADF),
        }
    };
    let bytes: u32 = match read_val(handle_ptr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let hty: i32 = match read_val(handle_ptr + 4) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    if bytes == 0 || bytes > 128 || hty != 1 || bytes != 8 { return Err(EINVAL); }
    let ino: u64 = match read_val(handle_ptr + 8) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let path = match HANDLES.lock_irqsave().get(&(ml.mnt, ino)) {
        Some(p) => p.clone(),
        None => return Err(ESTALE),
    };
    let l = match v.resolve(v.root(), &path, false) {
        Ok(x) => x,
        Err(_) => return Err(ESTALE),
    };
    if l.mnt != ml.mnt || l.ino != ino { return Err(ESTALE); }
    let a = v.stat(l)?;
    if vfs::is_lnk(a.mode) && flags & O_PATH == 0 { return Err(ELOOP); }
    if flags & O_DIRECTORY != 0 && !vfs::is_dir(a.mode) { return Err(ENOTDIR); }
    if vfs::is_dir(a.mode) && (flags & O_ACCMODE != O_RDONLY || flags & O_TRUNC != 0) { return Err(EISDIR); }
    let fmt = a.mode & vfs::S_IFMT;
    if flags & O_PATH == 0 {
        if let Some((tpid, tfd)) = crate::procfs::proc_fd_target(v.fs(l).name(), l.ino) {
            return install(open_proc_fd_file(tpid, tfd, flags)?, flags & O_CLOEXEC != 0);
        }
    }
    let kind = if (fmt == vfs::S_IFCHR || fmt == vfs::S_IFBLK) && flags & O_PATH == 0 {
        if v.mount_flags(l) & vfs::MNT_NODEV != 0 { return Err(EACCES); }
        crate::cgroup::check_device_allowed(fmt == vfs::S_IFBLK, vfs::dev_major(a.rdev), vfs::dev_minor(a.rdev), flags)?;
        let base_dev = if fmt == vfs::S_IFCHR && vfs::dev_major(a.rdev) == 136 {
            match crate::tty::devpts_slave_node(vfs::dev_minor(a.rdev)) {
                Some(d) => d,
                None => return Err(ENXIO),
            }
        } else {
            let dev_key = if fmt == vfs::S_IFBLK { a.rdev | 0x8000_0000 } else { a.rdev };
            match v.chrdev(dev_key) {
                Some(d) => d,
                None => return Err(ENXIO),
            }
        };
        let dev = base_dev.open_dev(flags)?;
        Kind::Chr { dev, ns: v.clone(), loc: l }
    } else if fmt == vfs::S_IFIFO && flags & O_PATH == 0 {
        return install(open_fifo_file(v.fs_id(l), l.ino, flags)?, flags & O_CLOEXEC != 0);
    } else if fmt == vfs::S_IFSOCK && flags & O_PATH == 0 {
        return Err(ENXIO);
    } else {
        if flags & O_PATH == 0 && crate::procfs::is_proc_kmsg(v.fs(l).name(), l.ino) {
            Kind::Chr { dev: crate::procfs::open_proc_kmsg_dev(), ns: v.clone(), loc: l }
        } else if flags & O_PATH == 0 && vfs::vops::str_eq(v.fs(l).name(), "selinuxfs") {
            if let Some(tx) = crate::selinux::open_tx_ino(l.ino) {
                Kind::Anon(crate::anon::AnonHandle::SelinuxTx(tx))
            } else {
                Kind::Inode { ns: v.clone(), loc: l, fs: v.fs(l) }
            }
        } else {
            Kind::Inode { ns: v.clone(), loc: l, fs: v.fs(l) }
        }
    };
    let f = File::new_with_path(kind, flags & !(O_CREAT | O_EXCL | O_TRUNC | O_CLOEXEC), Some(path));
    install(f, flags & O_CLOEXEC != 0)
}

pub(crate) const F_SEAL_SEAL: u32 = 1;
pub(crate) const F_SEAL_SHRINK: u32 = 2;
pub(crate) const F_SEAL_GROW: u32 = 4;
pub(crate) const F_SEAL_WRITE: u32 = 8;
pub(crate) const F_SEAL_FUTURE_WRITE: u32 = 16;
pub(crate) const F_SEAL_EXEC: u32 = 32;

exec static MEMFD_CLASS: LockClass = LockClass::new("memfd");
exec static MEMFD_SEALS: SpinLock<BTreeMap<u64, u32>> = SpinLock::new(&MEMFD_CLASS, BTreeMap::new());
exec static MEMFD_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);

pub(crate) fn memfd_seals(fs: &vfs::FsHandle, ino: u64) -> u32 {
    if !vfs::vops::str_eq(fs.name(), "memfd") { return 0; }
    match MEMFD_SEALS.lock_irqsave().get(&ino) {
        Some(v) => *v,
        None => 0,
    }
}

pub(crate) fn memfd_has_shared_writable_map(ino: u64) -> bool {
    let procs = process::all_processes();
    let mut pi: usize = 0;
    while pi < procs.len()
        decreases procs.len() - pi,
    {
        let mm = procs[pi].mm.lock_irqsave().clone();
        pi += 1;
        let g = mm.lock();
        let vkeys = vfs::vops::btree_keys(&g.vmas);
        let mut vki: usize = 0;
        while vki < vkeys.len()
            invariant 0 <= vki <= vkeys@.len(),
            decreases vkeys@.len() - vki,
        {
            if let Some(v) = g.vmas.get(&vkeys[vki]) {
                // i_mmap_writable counts VM_SHARED mappings with VM_MAYWRITE,
                // whatever their current protection.
                if v.shared && (v.may_write || v.prot & PROT_WRITE != 0) {
                    if let Some((ref f, _)) = v.file {
                        if vfs::vops::str_eq(f.fs.name(), "memfd") && f.ino == ino {
                            return true;
                        }
                    }
                }
            }
            vki += 1;
        }
    }
    false
}

pub(crate) fn sys_memfd_create(name_ptr: u64, flags: u32) -> R {
    const MFD_CLOEXEC: u32 = 1;
    const MFD_ALLOW_SEALING: u32 = 2;
    const MFD_HUGETLB: u32 = 4;
    const MFD_NOEXEC_SEAL: u32 = 8;
    const MFD_EXEC: u32 = 0x10;
    if flags & !(MFD_CLOEXEC | MFD_ALLOW_SEALING | MFD_HUGETLB | MFD_NOEXEC_SEAL | MFD_EXEC | 0xfc00_0000) != 0 {
        return Err(EINVAL);
    }
    if (flags & 0xfc00_0000 != 0) && (flags & MFD_HUGETLB == 0) {
        return Err(EINVAL);
    }
    if (flags & MFD_NOEXEC_SEAL != 0) && (flags & MFD_EXEC != 0) {
        return Err(EINVAL);
    }
    let uname = match read_cstr(name_ptr, 250) {
        Ok(s) => s,
        Err(e) => return Err(if e == ENAMETOOLONG { EINVAL } else { e }),
    };
    let (vfs_ref, ram_ref, memfd_mnt, prefix) = if flags & MFD_HUGETLB != 0 {
        let shift = (flags >> 26) & 0x3f;
        if shift != 0 && shift != usermm::HUGE_PAGE_SHIFT {
            return Err(ENODEV);
        }
        let (v, r, m) = crate::storage::hugetlb_fs();
        (v, r, m, "hugetlb")
    } else {
        let (v, r, m) = crate::storage::memfd_fs();
        (v, vfs::FsHandle::new(r), m, "memfd")
    };
    let seq = MEMFD_SEQ.fetch_add(1);
    let mut fname = String::from(prefix);
    fname.push('_');
    vfs::vops::push_dec_u64(&mut fname, seq);
    fname.push('_');
    let ubytes = uname.as_str().as_bytes();
    let mut san = Vec::new();
    let mut ui: usize = 0;
    while ui < ubytes.len()
        decreases ubytes.len() - ui,
    {
        san.push(if ubytes[ui] == b'/' { b'_' } else { ubytes[ui] });
        ui += 1;
    }
    if let Ok(s) = vfs::vops::bytes_to_utf8_string(san) {
        fname.push_str(&s);
    }
    let root = ram_ref.root();
    let mode = if flags & MFD_NOEXEC_SEAL != 0 { vfs::S_IFREG | 0o666 } else { vfs::S_IFREG | 0o777 };
    let ino = ram_ref.create(root, &fname, mode, 0)?;
    let mut init_seal = if flags & MFD_ALLOW_SEALING != 0 { 0 } else { F_SEAL_SEAL };
    if flags & MFD_NOEXEC_SEAL != 0 { init_seal |= F_SEAL_EXEC; }
    MEMFD_SEALS.lock_irqsave().insert(ino, init_seal);
    let mut fpath = String::from("/");
    fpath.push_str(prefix);
    fpath.push(':');
    fpath.push_str(&uname);
    let f = File::new_with_path(
        Kind::Inode { ns: vfs_ref, loc: Loc { mnt: memfd_mnt, ino }, fs: ram_ref },
        process::O_RDWR,
        Some(fpath),
    );
    install(f, flags & MFD_CLOEXEC != 0)
}

pub(crate) fn memfd_fcntl(f: &File, add: bool, arg: u32) -> R {
    let (fs, loc) = match &f.kind {
        Kind::Inode { fs, loc, .. } => (fs, loc),
        _ => return Err(EINVAL),
    };
    if vfs::vops::str_eq(fs.name(), "tmpfs") {
        let ta = fs.getattr(loc.ino)?;
        if ta.mode & vfs::S_IFMT != vfs::S_IFREG { return Err(EINVAL); }
        if !add { return Ok(F_SEAL_SEAL as i64); }
        if !f.writable() { return Err(EPERM); }
        if arg & !0x3f != 0 { return Err(EINVAL); }
        return Err(EPERM);
    }
    if !vfs::vops::str_eq(fs.name(), "memfd") { return Err(EINVAL); }
    if !add { return Ok(memfd_seals(fs, loc.ino) as i64); }
    if !f.writable() { return Err(EPERM); }
    if arg & !0x3f != 0 { return Err(EINVAL); }
    {
        let g = MEMFD_SEALS.lock_irqsave();
        let cur = match g.get(&loc.ino) {
            Some(v) => *v,
            None => return Err(EINVAL),
        };
        if cur & F_SEAL_SEAL != 0 { return Err(EPERM); }
        if arg & F_SEAL_WRITE != 0 && cur & F_SEAL_WRITE == 0 {
            vfs::vops::drop_val(g);
            if memfd_has_shared_writable_map(loc.ino) { return Err(EBUSY); }
            let mut g2 = MEMFD_SEALS.lock_irqsave();
            let cur2 = match g2.get_mut(&loc.ino) {
                Some(v) => v,
                None => return Err(EINVAL),
            };
            if *cur2 & F_SEAL_SEAL != 0 { return Err(EPERM); }
            *cur2 |= arg;
            return Ok(0);
        }
    }
    let mut g = MEMFD_SEALS.lock_irqsave();
    let seals = match g.get_mut(&loc.ino) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if *seals & F_SEAL_SEAL != 0 { return Err(EPERM); }
    *seals |= arg;
    Ok(0)
}

pub(crate) const FS_IMMUTABLE_FL: u32 = 0x10;
pub(crate) const FS_APPEND_FL: u32 = 0x20;
pub(crate) const FS_VERITY_FL: u32 = 0x0010_0000;
pub(crate) const FS_IOC_GETFLAGS: u32 = 0x8008_6601;
pub(crate) const FS_IOC_SETFLAGS: u32 = 0x4008_6602;
pub(crate) const FS_IOC_ENABLE_VERITY: u32 = 0x4080_6685;
pub(crate) const FS_IOC_MEASURE_VERITY: u32 = 0xc004_6686;
pub(crate) const FS_IOC_READ_VERITY_METADATA: u32 = 0xc028_6687;
pub(crate) const CAP_LINUX_IMMUTABLE: u32 = 9;

#[derive(Clone)]
struct FsVerityMeta {
    block_size: usize,
    data_size: u64,
    salt: Vec<u8>,
    descriptor: [u8; 256],
    digest: [u8; 32],
    leaf_hashes: Vec<[u8; 32]>,
}

exec static FSVERITY_CLASS: LockClass = LockClass::new("fsverity");
pub(crate) exec static FSVERITY_ACTIVE: sync::hooks::AtomicBoolCell = sync::hooks::AtomicBoolCell::new(false);
exec static FSVERITY_TABLE: SpinLock<BTreeMap<(usize, u64), FsVerityMeta>> = SpinLock::new(&FSVERITY_CLASS, BTreeMap::new());

pub(crate) fn is_fsverity_enabled(sb_id: usize, ino: u64) -> bool {
    if !FSVERITY_ACTIVE.load_relaxed() {
        return false;
    }
    FSVERITY_TABLE.lock_irqsave().contains_key(&(sb_id, ino))
}

pub(crate) fn verify_fsverity_read(fs: &vfs::FsHandle, ino: u64, off: u64, len: usize) -> Result<(), i32> {
    if !FSVERITY_ACTIVE.load_relaxed() || len == 0 {
        return Ok(());
    }
    let meta = {
        let g = FSVERITY_TABLE.lock_irqsave();
        match g.get(&(fs.sb_id(), ino)) {
            Some(m) => m.clone(),
            None => return Ok(()),
        }
    };
    if off >= meta.data_size {
        return Ok(());
    }
    let bsz = meta.block_size;
    if bsz == 0 || bsz > 65536 {
        return Err(EIO);
    }
    let bsz64 = bsz as u64;
    let end_raw = off.saturating_add(len as u64);
    let end_off = if end_raw > meta.data_size { meta.data_size } else { end_raw };
    if end_off <= off {
        return Ok(());
    }
    let start_blk = (off / bsz64) as usize;
    let end_blk = ((end_off - 1) / bsz64) as usize;
    if start_blk > end_blk {
        return Ok(());
    }
    let mut b = start_blk;
    while b <= end_blk
        invariant
            start_blk <= b <= end_blk,
            bsz > 0 && bsz <= 65536,
            bsz64 == bsz as u64,
        decreases end_blk - b,
    {
        if b >= meta.leaf_hashes.len() {
            return Err(EIO);
        }
        let blk_off = (b as u64).saturating_mul(bsz64);
        let rem = meta.data_size.saturating_sub(blk_off);
        let want = if rem < bsz64 { rem as usize } else { bsz };
        let mut buf = vfs::vops::vec_zeroed(bsz);
        let bs = buf.as_mut_slice();
        let mut got = 0usize;
        while got < want
            invariant 0 <= got <= want <= bs@.len(),
            decreases want - got,
        {
            match fs.read(ino, blk_off.saturating_add(got as u64), &mut bs[got..want]) {
                Ok(0) => break,
                Ok(r) => {
                    if r > want - got { got = want; } else { got += r; }
                }
                Err(e) => return Err(e),
            }
        }
        if got < want || want > buf.len() {
            return Err(EIO);
        }
        if !image_fs::verity::fsverity_verify_block(
            &buf.as_slice()[..want],
            &meta.leaf_hashes[b],
            bsz,
            meta.salt.as_slice(),
        ) {
            return Err(EIO);
        }
        if b == end_blk { break; }
        b += 1;
    }
    Ok(())
}

fn fsverity_ioctl_enable(f: &File, ns: &Arc<Vfs>, fs: &vfs::FsHandle, loc: Loc, arg: u64) -> R {
    if f.writable() {
        return Err(EACCES);
    }
    let mut raw = [0u8; 128];
    if copy_from_user(&mut raw, arg).is_err() {
        return Err(EFAULT);
    }
    let version = vfs::vops::u32_from_le([raw[0], raw[1], raw[2], raw[3]]);
    let hash_alg = vfs::vops::u32_from_le([raw[4], raw[5], raw[6], raw[7]]);
    let block_size = vfs::vops::u32_from_le([raw[8], raw[9], raw[10], raw[11]]) as usize;
    let salt_size = vfs::vops::u32_from_le([raw[12], raw[13], raw[14], raw[15]]) as usize;
    let salt_ptr = vfs::vops::u64_from_le([raw[16], raw[17], raw[18], raw[19], raw[20], raw[21], raw[22], raw[23]]);
    if version != 1 || hash_alg != 1 {
        return Err(EINVAL);
    }
    let log_bsz = match image_fs::verity::fsverity_log2_block_size(block_size) {
        Some(l) => l,
        None => return Err(EINVAL),
    };
    if salt_size > 32 {
        return Err(EINVAL);
    }
    let mut salt = vfs::vops::vec_zeroed(salt_size);
    if salt_size > 0 {
        if copy_from_user(salt.as_mut_slice(), salt_ptr).is_err() {
            return Err(EFAULT);
        }
    }
    let st = fs.getattr(loc.ino)?;
    if (st.mode & vfs::S_IFMT) != vfs::S_IFREG {
        return Err(EINVAL);
    }
    let key = (ns.fs_id(loc), loc.ino);
    if is_fsverity_enabled(key.0, key.1) {
        return Err(EEXIST);
    }
    if st.size > 64 * 1024 * 1024 {
        return Err(EFBIG);
    }
    let _ = usermm::page_cache_fsync(fs, loc.ino);
    let fsz = st.size as usize;
    let mut data = vfs::vops::vec_zeroed(fsz);
    let mut done = 0usize;
    {
        let ds = data.as_mut_slice();
        while done < fsz
            invariant 0 <= done <= fsz == ds@.len(),
            decreases fsz - done,
        {
            match fs.read(loc.ino, done as u64, &mut ds[done..fsz]) {
                Ok(0) => break,
                Ok(n) => {
                    if n > fsz - done { done = fsz; } else { done += n; }
                }
                Err(e) => return Err(e),
            }
        }
    }
    if done > data.len() {
        return Err(EIO);
    }
    let (root_hash, leaf_hashes) = image_fs::verity::fsverity_compute_merkle_sha256(
        &data.as_slice()[..done],
        block_size,
        salt.as_slice(),
    )?;
    let (descriptor, digest) = image_fs::verity::fsverity_build_descriptor_and_digest(
        done as u64,
        log_bsz,
        root_hash,
        salt.as_slice(),
    );
    let mut tbl = FSVERITY_TABLE.lock_irqsave();
    if tbl.contains_key(&key) {
        return Err(EEXIST);
    }
    tbl.insert(key, FsVerityMeta {
        block_size,
        data_size: done as u64,
        salt,
        descriptor,
        digest,
        leaf_hashes,
    });
    FSVERITY_ACTIVE.store(true);
    INODE_FLAGS_ACTIVE.store(true);
    IMMUTABLE_APPEND_ACTIVE.store(true);
    Ok(0)
}

fn fsverity_ioctl_measure(fs: &vfs::FsHandle, loc: Loc, arg: u64) -> R {
    let mut hdr = [0u8; 4];
    if copy_from_user(&mut hdr, arg).is_err() {
        return Err(EFAULT);
    }
    let cap = vfs::vops::u16_from_le([hdr[2], hdr[3]]);
    let key = (fs.sb_id(), loc.ino);
    let digest = {
        let tbl = FSVERITY_TABLE.lock_irqsave();
        match tbl.get(&key) {
            Some(m) => m.digest,
            None => return Err(ENODATA),
        }
    };
    if cap < 32 {
        return Err(EOVERFLOW);
    }
    let out_hdr = [1u8, 0u8, 32u8, 0u8];
    if copy_to_user(arg, &out_hdr).is_err() {
        return Err(EFAULT);
    }
    if copy_to_user(arg.saturating_add(4), &digest).is_err() {
        return Err(EFAULT);
    }
    Ok(0)
}

fn fsverity_ioctl_read_metadata(fs: &vfs::FsHandle, loc: Loc, arg: u64) -> R {
    let mut req = [0u8; 40];
    if copy_from_user(&mut req, arg).is_err() {
        return Err(EFAULT);
    }
    let mtype = vfs::vops::u64_from_le([req[0], req[1], req[2], req[3], req[4], req[5], req[6], req[7]]);
    let off = vfs::vops::u64_from_le([req[8], req[9], req[10], req[11], req[12], req[13], req[14], req[15]]) as usize;
    let len = vfs::vops::u64_from_le([req[16], req[17], req[18], req[19], req[20], req[21], req[22], req[23]]) as usize;
    let buf_ptr = vfs::vops::u64_from_le([req[24], req[25], req[26], req[27], req[28], req[29], req[30], req[31]]);
    let desc = {
        let tbl = FSVERITY_TABLE.lock_irqsave();
        match tbl.get(&(fs.sb_id(), loc.ino)) {
            Some(m) => m.descriptor,
            None => return Err(ENODATA),
        }
    };
    if mtype != 2 {
        return Err(EINVAL);
    }
    if off >= desc.len() {
        return Ok(0);
    }
    let rem = desc.len() - off;
    let take = if len < rem { len } else { rem };
    if take > 0 && copy_to_user(buf_ptr, &desc[off..off + take]).is_err() {
        return Err(EFAULT);
    }
    Ok(take as i64)
}

exec static INODE_FLAGS_CLASS: LockClass = LockClass::new("inode_flags");
exec static INODE_FLAGS: SpinLock<BTreeMap<(usize, u64), u32>> = SpinLock::new(&INODE_FLAGS_CLASS, BTreeMap::new());

pub(crate) fn inode_flags(v: &Vfs, l: Loc) -> u32 {
    if !INODE_FLAGS_ACTIVE.load_relaxed() {
        return 0;
    }
    let vbit = if FSVERITY_ACTIVE.load_relaxed() && is_fsverity_enabled(v.fs_id(l), l.ino) {
        FS_VERITY_FL
    } else {
        0
    };
    if let Some(fs) = v.try_fs(l) {
        if let Ok(vfs::FsOpReply::U32(fl)) = fs.fs_ctl(l.ino, vfs::FsOp::GetIflags) {
            return fl | vbit;
        }
    }
    let g = INODE_FLAGS.lock_irqsave();
    if g.is_empty() { return vbit; }
    match g.get(&(v.fs_id(l), l.ino)) {
        Some(fl) => *fl | vbit,
        None => vbit,
    }
}

pub(crate) fn clear_inode_flags(key: (usize, u64)) {
    if !INODE_FLAGS_ACTIVE.load_relaxed() {
        return;
    }
    let mut g = INODE_FLAGS.lock_irqsave();
    if !g.is_empty() { g.remove(&key); }
}

/// The path a directory or file had when it was removed while still in use
/// (open, or some task's cwd). Linux's d_path shows an unlinked dentry's last
/// path with " (deleted)" in /proc/<pid>/cwd and /proc/<pid>/fd/N; Levia
/// finds a path by walking up from the inode, which a removed inode no longer
/// allows, so the removal records it.
pub struct DeadName {
    pub ns: u64,
    pub fid: usize,
    pub ino: u64,
    pub path: String,
}

pub const DEAD_NAMES_MAX: usize = 256;

pub open spec fn spec_dead_name_is(e: DeadName, ns: u64, fid: usize, ino: u64) -> bool {
    e.ns == ns && e.fid == fid && e.ino == ino
}

pub struct DeadNames {
    pub entries: Vec<DeadName>,
}

impl DeadNames {
    pub open spec fn wf(&self) -> bool {
        self.entries@.len() <= DEAD_NAMES_MAX
    }

    pub const fn new() -> (t: Self)
        ensures
            t.wf(),
            t.entries@.len() == 0,
    {
        DeadNames { entries: Vec::new() }
    }

    /// Record that inode (ns, fid, ino) was removed from `path`. An older
    /// record of the same inode goes; past DEAD_NAMES_MAX the oldest goes.
    pub fn note(&mut self, ns: u64, fid: usize, ino: u64, path: String)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).entries@.len() >= 1,
            spec_dead_name_is(final(self).entries@.last(), ns, fid, ino),
            final(self).entries@.last().path@ == path@,
            forall|i: int| 0 <= i < final(self).entries@.len() - 1
                ==> !spec_dead_name_is(#[trigger] final(self).entries@[i], ns, fid, ino),
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
                self.entries@.len() <= DEAD_NAMES_MAX,
                forall|k: int| 0 <= k < i ==> !spec_dead_name_is(#[trigger] self.entries@[k], ns, fid, ino),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].ns == ns && self.entries[i].fid == fid && self.entries[i].ino == ino {
                let ghost before = self.entries@;
                let _ = self.entries.remove(i);
                proof {
                    assert forall|k: int| 0 <= k < i implies !spec_dead_name_is(#[trigger] self.entries@[k], ns, fid, ino) by {
                        assert(self.entries@[k] == before[k]);
                    };
                }
            } else {
                i += 1;
            }
        }
        if self.entries.len() >= DEAD_NAMES_MAX {
            let ghost before = self.entries@;
            let _ = self.entries.remove(0);
            proof {
                assert forall|k: int| 0 <= k < self.entries@.len() implies !spec_dead_name_is(#[trigger] self.entries@[k], ns, fid, ino) by {
                    assert(self.entries@[k] == before[k + 1]);
                };
            }
        }
        let ghost pre = self.entries@;
        self.entries.push(DeadName { ns, fid, ino, path });
        proof {
            assert forall|k: int| 0 <= k < self.entries@.len() - 1 implies !spec_dead_name_is(#[trigger] self.entries@[k], ns, fid, ino) by {
                assert(self.entries@[k] == pre[k]);
            };
        }
    }

    /// The path recorded for inode (ns, fid, ino), if it was removed while in use.
    pub fn find_path(&self, ns: u64, fid: usize, ino: u64) -> (r: Option<String>)
        ensures
            r.is_some() ==> exists|i: int| 0 <= i < self.entries@.len()
                && spec_dead_name_is(#[trigger] self.entries@[i], ns, fid, ino),
            r.is_none() ==> forall|i: int| 0 <= i < self.entries@.len()
                ==> !spec_dead_name_is(#[trigger] self.entries@[i], ns, fid, ino),
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
                forall|k: int| 0 <= k < i ==> !spec_dead_name_is(#[trigger] self.entries@[k], ns, fid, ino),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].ns == ns && self.entries[i].fid == fid && self.entries[i].ino == ino {
                proof {
                    assert(spec_dead_name_is(self.entries@[i as int], ns, fid, ino));
                }
                return Some(self.entries[i].path.clone());
            }
            i += 1;
        }
        None
    }
}

pub struct DeadNamesInv;

impl sync::spin::LockInv<DeadNames> for DeadNamesInv {
    open spec fn inv(t: &DeadNames) -> bool {
        t.wf()
    }
}

exec static DEAD_NAMES_CLASS: LockClass = LockClass::new("dead_names");
pub exec static DEAD_NAMES: SpinLock<DeadNames, DeadNamesInv> =
    SpinLock::new_inv(&DEAD_NAMES_CLASS, DeadNames::new());

/// A rename moved inode (ns, fid, ino) away from the name `from`, and it is
/// now at `to`. Files opened by `from` before `mark` (the next file id when
/// the rename was made) follow it, as d_path follows the dentry.
pub struct MovedName {
    pub ns: u64,
    pub fid: usize,
    pub ino: u64,
    pub mark: u64,
    pub from: String,
    pub to: String,
}

pub const MOVED_NAMES_MAX: usize = 256;

pub open spec fn spec_moved_is(e: MovedName, ns: u64, fid: usize, ino: u64) -> bool {
    e.ns == ns && e.fid == fid && e.ino == ino
}

pub struct MovedNames {
    pub entries: Vec<MovedName>,
}

impl MovedNames {
    pub open spec fn wf(&self) -> bool {
        self.entries@.len() <= MOVED_NAMES_MAX
    }

    pub const fn new() -> (t: Self)
        ensures
            t.wf(),
            t.entries@.len() == 0,
    {
        MovedNames { entries: Vec::new() }
    }

    /// A rename moved inode (ns, fid, ino) from `from` to `to`. Its records
    /// that ended at `from` now end at `to`, and a new one starts at `from`;
    /// past MOVED_NAMES_MAX the oldest goes.
    pub fn note(&mut self, ns: u64, fid: usize, ino: u64, mark: u64, from: String, to: String)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).entries@.len() >= 1,
            spec_moved_is(final(self).entries@.last(), ns, fid, ino),
            final(self).entries@.last().mark == mark,
            final(self).entries@.last().from@ == from@,
            final(self).entries@.last().to@ == to@,
    {
        let prev = vfs::vops::mem_replace(&mut self.entries, Vec::new());
        let mut i: usize = 0;
        while i < prev.len()
            invariant
                0 <= i <= prev@.len(),
                prev@.len() <= MOVED_NAMES_MAX,
                self.entries@.len() == i,
            decreases prev@.len() - i,
        {
            let retarget = prev[i].ns == ns && prev[i].fid == fid && prev[i].ino == ino
                && vfs::vops::str_eq(prev[i].to.as_str(), from.as_str());
            let to_i = if retarget { to.clone() } else { prev[i].to.clone() };
            self.entries.push(MovedName {
                ns: prev[i].ns,
                fid: prev[i].fid,
                ino: prev[i].ino,
                mark: prev[i].mark,
                from: prev[i].from.clone(),
                to: to_i,
            });
            i += 1;
        }
        if self.entries.len() >= MOVED_NAMES_MAX {
            let _ = self.entries.remove(0);
        }
        self.entries.push(MovedName { ns, fid, ino, mark, from, to });
    }

    /// Where renames took a file of inode (ns, fid, ino) opened by `from`
    /// with id `file_id`: the oldest record for `from` made after it opened.
    pub fn find_to(&self, ns: u64, fid: usize, ino: u64, from: &str, file_id: u64) -> (r: Option<String>)
        ensures
            r.is_some() ==> exists|i: int| 0 <= i < self.entries@.len()
                && spec_moved_is(#[trigger] self.entries@[i], ns, fid, ino)
                && file_id < self.entries@[i].mark,
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].ns == ns && self.entries[i].fid == fid && self.entries[i].ino == ino
                && file_id < self.entries[i].mark && vfs::vops::str_eq(self.entries[i].from.as_str(), from)
            {
                proof {
                    assert(spec_moved_is(self.entries@[i as int], ns, fid, ino));
                }
                return Some(self.entries[i].to.clone());
            }
            i += 1;
        }
        None
    }
}

pub struct MovedNamesInv;

impl sync::spin::LockInv<MovedNames> for MovedNamesInv {
    open spec fn inv(t: &MovedNames) -> bool {
        t.wf()
    }
}

exec static MOVED_NAMES_CLASS: LockClass = LockClass::new("moved_names");
pub exec static MOVED_NAMES: SpinLock<MovedNames, MovedNamesInv> =
    SpinLock::new_inv(&MOVED_NAMES_CLASS, MovedNames::new());

exec static XATTR_CLASS: LockClass = LockClass::new("xattr");
exec static XATTRS: SpinLock<BTreeMap<(usize, u64), BTreeMap<String, Vec<u8>>>> = SpinLock::new(&XATTR_CLASS, BTreeMap::new());

pub(crate) fn clear_xattrs_key(key: (usize, u64)) {
    if !XATTRS_ACTIVE.load_relaxed() {
        return;
    }
    let mut g = XATTRS.lock_irqsave();
    if !g.is_empty() {
        g.remove(&key);
    }
}

pub(crate) fn xattr_key(path_arg_info: Option<(u64, bool)>, fd: i32) -> Result<(Arc<Vfs>, Loc, u32, Option<String>), i32> {
    if let Some((path, follow)) = path_arg_info {
        let p_abs = match read_cstr(path, 4096) {
            Ok(s) if vfs::vops::str_starts_with(s.as_str(), "/") => Some(s),
            _ => None,
        };
        let (l, a) = lookup_at(AT_FDCWD, path, if follow { 0 } else { AT_SYMLINK_NOFOLLOW })?;
        return Ok((ns(), l, a.mode, p_abs));
    }
    let f = file(fd)?;
    if f.is_path() { return Err(EBADF); }
    let (v, l) = match f.loc() {
        Some(x) => x,
        None => return Err(EOPNOTSUPP),
    };
    let a = v.stat(l)?;
    Ok((v, l, a.mode, f.path.clone()))
}

fn opt_str_ref(o: &Option<String>) -> Option<&str> {
    match o {
        Some(s) => Some(s.as_str()),
        None => None,
    }
}

fn genfs_rel_path(v: &Arc<Vfs>, l: Loc, abs_path: Option<&str>) -> Option<String> {
    if vfs::vops::str_eq(v.fs(l).name(), "bpf") {
        return crate::bpf::bpffs_rel_path(l.ino);
    }
    let Some(ap) = abs_path else { return None; };
    let pfxs = [
        "/sys/kernel/tracing",
        "/sys/kernel/debug",
        "/sys/fs/cgroup",
        "/sys/fs/selinux",
        "/sys/fs/pstore",
        "/dev/pts",
        "/proc",
        "/sys",
    ];
    let mut pi: usize = 0;
    while pi < pfxs.len()
        invariant 0usize <= pi <= pfxs@.len(),
        decreases pfxs@.len() - pi,
    {
        let p = pfxs[pi];
        if vfs::vops::str_eq(ap, p) {
            return Some(String::from("/"));
        }
        if vfs::vops::str_starts_with(ap, p) {
            let pb = p.as_bytes();
            let ab = ap.as_bytes();
            if ab.len() > pb.len() && ab[pb.len()] == b'/' {
                if let Ok(rest) = vfs::vops::bytes_slice_to_utf8_string(&ab[pb.len()..]) {
                    return Some(rest);
                }
            }
        }
        pi += 1;
    }
    None
}

pub(crate) fn read_xattr_name(name_ptr: u64) -> Result<String, i32> {
    let name = match read_cstr(name_ptr, 256) {
        Ok(s) => s,
        Err(e) => return Err(if e == ENAMETOOLONG { ERANGE } else { e }),
    };
    if name.is_empty() { return Err(ERANGE); }
    Ok(name)
}

pub(crate) fn check_xattr_ns(name: &str, mode: u32, write: bool) -> Result<(), i32> {
    if vfs::vops::str_starts_with(name, "user.") {
        if name.len() == 5 { return Err(EINVAL); }
        let fmt = mode & vfs::S_IFMT;
        if fmt != vfs::S_IFREG && fmt != vfs::S_IFDIR && fmt != vfs::S_IFSOCK {
            return Err(if write { EPERM } else { ENODATA });
        }
        return Ok(());
    }
    let pfxs = ["trusted.", "security.", "system."];
    let mut i: usize = 0;
    while i < 3
        decreases 3usize - i,
    {
        let p = pfxs[i];
        if vfs::vops::str_starts_with(name, p) {
            if name.len() == p.len() { return Err(EINVAL); }
            if vfs::vops::str_eq(p, "trusted.") && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(if write { EPERM } else { ENODATA });
            }
            if vfs::vops::str_eq(p, "security.") {
                crate::perm::check_security_xattr(name, write)?;
            }
            return Ok(());
        }
        i += 1;
    }
    Err(EOPNOTSUPP)
}

pub(crate) fn selinux_inode_ctx(v: &Arc<Vfs>, l: Loc) -> String {
    let raw_opt = match v.fs(l).fs_ctl(l.ino, vfs::FsOp::GetXattr("security.selinux")) {
        Ok(vfs::FsOpReply::Bytes(b)) => Some(b),
        _ => {
            let key = (v.fs_id(l), l.ino);
            let sk = String::from("security.selinux");
            let map = XATTRS.lock_irqsave();
            match map.get(&key) {
                Some(a) => match a.get(&sk) {
                    Some(b) => Some(b.clone()),
                    None => None,
                },
                None => None,
            }
        }
    };
    if let Some(raw) = raw_opt {
        let mut end = raw.len();
        while end > 0 && raw[end - 1] == 0
            invariant 0usize <= end <= raw@.len(),
            decreases end,
        {
            end -= 1;
        }
        if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(&raw[..end]) {
            if !s.is_empty() {
                return s;
            }
        }
    }
    let rp = genfs_rel_path(v, l, None);
    crate::selinux::genfs_ctx(v.fs(l).name(), opt_str_ref(&rp))
}

fn apply_fscreate_xattr(v: &Arc<Vfs>, l: Loc) {
    let Some(fc) = crate::selinux::current_fscreate() else {
        return;
    };
    let mut val = vfs::vops::vec_from_slice(fc.as_str().as_bytes());
    val.push(0);
    if v.fs(l).fs_ctl(l.ino, vfs::FsOp::SetXattr { name: "security.selinux", val: &val, flags: 0 }).is_ok() {
        return;
    }
    let key = (v.fs_id(l), l.ino);
    let mut map = XATTRS.lock_irqsave();
    XATTRS_ACTIVE.store(true);
    if !map.contains_key(&key) {
        map.insert(key, BTreeMap::new());
    }
    if let Some(attrs) = map.get_mut(&key) {
        attrs.insert(String::from("security.selinux"), val);
    }
}

/// Whether the caller may set or remove a `system.` attribute (`system`), or a
/// `user.` one, and which error comes first. `owner_ok`: owner or CAP_FOWNER.
fn xattr_update_rule(system: bool, is_lnk: bool, dfl_acl_on_file: bool, sticky_dir: bool, owner_ok: bool) -> (res: Result<(), i32>)
    ensures
        res.is_ok() == (if system { !is_lnk && !dfl_acl_on_file && owner_ok } else { !sticky_dir || owner_ok }),
        system && is_lnk ==> res == Err::<(), i32>(EOPNOTSUPP),
        system && !is_lnk && dfl_acl_on_file ==> res == Err::<(), i32>(EACCES),
        res matches Err(e) ==> e == EPERM || (system && (is_lnk || dfl_acl_on_file)),
{
    if system {
        if is_lnk {
            return Err(EOPNOTSUPP);
        }
        if dfl_acl_on_file {
            return Err(EACCES);
        }
        if !owner_ok {
            return Err(EPERM);
        }
    } else if sticky_dir && !owner_ok {
        return Err(EPERM);
    }
    Ok(())
}

/// XATTR_CREATE needs the name to be new, XATTR_REPLACE needs it to exist.
fn xattr_flags_rule(flags: u32, exists: bool) -> (res: Result<(), i32>)
    ensures
        res.is_ok() == !((flags & 1u32 != 0u32 && exists) || (flags & 2u32 != 0u32 && !exists)),
        flags & 1u32 != 0u32 && exists ==> res == Err::<(), i32>(EEXIST),
        flags & 2u32 != 0u32 && !exists ==> res == Err::<(), i32>(ENODATA),
{
    if flags & 1 != 0 && exists {
        return Err(EEXIST);
    }
    if flags & 2 != 0 && !exists {
        return Err(ENODATA);
    }
    Ok(())
}

fn check_xattr_inode_perm(v: &Arc<Vfs>, l: Loc, name: &str, attr: &vfs::Attr, is_remove: bool) -> Result<(), i32> {
    if v.is_ro(l) {
        return Err(EROFS);
    }
    if inode_flags(v, l) & (FS_IMMUTABLE_FL | FS_APPEND_FL) != 0 {
        return Err(EPERM);
    }
    if vfs::vops::str_eq(name, "security.selinux") {
        // Linux `selinux_inode_setxattr`: delegates `security.selinux` to SELinux
        // rather than requiring CAP_SYS_ADMIN/CAP_MAC_ADMIN. Non-root daemons like
        // Android `artd` relabel files they own (or with CAP_FOWNER).
        let cred = crate::perm::current();
        let owner_ok = cred.fsuid == attr.uid
            || crate::perm::has(crate::perm::CAP_FOWNER)
            || crate::perm::has(crate::perm::CAP_SYS_ADMIN)
            || crate::perm::has(crate::perm::CAP_MAC_ADMIN);
        if !owner_ok {
            return Err(EPERM);
        }
        return Ok(());
    }
    check_xattr_ns(name, attr.mode, true)?;
    if vfs::vops::str_starts_with(name, "system.") {
        let lnk = vfs::is_lnk(attr.mode);
        let dfl = !is_remove && vfs::vops::str_eq(name, "system.posix_acl_default") && !vfs::is_dir(attr.mode);
        // the capability is asked for only if the answer depends on it
        let owner_ok = crate::perm::current().fsuid == attr.uid
            || (!lnk && !dfl && crate::perm::capable_wrt_inode(attr, crate::perm::CAP_FOWNER));
        return xattr_update_rule(true, lnk, dfl, false, owner_ok);
    }
    if vfs::vops::str_starts_with(name, "user.") {
        let sticky = vfs::is_dir(attr.mode) && (attr.mode & vfs::S_ISVTX != 0);
        let owner_ok = crate::perm::current().fsuid == attr.uid
            || (sticky && crate::perm::capable_wrt_inode(attr, crate::perm::CAP_FOWNER));
        xattr_update_rule(false, false, false, sticky, owner_ok)?;
        crate::perm::check_loc(&v.fs(l), l.ino, attr, vfs::MAY_WRITE)?;
    }
    Ok(())
}

/// setxattr_copy(): the flags, the name, the size and the value, in that
/// order, all before the file is looked up.
pub(crate) fn setxattr_copy(name_ptr: u64, val_ptr: u64, size: usize, flags: u32) -> (res: Result<(String, Vec<u8>), i32>)
    ensures
        flags > 3u32 ==> res == Err::<(String, Vec<u8>), i32>(EINVAL),
        res matches Ok(nv) ==> flags <= 3u32 && size <= 65536 && nv.1@.len() == size,
{
    // XATTR_CREATE | XATTR_REPLACE
    if flags > 3 { return Err(EINVAL); }
    let name = read_xattr_name(name_ptr)?;
    if size > 65536 { return Err(E2BIG); }
    let mut val = vfs::vops::vec_zeroed(size);
    if size > 0 {
        match copy_from_user(&mut val, val_ptr) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok((name, val))
}

/// `nv` is what setxattr_copy() returned.
pub(crate) fn do_setxattr((v, l, _mode, _p): (Arc<Vfs>, Loc, u32, Option<String>), nv: (String, Vec<u8>), flags: u32) -> R {
    let (name, mut val) = nv;
    let attr = v.stat(l)?;
    check_xattr_inode_perm(&v, l, &name, &attr, false)?;
    if vfs::vops::str_eq(&name, "security.selinux") {
        let mut trim = val.len();
        while trim > 0 && val[trim - 1] == 0
            invariant 0usize <= trim <= val@.len(),
            decreases trim,
        {
            trim -= 1;
        }
        let parts = crate::selinux::validate_sec_context(&val[..trim])?;
        val = vfs::vops::vec_from_slice(parts.canonical.as_str().as_bytes());
        val.push(0);
    }
    if vfs::vops::str_eq(&name, "system.posix_acl_default") {
        DEFAULT_ACL_ACTIVE.store(true);
    }
    if vfs::vops::str_eq(&name, "security.capability") {
        FCAPS_ACTIVE.store(true);
    }
    match v.fs(l).fs_ctl(l.ino, vfs::FsOp::SetXattr { name: &name, val: &val, flags }) {
        Ok(_) => return Ok(0),
        Err(e) => {
            if e != EOPNOTSUPP && e != ENOTTY {
                return Err(e);
            }
        }
    }
    let key = (v.fs_id(l), l.ino);
    let mut map = XATTRS.lock_irqsave();
    XATTRS_ACTIVE.store(true);
    if !map.contains_key(&key) {
        map.insert(key, BTreeMap::new());
    }
    let attrs = match map.get_mut(&key) {
        Some(a) => a,
        None => return Err(EIO),
    };
    xattr_flags_rule(flags, attrs.contains_key(&name))?;
    attrs.insert(name, val);
    Ok(0)
}

pub(crate) fn do_getxattr((v, l, mode, abs_p): (Arc<Vfs>, Loc, u32, Option<String>), name: String, val_ptr: u64, size: usize) -> R {
    let xa_user = vfs::vops::str_starts_with(&name, "user.");
    if xa_user {
        check_xattr_ns(&name, mode, false)?;
    }
    if xa_user
        || !(vfs::vops::str_starts_with(&name, "security.")
            || vfs::vops::str_starts_with(&name, "system.")
            || vfs::vops::str_starts_with(&name, "trusted."))
    {
        let xa = v.stat(l)?;
        crate::perm::check_loc(&v.fs(l), l.ino, &xa, vfs::MAY_READ)?;
    }
    check_xattr_ns(&name, mode, false)?;
    let val = match v.fs(l).fs_ctl(l.ino, vfs::FsOp::GetXattr(&name)) {
        Ok(vfs::FsOpReply::Bytes(b)) => b,
        Err(e) => {
            if e != EOPNOTSUPP
                && e != ENOTTY
                && !(e == ENODATA && vfs::vops::str_eq(&name, "security.selinux"))
            {
                return Err(e);
            }
            let key = (v.fs_id(l), l.ino);
            let stored = {
                let map = XATTRS.lock_irqsave();
                match map.get(&key) {
                    Some(a) => match a.get(&name) {
                        Some(b) => Some(b.clone()),
                        None => None,
                    },
                    None => None,
                }
            };
            match stored {
                Some(b) => b,
                None if vfs::vops::str_eq(&name, "security.selinux") => {
                    let rp = genfs_rel_path(&v, l, opt_str_ref(&abs_p));
                    let def = crate::selinux::genfs_ctx(v.fs(l).name(), opt_str_ref(&rp));
                    let mut dv = vfs::vops::vec_from_slice(def.as_str().as_bytes());
                    dv.push(0);
                    dv
                }
                None => return Err(ENODATA),
            }
        }
        _ => {
            let key = (v.fs_id(l), l.ino);
            let stored = {
                let map = XATTRS.lock_irqsave();
                match map.get(&key) {
                    Some(a) => match a.get(&name) {
                        Some(b) => Some(b.clone()),
                        None => None,
                    },
                    None => None,
                }
            };
            match stored {
                Some(b) => b,
                None if vfs::vops::str_eq(&name, "security.selinux") => {
                    let rp = genfs_rel_path(&v, l, opt_str_ref(&abs_p));
                    let def = crate::selinux::genfs_ctx(v.fs(l).name(), opt_str_ref(&rp));
                    let mut dv = vfs::vops::vec_from_slice(def.as_str().as_bytes());
                    dv.push(0);
                    dv
                }
                None => return Err(ENODATA),
            }
        }
    };
    if size == 0 { return Ok(val.len() as i64); }
    if size < val.len() { return Err(ERANGE); }
    match copy_to_user(val_ptr, &val) {
        Ok(_) => Ok(val.len() as i64),
        Err(e) => Err(efault(e)),
    }
}

pub(crate) fn do_listxattr((v, l, _mode, _p): (Arc<Vfs>, Loc, u32, Option<String>), list_ptr: u64, size: usize) -> R {
    let has_admin = crate::perm::has(crate::perm::CAP_SYS_ADMIN);
    let buf = match v.fs(l).fs_ctl(l.ino, vfs::FsOp::ListXattr) {
        Ok(vfs::FsOpReply::Names(names)) => {
            let mut buf: Vec<u8> = Vec::new();
            let mut i: usize = 0;
            while i < names.len()
                decreases names.len() - i,
            {
                let k = &names[i];
                if has_admin || !vfs::vops::str_starts_with(k, "trusted.") {
                    vfs::vops::vec_extend_from_slice(&mut buf, k.as_str().as_bytes());
                    buf.push(0);
                }
                i += 1;
            }
            buf
        }
        Err(e) => {
            if e != EOPNOTSUPP && e != ENOTTY {
                return Err(e);
            }
            let key = (v.fs_id(l), l.ino);
            let map = XATTRS.lock_irqsave();
            let mut buf: Vec<u8> = Vec::new();
            if let Some(a) = map.get(&key) {
                let xkeys = vfs::vops::btree_keys(a);
                let mut xi: usize = 0;
                while xi < xkeys.len()
                    invariant 0 <= xi <= xkeys@.len(),
                    decreases xkeys@.len() - xi,
                {
                    let k = &xkeys[xi];
                    if has_admin || !vfs::vops::str_starts_with(k, "trusted.") {
                        vfs::vops::vec_extend_from_slice(&mut buf, k.as_str().as_bytes());
                        buf.push(0);
                    }
                    xi += 1;
                }
            }
            buf
        }
        _ => {
            let key = (v.fs_id(l), l.ino);
            let map = XATTRS.lock_irqsave();
            let mut buf: Vec<u8> = Vec::new();
            if let Some(a) = map.get(&key) {
                let xkeys = vfs::vops::btree_keys(a);
                let mut xi: usize = 0;
                while xi < xkeys.len()
                    invariant 0 <= xi <= xkeys@.len(),
                    decreases xkeys@.len() - xi,
                {
                    let k = &xkeys[xi];
                    if has_admin || !vfs::vops::str_starts_with(k, "trusted.") {
                        vfs::vops::vec_extend_from_slice(&mut buf, k.as_str().as_bytes());
                        buf.push(0);
                    }
                    xi += 1;
                }
            }
            buf
        }
    };
    if size == 0 { return Ok(buf.len() as i64); }
    if size < buf.len() { return Err(ERANGE); }
    if !buf.is_empty() {
        match copy_to_user(list_ptr, &buf) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(buf.len() as i64)
}

pub(crate) fn do_removexattr((v, l, _mode, _p): (Arc<Vfs>, Loc, u32, Option<String>), name: String) -> R {
    let attr = v.stat(l)?;
    check_xattr_inode_perm(&v, l, &name, &attr, true)?;
    match v.fs(l).fs_ctl(l.ino, vfs::FsOp::RemoveXattr(&name)) {
        Ok(_) => return Ok(0),
        Err(e) => {
            if e != EOPNOTSUPP && e != ENOTTY {
                return Err(e);
            }
        }
    }
    let key = (v.fs_id(l), l.ino);
    let mut map = XATTRS.lock_irqsave();
    let a = match map.get_mut(&key) {
        Some(x) => x,
        None => return Err(ENODATA),
    };
    if a.remove(&name).is_none() { return Err(ENODATA); }
    Ok(0)
}

pub(crate) fn sys_setxattr(p: Option<(u64, bool)>, n: u64, v: u64, s: usize, f: u32) -> R {
    let nv = setxattr_copy(n, v, s, f)?;
    do_setxattr(xattr_key(p, -1)?, nv, f)
}
pub(crate) fn sys_fsetxattr(fd: i32, n: u64, v: u64, s: usize, f: u32) -> R {
    let nv = setxattr_copy(n, v, s, f)?;
    if let Some(id) = pidfd_xattr_id(fd) {
        // pidfs: simple_xattr_set() on the task's pidfs inode.
        let (name, val) = nv;
        pidfs_xattr_check(&name)?;
        let mut map = PIDFS_XATTRS.lock_irqsave();
        if !map.contains_key(&id) {
            map.insert(id, BTreeMap::new());
        }
        let attrs = match map.get_mut(&id) {
            Some(a) => a,
            None => return Err(EIO),
        };
        let exists = attrs.contains_key(&name);
        if f & 1u32 != 0u32 && exists { return Err(EEXIST); }
        if f & 2u32 != 0u32 && !exists { return Err(ENODATA); }
        attrs.insert(name, val);
        return Ok(0);
    }
    do_setxattr(xattr_key(None, fd)?, nv, f)
}
pub(crate) fn sys_getxattr(p: Option<(u64, bool)>, n: u64, v: u64, s: usize) -> R {
    let name = read_xattr_name(n)?;
    do_getxattr(xattr_key(p, -1)?, name, v, s)
}
pub(crate) fn sys_fgetxattr(fd: i32, n: u64, v: u64, s: usize) -> R {
    let name = read_xattr_name(n)?;
    if let Some(id) = pidfd_xattr_id(fd) {
        pidfs_xattr_check(&name)?;
        let val = {
            let map = PIDFS_XATTRS.lock_irqsave();
            match map.get(&id) {
                Some(a) => match a.get(&name) {
                    Some(b) => b.clone(),
                    None => return Err(ENODATA),
                },
                None => return Err(ENODATA),
            }
        };
        if s == 0 { return Ok(val.len() as i64); }
        if s < val.len() { return Err(ERANGE); }
        return match copy_to_user(v, &val) {
            Ok(_) => Ok(val.len() as i64),
            Err(e) => Err(efault(e)),
        };
    }
    do_getxattr(xattr_key(None, fd)?, name, v, s)
}
pub(crate) fn sys_listxattr(p: Option<(u64, bool)>, l: u64, s: usize) -> R { do_listxattr(xattr_key(p, -1)?, l, s) }
pub(crate) fn sys_flistxattr(fd: i32, l: u64, s: usize) -> R {
    if let Some(id) = pidfd_xattr_id(fd) {
        // trusted.* names are listed only for CAP_SYS_ADMIN.
        let has_admin = crate::perm::has(crate::perm::CAP_SYS_ADMIN);
        let mut buf: Vec<u8> = Vec::new();
        {
            let map = PIDFS_XATTRS.lock_irqsave();
            if let Some(a) = map.get(&id) {
                let xkeys = vfs::vops::btree_keys(a);
                let mut xi: usize = 0;
                while xi < xkeys.len()
                    invariant 0 <= xi <= xkeys@.len(),
                    decreases xkeys@.len() - xi,
                {
                    if has_admin {
                        vfs::vops::vec_extend_from_slice(&mut buf, xkeys[xi].as_str().as_bytes());
                        buf.push(0);
                    }
                    xi += 1;
                }
            }
        }
        if s == 0 { return Ok(buf.len() as i64); }
        if s < buf.len() { return Err(ERANGE); }
        if !buf.is_empty() {
            match copy_to_user(l, &buf) {
                Ok(_) => {}
                Err(e) => return Err(efault(e)),
            }
        }
        return Ok(buf.len() as i64);
    }
    do_listxattr(xattr_key(None, fd)?, l, s)
}
pub(crate) fn sys_removexattr(p: Option<(u64, bool)>, n: u64) -> R {
    let name = read_xattr_name(n)?;
    do_removexattr(xattr_key(p, -1)?, name)
}
pub(crate) fn sys_fremovexattr(fd: i32, n: u64) -> R {
    let name = read_xattr_name(n)?;
    if let Some(id) = pidfd_xattr_id(fd) {
        pidfs_xattr_check(&name)?;
        let mut map = PIDFS_XATTRS.lock_irqsave();
        let a = match map.get_mut(&id) {
            Some(x) => x,
            None => return Err(ENODATA),
        };
        if a.remove(&name).is_none() { return Err(ENODATA); }
        return Ok(0);
    }
    do_removexattr(xattr_key(None, fd)?, name)
}

// ---- pidfs xattrs ------------------------------------------------------------
// pidfs keeps trusted.* xattrs (simple_xattrs) on the task's pidfs inode, which
// every pidfd for the task shares. Keyed here by the process's pidfd identity.

exec static PIDFS_XATTRS: SpinLock<BTreeMap<u64, BTreeMap<String, Vec<u8>>>> = SpinLock::new(&XATTR_CLASS, BTreeMap::new());

/// The pidfs inode identity behind `fd`, if it is a pidfd.
fn pidfd_xattr_id(fd: i32) -> (r: Option<u64>)
    ensures
        fd < 0i32 ==> r.is_none(),
{
    if fd < 0 { return None; }
    let f = match file(fd) {
        Ok(f) => f,
        Err(_) => return None,
    };
    match &f.kind {
        Kind::Anon(a) => match a.as_pidfd() {
            Some(pf) => Some(pf.pidfd_id),
            None => None,
        },
        _ => None,
    }
}

/// pidfs_xattr_handlers: only trusted.*, which needs CAP_SYS_ADMIN.
fn pidfs_xattr_check(name: &String) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> (res.unwrap_err() == EOPNOTSUPP || res.unwrap_err() == EPERM),
{
    if !vfs::vops::str_starts_with(name, "trusted.") { return Err(EOPNOTSUPP); }
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
    Ok(())
}

pub(crate) fn sys_sync_file_range(fd: i32, offset: i64, nbytes: i64, flags: u32) -> R {
    let f = file(fd)?;
    if f.is_path() { return Err(EBADF); }
    if offset < 0 || nbytes < 0 || (flags & !7) != 0 { return Err(EINVAL); }
    if offset.checked_add(nbytes).is_none() { return Err(EINVAL); }
    match &f.kind {
        Kind::Inode { ns, fs, loc } => {
            let fmt = ns.stat(*loc)?.mode & vfs::S_IFMT;
            if fmt != vfs::S_IFREG && fmt != vfs::S_IFBLK { return Err(ESPIPE); }
            if flags & 6 != 0 { let _ = fs.sync(); }
            Ok(0)
        }
        Kind::Chr { ns, loc, .. } => {
            if ns.stat(*loc)?.mode & vfs::S_IFMT == vfs::S_IFBLK { Ok(0) } else { Err(ESPIPE) }
        }
        _ => Err(ESPIPE),
    }
}

pub(crate) fn sys_readahead(fd: i32, _offset: i64, _count: usize) -> R {
    let f = file(fd)?;
    if f.is_path() || !f.readable() { return Err(EBADF); }
    match &f.kind {
        Kind::Inode { ns, loc, .. } => {
            let fmt = ns.stat(*loc)?.mode & vfs::S_IFMT;
            if fmt == vfs::S_IFREG || fmt == vfs::S_IFBLK { Ok(0) } else { Err(EINVAL) }
        }
        Kind::Chr { ns, loc, .. } => {
            if ns.stat(*loc)?.mode & vfs::S_IFMT == vfs::S_IFBLK { Ok(0) } else { Err(EINVAL) }
        }
        Kind::Anon(a) if a.as_pidfd().is_some() => Ok(0),
        _ => Err(EINVAL),
    }
}

pub(crate) fn sys_cachestat(fd: i32, range_ptr: u64, out_ptr: u64, flags: u32) -> R {
    let f = file(fd)?;
    if f.is_path() { return Err(EBADF); }
    if range_ptr == 0 || out_ptr == 0 { return Err(EFAULT); }
    let range: [u64; 2] = match read_val(range_ptr) {
        Ok(v) => v,
        Err(e) => return Err(efault(e)),
    };
    if flags != 0 { return Err(EINVAL); }
    let (off, len) = (range[0], range[1]);
    let end = if len == 0 { u64::MAX } else { off.saturating_add(len) };
    let nr_cache: u64 = match &f.kind {
        Kind::Inode { fs, loc, .. } => {
            if vfs::vops::str_eq(fs.name(), "hugetlbfs") { return Err(EOPNOTSUPP); }
            let a = fs.getattr(loc.ino)?;
            if (a.mode & vfs::S_IFMT) != vfs::S_IFREG {
                0
            } else {
                match fs.allocated_pages_in_range(loc.ino, off, end) {
                    Ok(v) => v,
                    Err(_) => 0,
                }
            }
        }
        _ => 0,
    };
    let out = [nr_cache, 0u64, 0u64, 0u64, 0u64];
    match write_val(out_ptr, &out) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

pub(crate) fn resolve_fileattr_loc(dfd: i32, path: u64, at_flags: u32) -> Result<(Arc<Vfs>, Loc, vfs::Attr), i32> {
    if path == 0 && (at_flags & AT_EMPTY_PATH != 0) && dfd >= 0 {
        let f = file(dfd)?;
        let (v, l) = match f.loc() {
            Some(x) => x,
            None => return Err(EBADF),
        };
        let a = v.stat(l)?;
        Ok((v, l, a))
    } else {
        let (l, a) = lookup_at(dfd, path, at_flags)?;
        Ok((ns(), l, a))
    }
}

pub(crate) fn sys_file_getattr(dfd: i32, path: u64, ufattr: u64, usize_: usize, at_flags: u32) -> R {
    if at_flags & !(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH) != 0 { return Err(EINVAL); }
    if usize_ > 4096 { return Err(E2BIG); }
    if usize_ < 24 { return Err(EINVAL); }
    let (v, l, _) = resolve_fileattr_loc(dfd, path, at_flags)?;
    if ufattr == 0 { return Err(EFAULT); }
    let fl = inode_flags(&v, l);
    let mut xflags = 0u64;
    if fl & FS_IMMUTABLE_FL != 0 { xflags |= 0x08; }
    if fl & FS_APPEND_FL != 0 { xflags |= 0x10; }
    if fl & 0x08 != 0 { xflags |= 0x20; } // FS_SYNC_FL
    if fl & 0x80 != 0 { xflags |= 0x40; } // FS_NOATIME_FL
    if fl & 0x40 != 0 { xflags |= 0x80; } // FS_NODUMP_FL
    let mut buf = [0u8; 24];
    fs_put_u64_le(&mut buf, 0, xflags);
    match copy_to_user(ufattr, &buf) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    if usize_ > 24 {
        let tail = vfs::vops::vec_zeroed(usize_ - 24);
        match copy_to_user(ufattr + 24, &tail) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

pub(crate) fn sys_file_setattr(dfd: i32, path: u64, ufattr: u64, usize_: usize, at_flags: u32) -> R {
    if at_flags & !(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH) != 0 { return Err(EINVAL); }
    if usize_ > 4096 { return Err(E2BIG); }
    if usize_ < 24 { return Err(EINVAL); }
    if ufattr == 0 { return Err(EFAULT); }
    let mut buf = [0u8; 24];
    match copy_from_user(&mut buf, ufattr) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    if usize_ > 24 {
        let mut tail = vfs::vops::vec_zeroed(usize_ - 24);
        match copy_from_user(&mut tail, ufattr + 24) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        let mut ti: usize = 0;
        while ti < tail.len()
            decreases tail.len() - ti,
        {
            if tail[ti] != 0 { return Err(E2BIG); }
            ti += 1;
        }
    }
    let fa_xflags = fs_read_u64_le(&buf, 0);
    let fa_extsize = fs_read_u32_le(&buf, 8);
    let _fa_nextents = fs_read_u32_le(&buf, 12);
    let fa_projid = fs_read_u32_le(&buf, 16);
    let fa_cowextsize = fs_read_u32_le(&buf, 20);
    let (v, l, a) = resolve_fileattr_loc(dfd, path, at_flags)?;
    if v.is_ro(l) { return Err(EROFS); }
    crate::perm::owner_or_capable(&a)?;
    if fa_extsize != 0 || fa_cowextsize != 0 || fa_projid != 0 || (fa_xflags & !0xf8) != 0 {
        return Err(EOPNOTSUPP);
    }
    let mut fl = 0u32;
    if fa_xflags & 0x08 != 0 { fl |= FS_IMMUTABLE_FL; }
    if fa_xflags & 0x10 != 0 { fl |= FS_APPEND_FL; }
    if fa_xflags & 0x20 != 0 { fl |= 0x08; }
    if fa_xflags & 0x40 != 0 { fl |= 0x80; }
    if fa_xflags & 0x80 != 0 { fl |= 0x40; }
    let key = (v.fs_id(l), l.ino);
    let cur = inode_flags(&v, l);
    if ((cur ^ fl) & (FS_IMMUTABLE_FL | FS_APPEND_FL)) != 0 && !crate::perm::has(CAP_LINUX_IMMUTABLE) {
        return Err(EPERM);
    }
    match v.fs(l).fs_ctl(l.ino, vfs::FsOp::SetIflags(fl)) {
        Ok(_) => {
            if fl != 0 { INODE_FLAGS_ACTIVE.store(true); }
            if (fl & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL)) != 0 {
                IMMUTABLE_APPEND_ACTIVE.store(true);
            }
            clear_inode_flags(key);
        }
        Err(e) => {
            if e == ENOTTY || e == EOPNOTSUPP {
                let mut g = INODE_FLAGS.lock_irqsave();
                if fl == 0 { g.remove(&key); } else {
                    g.insert(key, fl);
                    INODE_FLAGS_ACTIVE.store(true);
                    INODE_FLAGS_MAP_ACTIVE.store(true);
                    if (fl & (FS_IMMUTABLE_FL | FS_APPEND_FL | FS_VERITY_FL)) != 0 {
                        IMMUTABLE_APPEND_ACTIVE.store(true);
                    }
                }
            } else {
                return Err(e);
            }
        }
    }
    Ok(0)
}

pub(crate) fn read_file_all(fd: i32, max_bytes: usize) -> Result<Vec<u8>, i32> {
    let f = file(fd)?;
    if !f.readable() {
        return Err(EBADF);
    }
    let mut out: Vec<u8> = Vec::new();
    let mut chunk = vfs::vops::vec_zeroed(65536);
    let mut off = 0u64;
    loop
        invariant
            out@.len() <= max_bytes,
        decreases max_bytes - out@.len(),
    {
        let n_raw = do_read(&f, &mut chunk, Some(off))?;
        if n_raw <= 0 {
            break;
        }
        #[verifier::truncate]
        let n = (n_raw as usize).min(chunk.len());
        if n == 0 {
            break;
        }
        if n > max_bytes.saturating_sub(out.len()) {
            return Err(ENOMEM);
        }
        vfs::vops::vec_extend_from_slice(&mut out, &chunk[..n]);
        off = off.saturating_add(n as u64);
    }
    Ok(out)
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<ProcmapQuery>() == 104);

