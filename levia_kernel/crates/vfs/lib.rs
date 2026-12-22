// SPDX-License-Identifier: Apache-2.0
//! The virtual filesystem for Lane B (M5): one namespace over many
//! filesystems. Compare fs/namei.c (path walking), fs/namespace.c (mounts),
//! fs/open.c and fs/read_write.c (files).
//!
//! A filesystem is anything implementing `FileSystem`, which speaks inode
//! numbers and errno values -- the vocabulary the syscall layer (M6) needs,
//! so nothing is translated twice. On top: a mount table, path resolution
//! with symlinks and `..` across mount points, open files with offsets, a
//! character-device registry, and three filesystems -- ramfs (the rootfs the
//! initramfs unpacks into), ext4 through the `ext4` crate, and whatever the
//! image registers (procfs and sysfs come with M6).
#![cfg_attr(not(test), no_std)]
extern crate alloc;

pub mod cpio;
pub mod ext4fs;
pub mod gzip;
pub mod ramfs;
pub mod runtime;
pub mod synthfs;
pub mod vops;
#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;

pub use runtime::*;
pub use ramfs::{bump_ramfs_mut_gen, ramfs_mut_gen};
pub use ext4fs::{bump_ext4_stat_gen, ext4_stat_gen};

#[allow(unused_imports)]
use alloc::collections::{BTreeMap, BTreeSet};
#[allow(unused_imports)]
use alloc::string::{String, ToString};
#[allow(unused_imports)]
use alloc::sync::Arc;
#[allow(unused_imports)]
use alloc::vec::Vec;
#[allow(unused_imports)]
use core::sync::atomic::{AtomicU64, Ordering};
#[allow(unused_imports)]
use sync::lockdep::LockClass;
#[allow(unused_imports)]
use sync::mutex::Mutex;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

global size_of usize == 8;

/// errno values, as the syscall ABI returns them (negated).
pub mod errno {
    pub const EPERM: i32 = 1;
    pub const ENOENT: i32 = 2;
    pub const EIO: i32 = 5;
    pub const ENXIO: i32 = 6;
    pub const EBADF: i32 = 9;
    pub const EAGAIN: i32 = 11;
    pub const ENOMEM: i32 = 12;
    pub const EACCES: i32 = 13;
    pub const EFAULT: i32 = 14;
    pub const EBUSY: i32 = 16;
    pub const EEXIST: i32 = 17;
    pub const EXDEV: i32 = 18;
    pub const ENODEV: i32 = 19;
    pub const ENOTDIR: i32 = 20;
    pub const EISDIR: i32 = 21;
    pub const EINVAL: i32 = 22;
    pub const EMFILE: i32 = 24;
    pub const ENOTTY: i32 = 25;
    pub const EFBIG: i32 = 27;
    pub const ENOSPC: i32 = 28;
    pub const ESPIPE: i32 = 29;
    pub const EROFS: i32 = 30;
    pub const EMLINK: i32 = 31;
    pub const EPIPE: i32 = 32;
    pub const ERANGE: i32 = 34;
    pub const ENAMETOOLONG: i32 = 36;
    pub const ENOSYS: i32 = 38;
    pub const ENOTEMPTY: i32 = 39;
    pub const ELOOP: i32 = 40;
    pub const ENOMSG: i32 = 42;
    pub const EIDRM: i32 = 43;
    pub const ENODATA: i32 = 61;
    pub const EOVERFLOW: i32 = 75;
    pub const EOPNOTSUPP: i32 = 95;
    pub const ETIMEDOUT: i32 = 110;
    pub const EAFNOSUPPORT: i32 = 97;
    pub const ENOTSOCK: i32 = 88;
    pub const EWOULDBLOCK: i32 = EAGAIN;
    pub const EUSERS: i32 = 87;
    pub const EDOM: i32 = 33;
    pub const ETXTBSY: i32 = 26;
    pub const EDEADLK: i32 = 35;
    pub const ECHILD: i32 = 10;
    pub const ENOEXEC: i32 = 8;
    pub const E2BIG: i32 = 7;
    pub const EINTR: i32 = 4;
    pub const ESRCH: i32 = 3;
    pub const ENOKEY: i32 = 126;
    pub const EKEYEXPIRED: i32 = 127;
    pub const EKEYREVOKED: i32 = 128;
    pub const EKEYREJECTED: i32 = 129;
}
use errno::*;

pub type Result<T> = core::result::Result<T, i32>;
pub type Ino = u64;

pub const S_IFMT: u32 = 0o170000;
pub const S_IFREG: u32 = 0o100000;
pub const S_IFDIR: u32 = 0o040000;
pub const S_IFLNK: u32 = 0o120000;
pub const S_IFCHR: u32 = 0o020000;
pub const S_IFBLK: u32 = 0o060000;
pub const S_IFIFO: u32 = 0o010000;
pub const S_IFSOCK: u32 = 0o140000;

pub const MAY_EXEC: u32 = 1;
pub const MAY_WRITE: u32 = 2;
pub const MAY_READ: u32 = 4;
pub const S_ISUID: u32 = 0o4000;
pub const S_ISGID: u32 = 0o2000;
pub const S_ISVTX: u32 = 0o1000;
pub const NAME_MAX: usize = 255;

pub const MNT_RDONLY: u32      = 0x0001;
pub const MNT_NOSUID: u32      = 0x0002;
pub const MNT_NODEV: u32       = 0x0004;
pub const MNT_NOEXEC: u32      = 0x0008;
pub const MNT_SYNCHRONOUS: u32 = 0x0010;
pub const MNT_NOATIME: u32     = 0x0400;
pub const MNT_NODIRATIME: u32  = 0x0800;
pub const MNT_RELATIME: u32    = 0x1000;
pub const MNT_NOSYMFOLLOW: u32 = 0x2000;
pub const MNT_LOCK_READONLY: u32 = MNT_RDONLY;
pub const MNT_LOCK_NOSUID: u32   = MNT_NOSUID;
pub const MNT_LOCK_NODEV: u32    = MNT_NODEV;
pub const MNT_LOCK_NOEXEC: u32   = MNT_NOEXEC;
pub const MNT_LOCK_ATIME: u32    = 0x0010_0000;
pub const MNT_UNIQUE_ID_OFFSET: u64 = 1u64 << 31;
pub const MAX_SYMLINKS: usize = 40;

/// What stat(2) reports.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Attr {
    pub ino: Ino,
    pub mode: u32,
    pub nlink: u32,
    pub uid: u32,
    pub gid: u32,
    pub rdev: u32,
    pub size: u64,
    pub blocks: u64,
    pub blksize: u32,
    pub atime: u64,
    pub mtime: u64,
    pub ctime: u64,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SetAttr {
    pub mode: Option<u32>,
    pub uid: Option<u32>,
    pub gid: Option<u32>,
    pub size: Option<u64>,
    pub atime: Option<u64>,
    pub mtime: Option<u64>,
}

/// Extended stat attributes including nanosecond timestamps and birth time.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct AttrExt {
    pub attr: Attr,
    pub atime_ns: u32,
    pub mtime_ns: u32,
    pub ctime_ns: u32,
    pub btime: u64,
    pub btime_ns: u32,
}

/// Result of a single-lock same-filesystem fast path walk (`FileSystem::walk_same_fs`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct WalkFastHit {
    pub ino: Ino,
    pub parent_ino: Ino,
    pub symlinks_followed: bool,
    /// Non-zero when the only symlink followed was /proc/self: the pid it
    /// reads as, so the caller can name the file without a second walk.
    pub self_pid: u32,
    pub attr: Attr,
    pub atime_ns: u32,
    pub mtime_ns: u32,
    pub ctime_ns: u32,
    pub iflags: u32,
    pub has_xattrs: bool,
}

/// Outcome of `FileSystem::walk_same_fs`, allowing `Vfs::walk_same_fs_try` to cross
/// intermediate mount points (e.g. `/tmp/...`) and absolute symlinks without falling back
/// to the general walk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WalkFastRes {
    Hit(WalkFastHit),
    MountCross { ino: Ino, rest_off: usize, symlinks_followed: bool },
    AbsSymlink { target: String, rest_off: usize },
    Err(i32),
    Fallback,
}

/// Extended setattr request including nanosecond timestamps.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SetAttrExt {
    pub base: SetAttr,
    pub atime_ns: Option<u32>,
    pub mtime_ns: Option<u32>,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct StatFs {
    pub fs_type: u64,
    pub bsize: u64,
    pub blocks: u64,
    pub bfree: u64,
    pub files: u64,
    pub ffree: u64,
    pub namelen: u64,
}

/// A place in the namespace: a mount and an inode within it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loc {
    pub mnt: usize,
    pub ino: Ino,
}

// ---- verified mode, device, permission, and path helpers -------------------------

pub open spec fn spec_file_type(mode: u32) -> u32 {
    mode & S_IFMT
}

pub open spec fn spec_mode_perms(mode: u32) -> u32 {
    mode & 0o7777u32
}

pub fn file_type(mode: u32) -> (ft: u32)
    ensures
        ft == spec_file_type(mode),
        (ft & !S_IFMT) == 0,
{
    let ft = mode & S_IFMT;
    proof {
        assert((ft & !0o170000u32) == 0u32) by (bit_vector)
            requires ft == (mode & 0o170000u32);
    }
    ft
}

pub fn mode_perms(mode: u32) -> (perms: u32)
    ensures
        perms == spec_mode_perms(mode),
        perms <= 0o7777u32,
{
    let perms = mode & 0o7777;
    proof {
        assert(perms <= 0o7777u32) by (bit_vector)
            requires perms == (mode & 0o7777u32);
    }
    perms
}

pub fn is_dir(mode: u32) -> (ok: bool)
    ensures ok <==> (spec_file_type(mode) == S_IFDIR),
{
    mode & S_IFMT == S_IFDIR
}

pub fn is_lnk(mode: u32) -> (ok: bool)
    ensures ok <==> (spec_file_type(mode) == S_IFLNK),
{
    mode & S_IFMT == S_IFLNK
}

pub fn is_reg(mode: u32) -> (ok: bool)
    ensures ok <==> (spec_file_type(mode) == S_IFREG),
{
    mode & S_IFMT == S_IFREG
}

pub fn is_chr(mode: u32) -> (ok: bool)
    ensures ok <==> (spec_file_type(mode) == S_IFCHR),
{
    mode & S_IFMT == S_IFCHR
}

pub fn is_blk(mode: u32) -> (ok: bool)
    ensures ok <==> (spec_file_type(mode) == S_IFBLK),
{
    mode & S_IFMT == S_IFBLK
}

pub fn is_fifo(mode: u32) -> (ok: bool)
    ensures ok <==> (spec_file_type(mode) == S_IFIFO),
{
    mode & S_IFMT == S_IFIFO
}

pub fn is_sock(mode: u32) -> (ok: bool)
    ensures ok <==> (spec_file_type(mode) == S_IFSOCK),
{
    mode & S_IFMT == S_IFSOCK
}

pub fn dtype_of(mode: u32) -> (dt: u8)
    ensures
        (spec_file_type(mode) == S_IFREG) <==> (dt == 8u8),
        (spec_file_type(mode) == S_IFDIR) <==> (dt == 4u8),
        (spec_file_type(mode) == S_IFLNK) <==> (dt == 10u8),
        (spec_file_type(mode) == S_IFCHR) <==> (dt == 2u8),
        (spec_file_type(mode) == S_IFBLK) <==> (dt == 6u8),
        (spec_file_type(mode) == S_IFIFO) <==> (dt == 1u8),
        (spec_file_type(mode) == S_IFSOCK) <==> (dt == 12u8),
        dt == 0u8 || dt == 1u8 || dt == 2u8 || dt == 4u8 || dt == 6u8 || dt == 8u8 || dt == 10u8 || dt == 12u8,
{
    match mode & S_IFMT {
        S_IFREG => 8,
        S_IFDIR => 4,
        S_IFLNK => 10,
        S_IFCHR => 2,
        S_IFBLK => 6,
        S_IFIFO => 1,
        S_IFSOCK => 12,
        _ => 0,
    }
}

pub fn merge_mode_perms(old_mode: u32, new_perms: u32) -> (res: u32)
    ensures
        spec_file_type(res) == spec_file_type(old_mode),
        spec_mode_perms(res) == spec_mode_perms(new_perms),
{
    let res = (old_mode & S_IFMT) | (new_perms & 0o7777);
    proof {
        assert((res & S_IFMT) == (old_mode & S_IFMT) && (res & 0o7777u32) == (new_perms & 0o7777u32))
            by (bit_vector)
            requires
                res == (((old_mode & 0o170000u32) | (new_perms & 0o7777u32)) as u32);
    }
    res
}

pub open spec fn spec_mkdev(major: u32, minor: u32) -> u32 {
    (major << 8u32) | (minor & 0xffu32) | ((minor & !0xffu32) << 12u32)
}

pub open spec fn spec_dev_major(d: u32) -> u32 {
    (d >> 8u32) & 0xfffu32
}

pub open spec fn spec_dev_minor(d: u32) -> u32 {
    (d & 0xffu32) | ((d >> 12u32) & !0xffu32)
}

pub fn mkdev(major: u32, minor: u32) -> (d: u32)
    ensures
        d == spec_mkdev(major, minor),
        major <= 0xfffu32 && minor <= 0xfffffu32 ==> (
            spec_dev_major(d) == major && spec_dev_minor(d) == minor
        ),
{
    let d = (major << 8) | (minor & 0xff) | ((minor & !0xff) << 12);
    proof {
        assert(major <= 0xfffu32 && minor <= 0xfffffu32 ==> (
            ((d >> 8u32) & 0xfffu32) == major
            && ((d & 0xffu32) | ((d >> 12u32) & !0xffu32)) == minor
        )) by (bit_vector)
            requires
                d == ((((major << 8u32) | (minor & 0xffu32)) | ((minor & !0xffu32) << 12u32)) as u32);
    }
    d
}

pub fn dev_major(d: u32) -> (major: u32)
    ensures
        major == spec_dev_major(d),
        major <= 0xfffu32,
{
    let major = (d >> 8) & 0xfff;
    proof {
        assert(major <= 0xfffu32) by (bit_vector)
            requires major == ((d >> 8u32) & 0xfffu32);
    }
    major
}

pub fn dev_minor(d: u32) -> (minor: u32)
    ensures
        minor == spec_dev_minor(d),
        minor <= 0xfffffu32,
        spec_mkdev(spec_dev_major(d), minor) == d,
{
    let minor = (d & 0xff) | ((d >> 12) & !0xff);
    proof {
        assert(minor <= 0xfffffu32
            && ((((d >> 8u32) & 0xfffu32) << 8u32) | (minor & 0xffu32) | ((minor & !0xffu32) << 12u32)) == d)
            by (bit_vector)
            requires
                minor == (((d & 0xffu32) | ((d >> 12u32) & !0xffu32)) as u32);
    }
    minor
}

pub open spec fn spec_has_suid(mode: u32) -> bool {
    (mode & S_ISUID) != 0
}

pub open spec fn spec_has_sgid(mode: u32) -> bool {
    (mode & S_ISGID) != 0
}

pub open spec fn spec_has_sticky(mode: u32) -> bool {
    (mode & S_ISVTX) != 0
}

pub fn has_suid(mode: u32) -> (ok: bool)
    ensures ok == spec_has_suid(mode),
{
    (mode & S_ISUID) != 0
}

pub fn has_sgid(mode: u32) -> (ok: bool)
    ensures ok == spec_has_sgid(mode),
{
    (mode & S_ISGID) != 0
}

pub fn has_sticky(mode: u32) -> (ok: bool)
    ensures ok == spec_has_sticky(mode),
{
    (mode & S_ISVTX) != 0
}

pub open spec fn spec_dac_bits(mode: u32, is_owner: bool, in_group: bool) -> u32 {
    if is_owner {
        (mode >> 6u32) & 7u32
    } else if in_group {
        (mode >> 3u32) & 7u32
    } else {
        mode & 7u32
    }
}

/// Pure DAC mode permission check (`MAY_READ`/`MAY_WRITE`/`MAY_EXEC`) for owner, group, or other.
pub fn may_access(
    mode: u32,
    file_uid: u32,
    caller_uid: u32,
    caller_in_group: bool,
    mask: u32,
) -> (ok: bool)
    ensures
        ok == ((spec_dac_bits(mode, caller_uid == file_uid, caller_in_group) & mask) == mask),
        mask == 0u32 ==> ok,
        (mask & !7u32) != 0u32 ==> !ok,
{
    let bits = if caller_uid == file_uid {
        (mode >> 6) & 7
    } else if caller_in_group {
        (mode >> 3) & 7
    } else {
        mode & 7
    };
    proof {
        assert(((mode >> 6u32) & 7u32) <= 7u32) by (bit_vector);
        assert(((mode >> 3u32) & 7u32) <= 7u32) by (bit_vector);
        assert((mode & 7u32) <= 7u32) by (bit_vector);
        assert((bits & !7u32) == 0u32) by (bit_vector)
            requires bits <= 7u32;
        assert(((bits & mask) == mask) ==> ((mask & !7u32) == 0u32)) by (bit_vector)
            requires bits <= 7u32;
        assert((bits & 0u32) == 0u32) by (bit_vector);
    }
    (bits & mask) == mask
}

/// Sticky-directory (`S_ISVTX`) deletion check: in a sticky directory, only the directory
/// owner, the victim owner, or `CAP_FOWNER` may unlink or rename out.
pub fn may_delete_sticky_check(
    dir_mode: u32,
    dir_uid: u32,
    victim_uid: u32,
    caller_uid: u32,
    cap_fowner: bool,
) -> (ok: bool)
    ensures
        !spec_has_sticky(dir_mode) ==> ok,
        spec_has_sticky(dir_mode) ==> (ok == (cap_fowner || caller_uid == dir_uid || caller_uid == victim_uid)),
{
    if has_sticky(dir_mode) {
        cap_fowner || caller_uid == dir_uid || caller_uid == victim_uid
    } else {
        true
    }
}

/// Group ID and optional mode override (`S_ISGID`) inherited when creating a child in `dir`.
pub fn inherit_sgid_on_create(
    dir_mode: u32,
    dir_gid: u32,
    caller_gid: u32,
    child_mode: u32,
    is_dir_child: bool,
) -> (res: (u32, Option<u32>))
    ensures
        spec_has_sgid(dir_mode) ==> res.0 == dir_gid,
        !spec_has_sgid(dir_mode) ==> (res.0 == caller_gid && res.1.is_none()),
        (spec_has_sgid(dir_mode) && is_dir_child) ==> res.1 == Some((child_mode | S_ISGID) & 0o7777u32),
        !(spec_has_sgid(dir_mode) && is_dir_child) ==> res.1.is_none(),
        res.1.is_some() ==> ((res.1.unwrap() & !0o7777u32) == 0u32 && spec_has_sgid(res.1.unwrap())),
{
    if has_sgid(dir_mode) {
        let mode = if is_dir_child {
            let m = (child_mode | S_ISGID) & 0o7777;
            proof {
                assert(((m & !0o7777u32) == 0u32) && ((m & 0o2000u32) != 0u32)) by (bit_vector)
                    requires m == (((child_mode | 0o2000u32) & 0o7777u32) as u32);
            }
            Some(m)
        } else {
            None
        };
        (dir_gid, mode)
    } else {
        (caller_gid, None)
    }
}

/// Effective UID/GID computation for `execve` honoring `S_ISUID`/`S_ISGID` unless `MNT_NOSUID`.
pub fn exec_ugid_override(
    mode: u32,
    file_uid: u32,
    file_gid: u32,
    cur_euid: u32,
    cur_egid: u32,
    nosuid: bool,
) -> (res: (u32, u32))
    ensures
        nosuid ==> (res.0 == cur_euid && res.1 == cur_egid),
        !nosuid ==> (
            res.0 == (if spec_has_suid(mode) { file_uid } else { cur_euid })
            && res.1 == (if spec_has_sgid(mode) && (mode & 0o010u32) != 0u32 { file_gid } else { cur_egid })
        ),
{
    if nosuid {
        return (cur_euid, cur_egid);
    }
    let euid = if has_suid(mode) { file_uid } else { cur_euid };
    let egid = if has_sgid(mode) && (mode & 0o010) != 0 { file_gid } else { cur_egid };
    (euid, egid)
}

pub open spec fn spec_is_valid_component(s: Seq<u8>) -> bool {
    1 <= s.len() && s.len() <= NAME_MAX
        && (forall|i: int| 0 <= i < s.len() ==> s[i] != b'/' && s[i] != 0u8)
}

/// Validate a single path component byte slice (non-empty, <= 255 bytes, no '/' or NUL).
pub fn is_valid_component(b: &[u8]) -> (ok: bool)
    ensures
        ok == spec_is_valid_component(b@),
{
    if b.len() == 0 || b.len() > NAME_MAX {
        return false;
    }
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            1 <= b@.len() <= NAME_MAX,
            forall|j: int| 0 <= j < i ==> b@[j] != b'/' && b@[j] != 0u8,
        decreases b@.len() - i,
    {
        if b[i] == b'/' || b[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Check component name byte length against `NAME_MAX` (255).
pub fn check_name_len(name: &str) -> (res: Result<()>)
    ensures
        res.is_ok() || res.unwrap_err() == ENAMETOOLONG,
{
    if name.as_bytes().len() > NAME_MAX {
        Err(ENAMETOOLONG)
    } else {
        Ok(())
    }
}

/// Trim trailing `'/'` bytes, returning the new exclusive end index.
pub fn trim_trailing_slashes_end(b: &[u8]) -> (end: usize)
    ensures
        end <= b@.len(),
        end > 0 ==> b@[end - 1] != b'/',
        forall|i: int| end <= i < b@.len() ==> b@[i] == b'/',
{
    let mut end = b.len();
    while end > 0 && b[end - 1] == b'/'
        invariant
            end <= b@.len(),
            forall|i: int| end <= i < b@.len() ==> b@[i] == b'/',
        decreases end,
    {
        end -= 1;
    }
    end
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParentSplit {
    Empty,
    Root,
    InCwd { name_end: usize },
    AtRoot { name_end: usize },
    Sub { dir_end: usize, name_end: usize },
}

/// Split a path byte slice into parent-directory and final-component byte ranges.
pub fn split_parent_ranges(b: &[u8]) -> (res: ParentSplit)
    ensures
        match res {
            ParentSplit::Empty => b@.len() == 0,
            ParentSplit::Root => b@.len() > 0 && (forall|i: int| 0 <= i < b@.len() ==> b@[i] == b'/'),
            ParentSplit::InCwd { name_end } =>
                0 < name_end && name_end <= b@.len()
                && (forall|i: int| 0 <= i < name_end ==> b@[i] != b'/')
                && (forall|i: int| name_end <= i < b@.len() ==> b@[i] == b'/'),
            ParentSplit::AtRoot { name_end } =>
                1 < name_end && name_end <= b@.len()
                && b@[0] == b'/'
                && (forall|i: int| 1 <= i < name_end ==> b@[i] != b'/')
                && (forall|i: int| name_end <= i < b@.len() ==> b@[i] == b'/'),
            ParentSplit::Sub { dir_end, name_end } =>
                0 < dir_end && dir_end + 1 < name_end && name_end <= b@.len()
                && b@[dir_end as int] == b'/'
                && (forall|i: int| dir_end + 1 <= i < name_end ==> b@[i] != b'/')
                && (forall|i: int| name_end <= i < b@.len() ==> b@[i] == b'/'),
        },
{
    let end = trim_trailing_slashes_end(b);
    if end == 0 {
        return if b.len() > 0 { ParentSplit::Root } else { ParentSplit::Empty };
    }
    let mut i = end;
    while i > 0
        invariant
            0 <= i <= end,
            end > 0 && end <= b@.len(),
            b@[end - 1] != b'/',
            forall|j: int| i <= j < end ==> b@[j] != b'/',
            forall|j: int| end <= j < b@.len() ==> b@[j] == b'/',
        decreases i,
    {
        i -= 1;
        if b[i] == b'/' {
            if i == 0 {
                return ParentSplit::AtRoot { name_end: end };
            } else {
                return ParentSplit::Sub { dir_end: i, name_end: end };
            }
        }
    }
    ParentSplit::InCwd { name_end: end }
}

/// Strip repeated `"./"` prefixes from a byte path, returning the start offset.
pub fn trim_dot_slash_start(b: &[u8]) -> (start: usize)
    ensures
        start <= b@.len(),
        start > 0 ==> b@[start - 1] == b'/',
{
    let mut i: usize = 0;
    while b.len() - i >= 2 && b[i] == b'.' && b[i + 1] == b'/'
        invariant
            i <= b@.len(),
            i > 0 ==> b@[i - 1] == b'/',
        decreases b@.len() - i,
    {
        i += 2;
    }
    i
}

/// Collapse consecutive `'/'` bytes and strip trailing `'/'` (preserving root `"/"`).
pub fn normalize_slashes(b: &[u8]) -> (out: Vec<u8>)
    ensures
        b@.len() == 0 ==> out@.len() == 0,
        b@.len() > 0 ==> out@.len() > 0,
        b@.len() > 0 && b@[0] == b'/' ==> out@[0] == b'/',
        b@.len() > 0 && b@[0] != b'/' ==> out@[0] != b'/',
        forall|i: int| 0 <= i && i + 1 < out@.len() ==> !((#[trigger] out@[i]) == b'/' && out@[i + 1] == b'/'),
        out@.len() > 1 ==> out@[out@.len() - 1] != b'/',
{
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            i == 0 ==> out@.len() == 0,
            i > 0 ==> out@.len() > 0,
            i > 0 && b@[0] == b'/' ==> out@[0] == b'/',
            i > 0 && b@[0] != b'/' ==> out@[0] != b'/',
            forall|k: int| 0 <= k && k + 1 < out@.len() ==> !((#[trigger] out@[k]) == b'/' && out@[k + 1] == b'/'),
            out@.len() <= i,
        decreases b@.len() - i,
    {
        let c = b[i];
        if c == b'/' {
            if out.len() == 0 || out[out.len() - 1] != b'/' {
                out.push(b'/');
            }
        } else {
            out.push(c);
        }
        i += 1;
    }
    if out.len() > 1 && out[out.len() - 1] == b'/' {
        out.pop();
    }
    out
}

/// Overflow-free page count in `[start, min(end, file_size))` for 4 KiB pages.
pub fn allocated_pages_count(start: u64, end: u64, file_size: u64) -> (pages: u64)
    ensures
        start >= (if end < file_size { end } else { file_size }) ==> pages == 0,
{
    let clamped = if end < file_size { end } else { file_size };
    if start >= clamped {
        return 0;
    }
    let first_pg = start / 4096;
    let end_pg = (clamped - 1) / 4096 + 1;
    end_pg - first_pg
}

// ---- verified byte-slice, device, mount-option, idmap, and dcache cores ----------

pub const OVERFLOW_ID: u32 = 65534;
pub const MAX_IDMAP_EXTENTS: usize = 340;
pub const DCACHE_CAP: usize = 4096;
pub const DCACHE_BUCKETS: usize = 512;

pub const FS_KIND_EXT4: u8 = 1;
pub const FS_KIND_TMPFS: u8 = 2;
pub const FS_KIND_RAMFS: u8 = 3;
pub const FS_KIND_OVERLAY: u8 = 4;
pub const FS_KIND_FUSE: u8 = 5;

pub const EXT4_ERR_CONTINUE: u8 = 0;
pub const EXT4_ERR_RO: u8 = 1;
pub const EXT4_ERR_PANIC: u8 = 2;

pub const EXT4_DATA_ORDERED: u8 = 0;
pub const EXT4_DATA_JOURNAL: u8 = 1;
pub const EXT4_DATA_WRITEBACK: u8 = 2;

pub const OVL_REDIRECT_OFF: u8 = 0;
pub const OVL_REDIRECT_ON: u8 = 1;
pub const OVL_REDIRECT_FOLLOW: u8 = 2;
pub const OVL_REDIRECT_NOFOLLOW: u8 = 3;

pub const OVL_XINO_OFF: u8 = 0;
pub const OVL_XINO_ON: u8 = 1;
pub const OVL_XINO_AUTO: u8 = 2;

pub const OVL_VERITY_OFF: u8 = 0;
pub const OVL_VERITY_ON: u8 = 1;
pub const OVL_VERITY_REQUIRE: u8 = 2;

pub fn validate_nsec(ns: Option<u32>) -> (res: Result<()>)
    ensures
        res.is_ok() <==> (ns.is_none() || ns.unwrap() < 1_000_000_000u32),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    match ns {
        Some(v) if v >= 1_000_000_000u32 => Err(EINVAL),
        _ => Ok(()),
    }
}

pub open spec fn spec_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
}

pub fn bytes_eq(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq <==> spec_bytes_eq(a@, b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub fn bytes_eq_range(a: &[u8], s: usize, e: usize, lit: &[u8]) -> (eq: bool)
    requires
        s <= e <= a@.len(),
    ensures
        eq <==> spec_bytes_eq(a@.subrange(s as int, e as int), lit@),
{
    let len = e - s;
    if len != lit.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            s + len == e <= a@.len(),
            len == lit@.len(),
            forall|j: int| 0 <= j < i ==> a@[s + j] == lit@[j],
        decreases len - i,
    {
        if a[s + i] != lit[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < len implies a@.subrange(s as int, e as int)[j] == lit@[j] by {
            assert(a@.subrange(s as int, e as int)[j] == a@[s + j]);
        };
    }
    true
}

pub fn bytes_starts_with_range(a: &[u8], s: usize, e: usize, pfx: &[u8]) -> (ok: bool)
    requires
        s <= e <= a@.len(),
    ensures
        ok ==> (e - s >= pfx@.len() && spec_bytes_eq(a@.subrange(s as int, (s + pfx@.len()) as int), pfx@)),
{
    if e - s < pfx.len() {
        return false;
    }
    bytes_eq_range(a, s, s + pfx.len(), pfx)
}

fn is_ascii_ws(c: u8) -> (ok: bool) {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

pub fn trim_range(b: &[u8], s: usize, e: usize) -> (res: (usize, usize))
    requires
        s <= e <= b@.len(),
    ensures
        s <= res.0 <= res.1 <= e,
{
    let mut lo = s;
    let mut hi = e;
    while lo < hi && is_ascii_ws(b[lo])
        invariant
            s <= lo <= hi <= e <= b@.len(),
        decreases hi - lo,
    {
        lo += 1;
    }
    while hi > lo && is_ascii_ws(b[hi - 1])
        invariant
            s <= lo <= hi <= e <= b@.len(),
        decreases hi - lo,
    {
        hi -= 1;
    }
    (lo, hi)
}

pub fn parse_dec_u64_range(b: &[u8], s: usize, e: usize) -> (res: Option<u64>)
    requires
        s <= e <= b@.len(),
    ensures
        s == e ==> res.is_none(),
{
    if s >= e {
        return None;
    }
    let mut val: u64 = 0;
    let mut i = s;
    while i < e
        invariant s <= i <= e <= b@.len(),
        decreases e - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            return None;
        }
        let d = (c - b'0') as u64;
        val = match val.checked_mul(10) {
            Some(v) => match v.checked_add(d) {
                Some(sum) => sum,
                None => return None,
            },
            None => return None,
        };
        i += 1;
    }
    Some(val)
}

pub fn parse_dec_u32_range(b: &[u8], s: usize, e: usize) -> (res: Option<u32>)
    requires
        s <= e <= b@.len(),
    ensures
        s == e ==> res.is_none(),
{
    match parse_dec_u64_range(b, s, e) {
        Some(v) if v <= (u32::MAX as u64) => Some(v as u32),
        _ => None,
    }
}

pub fn parse_oct_u32_range(b: &[u8], s: usize, e: usize) -> (res: Option<u32>)
    requires
        s <= e <= b@.len(),
    ensures
        s == e ==> res.is_none(),
        res.is_some() ==> res.unwrap() <= 0o177777u32,
{
    if s >= e {
        return None;
    }
    let mut val: u32 = 0;
    let mut i = s;
    while i < e
        invariant
            s <= i <= e <= b@.len(),
            val <= 0o177777u32,
        decreases e - i,
    {
        let c = b[i];
        if c < b'0' || c > b'7' {
            return None;
        }
        let d = (c - b'0') as u32;
        if val > (0o177777u32 / 8u32) {
            return None;
        }
        let next = val * 8 + d;
        if next > 0o177777u32 {
            return None;
        }
        val = next;
        i += 1;
    }
    Some(val)
}

/// The mount index stat_of_file() gives a pidfd: past any mount table.
pub const PIDFS_MNT: usize = 0x100004;
/// pidfs's st_dev, for a pidfd (mount_dev() of PIDFS_MNT, 0x800 + PIDFS_MNT)
/// and for a mount of a pidfd alike: Linux has one pidfs superblock.
pub const PIDFS_DEV: u64 = 0x100804;

pub fn source_dev(source: &str, mnt: usize) -> u64 {
    let b = source.as_bytes();
    let len = b.len();
    if bytes_starts_with_range(b, 0, len, b"/dev/vd") && len == 8 {
        let c = b[7];
        if c >= b'a' && c <= b'z' {
            return mkdev(254, 16 * ((c - b'a') as u32)) as u64;
        }
    } else if bytes_starts_with_range(b, 0, len, b"/dev/loop") && len > 9 {
        if let Some(idx) = parse_dec_u32_range(b, 9, len) {
            return mkdev(7, idx) as u64;
        }
    } else if bytes_eq_range(b, 0, len, b"/dev/zram0") {
        return mkdev(252, 0) as u64;
    }
    0x800u64.saturating_add(mnt as u64)
}

pub fn is_dcache_skip_fs(name: &str) -> bool {
    let b = name.as_bytes();
    let len = b.len();
    bytes_eq_range(b, 0, len, b"proc")
        || bytes_eq_range(b, 0, len, b"devpts")
        || bytes_eq_range(b, 0, len, b"sysfs")
        || bytes_eq_range(b, 0, len, b"cgroup2")
        || bytes_eq_range(b, 0, len, b"tracefs")
        || bytes_eq_range(b, 0, len, b"debugfs")
        || bytes_eq_range(b, 0, len, b"bpf")
        || bytes_eq_range(b, 0, len, b"securityfs")
        || bytes_eq_range(b, 0, len, b"magicfd")
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct MountOpts {
    pub fs_kind: u8,
    pub set_flags: u32,
    pub clr_flags: u32,
    pub size_bytes: Option<u64>,
    pub size_pct: Option<u8>,
    pub nr_blocks: Option<u64>,
    pub nr_inodes: Option<u64>,
    pub mode: Option<u32>,
    pub uid: Option<u32>,
    pub gid: Option<u32>,
    pub errors_mode: u8,
    pub data_mode: u8,
    pub nobarrier: bool,
    pub discard: bool,
    pub acl: bool,
    pub user_xattr: bool,
    pub buffered_iomap: bool,
    pub journal_async_commit: bool,
    pub commit_secs: Option<u64>,
    pub has_lowerdir: bool,
    pub has_upperdir: bool,
    pub has_workdir: bool,
    pub ovl_redirect_dir: u8,
    pub ovl_index: Option<bool>,
    pub ovl_metacopy: Option<bool>,
    pub ovl_xino: u8,
    pub ovl_volatile: bool,
    pub ovl_verity: u8,
    pub fuse_fd: Option<i32>,
    pub fuse_rootmode: Option<u32>,
    pub fuse_user_id: Option<u32>,
    pub fuse_group_id: Option<u32>,
    pub fuse_allow_other: bool,
    pub fuse_default_permissions: bool,
    pub fuse_max_read: Option<u32>,
    pub fuse_blksize: Option<u32>,
}

fn parse_tmpfs_size_opt(b: &[u8], vs: usize, ve: usize) -> (res: Result<(Option<u64>, Option<u8>)>)
    requires
        vs <= ve <= b@.len(),
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if vs >= ve {
        return Err(EINVAL);
    }
    let last = b[ve - 1];
    if last == b'%' {
        let Some(pct) = parse_dec_u64_range(b, vs, ve - 1) else {
            return Err(EINVAL);
        };
        if pct > 100 {
            return Err(EINVAL);
        }
        return Ok((None, Some(pct as u8)));
    }
    let (num_end, mult): (usize, u64) = if last == b'k' || last == b'K' {
        (ve - 1, 1024u64)
    } else if last == b'm' || last == b'M' {
        (ve - 1, 1024u64 * 1024u64)
    } else if last == b'g' || last == b'G' {
        (ve - 1, 1024u64 * 1024u64 * 1024u64)
    } else {
        (ve, 1u64)
    };
    let Some(n) = parse_dec_u64_range(b, vs, num_end) else {
        return Err(EINVAL);
    };
    match n.checked_mul(mult) {
        Some(total) => Ok((Some(total), None)),
        None => Err(EINVAL),
    }
}

fn apply_generic_mount_opt(mo: &mut MountOpts, b: &[u8], ks: usize, ke: usize, has_val: bool) -> bool
    requires
        ks <= ke <= b@.len(),
{
    if has_val {
        return false;
    }
    if bytes_eq_range(b, ks, ke, b"ro") {
        mo.set_flags |= MNT_RDONLY;
        mo.clr_flags &= !MNT_RDONLY;
        true
    } else if bytes_eq_range(b, ks, ke, b"rw") {
        mo.clr_flags |= MNT_RDONLY;
        mo.set_flags &= !MNT_RDONLY;
        true
    } else if bytes_eq_range(b, ks, ke, b"nosuid") {
        mo.set_flags |= MNT_NOSUID;
        mo.clr_flags &= !MNT_NOSUID;
        true
    } else if bytes_eq_range(b, ks, ke, b"suid") {
        mo.clr_flags |= MNT_NOSUID;
        mo.set_flags &= !MNT_NOSUID;
        true
    } else if bytes_eq_range(b, ks, ke, b"nodev") {
        mo.set_flags |= MNT_NODEV;
        mo.clr_flags &= !MNT_NODEV;
        true
    } else if bytes_eq_range(b, ks, ke, b"dev") {
        mo.clr_flags |= MNT_NODEV;
        mo.set_flags &= !MNT_NODEV;
        true
    } else if bytes_eq_range(b, ks, ke, b"noexec") {
        mo.set_flags |= MNT_NOEXEC;
        mo.clr_flags &= !MNT_NOEXEC;
        true
    } else if bytes_eq_range(b, ks, ke, b"exec") {
        mo.clr_flags |= MNT_NOEXEC;
        mo.set_flags &= !MNT_NOEXEC;
        true
    } else if bytes_eq_range(b, ks, ke, b"sync") {
        mo.set_flags |= MNT_SYNCHRONOUS;
        mo.clr_flags &= !MNT_SYNCHRONOUS;
        true
    } else if bytes_eq_range(b, ks, ke, b"async") {
        mo.clr_flags |= MNT_SYNCHRONOUS;
        mo.set_flags &= !MNT_SYNCHRONOUS;
        true
    } else if bytes_eq_range(b, ks, ke, b"noatime") {
        mo.set_flags |= MNT_NOATIME;
        mo.set_flags &= !MNT_RELATIME;
        mo.clr_flags |= MNT_RELATIME;
        true
    } else if bytes_eq_range(b, ks, ke, b"atime") {
        mo.clr_flags |= MNT_NOATIME;
        mo.set_flags &= !MNT_NOATIME;
        true
    } else if bytes_eq_range(b, ks, ke, b"nodiratime") {
        mo.set_flags |= MNT_NODIRATIME;
        mo.clr_flags &= !MNT_NODIRATIME;
        true
    } else if bytes_eq_range(b, ks, ke, b"diratime") {
        mo.clr_flags |= MNT_NODIRATIME;
        mo.set_flags &= !MNT_NODIRATIME;
        true
    } else if bytes_eq_range(b, ks, ke, b"relatime") {
        mo.set_flags |= MNT_RELATIME;
        mo.set_flags &= !MNT_NOATIME;
        mo.clr_flags |= MNT_NOATIME;
        true
    } else if bytes_eq_range(b, ks, ke, b"strictatime") {
        mo.clr_flags |= MNT_RELATIME | MNT_NOATIME;
        mo.set_flags &= !(MNT_RELATIME | MNT_NOATIME);
        true
    } else if bytes_eq_range(b, ks, ke, b"nosymfollow") {
        mo.set_flags |= MNT_NOSYMFOLLOW;
        mo.clr_flags &= !MNT_NOSYMFOLLOW;
        true
    } else if bytes_eq_range(b, ks, ke, b"symfollow") {
        mo.clr_flags |= MNT_NOSYMFOLLOW;
        mo.set_flags &= !MNT_NOSYMFOLLOW;
        true
    } else if bytes_eq_range(b, ks, ke, b"defaults") {
        true
    } else {
        false
    }
}

/// Verified mount-option parser for `ext4`, `tmpfs`, `ramfs`, `overlay`, and `fuse`.
/// Rejects unknown or malformed keys/values with `EINVAL`.
pub fn parse_mount_opts(fstype: &str, opts: &str) -> (res: Result<MountOpts>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
        res.is_ok() ==> !(res.unwrap().fs_kind == FS_KIND_EXT4
            && res.unwrap().buffered_iomap
            && res.unwrap().data_mode == EXT4_DATA_JOURNAL),
{
    let fb = fstype.as_bytes();
    let flen = fb.len();
    let fs_kind = if bytes_eq_range(fb, 0, flen, b"ext4") {
        FS_KIND_EXT4
    } else if bytes_eq_range(fb, 0, flen, b"tmpfs") {
        FS_KIND_TMPFS
    } else if bytes_eq_range(fb, 0, flen, b"ramfs") {
        FS_KIND_RAMFS
    } else if bytes_eq_range(fb, 0, flen, b"overlay") {
        FS_KIND_OVERLAY
    } else if bytes_eq_range(fb, 0, flen, b"fuse")
        || (bytes_starts_with_range(fb, 0, flen, b"fuse.") && flen > 5)
    {
        FS_KIND_FUSE
    } else {
        return Err(EINVAL);
    };

    let mut mo = MountOpts {
        fs_kind,
        set_flags: 0,
        clr_flags: 0,
        size_bytes: None,
        size_pct: None,
        nr_blocks: None,
        nr_inodes: None,
        mode: None,
        uid: None,
        gid: None,
        errors_mode: EXT4_ERR_CONTINUE,
        data_mode: EXT4_DATA_ORDERED,
        nobarrier: false,
        discard: false,
        acl: false,
        user_xattr: false,
        buffered_iomap: false,
        journal_async_commit: false,
        commit_secs: None,
        has_lowerdir: false,
        has_upperdir: false,
        has_workdir: false,
        ovl_redirect_dir: OVL_REDIRECT_OFF,
        ovl_index: None,
        ovl_metacopy: None,
        ovl_xino: OVL_XINO_OFF,
        ovl_volatile: false,
        ovl_verity: OVL_VERITY_OFF,
        fuse_fd: None,
        fuse_rootmode: None,
        fuse_user_id: None,
        fuse_group_id: None,
        fuse_allow_other: false,
        fuse_default_permissions: false,
        fuse_max_read: None,
        fuse_blksize: None,
    };

    let ob = opts.as_bytes();
    let olen = ob.len();
    let mut pos: usize = 0;
    while pos < olen
        invariant
            0 <= pos <= olen,
            olen == ob@.len(),
        decreases olen - pos,
    {
        let mut next = pos;
        while next < olen && ob[next] != b','
            invariant
                pos <= next <= olen,
                olen == ob@.len(),
            decreases olen - next,
        {
            next += 1;
        }
        let (ts, te) = trim_range(ob, pos, next);
        pos = if next < olen { next + 1 } else { olen };
        if ts >= te {
            continue;
        }

        let mut eq_idx: Option<usize> = None;
        let mut k = ts;
        while k < te
            invariant
                ts <= k <= te <= olen,
                olen == ob@.len(),
                eq_idx.is_some() ==> (ts <= eq_idx.unwrap() < k),
            decreases te - k,
        {
            if eq_idx.is_none() && ob[k] == b'=' {
                eq_idx = Some(k);
            }
            k += 1;
        }
        let (ks, ke, has_val, vs, ve) = match eq_idx {
            Some(eq) => (ts, eq, true, eq + 1, te),
            None => (ts, te, false, te, te),
        };
        if ks >= ke {
            return Err(EINVAL);
        }
        if apply_generic_mount_opt(&mut mo, ob, ks, ke, has_val) {
            continue;
        }

        if fs_kind == FS_KIND_EXT4 {
            if bytes_eq_range(ob, ks, ke, b"errors") {
                if !has_val { return Err(EINVAL); }
                if bytes_eq_range(ob, vs, ve, b"continue") {
                    mo.errors_mode = EXT4_ERR_CONTINUE;
                } else if bytes_eq_range(ob, vs, ve, b"remount-ro") {
                    mo.errors_mode = EXT4_ERR_RO;
                } else if bytes_eq_range(ob, vs, ve, b"panic") {
                    mo.errors_mode = EXT4_ERR_PANIC;
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"data") {
                if !has_val { return Err(EINVAL); }
                if bytes_eq_range(ob, vs, ve, b"ordered") {
                    mo.data_mode = EXT4_DATA_ORDERED;
                } else if bytes_eq_range(ob, vs, ve, b"journal") {
                    mo.data_mode = EXT4_DATA_JOURNAL;
                } else if bytes_eq_range(ob, vs, ve, b"writeback") {
                    mo.data_mode = EXT4_DATA_WRITEBACK;
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"barrier") {
                if !has_val || bytes_eq_range(ob, vs, ve, b"1") {
                    mo.nobarrier = false;
                } else if bytes_eq_range(ob, vs, ve, b"0") {
                    mo.nobarrier = true;
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"nobarrier") && !has_val {
                mo.nobarrier = true;
            } else if bytes_eq_range(ob, ks, ke, b"discard") && !has_val {
                mo.discard = true;
            } else if bytes_eq_range(ob, ks, ke, b"nodiscard") && !has_val {
                mo.discard = false;
            } else if bytes_eq_range(ob, ks, ke, b"acl") && !has_val {
                mo.acl = true;
            } else if bytes_eq_range(ob, ks, ke, b"noacl") && !has_val {
                mo.acl = false;
            } else if bytes_eq_range(ob, ks, ke, b"user_xattr") && !has_val {
                mo.user_xattr = true;
            } else if bytes_eq_range(ob, ks, ke, b"nouser_xattr") && !has_val {
                mo.user_xattr = false;
            } else if bytes_eq_range(ob, ks, ke, b"buffered_iomap") && !has_val {
                mo.buffered_iomap = true;
            } else if bytes_eq_range(ob, ks, ke, b"nobuffered_iomap") && !has_val {
                mo.buffered_iomap = false;
            } else if bytes_eq_range(ob, ks, ke, b"journal_async_commit") && !has_val {
                mo.journal_async_commit = true;
            } else if bytes_eq_range(ob, ks, ke, b"nojournal_async_commit") && !has_val {
                mo.journal_async_commit = false;
            } else if bytes_eq_range(ob, ks, ke, b"commit") && has_val {
                let Some(c) = parse_dec_u64_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.commit_secs = Some(c);
            } else if (bytes_eq_range(ob, ks, ke, b"noload")
                || bytes_eq_range(ob, ks, ke, b"norecovery")
                || bytes_eq_range(ob, ks, ke, b"journal_checksum")
                || bytes_eq_range(ob, ks, ke, b"nojournal_checksum")
                || bytes_eq_range(ob, ks, ke, b"noauto_da_alloc")
                || bytes_eq_range(ob, ks, ke, b"auto_da_alloc")
                || bytes_eq_range(ob, ks, ke, b"dioread_lock")
                || bytes_eq_range(ob, ks, ke, b"dioread_nolock")
                || bytes_eq_range(ob, ks, ke, b"delalloc")
                || bytes_eq_range(ob, ks, ke, b"nodelalloc")
                || bytes_eq_range(ob, ks, ke, b"init_itable")
                || bytes_eq_range(ob, ks, ke, b"noinit_itable"))
                && !has_val
            {
                // accepted ext4 boolean flags
            } else if (bytes_eq_range(ob, ks, ke, b"resuid")
                || bytes_eq_range(ob, ks, ke, b"resgid")
                || bytes_eq_range(ob, ks, ke, b"inode_readahead_blks"))
                && has_val
            {
                if parse_dec_u32_range(ob, vs, ve).is_none() { return Err(EINVAL); }
            } else if (bytes_eq_range(ob, ks, ke, b"sb")
                || bytes_eq_range(ob, ks, ke, b"stripe"))
                && has_val
            {
                if parse_dec_u64_range(ob, vs, ve).is_none() { return Err(EINVAL); }
            } else {
                return Err(EINVAL);
            }
        } else if fs_kind == FS_KIND_TMPFS || fs_kind == FS_KIND_RAMFS {
            if bytes_eq_range(ob, ks, ke, b"size") && has_val {
                let (sb, sp) = parse_tmpfs_size_opt(ob, vs, ve)?;
                mo.size_bytes = sb;
                mo.size_pct = sp;
            } else if bytes_eq_range(ob, ks, ke, b"mode") && has_val {
                let Some(m) = parse_oct_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                if m > 0o7777u32 {
                    return Err(EINVAL);
                }
                mo.mode = Some(m);
            } else if bytes_eq_range(ob, ks, ke, b"uid") && has_val {
                let Some(u) = parse_dec_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.uid = Some(u);
            } else if bytes_eq_range(ob, ks, ke, b"gid") && has_val {
                let Some(g) = parse_dec_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.gid = Some(g);
            } else if fs_kind == FS_KIND_TMPFS && bytes_eq_range(ob, ks, ke, b"nr_blocks") && has_val {
                let Some(n) = parse_dec_u64_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.nr_blocks = Some(n);
            } else if fs_kind == FS_KIND_TMPFS && bytes_eq_range(ob, ks, ke, b"nr_inodes") && has_val {
                let Some(n) = parse_dec_u64_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.nr_inodes = Some(n);
            } else if fs_kind == FS_KIND_TMPFS && bytes_eq_range(ob, ks, ke, b"huge") && has_val {
                if !(bytes_eq_range(ob, vs, ve, b"never")
                    || bytes_eq_range(ob, vs, ve, b"always")
                    || bytes_eq_range(ob, vs, ve, b"within_size")
                    || bytes_eq_range(ob, vs, ve, b"advise")
                    || bytes_eq_range(ob, vs, ve, b"deny")
                    || bytes_eq_range(ob, vs, ve, b"force"))
                {
                    return Err(EINVAL);
                }
            } else {
                return Err(EINVAL);
            }
        } else if fs_kind == FS_KIND_OVERLAY {
            if bytes_eq_range(ob, ks, ke, b"lowerdir") && has_val && vs < ve {
                mo.has_lowerdir = true;
            } else if bytes_eq_range(ob, ks, ke, b"upperdir") && has_val && vs < ve {
                mo.has_upperdir = true;
            } else if bytes_eq_range(ob, ks, ke, b"workdir") && has_val && vs < ve {
                mo.has_workdir = true;
            } else if bytes_eq_range(ob, ks, ke, b"redirect_dir") && !has_val {
                mo.ovl_redirect_dir = OVL_REDIRECT_ON;
            } else if bytes_eq_range(ob, ks, ke, b"redirect_dir") && has_val {
                if bytes_eq_range(ob, vs, ve, b"off") {
                    mo.ovl_redirect_dir = OVL_REDIRECT_OFF;
                } else if bytes_eq_range(ob, vs, ve, b"on") {
                    mo.ovl_redirect_dir = OVL_REDIRECT_ON;
                } else if bytes_eq_range(ob, vs, ve, b"follow") {
                    mo.ovl_redirect_dir = OVL_REDIRECT_FOLLOW;
                } else if bytes_eq_range(ob, vs, ve, b"nofollow") {
                    mo.ovl_redirect_dir = OVL_REDIRECT_NOFOLLOW;
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"index") && has_val {
                if bytes_eq_range(ob, vs, ve, b"on") {
                    mo.ovl_index = Some(true);
                } else if bytes_eq_range(ob, vs, ve, b"off") {
                    mo.ovl_index = Some(false);
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"metacopy") && !has_val {
                mo.ovl_metacopy = Some(true);
            } else if bytes_eq_range(ob, ks, ke, b"metacopy") && has_val {
                if bytes_eq_range(ob, vs, ve, b"on") {
                    mo.ovl_metacopy = Some(true);
                } else if bytes_eq_range(ob, vs, ve, b"off") {
                    mo.ovl_metacopy = Some(false);
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"xino") && has_val {
                if bytes_eq_range(ob, vs, ve, b"off") {
                    mo.ovl_xino = OVL_XINO_OFF;
                } else if bytes_eq_range(ob, vs, ve, b"on") {
                    mo.ovl_xino = OVL_XINO_ON;
                } else if bytes_eq_range(ob, vs, ve, b"auto") {
                    mo.ovl_xino = OVL_XINO_AUTO;
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"verity") && has_val {
                if bytes_eq_range(ob, vs, ve, b"off") {
                    mo.ovl_verity = OVL_VERITY_OFF;
                } else if bytes_eq_range(ob, vs, ve, b"on") {
                    mo.ovl_verity = OVL_VERITY_ON;
                } else if bytes_eq_range(ob, vs, ve, b"require") {
                    mo.ovl_verity = OVL_VERITY_REQUIRE;
                } else {
                    return Err(EINVAL);
                }
            } else if bytes_eq_range(ob, ks, ke, b"volatile") && !has_val {
                mo.ovl_volatile = true;
            } else if bytes_eq_range(ob, ks, ke, b"userxattr") && !has_val {
                mo.user_xattr = true;
            } else {
                return Err(EINVAL);
            }
        } else {
            // FS_KIND_FUSE
            if bytes_eq_range(ob, ks, ke, b"fd") && has_val {
                let Some(fd_u) = parse_dec_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                if fd_u > (i32::MAX as u32) {
                    return Err(EINVAL);
                }
                mo.fuse_fd = Some(fd_u as i32);
            } else if bytes_eq_range(ob, ks, ke, b"rootmode") && has_val {
                let Some(rm) = parse_oct_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.fuse_rootmode = Some(rm);
            } else if bytes_eq_range(ob, ks, ke, b"user_id") && has_val {
                let Some(u) = parse_dec_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.fuse_user_id = Some(u);
            } else if bytes_eq_range(ob, ks, ke, b"group_id") && has_val {
                let Some(g) = parse_dec_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.fuse_group_id = Some(g);
            } else if bytes_eq_range(ob, ks, ke, b"allow_other") && !has_val {
                mo.fuse_allow_other = true;
            } else if bytes_eq_range(ob, ks, ke, b"allow_root") && !has_val {
                mo.fuse_allow_other = true;
            } else if bytes_eq_range(ob, ks, ke, b"default_permissions") && !has_val {
                mo.fuse_default_permissions = true;
            } else if bytes_eq_range(ob, ks, ke, b"max_read") && has_val {
                let Some(mr) = parse_dec_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.fuse_max_read = Some(mr);
            } else if bytes_eq_range(ob, ks, ke, b"blksize") && has_val {
                let Some(bs) = parse_dec_u32_range(ob, vs, ve) else { return Err(EINVAL); };
                mo.fuse_blksize = Some(bs);
            } else if (bytes_eq_range(ob, ks, ke, b"subtype") || bytes_eq_range(ob, ks, ke, b"fsname"))
                && has_val && vs < ve
            {
                // accepted FUSE metadata strings
            } else if bytes_eq_range(ob, ks, ke, b"blkdev") && !has_val {
                // accepted FUSE flag
            } else {
                return Err(EINVAL);
            }
        }
    }
    if mo.fs_kind == FS_KIND_EXT4 && mo.buffered_iomap && mo.data_mode == EXT4_DATA_JOURNAL {
        return Err(EINVAL);
    }
    Ok(mo)
}

// ---- verified IdMap ---------------------------------------------------------------

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct IdMapRange {
    pub user_base: u32,
    pub fs_base: u32,
    pub count: u32,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct IdMap {
    pub uids: Vec<IdMapRange>,
    pub gids: Vec<IdMapRange>,
}

pub open spec fn spec_range_valid(r: IdMapRange) -> bool {
    r.count > 0u32
        && (r.user_base as u64) + (r.count as u64) <= (u32::MAX as u64)
        && (r.fs_base as u64) + (r.count as u64) <= (u32::MAX as u64)
}

pub open spec fn spec_ranges_disjoint(r1: IdMapRange, r2: IdMapRange) -> bool {
    ((r1.user_base as u64) + (r1.count as u64) <= (r2.user_base as u64)
        || (r2.user_base as u64) + (r2.count as u64) <= (r1.user_base as u64))
    && ((r1.fs_base as u64) + (r1.count as u64) <= (r2.fs_base as u64)
        || (r2.fs_base as u64) + (r2.count as u64) <= (r1.fs_base as u64))
}

pub open spec fn spec_idmap_list_wf(s: Seq<IdMapRange>) -> bool {
    s.len() <= MAX_IDMAP_EXTENTS
        && (forall|i: int| 0 <= i < s.len() ==> spec_range_valid(#[trigger] s[i]))
        && (forall|i: int, j: int| 0 <= i < j < s.len() ==> spec_ranges_disjoint(#[trigger] s[i], #[trigger] s[j]))
}

pub open spec fn spec_idmap_to_user_from(s: Seq<IdMapRange>, fs_id: u32, idx: int) -> Option<u32>
    decreases (if 0 <= idx && idx <= s.len() { s.len() - idx } else { 0 }),
{
    if idx < 0 || idx >= s.len() {
        None
    } else {
        let r = s[idx];
        if r.fs_base <= fs_id && (fs_id - r.fs_base) < r.count {
            let off = fs_id - r.fs_base;
            if (r.user_base as u64) + (off as u64) <= (u32::MAX as u64) {
                Some((r.user_base + off) as u32)
            } else {
                None
            }
        } else {
            spec_idmap_to_user_from(s, fs_id, idx + 1)
        }
    }
}

pub open spec fn spec_idmap_from_user_from(s: Seq<IdMapRange>, user_id: u32, idx: int) -> Option<u32>
    decreases (if 0 <= idx && idx <= s.len() { s.len() - idx } else { 0 }),
{
    if idx < 0 || idx >= s.len() {
        None
    } else {
        let r = s[idx];
        if r.user_base <= user_id && (user_id - r.user_base) < r.count {
            let off = user_id - r.user_base;
            if (r.fs_base as u64) + (off as u64) <= (u32::MAX as u64) {
                Some((r.fs_base + off) as u32)
            } else {
                None
            }
        } else {
            spec_idmap_from_user_from(s, user_id, idx + 1)
        }
    }
}

pub fn idmap_to_user(ranges: &[IdMapRange], fs_id: u32) -> (res: Option<u32>)
    ensures
        res == spec_idmap_to_user_from(ranges@, fs_id, 0),
{
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            0 <= i <= ranges@.len(),
            spec_idmap_to_user_from(ranges@, fs_id, 0) == spec_idmap_to_user_from(ranges@, fs_id, i as int),
        decreases ranges@.len() - i,
    {
        let r = ranges[i];
        if r.fs_base <= fs_id && fs_id - r.fs_base < r.count {
            let off = fs_id - r.fs_base;
            return r.user_base.checked_add(off);
        }
        i += 1;
    }
    None
}

pub fn idmap_from_user(ranges: &[IdMapRange], user_id: u32) -> (res: Option<u32>)
    ensures
        res == spec_idmap_from_user_from(ranges@, user_id, 0),
{
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            0 <= i <= ranges@.len(),
            spec_idmap_from_user_from(ranges@, user_id, 0) == spec_idmap_from_user_from(ranges@, user_id, i as int),
        decreases ranges@.len() - i,
    {
        let r = ranges[i];
        if r.user_base <= user_id && user_id - r.user_base < r.count {
            let off = user_id - r.user_base;
            return r.fs_base.checked_add(off);
        }
        i += 1;
    }
    None
}

proof fn lemma_idmap_to_user_match(s: Seq<IdMapRange>, fs_id: u32, idx: int, k: int)
    requires
        spec_idmap_list_wf(s),
        0 <= idx <= k < s.len(),
        s[k].fs_base <= fs_id && (fs_id - s[k].fs_base) < s[k].count,
    ensures
        spec_idmap_to_user_from(s, fs_id, idx) == Some((s[k].user_base + (fs_id - s[k].fs_base)) as u32),
    decreases k - idx,
{
    if idx < k {
        assert(spec_ranges_disjoint(s[idx], s[k]));
        assert(!(s[idx].fs_base <= fs_id && (fs_id - s[idx].fs_base) < s[idx].count));
        lemma_idmap_to_user_match(s, fs_id, idx + 1, k);
    } else {
        assert(spec_range_valid(s[k]));
    }
}

proof fn lemma_idmap_from_user_match(s: Seq<IdMapRange>, user_id: u32, idx: int, k: int)
    requires
        spec_idmap_list_wf(s),
        0 <= idx <= k < s.len(),
        s[k].user_base <= user_id && (user_id - s[k].user_base) < s[k].count,
    ensures
        spec_idmap_from_user_from(s, user_id, idx) == Some((s[k].fs_base + (user_id - s[k].user_base)) as u32),
    decreases k - idx,
{
    if idx < k {
        assert(spec_ranges_disjoint(s[idx], s[k]));
        assert(!(s[idx].user_base <= user_id && (user_id - s[idx].user_base) < s[idx].count));
        lemma_idmap_from_user_match(s, user_id, idx + 1, k);
    } else {
        assert(spec_range_valid(s[k]));
    }
}

proof fn lemma_idmap_to_from_step(s: Seq<IdMapRange>, fs_id: u32, u: u32, idx: int)
    requires
        spec_idmap_list_wf(s),
        0 <= idx <= s.len(),
        spec_idmap_to_user_from(s, fs_id, idx) == Some(u),
    ensures
        spec_idmap_from_user_from(s, u, 0) == Some(fs_id),
    decreases s.len() - idx,
{
    if idx < s.len() {
        let r = s[idx];
        if r.fs_base <= fs_id && (fs_id - r.fs_base) < r.count {
            assert(spec_range_valid(r));
            let off = fs_id - r.fs_base;
            assert(u == (r.user_base + off) as u32);
            lemma_idmap_from_user_match(s, u, 0, idx);
        } else {
            lemma_idmap_to_from_step(s, fs_id, u, idx + 1);
        }
    }
}

pub proof fn lemma_idmap_roundtrip(s: Seq<IdMapRange>, fs_id: u32, u: u32)
    requires
        spec_idmap_list_wf(s),
        spec_idmap_to_user_from(s, fs_id, 0) == Some(u),
    ensures
        spec_idmap_from_user_from(s, u, 0) == Some(fs_id),
{
    lemma_idmap_to_from_step(s, fs_id, u, 0);
}

fn validate_idmap_ranges(ranges: &[IdMapRange]) -> (res: Result<()>)
    ensures
        res.is_ok() <==> spec_idmap_list_wf(ranges@),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if ranges.len() > MAX_IDMAP_EXTENTS {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            0 <= i <= ranges@.len(),
            ranges@.len() <= MAX_IDMAP_EXTENTS,
            forall|a: int| 0 <= a < i ==> spec_range_valid(#[trigger] ranges@[a]),
            forall|a: int, b: int| 0 <= a < b < i ==> spec_ranges_disjoint(#[trigger] ranges@[a], #[trigger] ranges@[b]),
        decreases ranges@.len() - i,
    {
        let r = ranges[i];
        if r.count == 0
            || (r.user_base as u64) + (r.count as u64) > (u32::MAX as u64)
            || (r.fs_base as u64) + (r.count as u64) > (u32::MAX as u64)
        {
            return Err(EINVAL);
        }
        let mut j: usize = 0;
        while j < i
            invariant
                0 <= j <= i < ranges@.len(),
                spec_range_valid(r),
                r == ranges@[i as int],
                forall|a: int| 0 <= a < i ==> spec_range_valid(#[trigger] ranges@[a]),
                forall|a: int| 0 <= a < j ==> spec_ranges_disjoint(#[trigger] ranges@[a], ranges@[i as int]),
            decreases i - j,
        {
            let o = ranges[j];
            let u_disj = (o.user_base as u64) + (o.count as u64) <= (r.user_base as u64)
                || (r.user_base as u64) + (r.count as u64) <= (o.user_base as u64);
            let f_disj = (o.fs_base as u64) + (o.count as u64) <= (r.fs_base as u64)
                || (r.fs_base as u64) + (r.count as u64) <= (o.fs_base as u64);
            if !u_disj || !f_disj {
                return Err(EINVAL);
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

impl IdMap {
    pub fn validate(&self) -> (res: Result<()>)
        ensures
            res.is_ok() <==> (spec_idmap_list_wf(self.uids@) && spec_idmap_list_wf(self.gids@)),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        validate_idmap_ranges(&self.uids)?;
        validate_idmap_ranges(&self.gids)
    }

    pub fn map_attr_to_user(&self, mut a: Attr) -> Attr {
        a.uid = match idmap_to_user(&self.uids, a.uid) {
            Some(u) => u,
            None => OVERFLOW_ID,
        };
        a.gid = match idmap_to_user(&self.gids, a.gid) {
            Some(g) => g,
            None => OVERFLOW_ID,
        };
        a
    }

    pub fn map_ugid_from_user(&self, user_uid: u32, user_gid: u32) -> (res: Result<(u32, u32)>)
        ensures
            res.is_err() ==> res.unwrap_err() == EOVERFLOW,
    {
        let u = match idmap_from_user(&self.uids, user_uid) {
            Some(v) => v,
            None => return Err(EOVERFLOW),
        };
        let g = match idmap_from_user(&self.gids, user_gid) {
            Some(v) => v,
            None => return Err(EOVERFLOW),
        };
        Ok((u, g))
    }
}

// ---- verified bounded positive + negative Dcache ---------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DcacheState {
    Positive(Ino),
    Negative,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DcacheLookup {
    Miss,
    Positive(Ino),
    Negative,
}

#[derive(Clone, Debug)]
pub struct DcacheEntry {
    pub fs_id: usize,
    pub dir_ino: Ino,
    pub name: Vec<u8>,
    pub hash: u64,
}

pub struct Dcache {
    pub entries: Vec<DcacheEntry>,
    pub states: Vec<DcacheState>,
    pub stamps: Vec<u64>,
    pub nexts: Vec<usize>,
    pub heads: Vec<usize>,
    pub cap: usize,
    pub evict_cursor: usize,
    pub tick: u64,
    pub gen: u64,
    pub hits: u64,
    pub neg_hits: u64,
    pub misses: u64,
}

fn clone_bytes(b: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == b@.len(),
        forall|i: int| 0 <= i < b@.len() ==> out@[i] == b@[i],
{
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> out@[j] == b@[j],
        decreases b@.len() - i,
    {
        out.push(b[i]);
        i += 1;
    }
    out
}

fn dcache_hash(fs_id: usize, dir_ino: Ino, name: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64 ^ (fs_id as u64);
    h = h.wrapping_mul(0x0100_0000_01b3u64) ^ dir_ino;
    let mut i: usize = 0;
    while i < name.len()
        invariant 0 <= i <= name@.len(),
        decreases name@.len() - i,
    {
        h = (h ^ (name[i] as u64)).wrapping_mul(0x0100_0000_01b3u64);
        i += 1;
    }
    h
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn dcache_bucket(h: u64) -> (b: usize)
    ensures
        b < DCACHE_BUCKETS,
{
    let b = ((h ^ (h >> 16u64)) & 511u64) as usize;
    proof {
        assert((((h ^ (h >> 16u64)) & 511u64) as usize) < 512usize) by (bit_vector);
    }
    b
}

impl Dcache {
    pub open spec fn wf(&self) -> bool {
        self.cap > 0usize
            && self.entries@.len() <= self.cap
            && self.states@.len() == self.entries@.len()
            && self.stamps@.len() == self.entries@.len()
            && self.nexts@.len() == self.entries@.len()
            && self.heads@.len() == DCACHE_BUCKETS
            && (forall|b: int| 0 <= b < DCACHE_BUCKETS ==>
                (#[trigger] self.heads@[b]) == usize::MAX || self.heads@[b] < self.entries@.len())
            && (forall|i: int| 0 <= i < self.entries@.len() ==>
                (#[trigger] self.nexts@[i]) == usize::MAX || self.nexts@[i] < self.entries@.len())
    }

    pub fn new(cap: usize) -> (c: Self)
        requires
            cap > 0usize,
        ensures
            c.wf(),
            c.cap == cap,
            c.entries@.len() == 0usize,
    {
        let mut heads: Vec<usize> = Vec::with_capacity(DCACHE_BUCKETS);
        let mut bi: usize = 0;
        while bi < DCACHE_BUCKETS
            invariant
                0 <= bi <= DCACHE_BUCKETS,
                heads@.len() == bi,
                forall|b: int| 0 <= b < bi ==> (#[trigger] heads@[b]) == usize::MAX,
            decreases DCACHE_BUCKETS - bi,
        {
            heads.push(usize::MAX);
            bi += 1;
        }
        Dcache {
            entries: Vec::new(),
            states: Vec::new(),
            stamps: Vec::new(),
            nexts: Vec::new(),
            heads,
            cap,
            evict_cursor: 0,
            tick: 1,
            gen: 0,
            hits: 0,
            neg_hits: 0,
            misses: 0,
        }
    }

    pub fn len(&self) -> (n: usize)
        requires self.wf(),
        ensures n == self.entries@.len() && n <= self.cap,
    {
        self.entries.len()
    }

    pub fn stats(&self) -> (usize, u64, u64, u64) {
        (self.entries.len(), self.hits, self.neg_hits, self.misses)
    }

    fn unlink_from_bucket(&mut self, b: usize, target: usize)
        requires
            old(self).wf(),
            b < DCACHE_BUCKETS,
            target < old(self).entries@.len(),
        ensures
            final(self).wf(),
            final(self).cap == old(self).cap,
            final(self).entries@ == old(self).entries@,
            final(self).states@ == old(self).states@,
            final(self).stamps@ == old(self).stamps@,
    {
        let n = self.entries.len();
        let mut cur = self.heads[b];
        let mut prev: usize = usize::MAX;
        let mut steps: usize = 0;
        while cur != usize::MAX && steps < n
            invariant
                self.wf(),
                self.cap == old(self).cap,
                self.entries@ == old(self).entries@,
                self.states@ == old(self).states@,
                self.stamps@ == old(self).stamps@,
                n == self.entries@.len(),
                b < DCACHE_BUCKETS,
                target < n,
                cur == usize::MAX || cur < n,
                prev == usize::MAX || prev < n,
                0 <= steps <= n,
            decreases n - steps,
        {
            let nxt = self.nexts[cur];
            if cur == target {
                if prev == usize::MAX {
                    crate::vops::vec_set(&mut self.heads, b, nxt);
                } else {
                    crate::vops::vec_set(&mut self.nexts, prev, nxt);
                }
                crate::vops::vec_set(&mut self.nexts, cur, usize::MAX);
                return;
            }
            prev = cur;
            cur = nxt;
            steps += 1;
        }
    }

    fn rebuild_buckets(&mut self)
        requires
            old(self).cap > 0usize,
            old(self).entries@.len() <= old(self).cap,
            old(self).states@.len() == old(self).entries@.len(),
            old(self).stamps@.len() == old(self).entries@.len(),
            old(self).nexts@.len() == old(self).entries@.len(),
            old(self).heads@.len() == DCACHE_BUCKETS,
        ensures
            final(self).wf(),
            final(self).cap == old(self).cap,
            final(self).entries@ == old(self).entries@,
    {
        let mut bi: usize = 0;
        while bi < DCACHE_BUCKETS
            invariant
                0 <= bi <= DCACHE_BUCKETS,
                self.cap == old(self).cap,
                self.entries@ == old(self).entries@,
                self.states@.len() == self.entries@.len(),
                self.stamps@.len() == self.entries@.len(),
                self.nexts@.len() == self.entries@.len(),
                self.heads@.len() == DCACHE_BUCKETS,
                forall|j: int| 0 <= j < bi ==> (#[trigger] self.heads@[j]) == usize::MAX,
            decreases DCACHE_BUCKETS - bi,
        {
            crate::vops::vec_set(&mut self.heads, bi, usize::MAX);
            bi += 1;
        }
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.entries@.len(),
                self.cap == old(self).cap,
                self.entries@ == old(self).entries@,
                self.states@.len() == n,
                self.stamps@.len() == n,
                self.nexts@.len() == n,
                self.heads@.len() == DCACHE_BUCKETS,
                forall|b: int| 0 <= b < DCACHE_BUCKETS ==>
                    (#[trigger] self.heads@[b]) == usize::MAX || self.heads@[b] < n,
                forall|k: int| 0 <= k < i ==>
                    (#[trigger] self.nexts@[k]) == usize::MAX || self.nexts@[k] < n,
            decreases n - i,
        {
            let b = dcache_bucket(self.entries[i].hash);
            let old_h = self.heads[b];
            crate::vops::vec_set(&mut self.nexts, i, old_h);
            crate::vops::vec_set(&mut self.heads, b, i);
            i += 1;
        }
    }

    pub fn lookup(&mut self, fs_id: usize, dir_ino: Ino, name: &[u8]) -> (res: DcacheLookup)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap == old(self).cap,
            final(self).entries@.len() == old(self).entries@.len(),
    {
        let h = dcache_hash(fs_id, dir_ino, name);
        let b = dcache_bucket(h);
        let n = self.entries.len();
        let mut cur = self.heads[b];
        let mut steps: usize = 0;
        while cur != usize::MAX && steps < n
            invariant
                self.wf(),
                self.cap == old(self).cap,
                n == self.entries@.len() == old(self).entries@.len(),
                cur == usize::MAX || cur < n,
                0 <= steps <= n,
            decreases n - steps,
        {
            if self.entries[cur].hash == h
                && self.entries[cur].fs_id == fs_id
                && self.entries[cur].dir_ino == dir_ino
                && bytes_eq(&self.entries[cur].name, name)
            {
                let stamp = self.tick;
                self.tick = self.tick.wrapping_add(1);
                crate::vops::vec_set(&mut self.stamps, cur, stamp);
                match self.states[cur] {
                    DcacheState::Positive(ino) => {
                        self.hits = self.hits.wrapping_add(1);
                        return DcacheLookup::Positive(ino);
                    }
                    DcacheState::Negative => {
                        self.neg_hits = self.neg_hits.wrapping_add(1);
                        return DcacheLookup::Negative;
                    }
                }
            }
            cur = self.nexts[cur];
            steps += 1;
        }
        self.misses = self.misses.wrapping_add(1);
        DcacheLookup::Miss
    }

    fn insert_state(&mut self, fs_id: usize, dir_ino: Ino, name: &[u8], state: DcacheState)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap == old(self).cap,
    {
        let h = dcache_hash(fs_id, dir_ino, name);
        let b = dcache_bucket(h);
        let stamp = self.tick;
        self.tick = self.tick.wrapping_add(1);
        let n = self.entries.len();
        let mut cur = self.heads[b];
        let mut steps: usize = 0;
        while cur != usize::MAX && steps < n
            invariant
                self.wf(),
                self.cap == old(self).cap,
                n == self.entries@.len() == old(self).entries@.len(),
                b < DCACHE_BUCKETS,
                cur == usize::MAX || cur < n,
                0 <= steps <= n,
            decreases n - steps,
        {
            if self.entries[cur].hash == h
                && self.entries[cur].fs_id == fs_id
                && self.entries[cur].dir_ino == dir_ino
                && bytes_eq(&self.entries[cur].name, name)
            {
                crate::vops::vec_set(&mut self.states, cur, state);
                crate::vops::vec_set(&mut self.stamps, cur, stamp);
                return;
            }
            cur = self.nexts[cur];
            steps += 1;
        }
        let fresh = DcacheEntry {
            fs_id,
            dir_ino,
            name: clone_bytes(name),
            hash: h,
        };
        if n < self.cap {
            let old_h = self.heads[b];
            self.entries.push(fresh);
            self.states.push(state);
            self.stamps.push(stamp);
            self.nexts.push(old_h);
            crate::vops::vec_set(&mut self.heads, b, n);
            return;
        }
        let victim = if n <= 64usize {
            let mut v: usize = 0;
            let mut min_stamp = self.stamps[0];
            let mut k: usize = 1;
            while k < n
                invariant
                    1 <= k <= n,
                    0 <= v < n,
                    n == self.entries@.len(),
                    self.wf(),
                decreases n - k,
            {
                if self.stamps[k] < min_stamp {
                    min_stamp = self.stamps[k];
                    v = k;
                }
                k += 1;
            }
            v
        } else {
            let start = self.evict_cursor % n;
            let mut v: usize = start;
            let mut min_stamp = self.stamps[start];
            let mut s: usize = 1;
            while s < 16usize
                invariant
                    1 <= s <= 16usize,
                    0 <= start < n,
                    0 <= v < n,
                    n == self.entries@.len(),
                    n > 64usize,
                    self.wf(),
                decreases 16usize - s,
            {
                let rem = n - start;
                let idx = if s < rem { start + s } else { s - rem };
                if self.stamps[idx] < min_stamp {
                    min_stamp = self.stamps[idx];
                    v = idx;
                }
                s += 1;
            }
            let rem16 = n - start;
            self.evict_cursor = if 16usize < rem16 { start + 16usize } else { 16usize - rem16 };
            v
        };
        let old_b = dcache_bucket(self.entries[victim].hash);
        self.unlink_from_bucket(old_b, victim);
        crate::vops::vec_set(&mut self.entries, victim, fresh);
        crate::vops::vec_set(&mut self.states, victim, state);
        crate::vops::vec_set(&mut self.stamps, victim, stamp);
        let old_h = self.heads[b];
        crate::vops::vec_set(&mut self.nexts, victim, old_h);
        crate::vops::vec_set(&mut self.heads, b, victim);
    }

    pub fn insert_positive(&mut self, fs_id: usize, dir_ino: Ino, name: &[u8], child_ino: Ino)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.insert_state(fs_id, dir_ino, name, DcacheState::Positive(child_ino));
    }

    pub fn insert_negative(&mut self, fs_id: usize, dir_ino: Ino, name: &[u8])
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.insert_state(fs_id, dir_ino, name, DcacheState::Negative);
    }

    pub fn invalidate_entry(&mut self, fs_id: usize, dir_ino: Ino, name: &[u8])
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.gen = self.gen.wrapping_add(1);
        let h = dcache_hash(fs_id, dir_ino, name);
        let b = dcache_bucket(h);
        let n = self.entries.len();
        let mut cur = self.heads[b];
        let mut found: Option<usize> = None;
        let mut steps: usize = 0;
        while cur != usize::MAX && steps < n
            invariant
                self.wf(),
                n == self.entries@.len(),
                cur == usize::MAX || cur < n,
                found.is_some() ==> found.unwrap() < n,
                0 <= steps <= n,
            decreases n - steps,
        {
            if self.entries[cur].hash == h
                && self.entries[cur].fs_id == fs_id
                && self.entries[cur].dir_ino == dir_ino
                && bytes_eq(&self.entries[cur].name, name)
            {
                found = Some(cur);
                break;
            }
            cur = self.nexts[cur];
            steps += 1;
        }
        let Some(idx) = found else { return; };
        let last = n - 1;
        if idx != last {
            let tail_e = self.entries[last].clone();
            let tail_st = self.states[last];
            let tail_sp = self.stamps[last];
            crate::vops::vec_set(&mut self.entries, idx, tail_e);
            crate::vops::vec_set(&mut self.states, idx, tail_st);
            crate::vops::vec_set(&mut self.stamps, idx, tail_sp);
        }
        self.entries.pop();
        self.states.pop();
        self.stamps.pop();
        self.nexts.pop();
        self.rebuild_buckets();
    }

    pub fn invalidate_dir(&mut self, fs_id: usize, dir_ino: Ino)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.gen = self.gen.wrapping_add(1);
        let mut removed = false;
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
                self.cap > 0usize,
                self.entries@.len() <= self.cap,
                self.states@.len() == self.entries@.len(),
                self.stamps@.len() == self.entries@.len(),
                self.nexts@.len() == self.entries@.len(),
                self.heads@.len() == DCACHE_BUCKETS,
                !removed ==> self.wf(),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].fs_id == fs_id && self.entries[i].dir_ino == dir_ino {
                let last = self.entries.len() - 1;
                if i != last {
                    let tail_e = self.entries[last].clone();
                    let tail_st = self.states[last];
                    let tail_sp = self.stamps[last];
                    crate::vops::vec_set(&mut self.entries, i, tail_e);
                    crate::vops::vec_set(&mut self.states, i, tail_st);
                    crate::vops::vec_set(&mut self.stamps, i, tail_sp);
                }
                self.entries.pop();
                self.states.pop();
                self.stamps.pop();
                self.nexts.pop();
                removed = true;
            } else {
                i += 1;
            }
        }
        if removed {
            self.rebuild_buckets();
        }
    }

    pub fn invalidate_fs(&mut self, fs_id: usize)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        self.gen = self.gen.wrapping_add(1);
        let mut removed = false;
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
                self.cap > 0usize,
                self.entries@.len() <= self.cap,
                self.states@.len() == self.entries@.len(),
                self.stamps@.len() == self.entries@.len(),
                self.nexts@.len() == self.entries@.len(),
                self.heads@.len() == DCACHE_BUCKETS,
                !removed ==> self.wf(),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].fs_id == fs_id {
                let last = self.entries.len() - 1;
                if i != last {
                    let tail_e = self.entries[last].clone();
                    let tail_st = self.states[last];
                    let tail_sp = self.stamps[last];
                    crate::vops::vec_set(&mut self.entries, i, tail_e);
                    crate::vops::vec_set(&mut self.states, i, tail_st);
                    crate::vops::vec_set(&mut self.stamps, i, tail_sp);
                }
                self.entries.pop();
                self.states.pop();
                self.stamps.pop();
                self.nexts.pop();
                removed = true;
            } else {
                i += 1;
            }
        }
        if removed {
            self.rebuild_buckets();
        }
    }

    pub fn clear(&mut self)
        requires old(self).wf(),
        ensures final(self).wf(), final(self).entries@.len() == 0usize,
    {
        self.gen = self.gen.wrapping_add(1);
        self.entries.clear();
        self.states.clear();
        self.stamps.clear();
        self.nexts.clear();
        let mut bi: usize = 0;
        while bi < DCACHE_BUCKETS
            invariant
                0 <= bi <= DCACHE_BUCKETS,
                self.cap > 0usize,
                self.entries@.len() == 0usize,
                self.states@.len() == 0usize,
                self.stamps@.len() == 0usize,
                self.nexts@.len() == 0usize,
                self.heads@.len() == DCACHE_BUCKETS,
                forall|j: int| 0 <= j < bi ==> (#[trigger] self.heads@[j]) == usize::MAX,
            decreases DCACHE_BUCKETS - bi,
        {
            crate::vops::vec_set(&mut self.heads, bi, usize::MAX);
            bi += 1;
        }
    }
}

#[derive(Debug, Clone)]
pub struct DirEntry {
    pub ino: Ino,
    pub name: String,
    /// `d_type`: DT_REG = 8, DT_DIR = 4, DT_LNK = 10, DT_CHR = 2, ...
    pub dtype: u8,
}

pub enum FsOp<'a> {
    GetXattr(&'a str),
    SetXattr { name: &'a str, val: &'a [u8], flags: u32 },
    ListXattr,
    RemoveXattr(&'a str),
    GetIflags,
    SetIflags(u32),
    GetAttrExt,
    SetAttrExt(SetAttrExt),
    FlushFile(u64),
    FsyncFile(bool),
    Forget(u64),
    Fallocate { mode: u32, off: u64, len: u64 },
    /// pick_link()'s touch_atime(): the walk followed this symlink on a mount
    /// with `mnt_flags` (`MNT_*`). A filesystem that keeps access times moves
    /// the link's atime by the relatime rules, without changing its ctime.
    LinkFollowed { mnt_flags: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FsOpReply {
    Ok,
    Bytes(Vec<u8>),
    Names(Vec<String>),
    U32(u32),
    Attr(AttrExt),
}

pub enum Magic {
    /// Somewhere else in the namespace.
    Loc(Loc),
    /// Somewhere else in the namespace, along with the target's known path.
    LocPath(Loc, String),
    /// An inode of the same filesystem instance.
    Local(Ino),
    /// Following it fails with this errno (get_link() returning an error).
    Err(i32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VfsCtl {
    DropDcache,
    DcacheStats,
    SetMountIdmap { mnt_root: Loc, map: IdMap },
    StatMapped(Loc),
    PinMount(Loc),
    UnpinMount(Loc),
    PruneDeadMounts,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VfsCtlReply {
    Ok,
    DcacheStats { len: usize, hits: u64, neg_hits: u64, misses: u64 },
    Attr(Attr),
}

pub struct MountInfo {
    pub id: usize,
    pub parent_id: usize,
    pub source: String,
    pub target: String,
    pub root_path: String,
    pub fstype: &'static str,
    pub ro: bool,
    pub flags: u32,
    pub shared_group: u32,
    pub master_group: u32,
    pub unbindable: bool,
}

pub struct MountStat {
    pub unique_id: u64,
    pub parent_unique_id: u64,
    pub id_old: u32,
    pub parent_id_old: u32,
    pub dev: u64,
    pub sb_magic: u64,
    pub flags: u32,
    pub shared_group: u32,
    pub master_group: u32,
    pub unbindable: bool,
    pub propagate_from: u32,
    pub root_path: String,
    pub mountpoint: String,
    pub fstype: &'static str,
    pub source: String,
}

pub const MS_UNBINDABLE: u32 = 0x0002_0000;
pub const MS_PRIVATE: u32 = 0x0004_0000;
pub const MS_SLAVE: u32 = 0x0008_0000;
pub const MS_SHARED: u32 = 0x0010_0000;

// ---- verified mount-table, refcount, umount, and propagation invariants ---------

/// Core verified metadata for each mount slot in a mount namespace.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MountNodeMeta {
    pub root: Ino,
    pub on: Option<Loc>,
    pub live: bool,
    pub shared_group: u32,
    pub master_group: u32,
    pub unbindable: bool,
    pub fs_active: bool,
    pub refs: usize,
    pub fs_id: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DotDotStep {
    StayAtRoot(Loc),
    ClimbToFs(Loc),
}

pub open spec fn spec_contains_usize(s: Seq<usize>, x: usize) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] s[k] == x
}

pub open spec fn spec_contains_u32(s: Seq<u32>, x: u32) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] s[k] == x
}

pub open spec fn spec_mount_parent(s: Seq<MountNodeMeta>, i: int) -> Option<int> {
    if 0 <= i < s.len() && s[i].live {
        match s[i].on {
            Some(loc) => {
                let p = loc.mnt as int;
                if 0 <= p < s.len() && s[p].live { Some(p) } else { None }
            }
            None => None,
        }
    } else {
        None
    }
}

pub open spec fn spec_mount_links_valid(s: Seq<MountNodeMeta>) -> bool {
    forall|i: int| #![auto] 0 <= i < s.len() && s[i].live ==> match s[i].on {
        Some(loc) => 0 <= (loc.mnt as int) < s.len() && s[loc.mnt as int].live,
        None => true,
    }
}

pub open spec fn spec_walk_parent(s: Seq<MountNodeMeta>, start: int, steps: nat) -> Option<int>
    decreases steps,
{
    if steps == 0 {
        if 0 <= start < s.len() && s[start].live { Some(start) } else { None }
    } else {
        match spec_mount_parent(s, start) {
            Some(p) => spec_walk_parent(s, p, (steps - 1) as nat),
            None => None,
        }
    }
}

/// Mount-table acyclicity invariant:
/// 1) every live mount's parent link targets an in-bounds live mount;
/// 2) no mount reaches itself in `1..=s.len()` parent hops.
#[verifier::opaque]
pub open spec fn spec_mount_acyclic(s: Seq<MountNodeMeta>) -> bool {
    spec_mount_links_valid(s)
    && forall|i: int, steps: nat| #![auto]
        0 <= i < s.len() && 1 <= steps <= s.len() ==> spec_walk_parent(s, i, steps) != Some(i)
}

/// Refcount and active-filesystem invariant for a mount slot.
pub open spec fn spec_mount_ref_inv_node(m: MountNodeMeta) -> bool {
    (m.live ==> m.fs_active)
    && (!m.fs_active ==> (!m.live && m.refs == 0 && m.fs_id == 0))
}

pub open spec fn spec_mount_ref_inv(s: Seq<MountNodeMeta>) -> bool {
    forall|i: int| #![auto] 0 <= i < s.len() ==> spec_mount_ref_inv_node(s[i])
}

pub open spec fn spec_total_pin_refs(s: Seq<MountNodeMeta>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (s[0].refs as int) + spec_total_pin_refs(s.drop_first())
    }
}

/// Local propagation-graph invariant for a mount slot.
pub open spec fn spec_prop_node_ok(m: MountNodeMeta) -> bool {
    (m.unbindable ==> m.shared_group == 0 && m.master_group == 0)
    && ((!m.live && !m.fs_active) ==> m.shared_group == 0 && m.master_group == 0)
    && (m.shared_group != 0 ==> m.shared_group != m.master_group)
}

pub open spec fn spec_prop_ns_ok(s: Seq<MountNodeMeta>) -> bool {
    forall|i: int| #![auto] 0 <= i < s.len() ==> spec_prop_node_ok(s[i])
}

pub open spec fn spec_slaves_backed_by(s: Seq<MountNodeMeta>, live_sgs: Seq<u32>) -> bool {
    forall|i: int| #![auto]
        0 <= i < s.len() && s[i].live && s[i].master_group != 0 ==> spec_contains_u32(live_sgs, s[i].master_group)
}

proof fn lemma_walk_parent_in_bounds(s: Seq<MountNodeMeta>, start: int, steps: nat)
    ensures
        spec_walk_parent(s, start, steps).is_some() ==> ({
            let dst = spec_walk_parent(s, start, steps).unwrap();
            0 <= dst < s.len() && s[dst].live
        }),
    decreases steps,
{
    if steps > 0 {
        if let Some(p) = spec_mount_parent(s, start) {
            lemma_walk_parent_in_bounds(s, p, (steps - 1) as nat);
        }
    }
}

proof fn lemma_walk_parent_step_add(s: Seq<MountNodeMeta>, start: int, a: nat, b: nat)
    ensures
        spec_walk_parent(s, start, a + b) == (match spec_walk_parent(s, start, a) {
            Some(mid) => spec_walk_parent(s, mid, b),
            None => None,
        }),
    decreases a,
{
    if a == 0 {
        if 0 <= start < s.len() && s[start].live {
        } else if b > 0 {
        }
    } else {
        match spec_mount_parent(s, start) {
            Some(p) => {
                lemma_walk_parent_step_add(s, p, (a - 1) as nat, b);
            }
            None => {}
        }
    }
}

proof fn lemma_walk_parent_mono(s: Seq<MountNodeMeta>, start: int, a: nat, b: nat)
    requires
        a <= b,
        spec_walk_parent(s, start, b).is_some(),
    ensures
        spec_walk_parent(s, start, a).is_some(),
{
    let diff = (b - a) as nat;
    lemma_walk_parent_step_add(s, start, a, diff);
}

proof fn lemma_walk_parent_step_one(s: Seq<MountNodeMeta>, start: int, step: nat, mid: int, p: int)
    requires
        spec_walk_parent(s, start, step) == Some(mid),
        spec_mount_parent(s, mid) == Some(p),
    ensures
        spec_walk_parent(s, start, (step + 1) as nat) == Some(p),
{
    lemma_walk_parent_step_add(s, start, step, 1);
    reveal_with_fuel(spec_walk_parent, 2);
}

proof fn lemma_walk_parent_step_none(s: Seq<MountNodeMeta>, start: int, step: nat, mid: int)
    requires
        spec_walk_parent(s, start, step) == Some(mid),
        spec_mount_parent(s, mid).is_none(),
    ensures
        forall|k: nat| k > step ==> #[trigger] spec_walk_parent(s, start, k).is_none(),
{
    assert forall|k: nat| k > step implies #[trigger] spec_walk_parent(s, start, k).is_none() by {
        let diff = (k - step) as nat;
        lemma_walk_parent_step_add(s, start, step, diff);
        reveal_with_fuel(spec_walk_parent, 2);
    };
}

proof fn lemma_pigeonhole_seq(v: Seq<int>, bound: nat) -> (pair: (int, int))
    requires
        v.len() > bound,
        forall|k: int| 0 <= k < v.len() ==> 0 <= #[trigger] v[k] < bound,
    ensures
        0 <= pair.0 < pair.1 < v.len(),
        v[pair.0] == v[pair.1],
    decreases bound,
{
    if bound == 0 {
        assert(0 <= v[0] < bound);
        assert(false);
        (0, 0)
    } else {
        let last = (bound - 1) as int;
        if exists|idx: int| 0 <= idx < v.len() && #[trigger] v[idx] == last {
            let idx = choose|idx: int| 0 <= idx < v.len() && #[trigger] v[idx] == last;
            if exists|j: int| 0 <= j < v.len() && j != idx && #[trigger] v[j] == last {
                let j = choose|j: int| 0 <= j < v.len() && j != idx && #[trigger] v[j] == last;
                if idx < j { (idx, j) } else { (j, idx) }
            } else {
                let v2 = v.subrange(0, idx) + v.subrange(idx + 1, v.len() as int);
                assert(v2.len() == v.len() - 1);
                assert forall|k: int| 0 <= k < v2.len() implies 0 <= #[trigger] v2[k] < bound - 1 by {
                    if k < idx {
                        assert(v2[k] == v[k]);
                        assert(k != idx);
                    } else {
                        assert(v2[k] == v[k + 1]);
                        assert(k + 1 != idx);
                    }
                };
                let (a2, b2) = lemma_pigeonhole_seq(v2, (bound - 1) as nat);
                let a = if a2 < idx { a2 } else { a2 + 1 };
                let b = if b2 < idx { b2 } else { b2 + 1 };
                assert(v[a] == v2[a2]);
                assert(v[b] == v2[b2]);
                (a, b)
            }
        } else {
            lemma_pigeonhole_seq(v, (bound - 1) as nat)
        }
    }
}

/// Named theorem: in an acyclic mount table, no live mount can have itself as parent.
pub proof fn theorem_mount_acyclic_no_self_loop(s: Seq<MountNodeMeta>, i: int)
    requires
        spec_mount_acyclic(s),
        0 <= i < s.len(),
        s[i].live,
    ensures
        s[i].on.is_none() || (s[i].on.unwrap().mnt as int) != i,
{
    reveal(spec_mount_acyclic);
    reveal_with_fuel(spec_walk_parent, 2);
    if let Some(loc) = s[i].on {
        if (loc.mnt as int) == i {
            assert(spec_mount_parent(s, i) == Some(i));
            assert(spec_walk_parent(s, i, 1) == Some(i));
        }
    }
}

/// Named theorem: in an acyclic mount table of size `N`, every parent walk of length `N` terminates (`None`).
pub proof fn theorem_mount_acyclic_terminates_walk(s: Seq<MountNodeMeta>, i: int)
    requires
        spec_mount_acyclic(s),
        0 <= i < s.len(),
    ensures
        spec_walk_parent(s, i, s.len()).is_none(),
{
    reveal(spec_mount_acyclic);
    if spec_walk_parent(s, i, s.len()).is_some() {
        let v: Seq<int> = Seq::new((s.len() + 1) as nat, |k: int| spec_walk_parent(s, i, k as nat).unwrap());
        assert forall|k: int| 0 <= k < v.len() implies 0 <= #[trigger] v[k] < s.len() by {
            lemma_walk_parent_mono(s, i, k as nat, s.len());
            lemma_walk_parent_in_bounds(s, i, k as nat);
        };
        let (a, b) = lemma_pigeonhole_seq(v, s.len());
        lemma_walk_parent_mono(s, i, a as nat, s.len());
        lemma_walk_parent_mono(s, i, b as nat, s.len());
        lemma_walk_parent_step_add(s, i, a as nat, (b - a) as nat);
        let d = (b - a) as nat;
        assert(1 <= d <= s.len());
        assert(spec_walk_parent(s, v[a], d) == Some(v[b]));
        assert(v[a] == v[b]);
        assert(spec_walk_parent(s, v[a], d) == Some(v[a]));
    }
}

proof fn lemma_walk_parent_old_eq_after_push(old_s: Seq<MountNodeMeta>, node: MountNodeMeta, j: int, steps: nat)
    requires
        spec_mount_links_valid(old_s),
        0 <= j < old_s.len(),
    ensures
        spec_walk_parent(old_s.push(node), j, steps) == spec_walk_parent(old_s, j, steps),
    decreases steps,
{
    let new_s = old_s.push(node);
    if steps > 0 {
        if let Some(p) = spec_mount_parent(old_s, j) {
            assert(0 <= p < old_s.len());
            assert(new_s[p] == old_s[p]);
            assert(spec_mount_parent(new_s, j) == Some(p));
            lemma_walk_parent_old_eq_after_push(old_s, node, p, (steps - 1) as nat);
        } else {
            if new_s[j].live {
                if let Some(loc) = new_s[j].on {
                    assert((loc.mnt as int) < old_s.len());
                    assert(old_s[loc.mnt as int].live);
                }
            }
        }
    }
}

/// Named theorem: pushing a live mount onto an acyclic table whose parent link targets an existing live mount preserves acyclicity.
pub proof fn theorem_mount_append_preserves_acyclic(old_s: Seq<MountNodeMeta>, node: MountNodeMeta)
    requires
        spec_mount_acyclic(old_s),
        node.on.is_some() ==> (
            (node.on.unwrap().mnt as int) < old_s.len()
            && old_s[node.on.unwrap().mnt as int].live
        ),
    ensures
        spec_mount_acyclic(old_s.push(node)),
{
    reveal(spec_mount_acyclic);
    let new_s = old_s.push(node);
    assert(spec_mount_links_valid(new_s));
    let n = old_s.len();
    assert forall|i: int, steps: nat| #![auto]
        0 <= i < new_s.len() && 1 <= steps <= new_s.len() implies spec_walk_parent(new_s, i, steps) != Some(i) by {
        if i < n {
            lemma_walk_parent_old_eq_after_push(old_s, node, i, steps);
            if steps <= n {
                assert(spec_walk_parent(old_s, i, steps) != Some(i));
            } else {
                theorem_mount_acyclic_terminates_walk(old_s, i);
                lemma_walk_parent_step_add(old_s, i, n, 1);
            }
        } else {
            assert(i == n);
            if let Some(p) = spec_mount_parent(new_s, n as int) {
                assert(0 <= p < n);
                lemma_walk_parent_old_eq_after_push(old_s, node, p, (steps - 1) as nat);
                lemma_walk_parent_in_bounds(old_s, p, (steps - 1) as nat);
            }
        }
    };
}

/// Named theorem: total pin refcounts remain non-negative across any mount table.
pub proof fn theorem_total_pin_refs_nonneg(s: Seq<MountNodeMeta>)
    ensures
        spec_total_pin_refs(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        theorem_total_pin_refs_nonneg(s.drop_first());
    }
}

proof fn lemma_walk_parent_same_links(a: Seq<MountNodeMeta>, b: Seq<MountNodeMeta>, start: int, steps: nat)
    requires
        a.len() == b.len(),
        forall|i: int| #![auto] 0 <= i < a.len() ==> (a[i].live == b[i].live && a[i].on == b[i].on),
    ensures
        spec_walk_parent(a, start, steps) == spec_walk_parent(b, start, steps),
    decreases steps,
{
    if steps > 0 {
        if let Some(p) = spec_mount_parent(a, start) {
            lemma_walk_parent_same_links(a, b, p, (steps - 1) as nat);
        }
    }
}

proof fn lemma_same_links_preserves_acyclic(a: Seq<MountNodeMeta>, b: Seq<MountNodeMeta>)
    requires
        spec_mount_acyclic(a),
        a.len() == b.len(),
        forall|i: int| #![auto] 0 <= i < a.len() ==> (a[i].live == b[i].live && a[i].on == b[i].on),
    ensures
        spec_mount_acyclic(b),
{
    reveal(spec_mount_acyclic);
    assert(spec_mount_links_valid(b));
    assert forall|i: int, st: nat| #![auto] 0 <= i < b.len() && 1 <= st <= b.len() implies
        spec_walk_parent(b, i, st) != Some(i) by {
        lemma_walk_parent_same_links(a, b, i, st);
    };
}

pub fn vec_contains_usize(v: &[usize], x: usize) -> (found: bool)
    ensures
        found <==> spec_contains_usize(v@, x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            forall|k: int| #![auto] 0 <= k < i ==> v@[k] != x,
        decreases v@.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

pub fn vec_contains_u32(v: &[u32], x: u32) -> (found: bool)
    ensures
        found <==> spec_contains_u32(v@, x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            forall|k: int| #![auto] 0 <= k < i ==> v@[k] != x,
        decreases v@.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// Decider verifying full mount-table acyclicity at runtime.
pub fn mount_table_is_acyclic(metas: &[MountNodeMeta]) -> (ok: bool)
    ensures
        ok <==> spec_mount_acyclic(metas@),
{
    proof {
        reveal(spec_mount_acyclic);
    }
    let n = metas.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n == metas@.len(),
            forall|j: int| #![auto] 0 <= j < i && metas@[j].live ==> (match metas@[j].on {
                Some(loc) => 0 <= (loc.mnt as int) < metas@.len() && metas@[loc.mnt as int].live,
                None => true,
            }),
        decreases n - i,
    {
        if metas[i].live {
            if let Some(loc) = metas[i].on {
                if loc.mnt >= n || !metas[loc.mnt].live {
                    proof {
                        reveal(spec_mount_acyclic);
                        assert(!spec_mount_links_valid(metas@));
                    }
                    return false;
                }
            }
        }
        i += 1;
    }
    assert(spec_mount_links_valid(metas@));
    i = 0;
    while i < n
        invariant
            0 <= i <= n == metas@.len(),
            spec_mount_links_valid(metas@),
            forall|j: int, st: nat| #![auto] 0 <= j < i && 1 <= st <= n ==> spec_walk_parent(metas@, j, st) != Some(j),
        decreases n - i,
    {
        let mut cur: usize = i;
        let mut live_cur = metas[i].live;
        let mut step: usize = 0;
        while step < n
            invariant
                0 <= step <= n == metas@.len(),
                spec_mount_links_valid(metas@),
                0 <= i < n,
                live_cur ==> (cur < n && metas@[cur as int].live && spec_walk_parent(metas@, i as int, step as nat) == Some(cur as int)),
                !live_cur ==> spec_walk_parent(metas@, i as int, step as nat).is_none(),
                forall|st: nat| #![auto] 1 <= st <= step ==> spec_walk_parent(metas@, i as int, st) != Some(i as int),
            decreases n - step,
        {
            if !live_cur {
                proof {
                    lemma_walk_parent_step_add(metas@, i as int, step as nat, 1);
                }
                step += 1;
                continue;
            }
            match metas[cur].on {
                Some(loc) => {
                    let p = loc.mnt;
                    assert(p < n && metas@[p as int].live);
                    assert(spec_mount_parent(metas@, cur as int) == Some(p as int));
                    proof {
                        lemma_walk_parent_step_one(metas@, i as int, step as nat, cur as int, p as int);
                    }
                    if p == i {
                        proof {
                            reveal(spec_mount_acyclic);
                            assert(spec_walk_parent(metas@, i as int, (step + 1) as nat) == Some(i as int));
                            assert(1 <= (step + 1) as nat <= n);
                        }
                        return false;
                    }
                    cur = p;
                    step += 1;
                }
                None => {
                    assert(spec_mount_parent(metas@, cur as int).is_none());
                    proof {
                        lemma_walk_parent_step_add(metas@, i as int, step as nat, 1);
                        reveal_with_fuel(spec_walk_parent, 2);
                    }
                    live_cur = false;
                    step += 1;
                }
            }
        }
        i += 1;
    }
    true
}

/// Live overmount resolution used by `Vfs::cross_down`.
/// Proves that on any acyclic mount table it resolves to a final `Loc` with no live overmount.
pub fn mount_cross_down_meta(metas: &[MountNodeMeta], l: Loc) -> (res: Loc)
    ensures
        res == l || (res.mnt < metas@.len() && metas@[res.mnt as int].live),
        spec_mount_acyclic(metas@) ==> (
            forall|i: int| 0 <= i < metas@.len() ==> !((#[trigger] metas@[i]).live && metas@[i].on == Some(res))
        ),
{
    let n = metas.len();
    let mut cur = l;
    let mut step: usize = 0;
    while step < n
        invariant
            0 <= step <= n == metas@.len(),
            cur == l || (cur.mnt < n && metas@[cur.mnt as int].live),
            spec_mount_acyclic(metas@) && step > 0 ==> (
                cur.mnt < n && metas@[cur.mnt as int].live
                && spec_walk_parent(metas@, cur.mnt as int, step as nat).is_some()
            ),
        decreases n - step,
    {
        let mut found: Option<usize> = None;
        let mut j: usize = n;
        while j > 0 && found.is_none()
            invariant
                0 <= j <= n == metas@.len(),
                found.is_none() ==> forall|k: int| j <= k < n ==> !((#[trigger] metas@[k]).live && metas@[k].on == Some(cur)),
                found.is_some() ==> ({
                    let idx = found.unwrap();
                    0 <= idx < n && metas@[idx as int].live && metas@[idx as int].on == Some(cur)
                }),
            decreases j,
        {
            let idx = j - 1;
            if metas[idx].live {
                if let Some(on_loc) = metas[idx].on {
                    if on_loc.mnt == cur.mnt && on_loc.ino == cur.ino {
                        found = Some(idx);
                    }
                }
            }
            j -= 1;
        }
        match found {
            Some(idx) => {
                proof {
                    if spec_mount_acyclic(metas@) {
                        reveal(spec_mount_acyclic);
                        assert(metas@[idx as int].live);
                        assert(metas@[idx as int].on == Some(cur));
                        assert(cur.mnt < n && metas@[cur.mnt as int].live);
                        assert(spec_mount_parent(metas@, idx as int) == Some(cur.mnt as int));
                        if step == 0 {
                            assert(spec_walk_parent(metas@, cur.mnt as int, 0) == Some(cur.mnt as int));
                            lemma_walk_parent_step_one(metas@, idx as int, 0, idx as int, cur.mnt as int);
                        } else {
                            lemma_walk_parent_step_add(metas@, idx as int, 1, step as nat);
                            reveal_with_fuel(spec_walk_parent, 2);
                        }
                    }
                }
                cur = Loc { mnt: idx, ino: metas[idx].root };
                step += 1;
            }
            None => {
                proof {
                    assert(j == 0);
                    assert forall|i: int| 0 <= i < metas@.len() implies !((#[trigger] metas@[i]).live && metas@[i].on == Some(cur)) by {
                        assert(0 <= i && i < n);
                    };
                }
                return cur;
            }
        }
    }
    proof {
        if spec_mount_acyclic(metas@) && n > 0 {
            theorem_mount_acyclic_terminates_walk(metas@, cur.mnt as int);
        }
    }
    cur
}

/// Live `..` mount-root climb helper called by `Vfs::lookup_one`.
pub fn mount_dotdot_climb_meta(metas: &[MountNodeMeta], dir: Loc) -> (step: DotDotStep)
    ensures
        spec_mount_acyclic(metas@) ==> (match step {
            DotDotStep::StayAtRoot(r) => r == dir || (r.mnt < metas@.len() && metas@[r.mnt as int].on.is_none()),
            DotDotStep::ClimbToFs(d) => d.mnt >= metas@.len() || d.ino != metas@[d.mnt as int].root || !metas@[d.mnt as int].live,
        }),
{
    let n = metas.len();
    let mut d = dir;
    let mut steps: usize = 0;
    while steps < n
        invariant
            0 <= steps <= n == metas@.len(),
            steps == 0 ==> d == dir,
            spec_mount_acyclic(metas@) && steps > 0 ==> (
                d.mnt < n && metas@[d.mnt as int].live
                && spec_walk_parent(metas@, dir.mnt as int, steps as nat) == Some(d.mnt as int)
            ),
        decreases n - steps,
    {
        if d.mnt >= n {
            return DotDotStep::ClimbToFs(d);
        }
        let m = &metas[d.mnt];
        if d.ino != m.root {
            return DotDotStep::ClimbToFs(d);
        }
        match m.on {
            Some(mp) => {
                if !m.live {
                    return DotDotStep::ClimbToFs(d);
                }
                proof {
                    if spec_mount_acyclic(metas@) {
                        reveal(spec_mount_acyclic);
                        assert(spec_mount_links_valid(metas@));
                        assert(mp.mnt < n && metas@[mp.mnt as int].live);
                        assert(spec_mount_parent(metas@, d.mnt as int) == Some(mp.mnt as int));
                        if steps == 0 {
                            reveal_with_fuel(spec_walk_parent, 2);
                            assert(spec_walk_parent(metas@, dir.mnt as int, 0) == Some(dir.mnt as int));
                        }
                        lemma_walk_parent_step_one(metas@, dir.mnt as int, steps as nat, d.mnt as int, mp.mnt as int);
                        assert(spec_walk_parent(metas@, dir.mnt as int, (steps + 1) as nat) == Some(mp.mnt as int));
                    }
                }
                d = mp;
                steps += 1;
            }
            None => return DotDotStep::StayAtRoot(d),
        }
    }
    if d.mnt >= n {
        return DotDotStep::ClimbToFs(d);
    }
    let m = &metas[d.mnt];
    if d.ino != m.root || !m.live {
        return DotDotStep::ClimbToFs(d);
    }
    proof {
        if spec_mount_acyclic(metas@) && n > 0 {
            theorem_mount_acyclic_terminates_walk(metas@, dir.mnt as int);
        }
    }
    DotDotStep::StayAtRoot(d)
}

/// Append a new live mount metadata node, preserving acyclicity and refcount invariants when links are valid.
pub fn mount_push_live_meta(metas: &mut Vec<MountNodeMeta>, node: MountNodeMeta)
    ensures
        final(metas)@ == old(metas)@.push(node),
        spec_mount_acyclic(old(metas)@)
            && (node.on.is_some() ==> ((node.on.unwrap().mnt as int) < old(metas)@.len() && old(metas)@[node.on.unwrap().mnt as int].live))
            ==> spec_mount_acyclic(final(metas)@),
        spec_mount_ref_inv(old(metas)@) && spec_mount_ref_inv_node(node)
            ==> spec_mount_ref_inv(final(metas)@),
        spec_prop_ns_ok(old(metas)@) && spec_prop_node_ok(node)
            ==> spec_prop_ns_ok(final(metas)@),
{
    proof {
        if spec_mount_acyclic(old(metas)@)
            && (node.on.is_none() || ((node.on.unwrap().mnt as int) < old(metas)@.len() && old(metas)@[node.on.unwrap().mnt as int].live))
        {
            theorem_mount_append_preserves_acyclic(old(metas)@, node);
        }
    }
    metas.push(node);
}

/// Cycle check before attaching or reparenting `child` onto `new_parent`.
/// On acyclic tables, returning `Ok(())` proves `new_parent` has no ancestor equal to `child`.
pub fn mount_check_no_mount_cycle(metas: &[MountNodeMeta], child: usize, new_parent: usize) -> (res: Result<()>)
    ensures
        res.is_ok() ==> child < metas@.len() && new_parent < metas@.len() && child != new_parent && metas@[new_parent as int].live,
        spec_mount_acyclic(metas@) && res.is_ok() ==> (
            forall|st: nat| #[trigger] spec_walk_parent(metas@, new_parent as int, st) != Some(child as int)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let n = metas.len();
    if child >= n || new_parent >= n || !metas[new_parent].live || child == new_parent {
        return Err(EINVAL);
    }
    let mut cur = new_parent;
    let mut step: usize = 0;
    proof {
        reveal_with_fuel(spec_walk_parent, 1);
    }
    while step < n
        invariant
            0 <= step <= n == metas@.len(),
            0 <= child < n,
            0 <= new_parent < n,
            metas@[new_parent as int].live,
            child != new_parent,
            0 <= cur < n,
            metas@[cur as int].live,
            cur != child,
            spec_walk_parent(metas@, new_parent as int, step as nat) == Some(cur as int),
            forall|k: nat| 0 <= k <= step ==> #[trigger] spec_walk_parent(metas@, new_parent as int, k) != Some(child as int),
        decreases n - step,
    {
        match metas[cur].on {
            Some(loc) => {
                let p = loc.mnt;
                if p >= n || !metas[p].live {
                    return Err(EINVAL);
                }
                assert(spec_mount_parent(metas@, cur as int) == Some(p as int));
                proof {
                    lemma_walk_parent_step_one(metas@, new_parent as int, step as nat, cur as int, p as int);
                }
                if p == child {
                    return Err(EINVAL);
                }
                cur = p;
                step += 1;
            }
            None => {
                proof {
                    assert(spec_mount_parent(metas@, cur as int).is_none());
                    lemma_walk_parent_step_none(metas@, new_parent as int, step as nat, cur as int);
                    assert forall|st: nat| #[trigger] spec_walk_parent(metas@, new_parent as int, st) != Some(child as int) by {
                        if st <= step {
                        } else {
                            assert(spec_walk_parent(metas@, new_parent as int, st).is_none());
                        }
                    };
                }
                return Ok(());
            }
        }
    }
    Err(EINVAL)
}

/// Activate `root_id` at `at` and cascade `live = true` down its attached subtree.
pub fn mount_activate_attached_subtree_meta(metas: &mut [MountNodeMeta], root_id: usize, at: Loc) -> (res: Result<()>)
    ensures
        final(metas)@.len() == old(metas)@.len(),
        res.is_ok() ==> root_id < final(metas)@.len() && final(metas)@[root_id as int].live && final(metas)@[root_id as int].on == Some(at),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let n = metas.len();
    if root_id >= n {
        return Err(EINVAL);
    }
    let mut root_node = metas[root_id];
    root_node.on = Some(at);
    metas[root_id] = root_node;
    let mut live_set: Vec<usize> = Vec::new();
    live_set.push(root_id);
    let mut outer: usize = 0;
    while outer < n
        invariant
            0 <= outer <= n == metas@.len(),
            live_set@.len() >= 1,
            live_set@[0] == root_id,
            metas@[root_id as int].on == Some(at),
            forall|k: int| 0 <= k < live_set@.len() ==> live_set@[k] < n,
        decreases n - outer,
    {
        let prev_len = live_set.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n == metas@.len(),
                live_set@.len() >= prev_len >= 1,
                live_set@[0] == root_id,
                metas@[root_id as int].on == Some(at),
                forall|k: int| 0 <= k < live_set@.len() ==> live_set@[k] < n,
            decreases n - i,
        {
            if !metas[i].live && !vec_contains_usize(live_set.as_slice(), i) {
                if let Some(o) = metas[i].on {
                    if vec_contains_usize(live_set.as_slice(), o.mnt) {
                        live_set.push(i);
                    }
                }
            }
            i += 1;
        }
        if live_set.len() == prev_len {
            break;
        }
        outer += 1;
    }
    let mut k: usize = 0;
    while k < live_set.len()
        invariant
            0 <= k <= live_set@.len(),
            metas@.len() == n,
            forall|j: int| 0 <= j < live_set@.len() ==> live_set@[j] < n,
            metas@[root_id as int].on == Some(at),
            k > 0 ==> metas@[root_id as int].live,
            forall|j: int| 0 <= j < k ==> metas@[live_set@[j] as int].live,
            live_set@[0] == root_id,
        decreases live_set@.len() - k,
    {
        let idx = live_set[k];
        let mut m = metas[idx];
        m.live = true;
        metas[idx] = m;
        k += 1;
    }
    Ok(())
}

/// Update parent mountpoint for `src_mnt` after cycle verification (`move_mount_at`).
pub fn mount_move_set_parent_meta(metas: &mut [MountNodeMeta], src_mnt: usize, at: Loc) -> (res: Result<()>)
    ensures
        final(metas)@.len() == old(metas)@.len(),
        res.is_ok() ==> src_mnt < final(metas)@.len() && final(metas)@[src_mnt as int].on == Some(at),
{
    if src_mnt >= metas.len() {
        return Err(EINVAL);
    }
    let mut m = metas[src_mnt];
    m.on = Some(at);
    metas[src_mnt] = m;
    Ok(())
}

/// Slide detached `mnt_id` beneath existing live mount `to` (`attach_mount_beneath`).
pub fn mount_attach_beneath_meta(metas: &mut [MountNodeMeta], mnt_id: usize, to: Loc) -> (res: Result<Loc>)
    ensures
        final(metas)@.len() == old(metas)@.len(),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let n = metas.len();
    if mnt_id == 0 || mnt_id == to.mnt || to.mnt == 0 || mnt_id >= n || to.mnt >= n {
        return Err(EINVAL);
    }
    if !metas[to.mnt].live || metas[to.mnt].root != to.ino || metas[to.mnt].on.is_none() {
        return Err(EINVAL);
    }
    let orig_on = metas[to.mnt].on;
    let new_root = metas[mnt_id].root;
    let mut mnode = metas[mnt_id];
    mnode.on = orig_on;
    metas[mnt_id] = mnode;
    let mut live_set: Vec<usize> = Vec::new();
    live_set.push(mnt_id);
    let mut outer: usize = 0;
    while outer < n
        invariant
            0 <= outer <= n == metas@.len(),
            forall|k: int| 0 <= k < live_set@.len() ==> live_set@[k] < n,
        decreases n - outer,
    {
        let prev = live_set.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n == metas@.len(),
                forall|k: int| 0 <= k < live_set@.len() ==> live_set@[k] < n,
            decreases n - i,
        {
            if !metas[i].live && !vec_contains_usize(live_set.as_slice(), i) {
                if let Some(o) = metas[i].on {
                    if vec_contains_usize(live_set.as_slice(), o.mnt) {
                        live_set.push(i);
                    }
                }
            }
            i += 1;
        }
        if live_set.len() == prev {
            break;
        }
        outer += 1;
    }
    let mut k: usize = 0;
    while k < live_set.len()
        invariant
            0 <= k <= live_set@.len(),
            metas@.len() == n,
            forall|j: int| 0 <= j < live_set@.len() ==> live_set@[j] < n,
        decreases live_set@.len() - k,
    {
        let idx = live_set[k];
        let mut m = metas[idx];
        m.live = true;
        metas[idx] = m;
        k += 1;
    }
    let mut tm = metas[to.mnt];
    tm.on = Some(Loc { mnt: mnt_id, ino: new_root });
    metas[to.mnt] = tm;
    Ok(Loc { mnt: mnt_id, ino: new_root })
}

/// Swap mountparent links in `pivot_root`.
pub fn mount_pivot_root_meta(metas: &mut [MountNodeMeta], cur_root: Loc, new_root: Loc, put_old: Loc) -> (res: Result<()>)
    ensures
        final(metas)@.len() == old(metas)@.len(),
        res.is_ok() ==> cur_root.mnt < final(metas)@.len() && new_root.mnt < final(metas)@.len()
            && final(metas)@[new_root.mnt as int].on == old(metas)@[cur_root.mnt as int].on
            && final(metas)@[cur_root.mnt as int].on == Some(put_old),
{
    let n = metas.len();
    if new_root.mnt >= n || put_old.mnt >= n || cur_root.mnt >= n {
        return Err(EINVAL);
    }
    if new_root.mnt == cur_root.mnt || put_old.mnt == cur_root.mnt {
        return Err(EBUSY);
    }
    if metas[new_root.mnt].root != new_root.ino || !metas[new_root.mnt].live {
        return Err(EBUSY);
    }
    let old_on = metas[cur_root.mnt].on;
    let mut nr = metas[new_root.mnt];
    nr.on = old_on;
    metas[new_root.mnt] = nr;
    let mut cr = metas[cur_root.mnt];
    cr.on = Some(put_old);
    metas[cur_root.mnt] = cr;
    Ok(())
}

/// Return the topmost live mount root covering namespace root `root_mnt`.
pub fn mount_topmost_root(metas: &[MountNodeMeta], root_mnt: usize) -> (res: Loc)
    ensures
        metas@.len() > 0 ==> res.mnt < metas@.len(),
{
    let n = metas.len();
    if n == 0 {
        return Loc { mnt: 0, ino: 1 };
    }
    let rm = if root_mnt < n { root_mnt } else { 0 };
    let mut cur = Loc { mnt: rm, ino: metas[rm].root };
    let mut step: usize = 0;
    while step < n
        invariant
            0 <= step <= n,
            n == metas@.len(),
            cur.mnt < n,
        decreases n - step,
    {
        let mut found: Option<Loc> = None;
        let mut j: usize = 0;
        while j < n
            invariant
                0 <= j <= n,
                n == metas@.len(),
                found.is_some() ==> found.unwrap().mnt < n,
            decreases n - j,
        {
            let m = &metas[j];
            if m.live {
                if let Some(on) = m.on {
                    if on.mnt == cur.mnt && on.ino == cur.ino {
                        found = Some(Loc { mnt: j, ino: m.root });
                    }
                }
            }
            j += 1;
        }
        match found {
            Some(nxt) if nxt.mnt != cur.mnt => cur = nxt,
            _ => break,
        }
        step += 1;
    }
    cur
}

/// Collect mount indices in subtree rooted at `root_mnt` (live or detached).
pub fn mount_collect_subtree_ids(metas: &[MountNodeMeta], root_mnt: usize) -> (ids: Vec<usize>)
    ensures
        forall|k: int| 0 <= k < ids@.len() ==> ids@[k] < metas@.len(),
{
    let n = metas.len();
    let mut ids: Vec<usize> = Vec::new();
    if root_mnt >= n {
        return ids;
    }
    ids.push(root_mnt);
    let mut head: usize = 0;
    while head < ids.len() && head < n
        invariant
            0 <= head <= ids@.len(),
            n == metas@.len(),
            forall|k: int| 0 <= k < ids@.len() ==> ids@[k] < n,
        decreases n - head,
    {
        let cur = ids[head];
        head += 1;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n == metas@.len(),
                0 <= head <= ids@.len(),
                forall|k: int| 0 <= k < ids@.len() ==> ids@[k] < n,
            decreases n - i,
        {
            if let Some(o) = metas[i].on {
                if o.mnt == cur && !vec_contains_usize(ids.as_slice(), i) && ids.len() < n {
                    ids.push(i);
                }
            }
            i += 1;
        }
    }
    ids
}

/// Pin an active or live mount slot, refusing unpinned dead inactive slots.
pub fn mount_pin_meta(metas: &mut [MountNodeMeta], mnt: usize) -> (res: Result<()>)
    ensures
        final(metas)@.len() == old(metas)@.len(),
        res.is_ok() <==> (mnt < old(metas)@.len() && (old(metas)@[mnt as int].live || old(metas)@[mnt as int].fs_active)),
        res.is_ok() ==> final(metas)@[mnt as int].refs >= 1 && final(metas)@[mnt as int].refs >= old(metas)@[mnt as int].refs,
        spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(final(metas)@),
        spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(final(metas)@),
        spec_mount_acyclic(old(metas)@) ==> spec_mount_acyclic(final(metas)@),
{
    if mnt >= metas.len() {
        return Err(EINVAL);
    }
    let m = metas[mnt];
    if !m.live && !m.fs_active {
        return Err(EINVAL);
    }
    let mut updated = m;
    updated.refs = if updated.refs < usize::MAX { updated.refs + 1 } else { usize::MAX };
    metas[mnt] = updated;
    proof {
        if spec_mount_acyclic(old(metas)@) {
            lemma_same_links_preserves_acyclic(old(metas)@, metas@);
        }
    }
    Ok(())
}

/// Unpin a mount slot; returns `Ok(Some(fs_id))` when the last pin on an unmounted slot clears `fs_active`.
pub fn mount_unpin_meta(metas: &mut [MountNodeMeta], mnt: usize) -> (res: Result<Option<usize>>)
    ensures
        final(metas)@.len() == old(metas)@.len(),
        res.is_err() <==> mnt >= old(metas)@.len(),
        res.is_ok() ==> ({
            let old_m = old(metas)@[mnt as int];
            let new_m = final(metas)@[mnt as int];
            new_m.refs <= old_m.refs
            && new_m.refs == (if old_m.refs > 0 { old_m.refs - 1 } else { 0 })
            && (new_m.refs > 0 || new_m.live ==> res.unwrap().is_none() && new_m.fs_active == old_m.fs_active)
            && ((!old_m.live && new_m.refs == 0 && old_m.fs_active) ==> (!new_m.fs_active && new_m.fs_id == 0 && res.unwrap().is_some()))
        }),
        spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(final(metas)@),
        spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(final(metas)@),
        spec_mount_acyclic(old(metas)@) ==> spec_mount_acyclic(final(metas)@),
{
    if mnt >= metas.len() {
        return Err(EINVAL);
    }
    let old_m = metas[mnt];
    let next_refs = old_m.refs.saturating_sub(1);
    let mut new_m = old_m;
    new_m.refs = next_refs;
    let released = if !new_m.live && next_refs == 0 && new_m.fs_active {
        let old_id = new_m.fs_id;
        new_m.fs_active = false;
        new_m.fs_id = 0;
        new_m.shared_group = 0;
        new_m.master_group = 0;
        Some(old_id)
    } else {
        None
    };
    metas[mnt] = new_m;
    proof {
        if spec_mount_acyclic(old(metas)@) {
            lemma_same_links_preserves_acyclic(old(metas)@, metas@);
        }
    }
    Ok(released)
}

pub fn mount_can_prune_entry(m: &MountNodeMeta, has_open_refs: bool) -> (prune: bool)
    ensures
        prune <==> (!m.live && m.refs == 0 && m.fs_active && !has_open_refs),
{
    !m.live && m.refs == 0 && m.fs_active && !has_open_refs
}

/// Mark a dead, unpinned slot as `fs_active = false` during `PruneDeadMounts`.
pub fn mount_mark_pruned_meta(metas: &mut [MountNodeMeta], idx: usize)
    requires
        idx < old(metas)@.len(),
        !old(metas)@[idx as int].live,
        old(metas)@[idx as int].refs == 0,
    ensures
        final(metas)@.len() == old(metas)@.len(),
        !final(metas)@[idx as int].fs_active,
        final(metas)@[idx as int].fs_id == 0,
        spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(final(metas)@),
        spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(final(metas)@),
        spec_mount_acyclic(old(metas)@) ==> spec_mount_acyclic(final(metas)@),
{
    let mut m = metas[idx];
    m.fs_active = false;
    m.fs_id = 0;
    m.shared_group = 0;
    m.master_group = 0;
    metas[idx] = m;
    proof {
        if spec_mount_acyclic(old(metas)@) {
            lemma_same_links_preserves_acyclic(old(metas)@, metas@);
        }
    }
}

proof fn lemma_walk_parent_drop_last(prev_s: Seq<MountNodeMeta>, next_s: Seq<MountNodeMeta>, j: int, steps: nat)
    requires
        prev_s.len() >= 2,
        next_s =~= prev_s.drop_last(),
        spec_mount_links_valid(prev_s),
        !prev_s[prev_s.len() - 1].live,
        0 <= j < next_s.len(),
    ensures
        spec_walk_parent(next_s, j, steps) == spec_walk_parent(prev_s, j, steps),
    decreases steps,
{
    if steps > 0 {
        if let Some(p) = spec_mount_parent(prev_s, j) {
            assert(prev_s[p].live);
            assert(p < prev_s.len() - 1);
            assert(next_s[p] == prev_s[p]);
            assert(spec_mount_parent(next_s, j) == Some(p));
            lemma_walk_parent_drop_last(prev_s, next_s, p, (steps - 1) as nat);
        }
    }
}

proof fn lemma_pop_dead_tail_preserves_acyclic(prev_s: Seq<MountNodeMeta>, next_s: Seq<MountNodeMeta>)
    requires
        spec_mount_acyclic(prev_s),
        prev_s.len() >= 2,
        next_s =~= prev_s.drop_last(),
        !prev_s[prev_s.len() - 1].live,
    ensures
        spec_mount_acyclic(next_s),
{
    reveal(spec_mount_acyclic);
    assert(spec_mount_links_valid(next_s)) by {
        assert forall|i: int| #![auto] 0 <= i < next_s.len() && next_s[i].live implies match next_s[i].on {
            Some(loc) => 0 <= (loc.mnt as int) < next_s.len() && next_s[loc.mnt as int].live,
            None => true,
        } by {
            assert(next_s[i] == prev_s[i]);
            if let Some(loc) = next_s[i].on {
                assert((loc.mnt as int) < prev_s.len());
                assert(prev_s[loc.mnt as int].live);
                assert((loc.mnt as int) != prev_s.len() - 1);
            }
        };
    };
    assert forall|i: int, st: nat| #![auto] 0 <= i < next_s.len() && 1 <= st <= next_s.len() implies
        spec_walk_parent(next_s, i, st) != Some(i) by {
        lemma_walk_parent_drop_last(prev_s, next_s, i, st);
    };
}

/// Trim dead, unpinned, inactive slots from the tail while preserving slot `0` and all invariants.
pub fn mount_pop_dead_tail_meta(metas: &mut Vec<MountNodeMeta>) -> (popped: usize)
    ensures
        old(metas)@.len() >= 1 ==> final(metas)@.len() >= 1,
        final(metas)@.len() <= old(metas)@.len(),
        spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(final(metas)@),
        spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(final(metas)@),
        spec_mount_acyclic(old(metas)@) ==> spec_mount_acyclic(final(metas)@),
{
    let mut popped: usize = 0;
    while metas.len() > 1
        invariant
            old(metas)@.len() >= 1 ==> metas@.len() >= 1,
            metas@.len() <= old(metas)@.len(),
            spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(metas@),
            spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(metas@),
            spec_mount_acyclic(old(metas)@) ==> spec_mount_acyclic(metas@),
        decreases metas@.len(),
    {
        let idx = metas.len() - 1;
        let last = metas[idx];
        if !last.live && !last.fs_active && last.refs == 0 {
            let ghost prev_s = metas@;
            let _ = metas.pop();
            proof {
                if spec_mount_acyclic(prev_s) {
                    lemma_pop_dead_tail_preserves_acyclic(prev_s, metas@);
                }
            }
            popped = popped.saturating_add(1);
        } else {
            break;
        }
    }
    popped
}

pub open spec fn spec_has_live_child(s: Seq<MountNodeMeta>, parent: usize) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).live && s[i].on.is_some() && s[i].on.unwrap().mnt == parent
}

/// Live precondition check for `umount` / `umount_detach`.
/// Proves active child mounts cause `Err(EBUSY)` when `!detach`, and invalid/root mounts cause `Err(EINVAL)`.
pub fn mount_check_umount_preconditions(metas: &[MountNodeMeta], l: Loc, detach: bool) -> (res: Result<()>)
    ensures
        (l.mnt >= metas@.len() || !metas@[l.mnt as int].live || l.ino != metas@[l.mnt as int].root || metas@[l.mnt as int].on.is_none())
            ==> (res.is_err() && res.unwrap_err() == EINVAL),
        (!detach && l.mnt < metas@.len() && metas@[l.mnt as int].live && l.ino == metas@[l.mnt as int].root && metas@[l.mnt as int].on.is_some()
            && spec_has_live_child(metas@, l.mnt))
            ==> (res.is_err() && res.unwrap_err() == EBUSY),
        res.is_ok() <==> (
            l.mnt < metas@.len()
            && metas@[l.mnt as int].live
            && l.ino == metas@[l.mnt as int].root
            && metas@[l.mnt as int].on.is_some()
            && (detach || !spec_has_live_child(metas@, l.mnt))
        ),
{
    if l.mnt >= metas.len() {
        return Err(EINVAL);
    }
    let x = metas[l.mnt];
    if !x.live || l.ino != x.root || x.on.is_none() {
        return Err(EINVAL);
    }
    if !detach {
        let mut i: usize = 0;
        while i < metas.len()
            invariant
                0 <= i <= metas@.len(),
                !detach,
                l.mnt < metas@.len() && metas@[l.mnt as int].live && l.ino == metas@[l.mnt as int].root && metas@[l.mnt as int].on.is_some(),
                forall|k: int| 0 <= k < i ==> !((#[trigger] metas@[k]).live && metas@[k].on.is_some() && metas@[k].on.unwrap().mnt == l.mnt),
            decreases metas@.len() - i,
        {
            if metas[i].live {
                if let Some(o) = metas[i].on {
                    if o.mnt == l.mnt {
                        assert(metas@[i as int].live && metas@[i as int].on.is_some() && metas@[i as int].on.unwrap().mnt == l.mnt);
                        assert(spec_has_live_child(metas@, l.mnt));
                        assert(!detach && spec_has_live_child(metas@, l.mnt));
                        return Err(EBUSY);
                    }
                }
            }
            i += 1;
        }
    }
    Ok(())
}

/// Count unmounted zero-ref active slots in `metas` sharing `fs_id == ptr`.
pub fn mount_count_removed_same_fs(metas: &[MountNodeMeta], dead_mnts: &[usize], ptr: usize) -> (cnt: usize)
    ensures
        cnt <= dead_mnts@.len(),
{
    let mut cnt: usize = 0;
    let mut i: usize = 0;
    while i < dead_mnts.len()
        invariant
            0 <= i <= dead_mnts@.len(),
            cnt <= i,
        decreases dead_mnts@.len() - i,
    {
        let m = dead_mnts[i];
        if m < metas.len() {
            let e = metas[m];
            if e.refs == 0 && e.fs_active && e.fs_id == ptr {
                cnt += 1;
            }
        }
        i += 1;
    }
    cnt
}

/// Refuse non-detached `umount` with `EBUSY` if pinned (`refs > 0`) or open file descriptors remain on the sole surviving mount(s).
pub fn mount_check_busy_refs(
    refs: usize,
    fs_active: bool,
    has_open_refs: bool,
    mount_refs: usize,
    removed_same: usize,
) -> (res: Result<()>)
    ensures
        refs > 0 ==> (res.is_err() && res.unwrap_err() == EBUSY),
        (fs_active && has_open_refs && mount_refs <= removed_same) ==> (res.is_err() && res.unwrap_err() == EBUSY),
        res.is_ok() <==> (refs == 0 && !(fs_active && has_open_refs && mount_refs <= removed_same)),
{
    if refs > 0 {
        return Err(EBUSY);
    }
    if fs_active && has_open_refs && mount_refs <= removed_same {
        return Err(EBUSY);
    }
    Ok(())
}

pub open spec fn spec_umount_allowed(
    metas: Seq<MountNodeMeta>,
    l: Loc,
    detach: bool,
    has_open_refs: bool,
    mount_refs: usize,
    removed_same: usize,
) -> bool {
    l.mnt < metas.len()
        && metas[l.mnt as int].live
        && l.ino == metas[l.mnt as int].root
        && metas[l.mnt as int].on.is_some()
        && (detach || !spec_has_live_child(metas, l.mnt))
        && metas[l.mnt as int].refs == 0
        && !(metas[l.mnt as int].fs_active && has_open_refs && mount_refs <= removed_same)
}

proof fn lemma_total_pin_refs_ge_elem(s: Seq<MountNodeMeta>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        spec_total_pin_refs(s) >= s[idx].refs as int,
    decreases s.len(),
{
    if idx == 0 {
        theorem_total_pin_refs_nonneg(s.drop_first());
    } else {
        lemma_total_pin_refs_ge_elem(s.drop_first(), idx - 1);
    }
}

/// Named theorem verifying busy-mount refusal across child mounts (acyclicity prevents self-child),
/// positive pin refcounts (reflected in `spec_total_pin_refs`), and active open files on the last mount.
pub proof fn theorem_umount_refuses_busy_or_active_child(
    metas: Seq<MountNodeMeta>,
    l: Loc,
    c: int,
    detach: bool,
    has_open_refs: bool,
    mount_refs: usize,
    removed_same: usize,
)
    requires
        spec_mount_acyclic(metas),
        l.mnt < metas.len(),
    ensures
        (!detach && 0 <= c < metas.len() && metas[c].live && metas[c].on.is_some() && metas[c].on.unwrap().mnt == l.mnt)
            ==> (c != l.mnt as int && spec_has_live_child(metas, l.mnt) && !spec_umount_allowed(metas, l, detach, has_open_refs, mount_refs, removed_same)),
        metas[l.mnt as int].refs > 0
            ==> (spec_total_pin_refs(metas) >= metas[l.mnt as int].refs as int && spec_total_pin_refs(metas) > 0 && !spec_umount_allowed(metas, l, detach, has_open_refs, mount_refs, removed_same)),
        (metas[l.mnt as int].fs_active && has_open_refs && mount_refs <= removed_same)
            ==> !spec_umount_allowed(metas, l, detach, has_open_refs, mount_refs, removed_same),
{
    if !detach && 0 <= c < metas.len() && metas[c].live && metas[c].on.is_some() && metas[c].on.unwrap().mnt == l.mnt {
        theorem_mount_acyclic_no_self_loop(metas, c);
        assert(spec_has_live_child(metas, l.mnt));
    }
    if metas[l.mnt as int].refs > 0 {
        lemma_total_pin_refs_ge_elem(metas, l.mnt as int);
    }
}

/// Mark mount `idx` unmounted; preserves refcount & local propagation invariants.
pub fn mount_mark_unmounted_meta(metas: &mut [MountNodeMeta], idx: usize) -> (res: (u32, u32, bool, usize))
    requires
        idx < old(metas)@.len(),
    ensures
        final(metas)@.len() == old(metas)@.len(),
        !final(metas)@[idx as int].live,
        final(metas)@[idx as int].on.is_none(),
        final(metas)@[idx as int].shared_group == 0,
        final(metas)@[idx as int].master_group == 0,
        final(metas)@[idx as int].refs == old(metas)@[idx as int].refs,
        (old(metas)@[idx as int].refs == 0) ==> !final(metas)@[idx as int].fs_active && final(metas)@[idx as int].fs_id == 0,
        spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(final(metas)@),
        spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(final(metas)@),
{
    let old_m = metas[idx];
    let old_sg = old_m.shared_group;
    let old_mg = old_m.master_group;
    let old_fs_id = old_m.fs_id;
    let mut new_m = old_m;
    new_m.live = false;
    new_m.on = None;
    new_m.shared_group = 0;
    new_m.master_group = 0;
    let mut became_inactive = false;
    if new_m.refs == 0 {
        if new_m.fs_active {
            new_m.fs_active = false;
            became_inactive = true;
        }
        new_m.fs_id = 0;
    }
    metas[idx] = new_m;
    (old_sg, old_mg, became_inactive, old_fs_id)
}

/// Live overmount reparent walk used during `umount_opts` (`dead` set reparenting).
pub fn mount_find_reparent_target(metas: &[MountNodeMeta], start_mnt: usize, will_unmount: &[bool]) -> (mp: Option<Loc>)
    requires
        will_unmount@.len() == metas@.len(),
    ensures
        mp.is_some() ==> mp.unwrap().mnt < metas@.len(),
{
    let n = metas.len();
    let mut cur = start_mnt;
    let mut mp: Option<Loc> = None;
    let mut step: usize = 0;
    while step < n && cur < n && will_unmount[cur]
        invariant
            0 <= step <= n == metas@.len(),
            will_unmount@.len() == n,
            mp.is_some() ==> mp.unwrap().mnt < n,
        decreases n - step,
    {
        match metas[cur].on {
            Some(loc) => {
                if loc.mnt >= n {
                    return mp;
                }
                mp = Some(loc);
                cur = loc.mnt;
                step += 1;
            }
            None => return None,
        }
    }
    mp
}

pub open spec fn spec_has_live_peer(s: Seq<MountNodeMeta>, sg: u32) -> bool {
    sg != 0u32 && exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).live && s[i].shared_group == sg
}

/// Check if any live mount in `metas` belongs to `shared_group == sg`.
pub fn prop_has_live_peer_ns(metas: &[MountNodeMeta], sg: u32) -> (found: bool)
    ensures
        found <==> spec_has_live_peer(metas@, sg),
{
    if sg == 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < metas.len()
        invariant
            0 <= i <= metas@.len(),
            sg != 0u32,
            forall|k: int| 0 <= k < i ==> !((#[trigger] metas@[k]).live && metas@[k].shared_group == sg),
        decreases metas@.len() - i,
    {
        if metas[i].live && metas[i].shared_group == sg {
            assert(0 <= (i as int) < metas@.len() && metas@[i as int].live && metas@[i as int].shared_group == sg);
            assert(spec_has_live_peer(metas@, sg));
            return true;
        }
        i += 1;
    }
    false
}

/// Append all live nonzero `shared_group` ids from `metas` into `live_sgs`.
pub fn prop_collect_live_sgs_ns(metas: &[MountNodeMeta], live_sgs: &mut Vec<u32>)
    ensures
        forall|x: u32| #[trigger] spec_contains_u32(old(live_sgs)@, x) ==> spec_contains_u32(final(live_sgs)@, x),
        forall|i: int| 0 <= i < metas@.len() && (#[trigger] metas@[i]).live && metas@[i].shared_group != 0
            ==> spec_contains_u32(final(live_sgs)@, metas@[i].shared_group),
        forall|x: u32| #[trigger] spec_contains_u32(final(live_sgs)@, x) ==> (
            spec_contains_u32(old(live_sgs)@, x)
            || exists|i: int| 0 <= i < metas@.len() && (#[trigger] metas@[i]).live && metas@[i].shared_group == x && x != 0
        ),
{
    let mut i: usize = 0;
    while i < metas.len()
        invariant
            0 <= i <= metas@.len(),
            forall|x: u32| #[trigger] spec_contains_u32(old(live_sgs)@, x) ==> spec_contains_u32(live_sgs@, x),
            forall|k: int| 0 <= k < i && (#[trigger] metas@[k]).live && metas@[k].shared_group != 0
                ==> spec_contains_u32(live_sgs@, metas@[k].shared_group),
            forall|x: u32| #[trigger] spec_contains_u32(live_sgs@, x) ==> (
                spec_contains_u32(old(live_sgs)@, x)
                || exists|k: int| 0 <= k < i && (#[trigger] metas@[k]).live && metas@[k].shared_group == x && x != 0
            ),
        decreases metas@.len() - i,
    {
        let m = metas[i];
        if m.live && m.shared_group != 0 && !vec_contains_u32(live_sgs.as_slice(), m.shared_group) {
            let ghost prev_sgs = live_sgs@;
            let sg = m.shared_group;
            live_sgs.push(sg);
            proof {
                assert(live_sgs@ == prev_sgs.push(sg));
                assert forall|x: u32| #[trigger] spec_contains_u32(prev_sgs, x) implies spec_contains_u32(live_sgs@, x) by {
                    let k = choose|k: int| 0 <= k < prev_sgs.len() && prev_sgs[k] == x;
                    assert(live_sgs@[k] == prev_sgs[k]);
                };
                assert(live_sgs@[prev_sgs.len() as int] == sg);
                assert forall|x: u32| #[trigger] spec_contains_u32(live_sgs@, x) implies (
                    spec_contains_u32(old(live_sgs)@, x)
                    || exists|k: int| 0 <= k < (i + 1) && (#[trigger] metas@[k]).live && metas@[k].shared_group == x && x != 0
                ) by {
                    let j = choose|j: int| 0 <= j < live_sgs@.len() && live_sgs@[j] == x;
                    if j < prev_sgs.len() {
                        assert(prev_sgs[j] == x);
                        assert(spec_contains_u32(prev_sgs, x));
                        if !spec_contains_u32(old(live_sgs)@, x) {
                            let k = choose|k: int| 0 <= k < i && (#[trigger] metas@[k]).live && metas@[k].shared_group == x && x != 0;
                            assert(0 <= k < (i + 1) && metas@[k].live && metas@[k].shared_group == x && x != 0);
                        }
                    } else {
                        assert(j == prev_sgs.len() && x == sg);
                        assert(metas@[i as int].live && metas@[i as int].shared_group == x && x != 0);
                    }
                };
            }
        }
        i += 1;
    }
}

fn lookup_dead_sg_parent(dead_keys: &[u32], dead_vals: &[u32], cur: u32) -> (next: u32)
    requires
        dead_keys@.len() == dead_vals@.len(),
{
    let mut i: usize = 0;
    while i < dead_keys.len()
        invariant
            0 <= i <= dead_keys@.len() == dead_vals@.len(),
        decreases dead_keys@.len() - i,
    {
        if dead_keys[i] == cur {
            return dead_vals[i];
        }
        i += 1;
    }
    0
}

/// Reparent surviving slaves whose `master_group` was dissolved, guaranteeing every live slave points to a live peer group in `live_sgs`.
pub fn prop_reparent_slaves_ns(
    metas: &mut [MountNodeMeta],
    live_sgs: &[u32],
    dead_keys: &[u32],
    dead_vals: &[u32],
)
    requires
        dead_keys@.len() == dead_vals@.len(),
    ensures
        final(metas)@.len() == old(metas)@.len(),
        spec_slaves_backed_by(final(metas)@, live_sgs@),
        spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(final(metas)@),
        spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(final(metas)@),
        spec_mount_acyclic(old(metas)@) ==> spec_mount_acyclic(final(metas)@),
{
    let n = metas.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n == metas@.len(),
            dead_keys@.len() == dead_vals@.len(),
            forall|k: int| #![auto] 0 <= k < n && k >= i ==> metas@[k] == old(metas)@[k],
            forall|k: int| #![auto] 0 <= k < i && metas@[k].live && metas@[k].master_group != 0
                ==> spec_contains_u32(live_sgs@, metas@[k].master_group),
            forall|k: int| #![auto] 0 <= k < i ==> (
                metas@[k].live == old(metas)@[k].live
                && metas@[k].on == old(metas)@[k].on
                && metas@[k].unbindable == old(metas)@[k].unbindable
                && metas@[k].shared_group == old(metas)@[k].shared_group
                && metas@[k].fs_active == old(metas)@[k].fs_active
                && metas@[k].refs == old(metas)@[k].refs
                && metas@[k].fs_id == old(metas)@[k].fs_id
                && (spec_prop_node_ok(old(metas)@[k]) ==> spec_prop_node_ok(metas@[k]))
            ),
        decreases n - i,
    {
        let mut m = metas[i];
        if m.live && m.master_group != 0 && !vec_contains_u32(live_sgs, m.master_group) {
            let mut cur = m.master_group;
            let mut hops: usize = 0;
            while cur != 0 && !vec_contains_u32(live_sgs, cur) && hops < 128
                invariant
                    0 <= hops <= 128,
                    dead_keys@.len() == dead_vals@.len(),
                decreases 128 - hops,
            {
                cur = lookup_dead_sg_parent(dead_keys, dead_vals, cur);
                hops += 1;
            }
            if cur != 0 && !vec_contains_u32(live_sgs, cur) {
                cur = 0;
            }
            if m.unbindable || (m.shared_group != 0 && cur == m.shared_group) {
                cur = 0;
            }
            m.master_group = cur;
            metas[i] = m;
        }
        i += 1;
    }
    proof {
        if spec_mount_acyclic(old(metas)@) {
            lemma_same_links_preserves_acyclic(old(metas)@, metas@);
        }
    }
}

/// Collect propagatable subtree rooted at `attached_root`, proving no `unbindable` mount enters the propagation set.
pub fn prop_collect_attached_subtree(metas: &[MountNodeMeta], attached_root: usize) -> (sub_ids: Vec<usize>)
    requires
        attached_root < metas@.len(),
    ensures
        forall|k: int| #![auto] 0 <= k < sub_ids@.len() ==> (
            sub_ids@[k] < metas@.len()
            && (!metas@[attached_root as int].unbindable ==> !metas@[sub_ids@[k] as int].unbindable)
        ),
        forall|k: int| #![auto] 1 <= k < sub_ids@.len() ==> (
            metas@[sub_ids@[k] as int].live && !metas@[sub_ids@[k] as int].unbindable
        ),
{
    let n = metas.len();
    let mut sub_ids: Vec<usize> = Vec::new();
    sub_ids.push(attached_root);
    let mut head: usize = 0;
    while head < sub_ids.len() && head < n
        invariant
            0 <= head <= sub_ids@.len(),
            n == metas@.len(),
            sub_ids@[0] == attached_root,
            attached_root < n,
            forall|k: int| #![auto] 0 <= k < sub_ids@.len() ==> sub_ids@[k] < n,
            forall|k: int| #![auto] 1 <= k < sub_ids@.len() ==> (metas@[sub_ids@[k] as int].live && !metas@[sub_ids@[k] as int].unbindable),
        decreases n - head,
    {
        let cur = sub_ids[head];
        head += 1;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n == metas@.len(),
                0 <= head <= sub_ids@.len(),
                sub_ids@.len() >= 1,
                sub_ids@[0] == attached_root,
                forall|k: int| #![auto] 0 <= k < sub_ids@.len() ==> sub_ids@[k] < n,
                forall|k: int| #![auto] 1 <= k < sub_ids@.len() ==> (metas@[sub_ids@[k] as int].live && !metas@[sub_ids@[k] as int].unbindable),
            decreases n - i,
        {
            if metas[i].live && !metas[i].unbindable && !vec_contains_usize(sub_ids.as_slice(), i) {
                if let Some(o) = metas[i].on {
                    if o.mnt == cur && sub_ids.len() < n {
                        sub_ids.push(i);
                    }
                }
            }
            i += 1;
        }
    }
    sub_ids
}

/// Apply `MS_SHARED`/`MS_SLAVE`/`MS_PRIVATE`/`MS_UNBINDABLE` to one mount slot, preserving local propagation & refcount/acyclicity invariants.
pub fn prop_apply_set_propagation_ns(
    metas: &mut [MountNodeMeta],
    idx: usize,
    prop: u32,
    fresh_sg: u32,
    has_peer: bool,
) -> (reparent: Option<(u32, u32)>)
    requires
        idx < old(metas)@.len(),
        fresh_sg != 0u32 && fresh_sg != old(metas)@[idx as int].master_group,
    ensures
        final(metas)@.len() == old(metas)@.len(),
        spec_prop_ns_ok(old(metas)@) ==> spec_prop_ns_ok(final(metas)@),
        spec_mount_ref_inv(old(metas)@) ==> spec_mount_ref_inv(final(metas)@),
        spec_mount_acyclic(old(metas)@) ==> spec_mount_acyclic(final(metas)@),
        old(metas)@[idx as int].live ==> ({
            let nm = final(metas)@[idx as int];
            (prop == MS_SHARED ==> (!nm.unbindable && nm.shared_group != 0u32))
            && (prop == MS_SLAVE ==> (!nm.unbindable && nm.shared_group == 0u32))
            && (prop == MS_PRIVATE ==> (!nm.unbindable && nm.shared_group == 0u32 && nm.master_group == 0u32))
            && (prop == MS_UNBINDABLE ==> (nm.unbindable && nm.shared_group == 0u32 && nm.master_group == 0u32))
        }),
{
    let mut x = metas[idx];
    if !x.live {
        return None;
    }
    let old_sg = x.shared_group;
    let old_mg = x.master_group;
    let rep = if prop == MS_SHARED {
        x.unbindable = false;
        if x.shared_group == 0 {
            x.shared_group = fresh_sg;
        }
        metas[idx] = x;
        None
    } else if prop == MS_SLAVE {
        x.unbindable = false;
        x.shared_group = 0;
        let r = if old_sg != 0 {
            if has_peer {
                x.master_group = old_sg;
                None
            } else {
                x.master_group = old_mg;
                Some((old_sg, old_mg))
            }
        } else {
            None
        };
        metas[idx] = x;
        r
    } else if prop == MS_PRIVATE || prop == MS_UNBINDABLE {
        x.shared_group = 0;
        x.master_group = 0;
        x.unbindable = prop == MS_UNBINDABLE;
        metas[idx] = x;
        if old_sg != 0 && !has_peer {
            Some((old_sg, old_mg))
        } else {
            None
        }
    } else {
        None
    };
    proof {
        if spec_mount_acyclic(old(metas)@) {
            lemma_same_links_preserves_acyclic(old(metas)@, metas@);
        }
    }
    rep
}

/// Filter criterion for direct peer propagation targets.
pub fn prop_is_direct_peer_candidate(pm: &MountNodeMeta, parent_sg: u32) -> (ok: bool)
    ensures
        ok <==> (parent_sg != 0u32 && pm.live && !pm.unbindable && pm.shared_group == parent_sg),
{
    parent_sg != 0 && pm.live && !pm.unbindable && pm.shared_group == parent_sg
}

/// Named theorem: propagation graph consistency ensures no unbindable peer leaks, no dead group leaks, and live slave backing after reparenting.
pub proof fn theorem_propagation_consistency(s: Seq<MountNodeMeta>, live_sgs: Seq<u32>, i: int)
    requires
        spec_prop_ns_ok(s),
        spec_slaves_backed_by(s, live_sgs),
        0 <= i < s.len(),
    ensures
        s[i].unbindable ==> (s[i].shared_group == 0 && s[i].master_group == 0),
        (!s[i].live && !s[i].fs_active) ==> (s[i].shared_group == 0 && s[i].master_group == 0),
        (s[i].live && s[i].master_group != 0) ==> spec_contains_u32(live_sgs, s[i].master_group),
{
}

} // verus!
