// SPDX-License-Identifier: Apache-2.0
//! ramfs: every file lives in memory and nowhere else. The rootfs the
//! initramfs unpacks into, and tmpfs's behaviour without its size limit
//! (fs/ramfs/inode.c, mm/shmem.c).
use crate::*;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::rwsem::RwSem;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub exec static RAMFS_MUT_GEN: AtomicU64Cell = AtomicU64Cell::new(0);

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn ramfs_mut_gen() -> u64 {
    RAMFS_MUT_GEN.load()
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn bump_ramfs_mut_gen() {
    let _ = RAMFS_MUT_GEN.fetch_add(2);
}

struct RamFsMutGuard;

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn ramfs_begin_mut() -> RamFsMutGuard {
    let _ = RAMFS_MUT_GEN.fetch_add(1);
    RamFsMutGuard
}

#[cfg(not(verus_keep_ghost))]
impl Drop for RamFsMutGuard {
    #[inline(always)]
    fn drop(&mut self) {
        let _ = RAMFS_MUT_GEN.fetch_add(1);
    }
}

pub const PAGE: usize = 4096;

pub const XATTR_NAME_MAX: usize = 255;
pub const XATTR_SIZE_MAX: usize = 65536;
pub const XATTR_LIST_MAX: usize = 65536;
pub const XATTR_CREATE: u32 = 1;
pub const XATTR_REPLACE: u32 = 2;

pub const FALLOC_FL_KEEP_SIZE: u32 = 1;
pub const FALLOC_FL_PUNCH_HOLE: u32 = 2;
pub const FALLOC_FL_ZERO_RANGE: u32 = 0x10;

/// Fallible zeroed page allocation (returns `None` on OOM instead of aborting).
fn alloc_zeroed_page() -> (res: Option<Vec<u8>>)
    ensures
        res.is_some() ==> ({
            let p = res.unwrap();
            p@.len() == PAGE && forall|i: int| 0 <= i < PAGE ==> p@[i] == 0u8
        }),
{
    let mut v: Vec<u8> = Vec::new();
    if v.try_reserve_exact(PAGE).is_err() {
        return None;
    }
    let mut i: usize = 0;
    while i < PAGE
        invariant
            0 <= i <= PAGE,
            v@.len() == i,
            forall|k: int| 0 <= k < i ==> v@[k] == 0u8,
        decreases PAGE - i,
    {
        v.push(0);
        i += 1;
    }
    Some(v)
}

/// Zero `buf[start..end]` with proven bounds and length preservation.
pub fn zero_range_slice(buf: &mut [u8], start: usize, end: usize)
    requires
        start <= end <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|i: int| start <= i < end ==> final(buf)@[i] == 0u8,
        forall|i: int| 0 <= i < start ==> final(buf)@[i] == old(buf)@[i],
        forall|i: int| end <= i < final(buf)@.len() ==> final(buf)@[i] == old(buf)@[i],
{
    crate::vops::slice_fill(&mut buf[start..end], 0u8);
}

/// Copy `len` bytes from `src[src_off..src_off+len]` into `dst[dst_off..dst_off+len]`.
pub fn copy_range_slice(dst: &mut [u8], dst_off: usize, src: &[u8], src_off: usize, len: usize)
    requires
        (dst_off as int) + (len as int) <= old(dst)@.len(),
        (src_off as int) + (len as int) <= src@.len(),
        (dst_off as int) + (len as int) <= usize::MAX as int,
        (src_off as int) + (len as int) <= usize::MAX as int,
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|i: int| (dst_off as int) <= i < (dst_off as int) + (len as int) ==> final(dst)@[i] == src@[src_off + (i - dst_off)],
        forall|i: int| 0 <= i < dst_off ==> final(dst)@[i] == old(dst)@[i],
        forall|i: int| dst_off + len <= i < final(dst)@.len() ==> final(dst)@[i] == old(dst)@[i],
{
    crate::vops::slice_copy(&mut dst[dst_off..dst_off + len], &src[src_off..src_off + len]);
}

pub open spec fn spec_page_chunk(pos: usize, limit: usize) -> (usize, usize, usize) {
    let page_idx = pos / PAGE;
    let pg_off = pos % PAGE;
    let rem_page = (PAGE - pg_off) as usize;
    let rem_total = (limit - pos) as usize;
    let take = if rem_page < rem_total { rem_page } else { rem_total };
    (page_idx, pg_off, take)
}

/// Compute page-sparse `(page_idx, pg_off, take)` chunk coordinates for `[pos, limit)`.
pub fn page_chunk(pos: usize, limit: usize) -> (chunk: (usize, usize, usize))
    requires
        pos < limit,
    ensures
        chunk == spec_page_chunk(pos, limit),
        chunk.0 == pos / PAGE,
        chunk.1 == pos % PAGE,
        chunk.1 < PAGE,
        chunk.2 > 0usize,
        chunk.1 + chunk.2 <= PAGE,
        pos + chunk.2 <= limit,
{
    let page_idx = pos / PAGE;
    let pg_off = pos % PAGE;
    let rem_page = PAGE - pg_off;
    let rem_total = limit - pos;
    let take = if rem_page < rem_total { rem_page } else { rem_total };
    (page_idx, pg_off, take)
}

/// Compute hole-zeroing / hole-punching bounds `(page_idx, pg_off, step, is_full_page)`.
pub fn hole_zero_chunk(pos: usize, limit: usize) -> (res: (usize, usize, usize, bool))
    requires
        pos < limit,
    ensures
        res.0 == pos / PAGE,
        res.1 == pos % PAGE,
        res.1 < PAGE,
        res.2 > 0usize,
        res.1 + res.2 <= PAGE,
        pos + res.2 <= limit,
        res.3 <==> (res.1 == 0usize && res.2 == PAGE),
{
    let (page_idx, pg_off, step) = page_chunk(pos, limit);
    let full = pg_off == 0 && step == PAGE;
    (page_idx, pg_off, step, full)
}

/// Bounded read length in `[0, buf_len]` clamped by `[off, file_len)`.
pub fn read_total_len(off: usize, buf_len: usize, file_len: usize) -> (n: usize)
    ensures
        off >= file_len ==> n == 0usize,
        off < file_len ==> (
            n <= buf_len
            && off + n <= file_len
            && n == (if buf_len < file_len - off { buf_len } else { (file_len - off) as usize })
        ),
{
    if off >= file_len {
        return 0;
    }
    let avail = file_len - off;
    if buf_len < avail { buf_len } else { avail }
}

/// Checked end offset for `write(off, data.len())`.
pub fn checked_write_end(off: usize, data_len: usize) -> (res: Result<usize>)
    ensures
        res.is_ok() <==> (off as int) + (data_len as int) <= (usize::MAX as int),
        res.is_ok() ==> res.unwrap() as int == (off as int) + (data_len as int),
        res.is_err() ==> res.unwrap_err() == EFBIG,
{
    match off.checked_add(data_len) {
        Some(end) => Ok(end),
        None => Err(EFBIG),
    }
}

/// Updated file size after writing `done` bytes at `off`.
pub fn write_new_file_len(old_len: usize, off: usize, done: usize) -> (new_len: usize)
    requires
        (off as int) + (done as int) <= (usize::MAX as int),
    ensures
        done == 0usize ==> new_len == old_len,
        done > 0usize ==> new_len >= old_len && new_len >= off + done,
{
    if done == 0 {
        return old_len;
    }
    let end = off + done;
    if old_len >= end { old_len } else { end }
}

/// Overflow-free page count kept when truncating a sparse file to `len` bytes.
pub fn truncate_keep_pages(len: usize) -> (keep: usize)
    ensures
        (keep as int) * (PAGE as int) >= (len as int),
        len == 0usize ==> keep == 0usize,
        len > 0usize ==> ((keep - 1) as int) * (PAGE as int) < (len as int),
{
    let q = len / PAGE;
    let r = len % PAGE;
    if r == 0 { q } else { q + 1 }
}

/// Partial-tail `(page_idx, tail_off)` to zero when truncating to `len`.
pub fn truncate_tail_offset(len: usize) -> (tail: Option<(usize, usize)>)
    ensures
        tail.is_some() <==> (len % PAGE != 0usize),
        tail.is_some() ==> ({
            let (pg, off) = tail.unwrap();
            pg == len / PAGE && off == len % PAGE && 0usize < off && off < PAGE
        }),
{
    let off = len % PAGE;
    if off == 0 {
        None
    } else {
        Some((len / PAGE, off))
    }
}

/// Convert optional byte limit into page limit without `u64` overflow.
pub fn max_pages_from_bytes(max_bytes: Option<u64>) -> (max_pages: Option<usize>)
    ensures
        max_bytes.is_none() ==> max_pages.is_none(),
        max_bytes.is_some() ==> max_pages.is_some(),
{
    match max_bytes {
        Some(b) => {
            let q = b / (PAGE as u64);
            let r = b % (PAGE as u64);
            proof {
                assert(q <= u64::MAX / 4096u64) by (nonlinear_arith)
                    requires q == b / 4096u64;
            }
            let pages = if r == 0 { q } else { q + 1 };
            Some(pages as usize)
        }
        None => None,
    }
}

pub fn pages_to_blocks512(num_pages: usize) -> (blocks: u64)
    ensures
        (num_pages as u64) <= u64::MAX / 8u64 ==> blocks == (num_pages as u64) * 8u64,
{
    (num_pages as u64).saturating_mul(8)
}

pub fn size_to_blocks512(size: u64) -> (blocks: u64)
    ensures
        (blocks as int) * 512 >= (size as int),
        size == 0u64 ==> blocks == 0u64,
{
    let q = size / 512;
    if size % 512 == 0 { q } else { q + 1 }
}

/// Validate `fallocate` range `[off, off + len)` and compute `[first_pg, end_pg)` page bounds.
pub fn fallocate_range(off: u64, len: u64) -> (res: Result<(usize, usize, usize)>)
    ensures
        len == 0u64 ==> res.is_err() && res.unwrap_err() == EINVAL,
        res.is_ok() ==> ({
            let (first_pg, end_pg, end) = res.unwrap();
            (off as usize) <= end
            && end as u64 == off + len
            && first_pg == (off as usize) / PAGE
            && first_pg <= end_pg
            && (end_pg as int) * (PAGE as int) >= (end as int)
        }),
        res.is_err() ==> (res.unwrap_err() == EINVAL || res.unwrap_err() == EFBIG),
{
    if len == 0 {
        return Err(EINVAL);
    }
    let end_u64 = match off.checked_add(len) {
        Some(v) => v,
        None => return Err(EFBIG),
    };
    let end = end_u64 as usize;
    let first_pg = (off as usize) / PAGE;
    let end_pg = truncate_keep_pages(end);
    Ok((first_pg, end_pg, end))
}

pub fn can_alloc_page(used: usize, max_pages: Option<usize>) -> (ok: bool)
    ensures
        max_pages.is_none() ==> ok,
        max_pages.is_some() ==> (ok <==> used < max_pages.unwrap()),
{
    match max_pages {
        Some(lim) => used < lim,
        None => true,
    }
}

pub fn can_alloc_pages(used: usize, add: usize, max_pages: Option<usize>) -> (ok: bool)
    ensures
        max_pages.is_none() ==> ok,
        max_pages.is_some() ==> (ok <==> ((used as int) + (add as int) <= (max_pages.unwrap() as int))),
{
    match max_pages {
        Some(lim) => {
            if add > lim {
                false
            } else {
                used <= lim - add
            }
        }
        None => true,
    }
}

pub fn sub_used_pages(used: usize, freed: usize) -> (rem: usize)
    ensures
        rem <= used,
        freed <= used ==> rem == used - freed,
        freed > used ==> rem == 0usize,
{
    used.saturating_sub(freed)
}

// ---- nlink / hardlink accounting -------------------------------------------------

pub fn nlink_for_new_node(mode: u32, is_tmpfile: bool) -> (nlink: u32)
    ensures
        is_tmpfile ==> nlink == 0u32,
        (!is_tmpfile && spec_file_type(mode) == S_IFDIR) ==> nlink == 2u32,
        (!is_tmpfile && spec_file_type(mode) != S_IFDIR) ==> nlink == 1u32,
{
    if is_tmpfile {
        0
    } else if is_dir(mode) {
        2
    } else {
        1
    }
}

pub fn nlink_dir_add(parent_nlink: u32, child_is_dir: bool) -> (new_nlink: u32)
    ensures
        !child_is_dir ==> new_nlink == parent_nlink,
        (child_is_dir && parent_nlink < u32::MAX) ==> new_nlink == parent_nlink + 1u32,
{
    if child_is_dir {
        parent_nlink.saturating_add(1)
    } else {
        parent_nlink
    }
}

pub fn nlink_dir_remove(parent_nlink: u32, child_is_dir: bool) -> (new_nlink: u32)
    ensures
        !child_is_dir ==> new_nlink == parent_nlink,
        child_is_dir ==> new_nlink <= parent_nlink,
        (child_is_dir && parent_nlink > 0u32) ==> new_nlink == parent_nlink - 1u32,
{
    if child_is_dir {
        parent_nlink.saturating_sub(1)
    } else {
        parent_nlink
    }
}

pub fn nlink_unlink(nlink: u32) -> (new_nlink: u32)
    ensures
        new_nlink <= nlink,
        nlink > 0u32 ==> new_nlink == nlink - 1u32,
        nlink == 0u32 ==> new_nlink == 0u32,
{
    nlink.saturating_sub(1)
}

pub fn nlink_hardlink(nlink: u32, is_dir_inode: bool) -> (res: Result<u32>)
    ensures
        is_dir_inode ==> res.is_err() && res.unwrap_err() == EPERM,
        (!is_dir_inode && nlink == u32::MAX) ==> res.is_err() && res.unwrap_err() == EMLINK,
        (!is_dir_inode && nlink < u32::MAX) ==> res == Ok((nlink + 1) as u32),
{
    if is_dir_inode {
        return Err(EPERM);
    }
    match nlink.checked_add(1) {
        Some(v) => Ok(v),
        None => Err(EMLINK),
    }
}

pub fn rename_nlink_update(
    same_parent: bool,
    moving_dir: bool,
    old_parent_nlink: u32,
    new_parent_nlink: u32,
) -> (res: (u32, u32))
    ensures
        (!moving_dir || same_parent) ==> (res.0 == old_parent_nlink && res.1 == new_parent_nlink),
        (moving_dir && !same_parent && old_parent_nlink > 0u32 && new_parent_nlink < u32::MAX) ==> (
            res.0 == old_parent_nlink - 1u32
            && res.1 == new_parent_nlink + 1u32
            && (res.0 as int) + (res.1 as int) == (old_parent_nlink as int) + (new_parent_nlink as int)
        ),
{
    if !moving_dir || same_parent {
        (old_parent_nlink, new_parent_nlink)
    } else {
        (old_parent_nlink.saturating_sub(1), new_parent_nlink.saturating_add(1))
    }
}

pub fn rename_exchange_nlink_update(
    same_parent: bool,
    dir1: bool,
    dir2: bool,
    old_parent_nlink: u32,
    new_parent_nlink: u32,
) -> (res: (u32, u32))
    ensures
        (same_parent || dir1 == dir2) ==> (res.0 == old_parent_nlink && res.1 == new_parent_nlink),
        (!same_parent && dir1 != dir2 && old_parent_nlink > 0u32 && new_parent_nlink > 0u32
            && old_parent_nlink < u32::MAX && new_parent_nlink < u32::MAX) ==> (
            (res.0 as int) + (res.1 as int) == (old_parent_nlink as int) + (new_parent_nlink as int)
        ),
{
    if same_parent || dir1 == dir2 {
        (old_parent_nlink, new_parent_nlink)
    } else if dir2 {
        (old_parent_nlink.saturating_add(1), new_parent_nlink.saturating_sub(1))
    } else {
        (old_parent_nlink.saturating_sub(1), new_parent_nlink.saturating_add(1))
    }
}

pub fn should_evict_inode(nlink: u32, has_open_refs: bool) -> (dead: bool)
    ensures
        dead <==> (nlink == 0u32 && !has_open_refs),
{
    nlink == 0 && !has_open_refs
}

pub fn dec_open_ref(cur: usize) -> (res: (usize, bool))
    ensures
        res.0 <= cur,
        cur > 0usize ==> res.0 == cur - 1usize,
        res.1 <==> (res.0 == 0usize),
{
    let next = cur.saturating_sub(1);
    (next, next == 0)
}

// ---- XATTR bounds ----------------------------------------------------------------

pub fn validate_xattr_set(name_len: usize, val_size: usize, flags: u32, exists: bool) -> (res: Result<()>)
    ensures
        res.is_ok() <==> (
            (flags & !(XATTR_CREATE | XATTR_REPLACE)) == 0u32
            && 1usize <= name_len && name_len <= XATTR_NAME_MAX
            && val_size <= XATTR_SIZE_MAX
            && ((flags & XATTR_CREATE) == 0u32 || !exists)
            && ((flags & XATTR_REPLACE) == 0u32 || exists)
        ),
        res.is_err() ==> (
            res.unwrap_err() == EINVAL
            || res.unwrap_err() == ERANGE
            || res.unwrap_err() == E2BIG
            || res.unwrap_err() == EEXIST
            || res.unwrap_err() == ENODATA
        ),
{
    if (flags & !(XATTR_CREATE | XATTR_REPLACE)) != 0 {
        return Err(EINVAL);
    }
    if name_len == 0 || name_len > XATTR_NAME_MAX {
        return Err(ERANGE);
    }
    if val_size > XATTR_SIZE_MAX {
        return Err(E2BIG);
    }
    if (flags & XATTR_CREATE) != 0 && exists {
        return Err(EEXIST);
    }
    if (flags & XATTR_REPLACE) != 0 && !exists {
        return Err(ENODATA);
    }
    Ok(())
}

pub fn check_xattr_get_buf(val_len: usize, buf_size: usize) -> (res: Result<usize>)
    requires
        val_len <= XATTR_SIZE_MAX,
    ensures
        buf_size == 0usize ==> res == Ok(val_len),
        (buf_size > 0usize && buf_size < val_len) ==> res == Err(ERANGE),
        (buf_size > 0usize && buf_size >= val_len) ==> (res == Ok(val_len) && res.unwrap() <= buf_size),
{
    if buf_size == 0 {
        Ok(val_len)
    } else if buf_size < val_len {
        Err(ERANGE)
    } else {
        Ok(val_len)
    }
}

pub fn check_xattr_list_buf(list_len: usize, buf_size: usize) -> (res: Result<usize>)
    ensures
        list_len > XATTR_LIST_MAX ==> res == Err(E2BIG),
        (list_len <= XATTR_LIST_MAX && buf_size == 0usize) ==> res == Ok(list_len),
        (list_len <= XATTR_LIST_MAX && buf_size > 0usize && buf_size < list_len) ==> res == Err(ERANGE),
        (list_len <= XATTR_LIST_MAX && buf_size > 0usize && buf_size >= list_len) ==> (
            res == Ok(list_len) && res.unwrap() <= buf_size && res.unwrap() <= XATTR_LIST_MAX
        ),
{
    if list_len > XATTR_LIST_MAX {
        return Err(E2BIG);
    }
    if buf_size == 0 {
        Ok(list_len)
    } else if buf_size < list_len {
        Err(ERANGE)
    } else {
        Ok(list_len)
    }
}

// ---- Directory / file mode, permission & size updates ----------------------------

pub fn normalize_create_mode(mode: u32) -> (res: (u32, bool))
    ensures
        (res.0 & S_IFMT) != 0u32,
        spec_file_type(res.0) == S_IFREG <==> res.1,
        (mode & S_IFMT) == 0u32 ==> (spec_file_type(res.0) == S_IFREG && res.1),
        (mode & S_IFMT) != 0u32 ==> res.0 == mode,
{
    let norm = if (mode & S_IFMT) == 0 { mode | S_IFREG } else { mode };
    proof {
        assert(((mode & 0o170000u32) == 0u32) ==> (
            (((mode | 0o100000u32) & 0o170000u32) == 0o100000u32)
        )) by (bit_vector);
        assert(((norm & 0o170000u32) != 0u32)) by (bit_vector)
            requires norm == (if (mode & 0o170000u32) == 0u32 { mode | 0o100000u32 } else { mode });
    }
    let is_file_body = is_reg(norm);
    (norm, is_file_body)
}

pub fn apply_setattr_meta(
    cur: Attr,
    mode: Option<u32>,
    uid: Option<u32>,
    gid: Option<u32>,
    atime: Option<u64>,
    mtime: Option<u64>,
    now: u64,
) -> (next: Attr)
    ensures
        next.ino == cur.ino,
        next.nlink == cur.nlink,
        next.rdev == cur.rdev,
        next.size == cur.size,
        spec_file_type(next.mode) == spec_file_type(cur.mode),
        mode.is_some() ==> spec_mode_perms(next.mode) == spec_mode_perms(mode.unwrap()),
        mode.is_none() ==> next.mode == cur.mode,
        next.uid == (if uid.is_some() { uid.unwrap() } else { cur.uid }),
        next.gid == (if gid.is_some() { gid.unwrap() } else { cur.gid }),
        next.atime == (if atime.is_some() { atime.unwrap() } else { cur.atime }),
        next.mtime == (if mtime.is_some() { mtime.unwrap() } else { cur.mtime }),
        next.ctime == now,
{
    let new_mode = match mode {
        Some(m) => merge_mode_perms(cur.mode, m),
        None => cur.mode,
    };
    Attr {
        ino: cur.ino,
        mode: new_mode,
        nlink: cur.nlink,
        uid: match uid { Some(u) => u, None => cur.uid },
        gid: match gid { Some(g) => g, None => cur.gid },
        rdev: cur.rdev,
        size: cur.size,
        blocks: cur.blocks,
        blksize: cur.blksize,
        atime: match atime { Some(t) => t, None => cur.atime },
        mtime: match mtime { Some(t) => t, None => cur.mtime },
        ctime: now,
    }
}

pub fn can_truncate_kind(is_dir_node: bool, is_file_node: bool) -> (res: Result<()>)
    ensures
        is_file_node && !is_dir_node ==> res.is_ok(),
        is_dir_node ==> res == Err(EISDIR),
        !is_dir_node && !is_file_node ==> res == Err(EINVAL),
{
    if is_dir_node {
        Err(EISDIR)
    } else if is_file_node {
        Ok(())
    } else {
        Err(EINVAL)
    }
}

pub fn build_ramfs_statfs(
    fs_type: u64,
    bsize: u64,
    max_pages: Option<usize>,
    used_pages: usize,
    num_nodes: usize,
) -> (sf: StatFs)
    ensures
        sf.fs_type == fs_type,
        sf.bsize == bsize,
        sf.namelen == 255u64,
        max_pages.is_none() ==> (sf.blocks == 0u64 && sf.bfree == 0u64 && sf.ffree == 0u64),
        max_pages.is_some() ==> (
            sf.blocks == max_pages.unwrap() as u64
            && sf.bfree <= sf.blocks
            && sf.ffree <= 65536u64
        ),
{
    let (blocks, bfree, ffree) = match max_pages {
        Some(lim) => (
            lim as u64,
            lim.saturating_sub(used_pages) as u64,
            65536u64.saturating_sub(num_nodes as u64),
        ),
        None => (0, 0, 0),
    };
    StatFs {
        fs_type,
        bsize,
        blocks,
        bfree,
        files: num_nodes as u64,
        ffree,
        namelen: 255,
    }
}

pub const RAMFS_FAST_PAGES: usize = 256;

/// Dense-prefix page map (`pg < 256` in a flat Vec, `pg >= 256` in BTreeMap overflow),
/// modeling Linux's shmem XArray for O(1) page lookup and contiguous range scans.
pub struct FilePages {
    pub fast: Vec<Option<Arc<Vec<u8>>>>,
    pub overflow: BTreeMap<usize, Arc<Vec<u8>>>,
    pub count: usize,
}

impl FilePages {
    pub fn new() -> Self {
        FilePages {
            fast: Vec::new(),
            overflow: BTreeMap::new(),
            count: 0,
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn len(&self) -> usize {
        self.count
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn contains_key(&self, pg: &usize) -> bool {
        let idx = *pg;
        if idx < RAMFS_FAST_PAGES {
            idx < self.fast.len() && self.fast[idx].is_some()
        } else {
            self.overflow.contains_key(pg)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn get(&self, pg: &usize) -> Option<&Arc<Vec<u8>>> {
        let idx = *pg;
        if idx < RAMFS_FAST_PAGES {
            if idx < self.fast.len() {
                self.fast[idx].as_ref()
            } else {
                None
            }
        } else {
            self.overflow.get(pg)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn get_mut(&mut self, pg: &usize) -> Option<&mut Arc<Vec<u8>>> {
        let idx = *pg;
        if idx < RAMFS_FAST_PAGES {
            if idx < self.fast.len() {
                self.fast[idx].as_mut()
            } else {
                None
            }
        } else {
            self.overflow.get_mut(pg)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn insert(&mut self, pg: usize, val: Arc<Vec<u8>>) {
        if pg < RAMFS_FAST_PAGES {
            while self.fast.len() <= pg
                decreases (pg + 1) - self.fast@.len(),
            {
                self.fast.push(None);
            }
            if self.fast[pg].is_none() {
                self.count = self.count.saturating_add(1);
            }
            self.fast[pg] = Some(val);
        } else if self.overflow.insert(pg, val).is_none() {
            self.count = self.count.saturating_add(1);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn remove(&mut self, pg: &usize) -> Option<Arc<Vec<u8>>> {
        let idx = *pg;
        if idx < RAMFS_FAST_PAGES {
            if idx < self.fast.len() {
                let prev = vops::mem_replace(&mut self.fast[idx], None);
                if prev.is_some() {
                    self.count = self.count.saturating_sub(1);
                }
                prev
            } else {
                None
            }
        } else {
            let prev = self.overflow.remove(pg);
            if prev.is_some() {
                self.count = self.count.saturating_sub(1);
            }
            prev
        }
    }

    pub fn keys(&self) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::with_capacity(self.count);
        let mut i: usize = 0;
        let flen = self.fast.len();
        while i < flen
            invariant 0 <= i <= flen, flen == self.fast@.len(),
            decreases flen - i,
        {
            if self.fast[i].is_some() {
                out.push(i);
            }
            i += 1;
        }
        if !self.overflow.is_empty() {
            let ok = vops::btree_keys(&self.overflow);
            let mut j: usize = 0;
            while j < ok.len()
                invariant 0 <= j <= ok@.len(),
                decreases ok@.len() - j,
            {
                out.push(ok[j]);
                j += 1;
            }
        }
        out
    }

    pub fn truncate_from(&mut self, keep: usize) -> usize {
        let mut freed: usize = 0;
        if keep < self.fast.len() {
            let mut i = keep;
            let flen = self.fast.len();
            while i < flen
                invariant keep <= i <= flen, flen == self.fast@.len(),
                decreases flen - i,
            {
                if self.fast[i].is_some() {
                    self.fast[i] = None;
                    freed = freed.saturating_add(1);
                }
                i += 1;
            }
            self.fast.truncate(keep);
        }
        if !self.overflow.is_empty() {
            let ok = vops::btree_keys(&self.overflow);
            let mut j: usize = 0;
            while j < ok.len()
                invariant 0 <= j <= ok@.len(),
                decreases ok@.len() - j,
            {
                let k = ok[j];
                if k >= keep && self.overflow.remove(&k).is_some() {
                    freed = freed.saturating_add(1);
                }
                j += 1;
            }
        }
        self.count = self.count.saturating_sub(freed);
        freed
    }
}

/// File data as sparse pages (4 KiB Arc<Vec<u8>> chunks allocated on demand for zero-copy reads/swaps).
pub struct Pages {
    pub pages: FilePages,
    pub len: usize,
}

impl Default for Pages {
    fn default() -> Self {
        Pages { pages: FilePages::new(), len: 0 }
    }
}

impl Pages {
    pub fn read(&self, off: usize, buf: &mut [u8]) -> (n: usize)
        ensures
            final(buf)@.len() == old(buf)@.len(),
            n <= old(buf)@.len(),
    {
        let n = read_total_len(off, buf.len(), self.len);
        let limit = off + n;
        let blen = buf.len();
        let mut done: usize = 0;
        while done < n
            invariant
                0 <= done <= n <= blen,
                blen == buf@.len(),
                buf@.len() == old(buf)@.len(),
                (off as int) + (n as int) == (limit as int),
                limit <= usize::MAX,
            decreases n - done,
        {
            let pos = off + done;
            let (pg, o, k) = page_chunk(pos, limit);
            let dend = done + k;
            let oend = o + k;
            if dend <= blen {
                match self.pages.get(&pg) {
                    Some(p) => {
                        let ps = p.as_slice();
                        if oend <= ps.len() {
                            copy_range_slice(buf, done, ps, o, k);
                        } else {
                            zero_range_slice(buf, done, dend);
                        }
                    }
                    None => zero_range_slice(buf, done, dend),
                }
            }
            done += k;
        }
        n
    }

    pub fn write(&mut self, off: usize, data: &[u8], used: &mut usize, max_pages: Option<usize>) -> (res: Result<usize>)
        ensures
            res.is_ok() ==> res.unwrap() <= data@.len(),
    {
        let limit = checked_write_end(off, data.len())?;
        let dlen = data.len();
        #[cfg(not(verus_keep_ghost))]
        {
            if dlen == 0 {
                return Ok(0);
            }
            let pg = off >> 12;
            let o = off & 4095;
            if pg < RAMFS_FAST_PAGES && pg < self.pages.fast.len() {
                if o + dlen <= PAGE {
                    if let Some(ref mut p) = self.pages.fast[pg] {
                        if let Some(buf) = Arc::get_mut(p) {
                            if o + dlen <= buf.len() {
                                buf[o..o + dlen].copy_from_slice(data);
                                self.len = write_new_file_len(self.len, off, dlen);
                                return Ok(dlen);
                            }
                        }
                    }
                } else if o + dlen <= 2 * PAGE && pg + 1 < RAMFS_FAST_PAGES && pg + 1 < self.pages.fast.len() {
                    let (left, right) = self.pages.fast.split_at_mut(pg + 1);
                    if let (Some(p0), Some(p1)) = (left[pg].as_mut(), right[0].as_mut()) {
                        if let (Some(b0), Some(b1)) = (Arc::get_mut(p0), Arc::get_mut(p1)) {
                            let k0 = PAGE - o;
                            let k1 = dlen - k0;
                            if b0.len() >= PAGE && b1.len() >= k1 {
                                b0[o..PAGE].copy_from_slice(&data[..k0]);
                                b1[..k1].copy_from_slice(&data[k0..]);
                                self.len = write_new_file_len(self.len, off, dlen);
                                return Ok(dlen);
                            }
                        }
                    }
                }
            }
        }
        let mut done: usize = 0;
        while done < dlen
            invariant
                0 <= done <= dlen == data@.len(),
                (off as int) + (dlen as int) == (limit as int),
                limit <= usize::MAX,
            decreases dlen - done,
        {
            let pos = off + done;
            let (pg, o, k) = page_chunk(pos, limit);
            let oend = o + k;
            let dend = done + k;
            if let Some(p) = self.pages.get_mut(&pg) {
                if oend <= p.len() && dend <= dlen {
                    vops::arc_vec_copy_in(p, o, &data[done..dend]);
                }
            } else {
                if !can_alloc_page(*used, max_pages) {
                    if done > 0 { break; } else { return Err(ENOSPC); }
                }
                let Some(mut page) = alloc_zeroed_page() else {
                    if done > 0 { break; } else { return Err(ENOSPC); }
                };
                if oend <= page.len() && dend <= dlen {
                    copy_range_slice(page.as_mut_slice(), o, data, done, k);
                }
                *used = (*used).saturating_add(1);
                self.pages.insert(pg, Arc::new(page));
            }
            done += k;
        }
        self.len = write_new_file_len(self.len, off, done);
        Ok(done)
    }

    pub fn truncate(&mut self, len: usize, used: &mut usize) {
        let keep = truncate_keep_pages(len);
        let freed = self.pages.truncate_from(keep);
        *used = sub_used_pages(*used, freed);
        if let Some((pg, tail_off)) = truncate_tail_offset(len) {
            if let Some(p) = self.pages.get_mut(&pg) {
                let plen = p.len();
                if tail_off <= plen {
                    vops::arc_vec_zero_range(p, tail_off, plen);
                }
            }
        }
        self.len = len;
    }

    pub open spec fn spec_rem_dist(pos: usize, limit: usize) -> int {
        if pos < limit { (limit - pos) as int } else { 0 }
    }

    pub fn punch_hole(&mut self, off: usize, end: usize) -> (freed: usize)
        requires
            off <= end,
        ensures
            final(self).len == old(self).len,
    {
        let punch_end = if end < self.len { end } else { self.len };
        let mut freed: usize = 0;
        let mut pos = off;
        while pos < punch_end
            invariant
                self.len == old(self).len,
            decreases Self::spec_rem_dist(pos, punch_end),
        {
            let (pg, pg_off, step, full) = hole_zero_chunk(pos, punch_end);
            if full {
                if self.pages.remove(&pg).is_some() {
                    freed = freed.saturating_add(1);
                }
            } else if let Some(b) = self.pages.get_mut(&pg) {
                let blen = b.len();
                let bend = pg_off + step;
                if bend <= blen {
                    vops::arc_vec_zero_range(b, pg_off, bend);
                }
            }
            pos += step;
        }
        freed
    }

    pub fn zero_range(&mut self, off: usize, end: usize)
        requires
            off <= end,
        ensures
            final(self).len == old(self).len,
    {
        let mut pos = off;
        while pos < end
            invariant
                self.len == old(self).len,
            decreases Self::spec_rem_dist(pos, end),
        {
            let (pg, pg_off, step, _) = hole_zero_chunk(pos, end);
            if let Some(b) = self.pages.get_mut(&pg) {
                let blen = b.len();
                let bend = pg_off + step;
                if bend <= blen {
                    vops::arc_vec_zero_range(b, pg_off, bend);
                }
            }
            pos += step;
        }
    }
}

enum Body {
    Dir(BTreeMap<String, (Ino, u8)>),
    File(Pages),
    Link(String),
    Node,
}

struct Node {
    attr: Attr,
    atime_ns: u32,
    mtime_ns: u32,
    ctime_ns: u32,
    btime: u64,
    btime_ns: u32,
    iflags: u32,
    xattrs: BTreeMap<String, Vec<u8>>,
    parent: Ino,
    open_refs: usize,
    /// A removed directory holds one reference on `parent` while it lives,
    /// as a dentry holds d_parent (retire_dir(), maybe_free()).
    pins_parent: bool,
    body: Body,
}

struct State {
    nodes: BTreeMap<Ino, Node>,
    next: Ino,
    open_total: usize,
    max_pages: Option<usize>,
    used_pages: UsedPages,
}

/// Pages held by every tmpfs-like file system: NR_SHMEM, which /proc/meminfo
/// shows as Shmem and as part of Cached.
pub exec static SHMEM_PAGES: AtomicUsizeCell = AtomicUsizeCell::new(0);

/// One file system's page count, kept in SHMEM_PAGES too until it is dropped.
struct UsedPages {
    n: usize,
}

impl UsedPages {
    fn set(&mut self, n: usize)
        ensures
            final(self).n == n,
    {
        let old = self.n;
        self.n = n;
        if n > old {
            let _ = SHMEM_PAGES.fetch_add(n - old);
        } else if n < old {
            let _ = SHMEM_PAGES.fetch_sub(old - n);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for UsedPages {
    fn drop(&mut self) {
        let _ = SHMEM_PAGES.fetch_sub(self.n);
    }
}

fn maybe_free(st: &mut State, ino: Ino)
    ensures
        final(st).next == old(st).next,
        final(st).open_total == old(st).open_total,
        final(st).max_pages == old(st).max_pages,
{
    let mut cur = ino;
    let mut hops: usize = 0;
    while hops < usize::MAX
        invariant
            st.next == old(st).next,
            st.open_total == old(st).open_total,
            st.max_pages == old(st).max_pages,
        decreases usize::MAX - hops,
    {
        hops += 1;
        let (dead, held_parent) = match st.nodes.get(&cur) {
            Some(n) => (should_evict_inode(n.attr.nlink, n.open_refs > 0), if n.pins_parent { Some(n.parent) } else { None }),
            None => (false, None),
        };
        if !dead {
            return;
        }
        if let Some(Node { body: Body::File(p), .. }) = st.nodes.remove(&cur) {
            let left = sub_used_pages(st.used_pages.n, p.pages.len());
            st.used_pages.set(left);
        }
        // A removed directory going away lets go of its parent, which may
        // be a removed directory itself that only this one kept.
        let parent = match held_parent {
            Some(pa) => pa,
            None => return,
        };
        match st.nodes.get_mut(&parent) {
            Some(pn) => {
                if pn.open_refs > 0 {
                    pn.open_refs = pn.open_refs - 1;
                }
            }
            None => return,
        }
        cur = parent;
    }
}

/// rmdir() or a rename over a directory: the directory loses its last name
/// and, while it lives (an open fd, a cwd), holds its parent, so `..` from
/// it reaches the old parent, removed or not (follow_dotdot()).
fn retire_dir(st: &mut State, ino: Ino)
    ensures
        final(st).next == old(st).next,
        final(st).open_total == old(st).open_total,
        final(st).max_pages == old(st).max_pages,
{
    let parent = match st.nodes.get_mut(&ino) {
        Some(n) => {
            n.attr.nlink = 0;
            if n.pins_parent || n.parent == ino {
                None
            } else {
                n.pins_parent = true;
                Some(n.parent)
            }
        }
        None => None,
    };
    if let Some(pa) = parent {
        let held = match st.nodes.get_mut(&pa) {
            Some(pn) => {
                pn.open_refs = pn.open_refs.saturating_add(1);
                true
            }
            None => false,
        };
        if !held {
            if let Some(n) = st.nodes.get_mut(&ino) {
                n.pins_parent = false;
            }
        }
    }
    maybe_free(st, ino);
}

/// The relatime rule (atime_needs_update(), relatime_need_update()): whether
/// an access at `now` on a mount with `mnt_flags` moves the access time.
pub fn atime_update_due(atime: u64, mtime: u64, ctime: u64, now: u64, mnt_flags: u32) -> (due: bool)
    ensures
        due == (atime != now
            && (mnt_flags & MNT_NOATIME) == 0u32
            && ((mnt_flags & MNT_RELATIME) == 0u32
                || atime <= mtime
                || atime <= ctime
                || now as int - atime as int >= 86400)),
{
    atime != now
        && (mnt_flags & MNT_NOATIME) == 0u32
        && ((mnt_flags & MNT_RELATIME) == 0u32
            || atime <= mtime
            || atime <= ctime
            || (now >= atime && now - atime >= 86400))
}

fn submounts_contains(submounts: &[Ino], ino: Ino) -> bool {
    let mut i: usize = 0;
    let n = submounts.len();
    while i < n
        invariant
            0 <= i <= n,
            n == submounts@.len(),
        decreases n - i,
    {
        if submounts[i] == ino {
            return true;
        }
        i += 1;
    }
    false
}

fn make_attr(ino: Ino, mode: u32, nlink: u32, rdev: u32, size: u64, now: u64) -> Attr {
    Attr {
        ino,
        mode,
        nlink,
        uid: 0,
        gid: 0,
        rdev,
        size,
        blocks: 0,
        blksize: 4096,
        atime: now,
        mtime: now,
        ctime: now,
    }
}

pub trait RamFsClock: Send + Sync {
    fn now_timespec(&self) -> (u64, u32);
}

struct ZeroRamFsClock;

impl RamFsClock for ZeroRamFsClock {
    fn now_timespec(&self) -> (u64, u32) {
        (0, 0)
    }
}

struct FnRamFsClock<F: Fn() -> u64 + Send + Sync + 'static> {
    f: F,
}

impl<F: Fn() -> u64 + Send + Sync + 'static> FnRamFsClock<F> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.f.requires(())
    }
}

impl<F: Fn() -> u64 + Send + Sync + 'static> RamFsClock for FnRamFsClock<F> {
    fn now_timespec(&self) -> (u64, u32) {
        proof {
            use_type_invariant(self);
        }
        ((self.f)(), 0)
    }
}

struct FnRamFsNsClock<F: Fn() -> (u64, u32) + Send + Sync + 'static> {
    f: F,
}

impl<F: Fn() -> (u64, u32) + Send + Sync + 'static> FnRamFsNsClock<F> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.f.requires(())
    }
}

impl<F: Fn() -> (u64, u32) + Send + Sync + 'static> RamFsClock for FnRamFsNsClock<F> {
    fn now_timespec(&self) -> (u64, u32) {
        proof {
            use_type_invariant(self);
        }
        let (sec, ns) = (self.f)();
        (sec, if ns < 1_000_000_000u32 { ns } else { 0u32 })
    }
}

pub exec static RAMFS_CLASS: LockClass ensures true {
    LockClass::new("ramfs")
}

pub struct RamFs {
    sb_id: usize,
    name: &'static str,
    st: RwSem<State>,
    clock: Arc<dyn RamFsClock>,
    mount_refs: AtomicUsizeCell,
}

impl RamFs {
    pub fn new(name: &'static str) -> RamFs {
        let now: u64 = 0;
        let mut nodes = BTreeMap::new();
        nodes.insert(1, Node {
            attr: make_attr(1, S_IFDIR | 0o755, 2, 0, 0, now),
            atime_ns: 0,
            mtime_ns: 0,
            ctime_ns: 0,
            btime: now,
            btime_ns: 0,
            iflags: 0,
            xattrs: BTreeMap::new(),
            parent: 1,
            open_refs: 0,
            pins_parent: false,
            body: Body::Dir(BTreeMap::new()),
        });
        RamFs {
            sb_id: alloc_sb_id(),
            name,
            st: RwSem::new(&RAMFS_CLASS, State { nodes, next: 2, open_total: 0, max_pages: None, used_pages: UsedPages { n: 0 } }),
            clock: Arc::new(ZeroRamFsClock),
            mount_refs: AtomicUsizeCell::new(0),
        }
    }

    pub fn with_clock<F: Fn() -> u64 + Send + Sync + 'static>(name: &'static str, clock: F) -> RamFs
        requires
            clock.requires(()),
    {
        Self::with_clock_limit(name, clock, None)
    }

    pub fn with_clock_limit<F: Fn() -> u64 + Send + Sync + 'static>(
        name: &'static str,
        clock: F,
        max_bytes: Option<u64>,
    ) -> RamFs
        requires
            clock.requires(()),
    {
        let mut nodes = BTreeMap::new();
        let now = clock();
        nodes.insert(1, Node {
            attr: make_attr(1, S_IFDIR | 0o755, 2, 0, 0, now),
            atime_ns: 0,
            mtime_ns: 0,
            ctime_ns: 0,
            btime: now,
            btime_ns: 0,
            iflags: 0,
            xattrs: BTreeMap::new(),
            parent: 1,
            open_refs: 0,
            pins_parent: false,
            body: Body::Dir(BTreeMap::new()),
        });
        let max_pages = max_pages_from_bytes(max_bytes);
        RamFs {
            sb_id: alloc_sb_id(),
            name,
            st: RwSem::new(&RAMFS_CLASS, State { nodes, next: 2, open_total: 0, max_pages, used_pages: UsedPages { n: 0 } }),
            clock: Arc::new(FnRamFsClock { f: clock }),
            mount_refs: AtomicUsizeCell::new(0),
        }
    }

    pub fn with_ns_clock_limit<F: Fn() -> (u64, u32) + Send + Sync + 'static>(
        name: &'static str,
        clock: F,
        max_bytes: Option<u64>,
    ) -> RamFs
        requires
            clock.requires(()),
    {
        let mut nodes = BTreeMap::new();
        let (now, raw_ns) = clock();
        let now_ns = if raw_ns < 1_000_000_000u32 { raw_ns } else { 0u32 };
        nodes.insert(1, Node {
            attr: make_attr(1, S_IFDIR | 0o755, 2, 0, 0, now),
            atime_ns: now_ns,
            mtime_ns: now_ns,
            ctime_ns: now_ns,
            btime: now,
            btime_ns: now_ns,
            iflags: 0,
            xattrs: BTreeMap::new(),
            parent: 1,
            open_refs: 0,
            pins_parent: false,
            body: Body::Dir(BTreeMap::new()),
        });
        let max_pages = max_pages_from_bytes(max_bytes);
        RamFs {
            sb_id: alloc_sb_id(),
            name,
            st: RwSem::new(&RAMFS_CLASS, State { nodes, next: 2, open_total: 0, max_pages, used_pages: UsedPages { n: 0 } }),
            clock: Arc::new(FnRamFsNsClock { f: clock }),
            mount_refs: AtomicUsizeCell::new(0),
        }
    }

    fn add(&self, dir: Ino, name: &str, mode: u32, rdev: u32, body: Body) -> Result<Ino> {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let ino = st.next;
        {
            let d = match st.nodes.get_mut(&dir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            if d.attr.nlink == 0 && matches!(d.body, Body::Dir(_)) {
                return Err(ENOENT);
            }
            let ents = match &mut d.body {
                Body::Dir(ents) => ents,
                _ => return Err(ENOTDIR),
            };
            if vops::btree_str_contains_key(ents, name) {
                return Err(EEXIST);
            }
            ents.insert(String::from(name), (ino, dtype_of(mode)));
            d.attr.mtime = now;
            d.attr.ctime = now;
            d.mtime_ns = now_ns;
            d.ctime_ns = now_ns;
            d.attr.nlink = nlink_dir_add(d.attr.nlink, is_dir(mode));
        }
        st.next = st.next.wrapping_add(1);
        let size = match &body {
            Body::Link(t) => t.as_str().len() as u64,
            _ => 0,
        };
        st.nodes.insert(ino, Node {
            attr: make_attr(ino, mode, nlink_for_new_node(mode, false), rdev, size, now),
            atime_ns: now_ns,
            mtime_ns: now_ns,
            ctime_ns: now_ns,
            btime: now,
            btime_ns: now_ns,
            iflags: 0,
            xattrs: BTreeMap::new(),
            parent: dir,
            open_refs: 0,
            pins_parent: false,
            body,
        });
        Ok(ino)
    }
}

fn walk_same_fs_state(st: &State, clock: &Arc<dyn RamFsClock>, start: Ino, path: &str, pos0: usize, submounts: &[Ino], mount_prefix: Option<&str>, follow_final: bool) -> WalkFastRes {
    let bytes = path.as_bytes();
    let blen = bytes.len();
    let is_dot = blen == 1 && bytes[0] == b'.';
    let mut pos = if is_dot { blen } else { pos0 };
    if pos >= blen && !is_dot {
        return WalkFastRes::Fallback;
    }
    let mut cur = start;
    let mut parent_ino = start;
    let mut symlinks_followed = false;
    while pos < blen
        invariant
            0 <= pos <= blen,
            blen == bytes@.len(),
        decreases blen - pos,
    {
        let cstart = pos;
        while pos < blen && bytes[pos] != b'/'
            invariant
                cstart <= pos <= blen,
                blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        let cend = pos;
        while pos < blen && bytes[pos] == b'/'
            invariant
                cstart <= cend <= pos <= blen,
                blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        let comp = match vops::str_subslice(path, cstart, cend) {
            Some(s) => s,
            None => return WalkFastRes::Fallback,
        };
        if comp == "." || comp == ".." {
            return WalkFastRes::Fallback;
        }
        if comp.len() > NAME_MAX {
            return WalkFastRes::Err(ENAMETOOLONG);
        }
        let next_ino = {
            let d = match st.nodes.get(&cur) {
                Some(d) => d,
                None => return WalkFastRes::Err(ENOENT),
            };
            if !is_dir(d.attr.mode) {
                return WalkFastRes::Err(ENOTDIR);
            }
            if d.attr.nlink == 0 {
                return WalkFastRes::Err(ENOENT);
            }
            // Only take the lock-free permission shortcut when owner, group, and other all have +x.
            let m = d.attr.mode;
            if (((m >> 6) & (m >> 3) & m) & MAY_EXEC) != MAY_EXEC {
                return WalkFastRes::Fallback;
            }
            let ents = match &d.body {
                Body::Dir(ents) => ents,
                _ => return WalkFastRes::Err(ENOTDIR),
            };
            match vops::btree_str_get(ents, comp) {
                Some(&(ino, _)) => ino,
                None => return WalkFastRes::Err(ENOENT),
            }
        };
        if submounts_contains(submounts, next_ino) {
            return WalkFastRes::MountCross { ino: next_ino, rest_off: pos, symlinks_followed };
        }
        let mut resolved = next_ino;
        let mut res_parent = cur;
        let mut sym_hops: usize = 0;
        while sym_hops < 8
            invariant 0 <= sym_hops <= 8,
            decreases 8 - sym_hops,
        {
            let n_node = match st.nodes.get(&resolved) {
                Some(n) => n,
                None => return WalkFastRes::Err(ENOENT),
            };
            if !is_lnk(n_node.attr.mode) || (pos >= blen && !follow_final) {
                break;
            }
            symlinks_followed = true;
            // pick_link() touches the link's atime: the slow walk does that
            // (FsOp::LinkFollowed), so go there when an update is due.
            let (now_s, _now_ns) = clock.now_timespec();
            if now_s != 0
                && atime_update_due(n_node.attr.atime, n_node.attr.mtime, n_node.attr.ctime, now_s, MNT_RELATIME)
            {
                return WalkFastRes::Fallback;
            }
            let target = match &n_node.body {
                Body::Link(t) => t.as_str(),
                _ => return WalkFastRes::Fallback,
            };
            let tb = target.as_bytes();
            let tlen = tb.len();
            if tlen == 0 {
                return WalkFastRes::Err(ENOENT);
            }
            let (mut sym_dir, mut tpos): (Ino, usize) = if tb[0] == b'/' {
                let mut matched_off: Option<usize> = None;
                if let Some(pfx) = mount_prefix {
                    let pb = pfx.as_bytes();
                    let plen = pb.len();
                    if plen > 0 && plen < tlen && (tlen - plen) > 2 && tb[tlen - 1] != b'/' && tb[1 + plen] == b'/' {
                        let mut eq = true;
                        let mut k: usize = 0;
                        while k < plen
                            invariant
                                0 <= k <= plen,
                                plen < tlen,
                                tlen - plen > 2,
                                tlen == tb@.len(),
                                plen == pb@.len(),
                            decreases plen - k,
                        {
                            if tb[1 + k] != pb[k] {
                                eq = false;
                                break;
                            }
                            k += 1;
                        }
                        if eq {
                            let mut skip = 2 + plen;
                            while skip < tlen && tb[skip] == b'/'
                                invariant
                                    0 <= skip <= tlen == tb@.len(),
                                decreases tlen - skip,
                            {
                                skip += 1;
                            }
                            if skip < tlen {
                                matched_off = Some(skip);
                            }
                        }
                    }
                }
                match matched_off {
                    Some(off) => (start, off),
                    None => return WalkFastRes::AbsSymlink { target: String::from(target), rest_off: pos },
                }
            } else {
                if tb[tlen - 1] == b'/' {
                    return WalkFastRes::Fallback;
                }
                (res_parent, 0)
            };
            // Walk relative or same-mount absolute symlink within this RamFs lock.
            let mut sym_cur = sym_dir;
            let mut hit_mid_sym = false;
            while tpos < tlen
                invariant
                    0 <= tpos <= tlen,
                    tlen == tb@.len(),
                decreases tlen - tpos,
            {
                let tcstart = tpos;
                while tpos < tlen && tb[tpos] != b'/'
                    invariant
                        tcstart <= tpos <= tlen,
                        tlen == tb@.len(),
                    decreases tlen - tpos,
                {
                    tpos += 1;
                }
                let tcend = tpos;
                while tpos < tlen && tb[tpos] == b'/'
                    invariant
                        tcstart <= tcend <= tpos <= tlen,
                        tlen == tb@.len(),
                    decreases tlen - tpos,
                {
                    tpos += 1;
                }
                let tcomp = match vops::str_subslice(target, tcstart, tcend) {
                    Some(s) => s,
                    None => return WalkFastRes::Fallback,
                };
                if tcomp == "." {
                    continue;
                }
                if tcomp == ".." || tcomp.len() > NAME_MAX {
                    return WalkFastRes::Fallback;
                }
                let d = match st.nodes.get(&sym_cur) {
                    Some(d) => d,
                    None => return WalkFastRes::Err(ENOENT),
                };
                if !is_dir(d.attr.mode) {
                    return WalkFastRes::Err(ENOTDIR);
                }
                if d.attr.nlink == 0 {
                    return WalkFastRes::Err(ENOENT);
                }
                let m = d.attr.mode;
                if (((m >> 6) & (m >> 3) & m) & MAY_EXEC) != MAY_EXEC {
                    return WalkFastRes::Fallback;
                }
                let pents = match &d.body {
                    Body::Dir(ents) => ents,
                    _ => return WalkFastRes::Err(ENOTDIR),
                };
                let step_ino = match vops::btree_str_get(pents, tcomp) {
                    Some(&(ino, _)) => ino,
                    None => return WalkFastRes::Err(ENOENT),
                };
                if submounts_contains(submounts, step_ino) {
                    if tpos >= tlen {
                        return WalkFastRes::MountCross { ino: step_ino, rest_off: pos, symlinks_followed };
                    }
                    return WalkFastRes::Fallback;
                }
                sym_dir = sym_cur;
                sym_cur = step_ino;
                if tpos < tlen {
                    let mid_lnk = match st.nodes.get(&sym_cur) {
                        Some(mn) => is_lnk(mn.attr.mode),
                        None => return WalkFastRes::Err(ENOENT),
                    };
                    if mid_lnk {
                        hit_mid_sym = true;
                        break;
                    }
                }
            }
            if hit_mid_sym {
                return WalkFastRes::Fallback;
            }
            res_parent = sym_dir;
            resolved = sym_cur;
            sym_hops += 1;
        }
        let final_mode = match st.nodes.get(&resolved) {
            Some(n) => n.attr.mode,
            None => return WalkFastRes::Err(ENOENT),
        };
        if is_lnk(final_mode) {
            return WalkFastRes::Fallback;
        }
        parent_ino = res_parent;
        cur = resolved;
    }
    let n = match st.nodes.get(&cur) {
        Some(n) => n,
        None => return WalkFastRes::Err(ENOENT),
    };
    let mut attr = n.attr;
    if attr.ino == 0 {
        attr.ino = cur;
    }
    attr.blocks = match &n.body {
        Body::File(p) => pages_to_blocks512(p.pages.len()),
        _ => size_to_blocks512(attr.size),
    };
    WalkFastRes::Hit(WalkFastHit {
        ino: cur,
        parent_ino,
        symlinks_followed,
        self_pid: 0,
        attr,
        atime_ns: n.atime_ns,
        mtime_ns: n.mtime_ns,
        ctime_ns: n.ctime_ns,
        iflags: n.iflags,
        has_xattrs: !n.xattrs.is_empty(),
    })
}

impl FileSystem for RamFs {
    fn name(&self) -> &'static str { self.name }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { 1 }

    fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> {
        let st = self.st.read();
        let d = match st.nodes.get(&dir) {
            Some(d) => d,
            None => return Err(ENOENT),
        };
        let ents = match &d.body {
            Body::Dir(ents) => ents,
            _ => return Err(ENOTDIR),
        };
        if name == "." {
            Ok(dir)
        } else if name == ".." {
            Ok(d.parent)
        } else if d.attr.nlink == 0 {
            Err(ENOENT)
        } else {
            match vops::btree_str_get(ents, name) {
                Some(&(ino, _)) => Ok(ino),
                None => Err(ENOENT),
            }
        }
    }

    fn getattr(&self, ino: Ino) -> Result<Attr> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        let mut a = n.attr;
        a.blocks = match &n.body {
            Body::File(p) => pages_to_blocks512(p.pages.len()),
            _ => size_to_blocks512(a.size),
        };
        Ok(a)
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<usize> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        match &n.body {
            Body::File(d) => Ok(d.read(off as usize, buf)),
            Body::Dir(_) => Err(EISDIR),
            _ => Err(EINVAL),
        }
    }

    fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<(usize, Attr)> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        match &n.body {
            Body::File(d) => {
                let mut a = n.attr;
                a.blocks = pages_to_blocks512(d.pages.len());
                Ok((d.read(off as usize, buf), a))
            }
            Body::Dir(_) => Err(EISDIR),
            _ => Err(EINVAL),
        }
    }

    fn read_page_arc(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, Attr)>> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        match &n.body {
            Body::File(d) => {
                let mut a = n.attr;
                a.blocks = pages_to_blocks512(d.pages.len());
                let page_opt = match d.pages.get(&pg) {
                    Some(p) => Some(p.clone()),
                    None => None,
                };
                Ok(Some((page_opt, d.len, a)))
            }
            Body::Dir(_) => Err(EISDIR),
            _ => Err(EINVAL),
        }
    }

    fn read_page_arc_fast(&self, ino: Ino, pg: usize) -> Result<Option<(Option<Arc<Vec<u8>>>, usize, u64)>> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        match &n.body {
            Body::File(d) => {
                let page_opt = match d.pages.get(&pg) {
                    Some(p) => Some(p.clone()),
                    None => None,
                };
                Ok(Some((page_opt, d.len, n.attr.atime)))
            }
            Body::Dir(_) => Err(EISDIR),
            _ => Err(EINVAL),
        }
    }

    fn write_pages_from_arcs(
        &self,
        ino: Ino,
        off: u64,
        pages: &[Option<Arc<Vec<u8>>>],
        first_off: usize,
        len: usize,
    ) -> Result<Option<usize>> {
        if len == 0 || pages.is_empty() {
            return Ok(Some(0));
        }
        if (off & 4095u64) != 0u64 || first_off != 0usize || (len & 4095usize) != 0usize {
            return Ok(None);
        }
        let count = len / PAGE;
        if count == 0 || count > pages.len() {
            return Ok(None);
        }
        let start_pg_u64 = off >> 12u64;
        if start_pg_u64 > (usize::MAX as u64) {
            return Err(EFBIG);
        }
        let start_pg = start_pg_u64 as usize;
        let end_pg = match start_pg.checked_add(count) {
            Some(v) => v,
            None => return Err(EFBIG),
        };
        let end = match end_pg.checked_mul(PAGE) {
            Some(v) => v,
            None => return Err(EFBIG),
        };
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let max_p = st.max_pages;
        let mut used = st.used_pages.n;
        {
            let n = match st.nodes.get_mut(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            let d = match &mut n.body {
                Body::File(d) => d,
                _ => return Err(EISDIR),
            };
            let need_exact_check = match max_p {
                Some(lim) => !can_alloc_pages(used, count, Some(lim)),
                None => false,
            };
            if need_exact_check {
                let mut missing: usize = 0;
                let mut mi: usize = 0;
                while mi < count
                    invariant 0 <= mi <= count, start_pg + count == end_pg, missing <= mi,
                    decreases count - mi,
                {
                    let pg = start_pg + mi;
                    if !d.pages.contains_key(&pg) {
                        missing += 1;
                    }
                    mi += 1;
                }
                if !can_alloc_pages(used, missing, max_p) {
                    return Err(ENOSPC);
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let mut i: usize = 0;
                while i < count
                    invariant
                        0 <= i <= count,
                        count <= pages@.len(),
                        start_pg + count == end_pg,
                    decreases count - i,
                {
                    let pg = start_pg + i;
                    let src_opt = &pages[i];
                    if let Some(slot) = d.pages.get_mut(&pg) {
                        let copied_in_place = vops::arc_vec_with_mut(slot, |dst: &mut [u8]| -> bool {
                            if dst.len() < PAGE {
                                return false;
                            }
                            match src_opt {
                                Some(sp) if sp.len() >= PAGE => {
                                    vops::slice_copy(&mut dst[..PAGE], &sp.as_slice()[..PAGE]);
                                }
                                _ => {
                                    vops::slice_fill(&mut dst[..PAGE], 0u8);
                                }
                            }
                            true
                        });
                        if !copied_in_place {
                            let mut fresh = vops::vec_zeroed(PAGE);
                            if let Some(sp) = src_opt {
                                if sp.len() >= PAGE {
                                    vops::slice_copy(&mut fresh.as_mut_slice()[..PAGE], &sp.as_slice()[..PAGE]);
                                }
                            }
                            *slot = Arc::new(fresh);
                        }
                    } else {
                        let mut fresh = vops::vec_zeroed(PAGE);
                        if let Some(sp) = src_opt {
                            if sp.len() >= PAGE {
                                vops::slice_copy(&mut fresh.as_mut_slice()[..PAGE], &sp.as_slice()[..PAGE]);
                            }
                        }
                        used = used.saturating_add(1);
                        d.pages.insert(pg, Arc::new(fresh));
                    }
                    i += 1;
                }
            }
            #[cfg(not(verus_keep_ghost))]
            {
                if end_pg <= RAMFS_FAST_PAGES {
                    if d.pages.fast.len() < end_pg {
                        d.pages.fast.resize_with(end_pg, || None);
                    }
                    let mut i: usize = 0;
                    while i < count {
                        let pg = start_pg + i;
                        let src_opt = &pages[i];
                        if let Some(ref mut slot) = d.pages.fast[pg] {
                            let copied_in_place = if let Some(v) = Arc::get_mut(slot) {
                                if v.len() >= PAGE {
                                    match src_opt {
                                        Some(sp) if sp.len() >= PAGE => {
                                            v[..PAGE].copy_from_slice(&sp[..PAGE]);
                                        }
                                        _ => {
                                            v[..PAGE].fill(0u8);
                                        }
                                    }
                                    true
                                } else {
                                    false
                                }
                            } else {
                                false
                            };
                            if !copied_in_place {
                                let mut fresh = vops::vec_zeroed(PAGE);
                                if let Some(sp) = src_opt {
                                    if sp.len() >= PAGE {
                                        fresh[..PAGE].copy_from_slice(&sp[..PAGE]);
                                    }
                                }
                                *slot = Arc::new(fresh);
                            }
                        } else {
                            let mut fresh = vops::vec_zeroed(PAGE);
                            if let Some(sp) = src_opt {
                                if sp.len() >= PAGE {
                                    fresh[..PAGE].copy_from_slice(&sp[..PAGE]);
                                }
                            }
                            d.pages.fast[pg] = Some(Arc::new(fresh));
                            d.pages.count = d.pages.count.saturating_add(1);
                            used = used.saturating_add(1);
                        }
                        i += 1;
                    }
                } else {
                    let mut i: usize = 0;
                    while i < count {
                        let pg = start_pg + i;
                        let src_opt = &pages[i];
                        if let Some(slot) = d.pages.get_mut(&pg) {
                            let copied_in_place = if let Some(v) = Arc::get_mut(slot) {
                                if v.len() >= PAGE {
                                    match src_opt {
                                        Some(sp) if sp.len() >= PAGE => {
                                            v[..PAGE].copy_from_slice(&sp[..PAGE]);
                                        }
                                        _ => {
                                            v[..PAGE].fill(0u8);
                                        }
                                    }
                                    true
                                } else {
                                    false
                                }
                            } else {
                                false
                            };
                            if !copied_in_place {
                                let mut fresh = vops::vec_zeroed(PAGE);
                                if let Some(sp) = src_opt {
                                    if sp.len() >= PAGE {
                                        fresh[..PAGE].copy_from_slice(&sp[..PAGE]);
                                    }
                                }
                                *slot = Arc::new(fresh);
                            }
                        } else {
                            let mut fresh = vops::vec_zeroed(PAGE);
                            if let Some(sp) = src_opt {
                                if sp.len() >= PAGE {
                                    fresh[..PAGE].copy_from_slice(&sp[..PAGE]);
                                }
                            }
                            used = used.saturating_add(1);
                            d.pages.insert(pg, Arc::new(fresh));
                        }
                        i += 1;
                    }
                }
            }
            if end > d.len {
                d.len = end;
            }
            n.attr.size = d.len as u64;
            n.attr.mtime = now;
            n.attr.ctime = now;
            n.mtime_ns = now_ns;
            n.ctime_ns = now_ns;
        }
        st.used_pages.set(used);
        Ok(Some(len))
    }

    fn read_pages_arc_fast(&self, ino: Ino, start_pg: usize, out: &mut [Option<Arc<Vec<u8>>>]) -> Result<Option<(usize, usize, u64)>> {
        let count = out.len();
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        match &n.body {
            Body::File(d) => {
                let atime_sec = n.attr.atime;
                #[cfg(verus_keep_ghost)]
                {
                    let mut filled: usize = 0;
                    while filled < count
                        invariant 0 <= filled <= count, count == out@.len(),
                        decreases count - filled,
                    {
                        let pg = match start_pg.checked_add(filled) {
                            Some(v) => v,
                            None => break,
                        };
                        out[filled] = match d.pages.get(&pg) {
                            Some(p) => Some(p.clone()),
                            None => None,
                        };
                        filled += 1;
                    }
                    Ok(Some((filled, d.len, atime_sec)))
                }
                #[cfg(not(verus_keep_ghost))]
                {
                    let end_pg = start_pg.saturating_add(count);
                    let filled = end_pg.saturating_sub(start_pg).min(count);
                    let target_end = start_pg + filled;
                    let fast_end = target_end.min(RAMFS_FAST_PAGES);
                    let mut cur_pg = start_pg;
                    if cur_pg < fast_end {
                        let flen = d.pages.fast.len();
                        let avail_end = fast_end.min(flen);
                        while cur_pg < avail_end {
                            out[cur_pg - start_pg] = d.pages.fast[cur_pg].clone();
                            cur_pg += 1;
                        }
                        while cur_pg < fast_end {
                            out[cur_pg - start_pg] = None;
                            cur_pg += 1;
                        }
                    }
                    if cur_pg < target_end {
                        for (&pg, p) in d.pages.overflow.range(cur_pg..target_end) {
                            while cur_pg < pg {
                                out[cur_pg - start_pg] = None;
                                cur_pg += 1;
                            }
                            out[cur_pg - start_pg] = Some(p.clone());
                            cur_pg += 1;
                        }
                        while cur_pg < target_end {
                            out[cur_pg - start_pg] = None;
                            cur_pg += 1;
                        }
                    }
                    Ok(Some((filled, d.len, atime_sec)))
                }
            }
            Body::Dir(_) => Err(EISDIR),
            _ => Err(EINVAL),
        }
    }

    fn swap_page_arc(&self, ino: Ino, pg: usize, page: Arc<Vec<u8>>) -> Result<Option<Option<Arc<Vec<u8>>>>> {
        if page.len() != PAGE {
            return Ok(None);
        }
        let off = match pg.checked_mul(PAGE) {
            Some(v) => v,
            None => return Err(EFBIG),
        };
        let end = match off.checked_add(PAGE) {
            Some(v) => v,
            None => return Err(EFBIG),
        };
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let max_p = st.max_pages;
        let mut used = st.used_pages.n;
        let old = {
            let n = match st.nodes.get_mut(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            let d = match &mut n.body {
                Body::File(d) => d,
                _ => return Err(EISDIR),
            };
            let old = if let Some(slot) = d.pages.get_mut(&pg) {
                Some(vops::mem_replace(slot, page))
            } else {
                if !can_alloc_page(used, max_p) {
                    return Err(ENOSPC);
                }
                used = used.saturating_add(1);
                d.pages.insert(pg, page);
                None
            };
            if end > d.len {
                d.len = end;
            }
            n.attr.size = d.len as u64;
            n.attr.mtime = now;
            n.attr.ctime = now;
            n.mtime_ns = now_ns;
            n.ctime_ns = now_ns;
            old
        };
        st.used_pages.set(used);
        Ok(Some(old))
    }

    fn swap_pages_arc_slice(&self, ino: Ino, start_pg: usize, pages: &mut [Option<Arc<Vec<u8>>>]) -> Result<bool> {
        let count = pages.len();
        if count == 0 {
            return Ok(true);
        }
        let end_pg = match start_pg.checked_add(count) {
            Some(v) => v,
            None => return Err(EFBIG),
        };
        let end = match end_pg.checked_mul(PAGE) {
            Some(v) => v,
            None => return Err(EFBIG),
        };
        let mut vi: usize = 0;
        while vi < count
            invariant 0 <= vi <= count, count == pages@.len(),
            decreases count - vi,
        {
            match &pages[vi] {
                Some(p) if p.len() == PAGE => {}
                _ => return Ok(false),
            }
            vi += 1;
        }
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let max_p = st.max_pages;
        let mut used = st.used_pages.n;
        {
            let n = match st.nodes.get_mut(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            let d = match &mut n.body {
                Body::File(d) => d,
                _ => return Err(EISDIR),
            };
            let need_exact_check = match max_p {
                Some(lim) => !can_alloc_pages(used, count, Some(lim)),
                None => false,
            };
            if need_exact_check {
                let mut missing: usize = 0;
                let mut mi: usize = 0;
                while mi < count
                    invariant 0 <= mi <= count, start_pg + count == end_pg, missing <= mi,
                    decreases count - mi,
                {
                    let pg = start_pg + mi;
                    if !d.pages.contains_key(&pg) {
                        missing += 1;
                    }
                    mi += 1;
                }
                if !can_alloc_pages(used, missing, max_p) {
                    return Err(ENOSPC);
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let mut i: usize = 0;
                while i < count
                    invariant
                        0 <= i <= count,
                        count == pages@.len(),
                        start_pg + count == end_pg,
                    decreases count - i,
                {
                    let pg = start_pg + i;
                    if let Some(p) = pages[i].take() {
                        if let Some(slot) = d.pages.get_mut(&pg) {
                            pages[i] = Some(vops::mem_replace(slot, p));
                        } else {
                            used = used.saturating_add(1);
                            d.pages.insert(pg, p);
                        }
                    }
                    i += 1;
                }
            }
            #[cfg(not(verus_keep_ghost))]
            {
                if end_pg <= RAMFS_FAST_PAGES {
                    if d.pages.fast.len() < end_pg {
                        d.pages.fast.resize_with(end_pg, || None);
                    }
                    let mut i: usize = 0;
                    while i < count {
                        let dst = &mut d.pages.fast[start_pg + i];
                        if dst.is_none() {
                            d.pages.count = d.pages.count.saturating_add(1);
                            used = used.saturating_add(1);
                        }
                        core::mem::swap(dst, &mut pages[i]);
                        i += 1;
                    }
                } else {
                    let mut i: usize = 0;
                    while i < count {
                        let pg = start_pg + i;
                        if let Some(p) = pages[i].take() {
                            if let Some(slot) = d.pages.get_mut(&pg) {
                                pages[i] = Some(core::mem::replace(slot, p));
                            } else {
                                used = used.saturating_add(1);
                                d.pages.insert(pg, p);
                            }
                        }
                        i += 1;
                    }
                }
            }
            if end > d.len {
                d.len = end;
            }
            n.attr.size = d.len as u64;
            n.attr.mtime = now;
            n.attr.ctime = now;
            n.mtime_ns = now_ns;
            n.ctime_ns = now_ns;
        }
        st.used_pages.set(used);
        Ok(true)
    }

    fn write_direct_from_user(&self, ino: Ino, off: u64, len: usize, ubuf: u64, copier: &'static dyn UserCopyFrom) -> Result<Option<usize>> {
        if len == 0 {
            return Ok(Some(0));
        }
        if len > PAGE || off > ((usize::MAX - PAGE) as u64) {
            return Ok(None);
        }
        let off_u = off as usize;
        let pg = off_u >> 12usize;
        let o = off_u & 4095usize;
        proof {
            assert((off_u & 4095usize) <= 4095usize) by (bit_vector);
        }
        if o + len > PAGE {
            return Ok(None);
        }
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let n = match st.nodes.get_mut(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        let d = match &mut n.body {
            Body::File(d) => d,
            _ => return Err(EISDIR),
        };
        if let Some(slot) = d.pages.get_mut(&pg) {
            let copied = vops::arc_vec_with_mut(slot, |buf: &mut [u8]| -> bool {
                o + len <= buf.len() && copier.copy_from_user_nofault(&mut buf[o..o + len], ubuf)
            });
            if copied {
                d.len = write_new_file_len(d.len, off_u, len);
                n.attr.size = d.len as u64;
                n.attr.mtime = now;
                n.attr.ctime = now;
                n.mtime_ns = now_ns;
                n.ctime_ns = now_ns;
                return Ok(Some(len));
            }
        }
        Ok(None)
    }

    fn dir_is_eof(&self, dir: Ino, idx: usize) -> bool {
        let st = self.st.read();
        if let Some(d) = st.nodes.get(&dir) {
            if let Body::Dir(ents) = &d.body {
                return d.attr.nlink > 0 && idx >= ents.len().saturating_add(2);
            }
        }
        false
    }

    fn getdents64_into(&self, dir: Ino, start_idx: usize, dst: &mut [u8]) -> Result<Option<(usize, usize, Attr)>> {
        let st = self.st.read();
        let d = match st.nodes.get(&dir) {
            Some(d) => d,
            None => return Err(ENOENT),
        };
        if d.attr.nlink == 0 {
            return Err(ENOENT);
        }
        let ents = match &d.body {
            Body::Dir(ents) => ents,
            _ => return Err(ENOTDIR),
        };
        let total = ents.len().saturating_add(2);
        let dir_attr = d.attr;
        if start_idx >= total {
            return Ok(Some((0, start_idx, dir_attr)));
        }
        let cap = dst.len();
        let mut pos: usize = 0;
        let mut cur: usize = start_idx;
        if cur == 0 {
            let reclen: usize = 24;
            if reclen > cap - pos {
                return Err(EINVAL);
            }
            vops::slice_copy(&mut dst[pos..pos + 8], &vops::u64_to_le(dir));
            vops::slice_copy(&mut dst[pos + 8..pos + 16], &vops::u64_to_le(1u64));
            vops::slice_copy(&mut dst[pos + 16..pos + 18], &vops::u16_to_le(24u16));
            dst[pos + 18] = 4u8;
            dst[pos + 19] = b'.';
            vops::slice_copy(&mut dst[pos + 20..pos + 24], &[0u8; 4]);
            pos += reclen;
            cur = 1;
        }
        if cur == 1 {
            let reclen: usize = 24;
            if reclen > cap - pos {
                if pos == 0 { return Err(EINVAL); }
                return Ok(Some((pos, cur, dir_attr)));
            }
            vops::slice_copy(&mut dst[pos..pos + 8], &vops::u64_to_le(d.parent));
            vops::slice_copy(&mut dst[pos + 8..pos + 16], &vops::u64_to_le(2u64));
            vops::slice_copy(&mut dst[pos + 16..pos + 18], &vops::u16_to_le(24u16));
            dst[pos + 18] = 4u8;
            dst[pos + 19] = b'.';
            dst[pos + 20] = b'.';
            vops::slice_copy(&mut dst[pos + 21..pos + 24], &[0u8; 3]);
            pos += reclen;
            cur = 2;
        }
        let skip = cur - 2;
        #[cfg(not(verus_keep_ghost))]
        {
            for (name, &(ino, dtype)) in ents.iter().skip(skip) {
                let nb = name.as_str().as_bytes();
                let nblen = nb.len();
                if nblen > 4096 {
                    break;
                }
                let reclen = (nblen + 27) & !7usize;
                if reclen > cap - pos {
                    if pos == 0 { return Err(EINVAL); }
                    break;
                }
                let next_off_v = cur.saturating_add(1) as u64;
                let reclen_u16 = reclen as u16;
                dst[pos..pos + 8].copy_from_slice(&ino.to_le_bytes());
                dst[pos + 8..pos + 16].copy_from_slice(&next_off_v.to_le_bytes());
                dst[pos + 16..pos + 18].copy_from_slice(&reclen_u16.to_le_bytes());
                dst[pos + 18] = dtype;
                dst[pos + 19..pos + 19 + nblen].copy_from_slice(nb);
                dst[pos + 19 + nblen..pos + reclen].fill(0);
                pos += reclen;
                cur = cur.saturating_add(1);
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            let list = vops::btree_entries(ents);
            let mut idx: usize = skip;
            while idx < list.len()
                invariant
                    pos <= cap,
                    cap == dst@.len(),
                decreases list@.len() - idx,
            {
                let nb = list[idx].0.as_str().as_bytes();
                let nblen = nb.len();
                if nblen > 4096 {
                    break;
                }
                let reclen = (nblen + 27) & !7usize;
                proof {
                    assert((nblen <= 4096usize) ==> (
                        ((add(nblen, 27usize) & !7usize) >= add(19usize, nblen))
                        && ((add(nblen, 27usize) & !7usize) <= 4128usize)
                    )) by (bit_vector);
                }
                if reclen > cap - pos {
                    if pos == 0 { return Err(EINVAL); }
                    break;
                }
                let (ino, dtype) = list[idx].1;
                let next_off_v = cur.saturating_add(1) as u64;
                #[verifier::truncate]
                let reclen_u16 = reclen as u16;
                vops::slice_copy(&mut dst[pos..pos + 8], &vops::u64_to_le(ino));
                vops::slice_copy(&mut dst[pos + 8..pos + 16], &vops::u64_to_le(next_off_v));
                vops::slice_copy(&mut dst[pos + 16..pos + 18], &vops::u16_to_le(reclen_u16));
                dst[pos + 18] = dtype;
                vops::slice_copy(&mut dst[pos + 19..pos + 19 + nblen], nb);
                let mut z = pos + 19 + nblen;
                let zend = pos + reclen;
                while z < zend
                    invariant pos <= z <= zend <= cap, cap == dst@.len(),
                    decreases zend - z,
                {
                    dst[z] = 0;
                    z += 1;
                }
                pos += reclen;
                cur = cur.saturating_add(1);
                idx += 1;
            }
        }
        Ok(Some((pos, cur, dir_attr)))
    }

    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> Result<usize> {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let max_p = st.max_pages;
        let mut used = st.used_pages.n;
        let written = {
            let n = match st.nodes.get_mut(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            let d = match &mut n.body {
                Body::File(d) => d,
                _ => return Err(EISDIR),
            };
            let w = d.write(off as usize, buf, &mut used, max_p)?;
            n.attr.size = d.len as u64;
            n.attr.mtime = now;
            n.attr.ctime = now;
            n.mtime_ns = now_ns;
            n.ctime_ns = now_ns;
            w
        };
        st.used_pages.set(used);
        Ok(written)
    }

    fn readdir(&self, dir: Ino) -> Result<Vec<DirEntry>> {
        let st = self.st.read();
        let d = match st.nodes.get(&dir) {
            Some(d) => d,
            None => return Err(ENOENT),
        };
        if d.attr.nlink == 0 {
            return Err(ENOENT);
        }
        let ents = match &d.body {
            Body::Dir(ents) => ents,
            _ => return Err(ENOTDIR),
        };
        let mut v: Vec<DirEntry> = Vec::with_capacity(ents.len().saturating_add(2));
        v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
        v.push(DirEntry { ino: d.parent, name: String::from(".."), dtype: 4 });
        let list = vops::btree_entries(ents);
        let mut i: usize = 0;
        while i < list.len()
            invariant 0 <= i <= list@.len(),
            decreases list@.len() - i,
        {
            let (ino, dtype) = list[i].1;
            v.push(DirEntry { ino, name: list[i].0.clone(), dtype });
            i += 1;
        }
        Ok(v)
    }

    fn create(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> Result<Ino> {
        let (mode, is_file_body) = normalize_create_mode(mode);
        let body = if is_file_body { Body::File(Pages::default()) } else { Body::Node };
        self.add(dir, name, mode, rdev, body)
    }

    fn create_tmpfile(&self, dir: Ino, mode: u32) -> Result<Ino> {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        {
            let d = match st.nodes.get(&dir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            if !matches!(d.body, Body::Dir(_)) {
                return Err(ENOTDIR);
            }
        }
        let ino = st.next;
        st.next = st.next.wrapping_add(1);
        let norm_mode = merge_mode_perms(S_IFREG, mode);
        st.nodes.insert(ino, Node {
            attr: make_attr(ino, norm_mode, nlink_for_new_node(norm_mode, true), 0, 0, now),
            atime_ns: now_ns,
            mtime_ns: now_ns,
            ctime_ns: now_ns,
            btime: now,
            btime_ns: now_ns,
            iflags: 0,
            xattrs: BTreeMap::new(),
            parent: dir,
            open_refs: 0,
            pins_parent: false,
            body: Body::File(Pages::default()),
        });
        Ok(ino)
    }

    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> Result<Ino> {
        self.add(dir, name, merge_mode_perms(S_IFDIR, mode), 0, Body::Dir(BTreeMap::new()))
    }

    fn unlink(&self, dir: Ino, name: &str) -> Result<()> {
        self.unlink_ino(dir, name).map(|_| ())
    }

    fn unlink_ino(&self, dir: Ino, name: &str) -> Result<Option<Ino>> {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let child_ino = {
            let d = match st.nodes.get(&dir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let ents = match &d.body {
                Body::Dir(ents) => ents,
                _ => return Err(ENOTDIR),
            };
            match vops::btree_str_get(ents, name) {
                Some(&(i, _)) => i,
                None => return Err(ENOENT),
            }
        };
        if let Some(n) = st.nodes.get(&child_ino) {
            if matches!(n.body, Body::Dir(_)) {
                return Err(EISDIR);
            }
        }
        let ino = {
            let d = match st.nodes.get_mut(&dir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let ents = match &mut d.body {
                Body::Dir(ents) => ents,
                _ => return Err(ENOTDIR),
            };
            let (ino, _) = match vops::btree_str_remove(ents, name) {
                Some(i) => i,
                None => return Err(ENOENT),
            };
            d.attr.mtime = now;
            d.attr.ctime = now;
            d.mtime_ns = now_ns;
            d.ctime_ns = now_ns;
            ino
        };
        if let Some(n) = st.nodes.get_mut(&ino) {
            n.attr.nlink = nlink_unlink(n.attr.nlink);
            n.attr.ctime = now;
            n.ctime_ns = now_ns;
        }
        maybe_free(st, ino);
        Ok(Some(ino))
    }

    fn rmdir(&self, dir: Ino, name: &str) -> Result<()> {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let ino = {
            let d = match st.nodes.get(&dir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let ents = match &d.body {
                Body::Dir(ents) => ents,
                _ => return Err(ENOTDIR),
            };
            match vops::btree_str_get(ents, name) {
                Some(&(i, _)) => i,
                None => return Err(ENOENT),
            }
        };
        {
            let target = match st.nodes.get(&ino) {
                Some(t) => t,
                None => return Err(ENOENT),
            };
            match &target.body {
                Body::Dir(e) => {
                    if !e.is_empty() {
                        return Err(ENOTEMPTY);
                    }
                }
                _ => return Err(ENOTDIR),
            }
        }
        if let Some(d) = st.nodes.get_mut(&dir) {
            if let Body::Dir(ents) = &mut d.body {
                let _ = vops::btree_str_remove(ents, name);
            }
            d.attr.nlink = nlink_dir_remove(d.attr.nlink, true);
        }
        retire_dir(st, ino);
        Ok(())
    }

    fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> {
        if oname == "." || oname == ".." || nname == "." || nname == ".." {
            return Err(EINVAL);
        }
        if odir == ndir && oname == nname {
            return Ok(());
        }
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let ino = {
            let d = match st.nodes.get(&odir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let ents = match &d.body {
                Body::Dir(ents) => ents,
                _ => return Err(ENOTDIR),
            };
            match vops::btree_str_get(ents, oname) {
                Some(&(i, _)) => i,
                None => return Err(ENOENT),
            }
        };
        let moving_mode = match st.nodes.get(&ino) {
            Some(n) => n.attr.mode,
            None => return Err(ENOENT),
        };
        let moving_dir = is_dir(moving_mode);
        if moving_dir && odir != ndir {
            // Ancestor check serialized inside self.st.write(): a directory may not move into itself.
            let mut p = ndir;
            let mut step: usize = 0;
            while step < 4096
                invariant
                    0 <= step <= 4096,
                decreases 4096 - step,
            {
                if p == ino {
                    return Err(EINVAL);
                }
                let pp = match st.nodes.get(&p) {
                    Some(n) => n.parent,
                    None => return Err(ENOENT),
                };
                if pp == p {
                    break;
                }
                p = pp;
                step += 1;
            }
            if step == 4096 {
                return Err(EINVAL);
            }
        }
        let victim_opt = {
            let d = match st.nodes.get(&ndir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let ents = match &d.body {
                Body::Dir(ents) => ents,
                _ => return Err(ENOTDIR),
            };
            vops::btree_str_get(ents, nname).map(|&(i, _)| i)
        };
        if let Some(victim) = victim_opt {
            if victim == ino {
                return Ok(());
            }
            let vdir = match st.nodes.get(&victim) {
                Some(vn) => match &vn.body {
                    Body::Dir(e) => {
                        if !moving_dir {
                            return Err(EISDIR);
                        }
                        if !e.is_empty() {
                            return Err(ENOTEMPTY);
                        }
                        true
                    }
                    _ => {
                        if moving_dir {
                            return Err(ENOTDIR);
                        }
                        false
                    }
                },
                None => return Err(ENOENT),
            };
            if let Some(d) = st.nodes.get_mut(&ndir) {
                if let Body::Dir(ents) = &mut d.body {
                    let _ = vops::btree_str_remove(ents, nname);
                }
                if vdir {
                    d.attr.nlink = nlink_dir_remove(d.attr.nlink, true);
                }
            }
            if vdir {
                retire_dir(st, victim);
            } else {
                if let Some(vn) = st.nodes.get_mut(&victim) {
                    if vn.attr.nlink > 0 {
                        vn.attr.nlink -= 1;
                    }
                }
                maybe_free(st, victim);
            }
        }
        let (now, now_ns) = self.clock.now_timespec();
        let old_nlink = match st.nodes.get(&odir) {
            Some(d) => d.attr.nlink,
            None => 0u32,
        };
        let new_nlink = match st.nodes.get(&ndir) {
            Some(d) => d.attr.nlink,
            None => 0u32,
        };
        let (upd_old, upd_new) = rename_nlink_update(odir == ndir, moving_dir, old_nlink, new_nlink);
        if let Some(d) = st.nodes.get_mut(&odir) {
            if let Body::Dir(e) = &mut d.body {
                let _ = vops::btree_str_remove(e, oname);
            }
            d.attr.nlink = upd_old;
            d.attr.mtime = now;
            d.attr.ctime = now;
            d.mtime_ns = now_ns;
            d.ctime_ns = now_ns;
        }
        if let Some(d) = st.nodes.get_mut(&ndir) {
            if let Body::Dir(e) = &mut d.body {
                e.insert(String::from(nname), (ino, dtype_of(moving_mode)));
            }
            if odir != ndir {
                d.attr.nlink = upd_new;
            }
            d.attr.mtime = now;
            d.attr.ctime = now;
            d.mtime_ns = now_ns;
            d.ctime_ns = now_ns;
        }
        if let Some(n) = st.nodes.get_mut(&ino) {
            n.parent = ndir;
            n.attr.ctime = now;
            n.ctime_ns = now_ns;
        }
        Ok(())
    }

    fn rename_exchange(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> Result<()> {
        if oname == "." || oname == ".." || nname == "." || nname == ".." {
            return Err(EINVAL);
        }
        if odir == ndir && oname == nname {
            return Ok(());
        }
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let ino1 = {
            let d = match st.nodes.get(&odir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let e = match &d.body {
                Body::Dir(e) => e,
                _ => return Err(ENOTDIR),
            };
            match vops::btree_str_get(e, oname) {
                Some(&(i, _)) => i,
                None => return Err(ENOENT),
            }
        };
        let ino2 = {
            let d = match st.nodes.get(&ndir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let e = match &d.body {
                Body::Dir(e) => e,
                _ => return Err(ENOTDIR),
            };
            match vops::btree_str_get(e, nname) {
                Some(&(i, _)) => i,
                None => return Err(ENOENT),
            }
        };
        let m1 = match st.nodes.get(&ino1) {
            Some(n) => n.attr.mode,
            None => return Err(ENOENT),
        };
        let dir1 = is_dir(m1);
        let m2 = match st.nodes.get(&ino2) {
            Some(n) => n.attr.mode,
            None => return Err(ENOENT),
        };
        let dir2 = is_dir(m2);
        if odir != ndir {
            if dir1 {
                let mut p = ndir;
                let mut step: usize = 0;
                while step < 4096
                    invariant 0 <= step <= 4096,
                    decreases 4096 - step,
                {
                    if p == ino1 { return Err(EINVAL); }
                    let pp = match st.nodes.get(&p) {
                        Some(n) => n.parent,
                        None => return Err(ENOENT),
                    };
                    if pp == p { break; }
                    p = pp;
                    step += 1;
                }
                if step == 4096 { return Err(EINVAL); }
            }
            if dir2 {
                let mut p = odir;
                let mut step: usize = 0;
                while step < 4096
                    invariant 0 <= step <= 4096,
                    decreases 4096 - step,
                {
                    if p == ino2 { return Err(EINVAL); }
                    let pp = match st.nodes.get(&p) {
                        Some(n) => n.parent,
                        None => return Err(ENOENT),
                    };
                    if pp == p { break; }
                    p = pp;
                    step += 1;
                }
                if step == 4096 { return Err(EINVAL); }
            }
        }
        let old_nlink = match st.nodes.get(&odir) {
            Some(d) => d.attr.nlink,
            None => 0u32,
        };
        let new_nlink = match st.nodes.get(&ndir) {
            Some(d) => d.attr.nlink,
            None => 0u32,
        };
        let (upd_old, upd_new) = rename_exchange_nlink_update(odir == ndir, dir1, dir2, old_nlink, new_nlink);
        if let Some(d) = st.nodes.get_mut(&odir) {
            if let Body::Dir(e) = &mut d.body {
                e.insert(String::from(oname), (ino2, dtype_of(m2)));
            }
            d.attr.nlink = upd_old;
            d.attr.mtime = now;
            d.attr.ctime = now;
            d.mtime_ns = now_ns;
            d.ctime_ns = now_ns;
        }
        if let Some(d) = st.nodes.get_mut(&ndir) {
            if let Body::Dir(e) = &mut d.body {
                e.insert(String::from(nname), (ino1, dtype_of(m1)));
            }
            if odir != ndir {
                d.attr.nlink = upd_new;
            }
            d.attr.mtime = now;
            d.attr.ctime = now;
            d.mtime_ns = now_ns;
            d.ctime_ns = now_ns;
        }
        if odir != ndir {
            if let Some(n) = st.nodes.get_mut(&ino1) {
                n.parent = ndir;
            }
            if let Some(n) = st.nodes.get_mut(&ino2) {
                n.parent = odir;
            }
        }
        Ok(())
    }

    fn symlink(&self, dir: Ino, name: &str, target: &str) -> Result<Ino> {
        self.add(dir, name, S_IFLNK | 0o777, 0, Body::Link(String::from(target)))
    }

    fn readlink(&self, ino: Ino) -> Result<String> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        match &n.body {
            Body::Link(t) => Ok(t.clone()),
            _ => Err(EINVAL),
        }
    }

    fn link(&self, ino: Ino, dir: Ino, name: &str) -> Result<()> {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (target_mode, target_nlink) = match st.nodes.get(&ino) {
            Some(n) => (n.attr.mode, n.attr.nlink),
            None => return Err(ENOENT),
        };
        let new_nlink = nlink_hardlink(target_nlink, is_dir(target_mode))?;
        {
            let d = match st.nodes.get_mut(&dir) {
                Some(d) => d,
                None => return Err(ENOENT),
            };
            let ents = match &mut d.body {
                Body::Dir(ents) => ents,
                _ => return Err(ENOTDIR),
            };
            if vops::btree_str_contains_key(ents, name) {
                return Err(EEXIST);
            }
            ents.insert(String::from(name), (ino, dtype_of(target_mode)));
        }
        let target = match st.nodes.get_mut(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        target.attr.nlink = new_nlink;
        Ok(())
    }

    fn setattr(&self, ino: Ino, a: &SetAttr) -> Result<()> {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let mut used = st.used_pages.n;
        {
            let n = match st.nodes.get_mut(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            if a.size.is_some() {
                can_truncate_kind(matches!(n.body, Body::Dir(_)), matches!(n.body, Body::File(_)))?;
            }
            n.attr = apply_setattr_meta(n.attr, a.mode, a.uid, a.gid, a.atime, a.mtime, now);
            if a.atime.is_some() {
                n.atime_ns = 0;
            }
            if a.mtime.is_some() {
                n.mtime_ns = 0;
            } else if a.size.is_some() {
                n.mtime_ns = now_ns;
            }
            if a.mode.is_some() || a.uid.is_some() || a.gid.is_some() || a.atime.is_some() || a.mtime.is_some() || a.size.is_some() {
                n.ctime_ns = now_ns;
            }
            if let Some(s) = a.size {
                if let Body::File(d) = &mut n.body {
                    d.truncate(s as usize, &mut used);
                    n.attr.size = s;
                    n.attr.mtime = now;
                }
            }
        }
        st.used_pages.set(used);
        Ok(())
    }

    fn fallocate(&self, ino: Ino, mode: u32, off: u64, len: u64) -> Result<()> {
        let ok_mode = mode == 0 || mode == FALLOC_FL_KEEP_SIZE || mode == 3 || mode == FALLOC_FL_ZERO_RANGE || mode == 0x11;
        if !ok_mode {
            return Err(EOPNOTSUPP);
        }
        let (first_pg, end_pg, end) = fallocate_range(off, len)?;
        if mode == (FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE) {
            let mut st_guard = self.st.write();
            let _mut_guard = ramfs_begin_mut();
            let st = &mut *st_guard;
            let (now, now_ns) = self.clock.now_timespec();
            let freed = {
                let n = match st.nodes.get_mut(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                let is_d = is_dir(n.attr.mode);
                let d = match &mut n.body {
                    Body::File(d) => d,
                    _ => return Err(if is_d { EISDIR } else { EINVAL }),
                };
                let freed = d.punch_hole(off as usize, end);
                n.attr.mtime = now;
                n.attr.ctime = now;
                n.mtime_ns = now_ns;
                n.ctime_ns = now_ns;
                freed
            };
            let left = sub_used_pages(st.used_pages.n, freed);
            st.used_pages.set(left);
            return Ok(());
        }

        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let (now, now_ns) = self.clock.now_timespec();
        let missing = {
            let n = match st.nodes.get(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            match &n.body {
                Body::File(d) => {
                    let mut cnt: usize = 0;
                    let mut pg = first_pg;
                    while pg < end_pg
                        invariant
                            first_pg <= pg <= end_pg,
                            cnt <= pg - first_pg,
                        decreases end_pg - pg,
                    {
                        if !d.pages.contains_key(&pg) {
                            cnt += 1;
                        }
                        pg += 1;
                    }
                    cnt
                }
                Body::Dir(_) => return Err(EISDIR),
                _ => return Err(EINVAL),
            }
        };
        if !can_alloc_pages(st.used_pages.n, missing, st.max_pages) {
            return Err(ENOSPC);
        }
        let mut new_pages: Vec<(usize, Vec<u8>)> = Vec::with_capacity(missing);
        {
            let n = match st.nodes.get(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            let d = match &n.body {
                Body::File(d) => d,
                _ => return Err(EINVAL),
            };
            let mut pg = first_pg;
            while pg < end_pg
                invariant
                    first_pg <= pg <= end_pg,
                decreases end_pg - pg,
            {
                if !d.pages.contains_key(&pg) {
                    let page = match alloc_zeroed_page() {
                        Some(p) => p,
                        None => return Err(ENOSPC),
                    };
                    new_pages.push((pg, page));
                }
                pg += 1;
            }
        }
        let added = new_pages.len();
        {
            let n = match st.nodes.get_mut(&ino) {
                Some(n) => n,
                None => return Err(ENOENT),
            };
            let d = match &mut n.body {
                Body::File(d) => d,
                _ => return Err(EINVAL),
            };
            while !new_pages.is_empty()
                decreases new_pages@.len(),
            {
                if let Some((pg, b)) = new_pages.pop() {
                    d.pages.insert(pg, Arc::new(b));
                }
            }
            if (mode & FALLOC_FL_ZERO_RANGE) != 0 {
                d.zero_range(off as usize, end);
            }
            if (mode & FALLOC_FL_KEEP_SIZE) == 0 && end > d.len {
                d.len = end;
                n.attr.size = end as u64;
                n.attr.mtime = now;
                n.attr.ctime = now;
                n.mtime_ns = now_ns;
                n.ctime_ns = now_ns;
            }
        }
        let grown = st.used_pages.n.saturating_add(added);
        st.used_pages.set(grown);
        Ok(())
    }

    fn seek_data(&self, ino: Ino, off: u64) -> Result<u64> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        let d = match &n.body {
            Body::File(d) => d,
            _ => return Err(if is_dir(n.attr.mode) { EISDIR } else { EINVAL }),
        };
        if off >= d.len as u64 {
            return Err(ENXIO);
        }
        let pg = (off as usize) / PAGE;
        if d.pages.contains_key(&pg) {
            return Ok(off);
        }
        let mut best: Option<usize> = None;
        let keys = d.pages.keys();
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            let k = keys[ki];
            if k > pg && k <= usize::MAX / PAGE && k * PAGE < d.len {
                let take = match best {
                    Some(b) => k < b,
                    None => true,
                };
                if take {
                    best = Some(k);
                }
            }
            ki += 1;
        }
        match best {
            Some(next_pg) => {
                if next_pg <= usize::MAX / PAGE {
                    Ok((next_pg * PAGE) as u64)
                } else {
                    Err(ENXIO)
                }
            }
            None => Err(ENXIO),
        }
    }

    fn seek_hole(&self, ino: Ino, off: u64) -> Result<u64> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        let d = match &n.body {
            Body::File(d) => d,
            _ => return Err(if is_dir(n.attr.mode) { EISDIR } else { EINVAL }),
        };
        if off >= d.len as u64 {
            return Err(ENXIO);
        }
        let mut pg = (off as usize) / PAGE;
        if !d.pages.contains_key(&pg) {
            return Ok(off);
        }
        while pg <= usize::MAX / PAGE && pg * PAGE < d.len && d.pages.contains_key(&pg)
            decreases (usize::MAX / PAGE) + 1 - pg,
        {
            pg += 1;
        }
        let end = if pg <= usize::MAX / PAGE {
            let p_off = pg * PAGE;
            if p_off < d.len { p_off } else { d.len }
        } else {
            d.len
        };
        Ok(end as u64)
    }

    fn allocated_pages_in_range(&self, ino: Ino, start: u64, end: u64) -> Result<u64> {
        let st = self.st.read();
        let n = match st.nodes.get(&ino) {
            Some(n) => n,
            None => return Err(ENOENT),
        };
        let d = match &n.body {
            Body::File(d) => d,
            _ => return Err(if is_dir(n.attr.mode) { EISDIR } else { EINVAL }),
        };
        let end_u = if (end as usize) < d.len { end as usize } else { d.len };
        if (start as usize) >= end_u {
            return Ok(0);
        }
        let first_pg = (start as usize) / PAGE;
        let end_pg = truncate_keep_pages(end_u);
        let mut cnt: u64 = 0;
        let keys = d.pages.keys();
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            let pg = keys[ki];
            if pg >= first_pg && pg < end_pg {
                cnt = cnt.saturating_add(1);
            }
            ki += 1;
        }
        Ok(cnt)
    }

    fn statfs(&self) -> StatFs {
        let st = self.st.read();
        let fs_type = if self.name == "tmpfs" {
            0x01021994
        } else if self.name == "hugetlbfs" {
            0x958458f6
        } else {
            0x858458f6
        };
        let bsize = if self.name == "hugetlbfs" { 2 * 1024 * 1024 } else { 4096 };
        build_ramfs_statfs(fs_type, bsize, st.max_pages, st.used_pages.n, st.nodes.len())
    }

    fn open_ref(&self, ino: Ino) {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        if let Some(n) = st.nodes.get_mut(&ino) {
            n.open_refs = n.open_refs.saturating_add(1);
            st.open_total = st.open_total.saturating_add(1);
        }
    }

    fn release(&self, ino: Ino) {
        let mut st_guard = self.st.write();
        let _mut_guard = ramfs_begin_mut();
        let st = &mut *st_guard;
        let mut maybe_evict = false;
        if let Some(n) = st.nodes.get_mut(&ino) {
            if n.open_refs > 0 {
                let (next, is_empty) = dec_open_ref(n.open_refs);
                n.open_refs = next;
                st.open_total = st.open_total.saturating_sub(1);
                if is_empty && n.attr.nlink == 0 {
                    maybe_evict = true;
                }
            }
        }
        if maybe_evict {
            maybe_free(st, ino);
        }
    }

    fn has_open_refs(&self) -> bool {
        self.st.read().open_total > 0
    }

    fn walk_same_fs(&self, start: Ino, path: &str, submounts: &[Ino], mount_prefix: Option<&str>, add_open_ref: bool, follow_final: bool) -> WalkFastRes {
        let bytes = path.as_bytes();
        let blen = bytes.len();
        if blen == 0 || bytes[blen - 1] == b'/' {
            return WalkFastRes::Fallback;
        }
        if submounts_contains(submounts, start) {
            return WalkFastRes::Fallback;
        }
        let mut pos: usize = 0;
        while pos < blen && bytes[pos] == b'/'
            invariant
                0 <= pos <= blen,
                blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        if pos >= blen {
            return WalkFastRes::Fallback;
        }
        if !add_open_ref {
            let st_guard = self.st.read();
            return walk_same_fs_state(&*st_guard, &self.clock, start, path, pos, submounts, mount_prefix, follow_final);
        }
        let mut st_guard = self.st.write();
        let st = &mut *st_guard;
        match walk_same_fs_state(st, &self.clock, start, path, pos, submounts, mount_prefix, follow_final) {
            WalkFastRes::Hit(hit) => {
                let n = match st.nodes.get_mut(&hit.ino) {
                    Some(n) => n,
                    None => return WalkFastRes::Err(ENOENT),
                };
                let fmt = n.attr.mode & S_IFMT;
                if fmt != S_IFREG && fmt != S_IFDIR {
                    return WalkFastRes::Fallback;
                }
                n.open_refs = n.open_refs.saturating_add(1);
                st.open_total = st.open_total.saturating_add(1);
                WalkFastRes::Hit(hit)
            }
            other => other,
        }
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

    fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> Result<FsOpReply> {
        match op {
            FsOp::GetXattr(name) => {
                if name.is_empty() || name.len() > XATTR_NAME_MAX {
                    return Err(ERANGE);
                }
                let st = self.st.read();
                let n = match st.nodes.get(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                if n.xattrs.is_empty() {
                    return Err(ENODATA);
                }
                let val = match vops::btree_str_get(&n.xattrs, name) {
                    Some(v) => v,
                    None => return Err(ENODATA),
                };
                let vlen = if val.len() < XATTR_SIZE_MAX { val.len() } else { XATTR_SIZE_MAX };
                let _ = check_xattr_get_buf(vlen, XATTR_SIZE_MAX)?;
                Ok(FsOpReply::Bytes(val.clone()))
            }
            FsOp::SetXattr { name, val, flags } => {
                let mut st_guard = self.st.write();
                let _mut_guard = ramfs_begin_mut();
                let st = &mut *st_guard;
                let (now, now_ns) = self.clock.now_timespec();
                let n = match st.nodes.get_mut(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                validate_xattr_set(name.len(), val.len(), flags, vops::btree_str_contains_key(&n.xattrs, name))?;
                n.xattrs.insert(String::from(name), vops::vec_from_slice(val));
                n.attr.ctime = now;
                n.ctime_ns = now_ns;
                Ok(FsOpReply::Ok)
            }
            FsOp::ListXattr => {
                let st = self.st.read();
                let n = match st.nodes.get(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                let mut total: usize = 0;
                let names = vops::btree_keys(&n.xattrs);
                let mut ni: usize = 0;
                while ni < names.len()
                    invariant 0 <= ni <= names@.len(),
                    decreases names@.len() - ni,
                {
                    total = total.saturating_add(names[ni].as_str().len().saturating_add(1));
                    ni += 1;
                }
                let _ = check_xattr_list_buf(total, XATTR_LIST_MAX)?;
                Ok(FsOpReply::Names(names))
            }
            FsOp::RemoveXattr(name) => {
                if name.is_empty() || name.len() > XATTR_NAME_MAX {
                    return Err(ERANGE);
                }
                let mut st_guard = self.st.write();
                let _mut_guard = ramfs_begin_mut();
                let st = &mut *st_guard;
                let (now, now_ns) = self.clock.now_timespec();
                let n = match st.nodes.get_mut(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                if vops::btree_str_remove(&mut n.xattrs, name).is_none() {
                    return Err(ENODATA);
                }
                n.attr.ctime = now;
                n.ctime_ns = now_ns;
                Ok(FsOpReply::Ok)
            }
            FsOp::GetIflags => {
                let st = self.st.read();
                let n = match st.nodes.get(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                Ok(FsOpReply::U32(n.iflags))
            }
            FsOp::SetIflags(flags) => {
                let mut st_guard = self.st.write();
                let _mut_guard = ramfs_begin_mut();
                let st = &mut *st_guard;
                let (now, now_ns) = self.clock.now_timespec();
                let n = match st.nodes.get_mut(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                n.iflags = flags;
                n.attr.ctime = now;
                n.ctime_ns = now_ns;
                Ok(FsOpReply::Ok)
            }
            FsOp::GetAttrExt => {
                let st = self.st.read();
                let n = match st.nodes.get(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                let mut attr = n.attr;
                attr.blocks = match &n.body {
                    Body::File(p) => pages_to_blocks512(p.pages.len()),
                    _ => size_to_blocks512(attr.size),
                };
                Ok(FsOpReply::Attr(AttrExt {
                    attr,
                    atime_ns: n.atime_ns,
                    mtime_ns: n.mtime_ns,
                    ctime_ns: n.ctime_ns,
                    btime: n.btime,
                    btime_ns: n.btime_ns,
                }))
            }
            FsOp::SetAttrExt(se) => {
                validate_nsec(se.atime_ns)?;
                validate_nsec(se.mtime_ns)?;
                self.setattr(ino, &se.base)?;
                let mut st_guard = self.st.write();
                let _mut_guard = ramfs_begin_mut();
                let st = &mut *st_guard;
                let n = match st.nodes.get_mut(&ino) {
                    Some(n) => n,
                    None => return Err(ENOENT),
                };
                if let Some(ns) = se.atime_ns {
                    n.atime_ns = ns;
                }
                if let Some(ns) = se.mtime_ns {
                    n.mtime_ns = ns;
                }
                Ok(FsOpReply::Ok)
            }
            FsOp::FlushFile(_) | FsOp::Forget(_) => Ok(FsOpReply::Ok),
            FsOp::LinkFollowed { mnt_flags } => {
                // touch_atime() on the link: the access time only, no ctime.
                let (now, now_ns) = self.clock.now_timespec();
                if now == 0 {
                    return Ok(FsOpReply::Ok);
                }
                let due = {
                    let st = self.st.read();
                    match st.nodes.get(&ino) {
                        Some(n) => atime_update_due(n.attr.atime, n.attr.mtime, n.attr.ctime, now, mnt_flags),
                        None => return Err(ENOENT),
                    }
                };
                if due {
                    let mut st_guard = self.st.write();
                    let _mut_guard = ramfs_begin_mut();
                    let st = &mut *st_guard;
                    if let Some(n) = st.nodes.get_mut(&ino) {
                        n.attr.atime = now;
                        n.atime_ns = now_ns;
                    }
                }
                Ok(FsOpReply::Ok)
            }
            FsOp::FsyncFile(_) => {
                match self.sync() {
                    Ok(()) => Ok(FsOpReply::Ok),
                    Err(e) => Err(e),
                }
            }
            FsOp::Fallocate { mode, off, len } => {
                match self.fallocate(ino, mode, off, len) {
                    Ok(()) => Ok(FsOpReply::Ok),
                    Err(e) => Err(e),
                }
            }
        }
    }
}

} // verus!
