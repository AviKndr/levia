// SPDX-License-Identifier: Apache-2.0
//! Verified FUSE wire header/opcode codec and attribute/reply frame builders.
extern crate alloc;
use vfs::errno::*;
use vfs::{Attr, AttrExt, SetAttrExt};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const FUSE_SUPER_MAGIC: u64 = 0x6573_5546;
pub const FUSECTL_SUPER_MAGIC: u64 = 0x6573_5543;

pub const FUSE_KERNEL_VERSION: u32 = 7;
pub const FUSE_KERNEL_MINOR_VERSION: u32 = 40;
pub const FUSE_MIN_MINOR_VERSION: u32 = 1;

pub const FUSE_IN_HEADER_LEN: usize = 40;
pub const FUSE_OUT_HEADER_LEN: usize = 16;
pub const FUSE_INIT_IN_LEN: usize = 64;
pub const FUSE_INIT_OUT_MIN_LEN: usize = 24;
pub const FUSE_ATTR_WIRE_LEN: usize = 88;
pub const FUSE_DIRENT_HDR_LEN: usize = 24;

pub const FUSE_DEFAULT_MAX_READAHEAD: u32 = 131072;
pub const FUSE_MIN_MAX_WRITE: u32 = 4096;
pub const FUSE_DEFAULT_MAX_WRITE: u32 = 131072;
pub const FUSE_MAX_MAX_WRITE: u32 = 1048576;
pub const FUSE_MAX_REQ_BODY: usize = 16 * 1024 * 1024;
pub const FUSE_UNIQUE_MIN: u64 = 2;

pub const FUSE_LOOKUP: u32 = 1;
pub const FUSE_FORGET: u32 = 2;
pub const FUSE_GETATTR: u32 = 3;
pub const FUSE_READLINK: u32 = 5;
pub const FUSE_SYMLINK: u32 = 6;
pub const FUSE_MKNOD: u32 = 8;
pub const FUSE_MKDIR: u32 = 9;
pub const FUSE_UNLINK: u32 = 10;
pub const FUSE_RMDIR: u32 = 11;
pub const FUSE_RENAME: u32 = 12;
pub const FUSE_LINK: u32 = 13;
pub const FUSE_OPEN: u32 = 14;
pub const FUSE_READ: u32 = 15;
pub const FUSE_WRITE: u32 = 16;
pub const FUSE_STATFS: u32 = 17;
pub const FUSE_RELEASE: u32 = 18;
pub const FUSE_FSYNC: u32 = 20;
pub const FUSE_SETXATTR: u32 = 21;
pub const FUSE_GETXATTR: u32 = 22;
pub const FUSE_LISTXATTR: u32 = 23;
pub const FUSE_REMOVEXATTR: u32 = 24;
pub const FUSE_FLUSH: u32 = 25;
pub const FUSE_SETATTR: u32 = 4;
pub const FUSE_INIT: u32 = 26;
pub const FUSE_OPENDIR: u32 = 27;
pub const FUSE_READDIR: u32 = 28;
pub const FUSE_RELEASEDIR: u32 = 29;
pub const FUSE_CREATE: u32 = 35;
pub const FUSE_FALLOCATE: u32 = 43;

pub const FUSE_FSYNC_FDATASYNC: u32 = 1u32;
pub const FUSE_SETXATTR_EXT: u32 = 1u32 << 29;
pub const FUSE_ENTRY_OUT_LEN: usize = 128;

pub const FUSE_ASYNC_READ: u32 = 1u32 << 0;
pub const FUSE_POSIX_LOCKS: u32 = 1u32 << 1;
pub const FUSE_ATOMIC_O_TRUNC: u32 = 1u32 << 3;
pub const FUSE_BIG_WRITES: u32 = 1u32 << 5;
pub const FUSE_DONT_MASK: u32 = 1u32 << 6;
pub const FUSE_FLOCK_LOCKS: u32 = 1u32 << 10;
pub const FUSE_INIT_EXT: u32 = 1u32 << 30;
pub const FUSE_INIT_IN_FLAGS: u32 =
    FUSE_ASYNC_READ | FUSE_POSIX_LOCKS | FUSE_ATOMIC_O_TRUNC | FUSE_BIG_WRITES | FUSE_DONT_MASK | FUSE_FLOCK_LOCKS | FUSE_INIT_EXT;
pub const FUSE_PASSTHROUGH_FLAGS2: u32 = 1u32 << 5; // bit 37 = FUSE_PASSTHROUGH (1ULL << 37)
pub const FUSE_INIT_IN_FLAGS2: u32 = FUSE_PASSTHROUGH_FLAGS2;
pub const FOPEN_PASSTHROUGH: u32 = 1u32 << 7;
pub const FUSE_MAX_STACK_DEPTH: u32 = 2;
pub const FUSE_DEV_IOC_BACKING_OPEN: u32 = 0x4010_e501;
pub const FUSE_DEV_IOC_BACKING_CLOSE: u32 = 0x4004_e502;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FuseInitParams {
    pub major: u32,
    pub minor: u32,
    pub max_readahead: u32,
    pub flags: u32,
    pub flags2: u32,
    pub max_write: u32,
    pub max_stack_depth: u32,
}

pub open spec fn spec_read_u32_le(b: Seq<u8>, off: int) -> u32 {
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

pub open spec fn spec_read_u64_le(b: Seq<u8>, off: int) -> u64 {
    (spec_read_u32_le(b, off) as u64) | ((spec_read_u32_le(b, off + 4) as u64) << 32u64)
}

pub open spec fn spec_valid_unique(u: u64) -> bool {
    u >= FUSE_UNIQUE_MIN
}

pub open spec fn spec_valid_in_header_len(total_len: usize, body_len: usize) -> bool {
    body_len <= FUSE_MAX_REQ_BODY
        && total_len == FUSE_IN_HEADER_LEN + body_len
        && FUSE_IN_HEADER_LEN <= total_len
        && total_len <= (u32::MAX as usize)
}

pub open spec fn spec_valid_out_header(buf_len: nat, hdr_len: usize) -> bool {
    buf_len >= FUSE_OUT_HEADER_LEN
        && hdr_len >= FUSE_OUT_HEADER_LEN
        && (hdr_len as nat) <= buf_len
}

pub open spec fn spec_clamp_max_write(raw: u32) -> u32 {
    if raw < FUSE_MIN_MAX_WRITE {
        FUSE_MIN_MAX_WRITE
    } else if raw > FUSE_MAX_MAX_WRITE {
        FUSE_MAX_MAX_WRITE
    } else {
        raw
    }
}

pub open spec fn spec_valid_init_params(p: FuseInitParams) -> bool {
    p.major == FUSE_KERNEL_VERSION
        && FUSE_MIN_MINOR_VERSION <= p.minor && p.minor <= FUSE_KERNEL_MINOR_VERSION
        && FUSE_MIN_MAX_WRITE <= p.max_write && p.max_write <= FUSE_MAX_MAX_WRITE
}

pub fn read_u32_le_at(b: &[u8], off: usize) -> (v: u32)
    requires
        off <= b.len(),
        b.len() - off >= 4,
    ensures
        v == spec_read_u32_le(b@, off as int),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

pub fn read_i32_le_at(b: &[u8], off: usize) -> (v: i32)
    requires
        off <= b.len(),
        b.len() - off >= 4,
    ensures
        v == (spec_read_u32_le(b@, off as int) as i32),
{
    #[verifier::truncate]
    let res = read_u32_le_at(b, off) as i32;
    res
}

pub fn read_u64_le_at(b: &[u8], off: usize) -> (v: u64)
    requires
        off <= b.len(),
        b.len() - off >= 8,
    ensures
        v == spec_read_u64_le(b@, off as int),
{
    let lo = read_u32_le_at(b, off) as u64;
    let hi = read_u32_le_at(b, off + 4) as u64;
    lo | (hi << 32u64)
}

pub fn write_u32_le_at(b: &mut [u8], off: usize, v: u32)
    requires
        off <= old(b).len(),
        old(b).len() - off >= 4,
    ensures
        final(b)@.len() == old(b)@.len(),
        spec_read_u32_le(final(b)@, off as int) == v,
        forall|i: int| (0 <= i < off as int || off as int + 4 <= i < final(b)@.len()) ==> final(b)@[i] == old(b)@[i],
{
    proof {
        assert(
            (v & 0xffu32) <= 255u32
                && ((v >> 8u32) & 0xffu32) <= 255u32
                && ((v >> 16u32) & 0xffu32) <= 255u32
                && ((v >> 24u32) & 0xffu32) <= 255u32
        ) by (bit_vector);
    }
    let b0 = (v & 0xffu32) as u8;
    let b1 = ((v >> 8u32) & 0xffu32) as u8;
    let b2 = ((v >> 16u32) & 0xffu32) as u8;
    let b3 = ((v >> 24u32) & 0xffu32) as u8;
    b[off] = b0;
    b[off + 1] = b1;
    b[off + 2] = b2;
    b[off + 3] = b3;
    proof {
        assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == v)
            by (bit_vector)
            requires
                b0 == ((v & 0xffu32) as u8),
                b1 == (((v >> 8u32) & 0xffu32) as u8),
                b2 == (((v >> 16u32) & 0xffu32) as u8),
                b3 == (((v >> 24u32) & 0xffu32) as u8);
    }
}

pub fn write_u64_le_at(b: &mut [u8], off: usize, v: u64)
    requires
        off <= old(b).len(),
        old(b).len() - off >= 8,
    ensures
        final(b)@.len() == old(b)@.len(),
        spec_read_u64_le(final(b)@, off as int) == v,
        forall|i: int| (0 <= i < off as int || off as int + 8 <= i < final(b)@.len()) ==> final(b)@[i] == old(b)@[i],
{
    proof {
        assert(
            (v & 0xffff_ffffu64) <= 0xffff_ffffu64
                && ((v >> 32u64) & 0xffff_ffffu64) <= 0xffff_ffffu64
        ) by (bit_vector);
    }
    let lo = (v & 0xffff_ffffu64) as u32;
    let hi = ((v >> 32u64) & 0xffff_ffffu64) as u32;
    write_u32_le_at(b, off, lo);
    write_u32_le_at(b, off + 4, hi);
    proof {
        assert((((lo as u64) | ((hi as u64) << 32u64))) == v) by (bit_vector)
            requires
                lo == ((v & 0xffff_ffffu64) as u32),
                hi == (((v >> 32u64) & 0xffff_ffffu64) as u32);
    }
}

pub fn alloc_unique_id(next_unique: u64) -> (res: Result<(u64, u64), i32>)
    requires
        spec_valid_unique(next_unique),
    ensures
        res.is_ok() ==> ({
            let (u, next) = res.unwrap();
            spec_valid_unique(u) && spec_valid_unique(next) && next == u + 1 && u < next
        }),
        res.is_err() ==> res.unwrap_err() == EOVERFLOW,
{
    match next_unique.checked_add(1) {
        Some(next) => Ok((next_unique, next)),
        None => Err(EOVERFLOW),
    }
}

pub fn encode_in_header(
    body_len: usize,
    opcode: u32,
    unique: u64,
    nodeid: u64,
    uid: u32,
    gid: u32,
    pid: u32,
) -> (res: Result<([u8; 40], usize), i32>)
    requires
        spec_valid_unique(unique),
    ensures
        res.is_ok() <==> body_len <= FUSE_MAX_REQ_BODY,
        res.is_ok() ==> ({
            let (hdr, total_len) = res.unwrap();
            spec_valid_in_header_len(total_len, body_len)
                && spec_read_u32_le(hdr@, 0) == total_len as u32
                && spec_read_u32_le(hdr@, 4) == opcode
                && spec_read_u64_le(hdr@, 8) == unique
                && spec_read_u64_le(hdr@, 16) == nodeid
                && spec_read_u32_le(hdr@, 24) == uid
                && spec_read_u32_le(hdr@, 28) == gid
                && spec_read_u32_le(hdr@, 32) == pid
                && spec_read_u32_le(hdr@, 36) == 0u32
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if body_len > FUSE_MAX_REQ_BODY {
        return Err(EINVAL);
    }
    let total_len = FUSE_IN_HEADER_LEN + body_len;
    let mut hdr = [0u8; 40];
    write_u32_le_at(&mut hdr, 0, total_len as u32);
    write_u32_le_at(&mut hdr, 4, opcode);
    write_u64_le_at(&mut hdr, 8, unique);
    write_u64_le_at(&mut hdr, 16, nodeid);
    write_u32_le_at(&mut hdr, 24, uid);
    write_u32_le_at(&mut hdr, 28, gid);
    write_u32_le_at(&mut hdr, 32, pid);
    write_u32_le_at(&mut hdr, 36, 0);
    Ok((hdr, total_len))
}

pub fn parse_out_header(buf: &[u8]) -> (res: Result<(usize, i32, u64), i32>)
    ensures
        res.is_ok() ==> ({
            let (len, _err, _unique) = res.unwrap();
            spec_valid_out_header(buf@.len(), len)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if buf.len() < FUSE_OUT_HEADER_LEN {
        return Err(EINVAL);
    }
    let len = read_u32_le_at(buf, 0) as usize;
    let err = read_i32_le_at(buf, 4);
    let unique = read_u64_le_at(buf, 8);
    if len < FUSE_OUT_HEADER_LEN || len > buf.len() {
        return Err(EINVAL);
    }
    Ok((len, err, unique))
}

pub fn clamp_max_write(raw: u32) -> (v: u32)
    ensures
        v == spec_clamp_max_write(raw),
        FUSE_MIN_MAX_WRITE <= v && v <= FUSE_MAX_MAX_WRITE,
{
    if raw < FUSE_MIN_MAX_WRITE {
        FUSE_MIN_MAX_WRITE
    } else if raw > FUSE_MAX_MAX_WRITE {
        FUSE_MAX_MAX_WRITE
    } else {
        raw
    }
}

pub fn clamp_write_len(req_len: usize, max_write: u32) -> (take: usize)
    requires
        FUSE_MIN_MAX_WRITE <= max_write && max_write <= FUSE_MAX_MAX_WRITE,
    ensures
        take <= req_len,
        take <= max_write as usize,
        take <= FUSE_MAX_REQ_BODY,
{
    let cap = max_write as usize;
    if req_len < cap { req_len } else { cap }
}

pub fn build_init_in() -> (buf: [u8; 64])
    ensures
        spec_read_u32_le(buf@, 0) == FUSE_KERNEL_VERSION,
        spec_read_u32_le(buf@, 4) == FUSE_KERNEL_MINOR_VERSION,
        spec_read_u32_le(buf@, 8) == FUSE_DEFAULT_MAX_READAHEAD,
        spec_read_u32_le(buf@, 12) == FUSE_INIT_IN_FLAGS,
        spec_read_u32_le(buf@, 16) == FUSE_INIT_IN_FLAGS2,
{
    let mut buf = [0u8; FUSE_INIT_IN_LEN];
    write_u32_le_at(&mut buf, 0, FUSE_KERNEL_VERSION);
    write_u32_le_at(&mut buf, 4, FUSE_KERNEL_MINOR_VERSION);
    write_u32_le_at(&mut buf, 8, FUSE_DEFAULT_MAX_READAHEAD);
    write_u32_le_at(&mut buf, 12, FUSE_INIT_IN_FLAGS);
    write_u32_le_at(&mut buf, 16, FUSE_INIT_IN_FLAGS2);
    buf
}

pub fn negotiate_fuse_init(rep: &[u8]) -> (res: Result<FuseInitParams, i32>)
    ensures
        res.is_ok() ==> spec_valid_init_params(res.unwrap()),
        res.is_err() ==> res.unwrap_err() == EIO,
{
    if rep.len() < 8 {
        return Err(EIO);
    }
    let major = read_u32_le_at(rep, 0);
    let raw_minor = read_u32_le_at(rep, 4);
    if major != FUSE_KERNEL_VERSION || raw_minor < FUSE_MIN_MINOR_VERSION {
        return Err(EIO);
    }
    let minor = if raw_minor <= FUSE_KERNEL_MINOR_VERSION {
        raw_minor
    } else {
        FUSE_KERNEL_MINOR_VERSION
    };
    let max_readahead = if rep.len() >= 12 {
        read_u32_le_at(rep, 8)
    } else {
        FUSE_DEFAULT_MAX_READAHEAD
    };
    let flags = if rep.len() >= 16 { read_u32_le_at(rep, 12) } else { 0 };
    let max_write = if rep.len() >= FUSE_INIT_OUT_MIN_LEN {
        clamp_max_write(read_u32_le_at(rep, 20))
    } else {
        FUSE_DEFAULT_MAX_WRITE
    };
    let flags2 = if rep.len() >= 36 { read_u32_le_at(rep, 32) } else { 0 };
    let max_stack_depth = if rep.len() >= 40 { read_u32_le_at(rep, 36) } else { 0 };
    Ok(FuseInitParams {
        major,
        minor,
        max_readahead,
        flags,
        flags2,
        max_write,
        max_stack_depth,
    })
}

pub fn decode_fuse_backing_map(buf: &[u8]) -> (res: Result<i32, i32>)
    ensures
        res.is_ok() ==> res.unwrap() >= 0i32,
{
    if buf.len() < 16 {
        return Err(EINVAL);
    }
    let fd = read_i32_le_at(buf, 0);
    let flags = read_u32_le_at(buf, 4);
    let padding = read_u64_le_at(buf, 8);
    if fd < 0 || flags != 0 || padding != 0 {
        return Err(EINVAL);
    }
    Ok(fd)
}

pub fn decode_fuse_open_out(rep: &[u8], off: usize) -> (u64, u32, i32) {
    if off > rep.len() || rep.len() - off < 8 {
        return (0, 0, 0);
    }
    let fh = read_u64_le_at(rep, off);
    let open_flags = if rep.len() - off >= 12 { read_u32_le_at(rep, off + 8) } else { 0 };
    let backing_id = if rep.len() - off >= 16 { read_i32_le_at(rep, off + 12) } else { 0 };
    (fh, open_flags, backing_id)
}

pub fn fuse_attr_bounds_ok(buf_len: usize, off: usize) -> (ok: bool)
    ensures
        ok <==> (off <= buf_len && buf_len - off >= FUSE_ATTR_WIRE_LEN),
{
    buf_len >= off && buf_len - off >= FUSE_ATTR_WIRE_LEN
}

pub fn fuse_dirent_step(data: &[u8], pos: usize) -> (res: Option<(u64, u64, usize, u8, usize)>)
    ensures
        res.is_some() ==> ({
            let (_ino, _next_off, namelen, _dtype, next_pos) = res.unwrap();
            pos + FUSE_DIRENT_HDR_LEN <= data@.len()
                && pos + FUSE_DIRENT_HDR_LEN + namelen <= data@.len()
                && next_pos > pos
                && (next_pos % 8usize) == (pos % 8usize)
        }),
{
    if pos > data.len() || data.len() - pos < FUSE_DIRENT_HDR_LEN {
        return None;
    }
    let ino = read_u64_le_at(data, pos);
    let next_off = read_u64_le_at(data, pos + 8);
    let namelen = read_u32_le_at(data, pos + 16) as usize;
    let dtype_raw = read_u32_le_at(data, pos + 20);
    #[verifier::truncate]
    let dtype = dtype_raw as u8;
    let avail = data.len() - pos - FUSE_DIRENT_HDR_LEN;
    if namelen > avail {
        return None;
    }
    let raw = FUSE_DIRENT_HDR_LEN + namelen + 7;
    let padded = raw & !7usize;
    proof {
        let raw64 = raw as u64;
        let pad64 = raw64 & !7u64;
        assert(pad64 >= 24u64 && (pad64 % 8u64) == 0u64) by (bit_vector)
            requires
                namelen <= 0xffff_ffffusize,
                raw64 == add(add(24u64, namelen as u64), 7u64),
                pad64 == (raw64 & !7u64);
        assert(padded == pad64 as usize);
    }
    let next_pos = match pos.checked_add(padded) {
        Some(np) => np,
        None => return None,
    };
    proof {
        assert((next_pos % 8usize) == (pos % 8usize)) by (nonlinear_arith)
            requires
                next_pos == pos + padded,
                (padded % 8usize) == 0usize;
    }
    Some((ino, next_off, namelen, dtype, next_pos))
}

pub fn decode_fuse_attr_ext(b: &[u8], off: usize) -> (res: Result<AttrExt, i32>)
    ensures
        res.is_ok() <==> (off <= b@.len() && b@.len() - off >= FUSE_ATTR_WIRE_LEN),
        res.is_err() ==> res.unwrap_err() == EIO,
{
    if !fuse_attr_bounds_ok(b.len(), off) {
        return Err(EIO);
    }
    let raw_bs = read_u32_le_at(b, off + 80);
    let blksize = if raw_bs < 4096 { 4096 } else { raw_bs };
    Ok(AttrExt {
        attr: Attr {
            ino: read_u64_le_at(b, off),
            mode: read_u32_le_at(b, off + 60),
            nlink: read_u32_le_at(b, off + 64),
            uid: read_u32_le_at(b, off + 68),
            gid: read_u32_le_at(b, off + 72),
            rdev: read_u32_le_at(b, off + 76),
            size: read_u64_le_at(b, off + 8),
            blocks: read_u64_le_at(b, off + 16),
            blksize,
            atime: read_u64_le_at(b, off + 24),
            mtime: read_u64_le_at(b, off + 32),
            ctime: read_u64_le_at(b, off + 40),
        },
        atime_ns: read_u32_le_at(b, off + 48),
        mtime_ns: read_u32_le_at(b, off + 52),
        ctime_ns: read_u32_le_at(b, off + 56),
        btime: 0,
        btime_ns: 0,
    })
}

pub fn encode_setattr_in(se: &SetAttrExt, fh: Option<u64>) -> (body: [u8; 88])
    ensures
        body@.len() == 88,
{
    let mut body = [0u8; 88];
    let mut valid: u32 = 0;
    if let Some(f) = fh {
        valid = valid | (1u32 << 6);
        write_u64_le_at(&mut body, 8, f);
    }
    if let Some(s) = se.base.size {
        valid = valid | (1u32 << 3);
        write_u64_le_at(&mut body, 16, s);
    }
    if let Some(at) = se.base.atime {
        valid = valid | (1u32 << 4);
        write_u64_le_at(&mut body, 32, at);
    }
    if let Some(mt) = se.base.mtime {
        valid = valid | (1u32 << 5);
        write_u64_le_at(&mut body, 40, mt);
    }
    if let Some(ans) = se.atime_ns {
        write_u32_le_at(&mut body, 56, ans);
    }
    if let Some(mns) = se.mtime_ns {
        write_u32_le_at(&mut body, 60, mns);
    }
    if let Some(m) = se.base.mode {
        valid = valid | (1u32 << 0);
        write_u32_le_at(&mut body, 68, m);
    }
    if let Some(u) = se.base.uid {
        valid = valid | (1u32 << 1);
        write_u32_le_at(&mut body, 76, u);
    }
    if let Some(g) = se.base.gid {
        valid = valid | (1u32 << 2);
        write_u32_le_at(&mut body, 80, g);
    }
    write_u32_le_at(&mut body, 0, valid);
    body
}

pub fn encode_flush_in(fh: u64, lock_owner: u64) -> (body: [u8; 24])
    ensures
        spec_read_u64_le(body@, 0) == fh,
        spec_read_u64_le(body@, 16) == lock_owner,
{
    let mut body = [0u8; 24];
    write_u64_le_at(&mut body, 0, fh);
    write_u64_le_at(&mut body, 16, lock_owner);
    body
}

pub fn encode_fsync_in(fh: u64, datasync: bool) -> (body: [u8; 16])
    ensures
        spec_read_u64_le(body@, 0) == fh,
        spec_read_u32_le(body@, 8) == (if datasync { FUSE_FSYNC_FDATASYNC } else { 0u32 }),
{
    let mut body = [0u8; 16];
    write_u64_le_at(&mut body, 0, fh);
    write_u32_le_at(&mut body, 8, if datasync { FUSE_FSYNC_FDATASYNC } else { 0u32 });
    body
}

pub fn encode_fallocate_in(fh: u64, off: u64, len: u64, mode: u32) -> (body: [u8; 32])
    ensures
        spec_read_u64_le(body@, 0) == fh,
        spec_read_u64_le(body@, 8) == off,
        spec_read_u64_le(body@, 16) == len,
        spec_read_u32_le(body@, 24) == mode,
{
    let mut body = [0u8; 32];
    write_u64_le_at(&mut body, 0, fh);
    write_u64_le_at(&mut body, 8, off);
    write_u64_le_at(&mut body, 16, len);
    write_u32_le_at(&mut body, 24, mode);
    body
}

pub fn encode_forget_in(nlookup: u64) -> (body: [u8; 8])
    ensures
        spec_read_u64_le(body@, 0) == nlookup,
{
    let mut body = [0u8; 8];
    write_u64_le_at(&mut body, 0, nlookup);
    body
}

pub fn encode_release_in(fh: u64, flags: u32) -> (body: [u8; 24])
    ensures
        spec_read_u64_le(body@, 0) == fh,
        spec_read_u32_le(body@, 8) == flags,
{
    let mut body = [0u8; 24];
    write_u64_le_at(&mut body, 0, fh);
    write_u32_le_at(&mut body, 8, flags);
    body
}

pub fn encode_getxattr_in(size: u32) -> (body: [u8; 8])
    ensures
        spec_read_u32_le(body@, 0) == size,
{
    let mut body = [0u8; 8];
    write_u32_le_at(&mut body, 0, size);
    body
}

pub fn encode_setxattr_hdr(val_len: u32, flags: u32, ext: bool) -> (res: ([u8; 16], usize))
    ensures
        res.1 == (if ext { 16usize } else { 8usize }),
        spec_read_u32_le(res.0@, 0) == val_len,
        spec_read_u32_le(res.0@, 4) == flags,
{
    let mut body = [0u8; 16];
    write_u32_le_at(&mut body, 0, val_len);
    write_u32_le_at(&mut body, 4, flags);
    (body, if ext { 16usize } else { 8usize })
}

} // verus!
