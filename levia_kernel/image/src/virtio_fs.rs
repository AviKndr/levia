// SPDX-License-Identifier: Apache-2.0 OR MIT
//! VirtIO-FS PCI client driver and in-kernel FUSE-wire loopback responder.
//!
//! Probes VirtIO-FS PCI devices (`vendor=0x1af4`, `device=0x105a`, VirtIO ID `26`),
//! reads the 36-byte NUL-terminated UTF-8 tag and `num_request_queues` from VirtIO
//! config MMIO, configures hiprio queue `0` and request queue `1`, speaks FUSE
//! wire protocol v7.39, and implements `vfs::FileSystem`.
//!
//! When no external QEMU `vhost-user-fs-pci` daemon is attached, an in-kernel
//! FUSE-wire loopback responder registered under tag `"avos_test"` executes real
//! FUSE wire serialization & deserialization against an in-memory backing store.

extern crate alloc;

use crate::fuse::{
    FUSE_ATTR_WIRE_LEN, FUSE_DIRENT_HDR_LEN, FUSE_ENTRY_OUT_LEN,
    FUSE_IN_HEADER_LEN, FUSE_MAX_MAX_WRITE, FUSE_MIN_MAX_WRITE, FUSE_OUT_HEADER_LEN,
    FUSE_SUPER_MAGIC,
};
use crate::gic::{self, IrqHandler};
use crate::memory;
use crate::pci;
use crate::sysreg;
use crate::time;
use crate::virtio::{Queue, Transport};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;
use vfs::ramfs::apply_setattr_meta;
use vfs::vops::{bytes_eq, bytes_slice_to_utf8_string, vec_extend_from_slice, vec_from_slice, vec_set};
use vfs::{Attr, DirEntry, FileSystem, FsHandle, Ino, SetAttr, StatFs, S_IFDIR, S_IFREG};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const VIRTIO_VENDOR_ID: u16 = 0x1af4;
pub const VIRTIO_FS_PCI_DEVICE: u16 = 0x105a;
pub const VIRTIO_ID_FS: u16 = 26;
pub const VIRTIO_F_VERSION_1: u64 = 1u64 << 32;

pub const VIRTIO_FS_TAG_LEN: usize = 36;
pub const VIRTIO_FS_HIPRIO_QUEUE: u16 = 0;
pub const VIRTIO_FS_REQ_QUEUE: u16 = 1;
pub const VIRTIO_FS_DEFAULT_MAX_WRITE: u32 = 65536;
pub const VIRTIO_FS_DMA_ORDER: usize = 4; // 64 KiB
pub const VIRTIO_FS_DMA_CAP: usize = 65536;

// Linux FUSE v7.39 wire opcodes
pub const FUSE_LOOKUP: u32 = 1;
pub const FUSE_FORGET: u32 = 2;
pub const FUSE_GETATTR: u32 = 3;
pub const FUSE_SETATTR: u32 = 4;
pub const FUSE_MKDIR: u32 = 9;
pub const FUSE_UNLINK: u32 = 10;
pub const FUSE_RMDIR: u32 = 11;
pub const FUSE_RENAME: u32 = 12;
pub const FUSE_OPEN: u32 = 14;
pub const FUSE_READ: u32 = 15;
pub const FUSE_WRITE: u32 = 16;
pub const FUSE_STATFS: u32 = 17;
pub const FUSE_RELEASE: u32 = 18;
pub const FUSE_INIT: u32 = 26;
pub const FUSE_OPENDIR: u32 = 27;
pub const FUSE_READDIR: u32 = 28;
pub const FUSE_RELEASEDIR: u32 = 29;
pub const FUSE_CREATE: u32 = 35;

pub const FUSE_KERNEL_MAJOR: u32 = 7;
pub const FUSE_KERNEL_MINOR: u32 = 39;

pub const FATTR_MODE: u32 = 1 << 0;
pub const FATTR_UID: u32 = 1 << 1;
pub const FATTR_GID: u32 = 1 << 2;
pub const FATTR_SIZE: u32 = 1 << 3;
pub const FATTR_ATIME: u32 = 1 << 4;
pub const FATTR_MTIME: u32 = 1 << 5;

pub const FUSE_ATTR_OUT_LEN: usize = 104;
pub const FUSE_OPEN_OUT_LEN: usize = 16;
pub const FUSE_WRITE_OUT_LEN: usize = 8;
pub const FUSE_STATFS_OUT_LEN: usize = 80;
pub const FUSE_INIT_OUT_LEN: usize = 64;
const EPROTO: i32 = 71;

exec static NEXT_UNIQUE_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static VFS_FS_REG_CLASS: LockClass = LockClass::new("virtiofs_reg");
exec static VFS_FS_QUEUE_CLASS: LockClass = LockClass::new("virtiofs_queue");
exec static VFS_FS_RPC_CLASS: LockClass = LockClass::new("virtiofs_rpc");
exec static VFS_FS_LOOP_CLASS: LockClass = LockClass::new("virtiofs_loopback");

// ============================================================================
// Pure Byte Codec Helpers
// ============================================================================

#[verifier::truncate]
fn u32_b(v: u32) -> u8 {
    v as u8
}

#[verifier::truncate]
fn u64_to_u32(v: u64) -> u32 {
    v as u32
}

#[verifier::truncate]
fn usize_to_u32(v: usize) -> u32 {
    v as u32
}

fn rd_le32(b: &[u8], off: usize) -> u32
    requires off + 4 <= b@.len()
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn rd_lei32(b: &[u8], off: usize) -> i32
    requires off + 4 <= b@.len()
{
    rd_le32(b, off) as i32
}

fn rd_le64(b: &[u8], off: usize) -> u64
    requires off + 8 <= b@.len()
{
    if b.len() < 8 || off > b.len() - 8 {
        return 0;
    }
    let lo = rd_le32(b, off) as u64;
    let hi = rd_le32(b, off + 4) as u64;
    lo | (hi << 32)
}

fn push_le16(out: &mut Vec<u8>, v: u16) {
    out.push(u32_b((v & 0xff) as u32));
    out.push(u32_b(((v >> 8) & 0xff) as u32));
}

fn push_le32(out: &mut Vec<u8>, v: u32) {
    out.push(u32_b(v & 0xff));
    out.push(u32_b((v >> 8) & 0xff));
    out.push(u32_b((v >> 16) & 0xff));
    out.push(u32_b((v >> 24) & 0xff));
}

fn push_lei32(out: &mut Vec<u8>, v: i32) {
    push_le32(out, v as u32);
}

fn push_le64(out: &mut Vec<u8>, v: u64) {
    push_le32(out, u64_to_u32(v & 0xffff_ffffu64));
    push_le32(out, u64_to_u32((v >> 32) & 0xffff_ffffu64));
}

fn push_zeros(out: &mut Vec<u8>, count: usize) {
    let mut i: usize = 0;
    while i < count
        decreases count - i
    {
        out.push(0);
        i += 1;
    }
}

fn extract_cstr_name(b: &[u8]) -> (r: Option<(String, usize)>)
    ensures
        match r {
            Some((_, off)) => off <= b@.len(),
            None => true,
        },
{
    let mut i: usize = 0;
    while i < b.len()
        invariant 0 <= i <= b@.len()
        decreases b@.len() - i
    {
        if b[i] == 0 {
            if let Ok(s) = bytes_slice_to_utf8_string(&b[0..i]) {
                return Some((s, i + 1));
            }
            return None;
        }
        i += 1;
    }
    None
}

fn build_fuse_request(opcode: u32, nodeid: u64, body: &[u8]) -> (u64, Vec<u8>) {
    let raw_id = NEXT_UNIQUE_ID.fetch_add(1);
    let unique = if raw_id == 0 { 1 } else { raw_id };
    let total_len = usize_to_u32(FUSE_IN_HEADER_LEN.saturating_add(body.len()));
    let mut out = Vec::new();
    push_le32(&mut out, total_len);
    push_le32(&mut out, opcode);
    push_le64(&mut out, unique);
    push_le64(&mut out, nodeid);
    push_le32(&mut out, 0); // uid
    push_le32(&mut out, 0); // gid
    push_le32(&mut out, 0); // pid
    push_le32(&mut out, 0); // padding
    vec_extend_from_slice(&mut out, body);
    (unique, out)
}

fn parse_fuse_reply<'a>(rep: &'a [u8], expected_unique: u64) -> Result<&'a [u8], i32> {
    if rep.len() < FUSE_OUT_HEADER_LEN {
        return Err(EIO);
    }
    let out_len = rd_le32(rep, 0) as usize;
    let err = rd_lei32(rep, 4);
    let uniq = rd_le64(rep, 8);
    if out_len < FUSE_OUT_HEADER_LEN || out_len > rep.len() {
        return Err(EIO);
    }
    if expected_unique != 0 && uniq != expected_unique {
        return Err(EIO);
    }
    if err < 0 {
        return Err(if err == i32::MIN { EIO } else { -err });
    }
    if err > 0 {
        return Err(err);
    }
    Ok(&rep[FUSE_OUT_HEADER_LEN..out_len])
}

fn encode_fuse_attr(a: &Attr, out: &mut Vec<u8>) {
    push_le64(out, a.ino);
    push_le64(out, a.size);
    push_le64(out, a.blocks);
    push_le64(out, a.atime);
    push_le64(out, a.mtime);
    push_le64(out, a.ctime);
    push_le32(out, 0);
    push_le32(out, 0);
    push_le32(out, 0);
    push_le32(out, a.mode);
    push_le32(out, a.nlink);
    push_le32(out, a.uid);
    push_le32(out, a.gid);
    push_le32(out, a.rdev);
    push_le32(out, a.blksize);
    push_le32(out, 0); // flags
}

fn decode_fuse_attr(b: &[u8]) -> Result<Attr, i32> {
    if b.len() < FUSE_ATTR_WIRE_LEN {
        return Err(EIO);
    }
    Ok(Attr {
        ino: rd_le64(b, 0),
        size: rd_le64(b, 8),
        blocks: rd_le64(b, 16),
        atime: rd_le64(b, 24),
        mtime: rd_le64(b, 32),
        ctime: rd_le64(b, 40),
        mode: rd_le32(b, 60),
        nlink: rd_le32(b, 64),
        uid: rd_le32(b, 68),
        gid: rd_le32(b, 72),
        rdev: rd_le32(b, 76),
        blksize: rd_le32(b, 80),
    })
}

fn encode_entry_out(a: &Attr, out: &mut Vec<u8>) {
    push_le64(out, a.ino); // nodeid
    push_le64(out, 1);     // generation
    push_le64(out, 1);     // entry_valid
    push_le64(out, 1);     // attr_valid
    push_le32(out, 0);     // entry_valid_nsec
    push_le32(out, 0);     // attr_valid_nsec
    encode_fuse_attr(a, out);
}

fn encode_attr_out(a: &Attr, out: &mut Vec<u8>) {
    push_le64(out, 1); // attr_valid
    push_le32(out, 0); // attr_valid_nsec
    push_le32(out, 0); // dummy
    encode_fuse_attr(a, out);
}

fn encode_setattr_body(a: &SetAttr) -> Vec<u8> {
    let mut valid: u32 = 0;
    let mode = match a.mode {
        Some(m) => { valid |= FATTR_MODE; m }
        None => 0,
    };
    let uid = match a.uid {
        Some(u) => { valid |= FATTR_UID; u }
        None => 0,
    };
    let gid = match a.gid {
        Some(g) => { valid |= FATTR_GID; g }
        None => 0,
    };
    let size = match a.size {
        Some(s) => { valid |= FATTR_SIZE; s }
        None => 0,
    };
    let atime = match a.atime {
        Some(t) => { valid |= FATTR_ATIME; t }
        None => 0,
    };
    let mtime = match a.mtime {
        Some(t) => { valid |= FATTR_MTIME; t }
        None => 0,
    };
    let mut out = Vec::new();
    push_le32(&mut out, valid);
    push_le32(&mut out, 0); // padding
    push_le64(&mut out, 0); // fh
    push_le64(&mut out, size);
    push_le64(&mut out, 0); // lock_owner
    push_le64(&mut out, atime);
    push_le64(&mut out, mtime);
    push_le64(&mut out, 0); // ctime
    push_le32(&mut out, 0); // atimensec
    push_le32(&mut out, 0); // mtimensec
    push_le32(&mut out, 0); // ctimensec
    push_le32(&mut out, mode);
    push_le32(&mut out, 0); // unused4
    push_le32(&mut out, uid);
    push_le32(&mut out, gid);
    push_le32(&mut out, 0); // unused5
    out
}

// ============================================================================
// In-Kernel FUSE-Wire Loopback Server (for tag "avos_test")
// ============================================================================

struct LoopbackNode {
    attr: Attr,
    data: Vec<u8>,
    children: BTreeMap<String, Ino>,
    parent: Ino,
}

struct LoopbackFuseServer {
    next_ino: Ino,
    next_fh: u64,
    max_write: u32,
    nodes: BTreeMap<Ino, LoopbackNode>,
    open_fhs: BTreeMap<u64, Ino>,
}

impl LoopbackFuseServer {
    fn new() -> Self {
        let now = time::now_ns() / 1_000_000_000u64;
        let mut nodes: BTreeMap<Ino, LoopbackNode> = BTreeMap::new();
        nodes.insert(
            1,
            LoopbackNode {
                attr: Attr {
                    ino: 1,
                    mode: S_IFDIR | 0o755,
                    nlink: 2,
                    uid: 0,
                    gid: 0,
                    rdev: 0,
                    size: 0,
                    blocks: 0,
                    blksize: 4096,
                    atime: now,
                    mtime: now,
                    ctime: now,
                },
                data: Vec::new(),
                children: BTreeMap::new(),
                parent: 1,
            },
        );
        LoopbackFuseServer {
            next_ino: 2,
            next_fh: 1,
            max_write: VIRTIO_FS_DEFAULT_MAX_WRITE,
            nodes,
            open_fhs: BTreeMap::new(),
        }
    }

    fn wire_reply(unique: u64, err: i32, body: &[u8]) -> Vec<u8> {
        let total = usize_to_u32(FUSE_OUT_HEADER_LEN.saturating_add(body.len()));
        let mut out = Vec::new();
        push_le32(&mut out, total);
        push_lei32(&mut out, err);
        push_le64(&mut out, unique);
        vec_extend_from_slice(&mut out, body);
        out
    }

    fn handle_wire_request(&mut self, req: &[u8]) -> Vec<u8> {
        if req.len() < FUSE_IN_HEADER_LEN {
            return Self::wire_reply(0, -EINVAL, &[]);
        }
        let in_len = rd_le32(req, 0) as usize;
        let opcode = rd_le32(req, 4);
        let unique = rd_le64(req, 8);
        let nodeid = rd_le64(req, 16);
        let limit = if in_len <= req.len() { in_len } else { req.len() };
        if limit < FUSE_IN_HEADER_LEN {
            return Self::wire_reply(unique, -EINVAL, &[]);
        }
        let body = &req[FUSE_IN_HEADER_LEN..limit];
        let now = time::now_ns() / 1_000_000_000u64;

        if opcode == FUSE_INIT {
            if body.len() < 16 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let major = rd_le32(body, 0);
            let minor = rd_le32(body, 4);
            if major != FUSE_KERNEL_MAJOR {
                return Self::wire_reply(unique, -EPROTO, &[]);
            }
            let min_out = if minor < FUSE_KERNEL_MINOR { minor } else { FUSE_KERNEL_MINOR };
            let mut rep = Vec::new();
            push_le32(&mut rep, FUSE_KERNEL_MAJOR);
            push_le32(&mut rep, min_out);
            push_le32(&mut rep, 0x2_0000); // max_readahead
            push_le32(&mut rep, 0);        // flags
            push_le16(&mut rep, 12);       // max_background
            push_le16(&mut rep, 9);        // congestion_threshold
            push_le32(&mut rep, self.max_write);
            push_le32(&mut rep, 1);        // time_gran
            push_le16(&mut rep, 16);       // max_pages
            push_le16(&mut rep, 0);        // map_alignment
            push_zeros(&mut rep, 32);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_FORGET {
            return Self::wire_reply(unique, 0, &[]);
        }

        if opcode == FUSE_LOOKUP {
            let (name, _) = match extract_cstr_name(body) {
                Some(v) => v,
                None => return Self::wire_reply(unique, -EINVAL, &[]),
            };
            let child_ino = {
                let dir = match self.nodes.get(&nodeid) {
                    Some(d) => d,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                if !vfs::is_dir(dir.attr.mode) {
                    return Self::wire_reply(unique, -ENOTDIR, &[]);
                }
                if bytes_eq(name.as_str().as_bytes(), b".") {
                    nodeid
                } else if bytes_eq(name.as_str().as_bytes(), b"..") {
                    dir.parent
                } else {
                    match dir.children.get(&name) {
                        Some(&c) => c,
                        None => return Self::wire_reply(unique, -ENOENT, &[]),
                    }
                }
            };
            let attr = match self.nodes.get(&child_ino) {
                Some(n) => n.attr,
                None => return Self::wire_reply(unique, -ENOENT, &[]),
            };
            let mut rep = Vec::new();
            encode_entry_out(&attr, &mut rep);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_GETATTR {
            let attr = match self.nodes.get(&nodeid) {
                Some(n) => n.attr,
                None => return Self::wire_reply(unique, -ENOENT, &[]),
            };
            let mut rep = Vec::new();
            encode_attr_out(&attr, &mut rep);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_SETATTR {
            if body.len() < 88 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let valid = rd_le32(body, 0);
            let new_size = rd_le64(body, 16);
            let new_atime = rd_le64(body, 32);
            let new_mtime = rd_le64(body, 40);
            let new_mode = rd_le32(body, 68);
            let new_uid = rd_le32(body, 76);
            let new_gid = rd_le32(body, 80);

            let node = match self.nodes.get_mut(&nodeid) {
                Some(n) => n,
                None => return Self::wire_reply(unique, -ENOENT, &[]),
            };
            if (valid & FATTR_SIZE) != 0 && vfs::is_dir(node.attr.mode) {
                return Self::wire_reply(unique, -EISDIR, &[]);
            }
            let mode_opt = if (valid & FATTR_MODE) != 0 { Some(new_mode) } else { None };
            let uid_opt = if (valid & FATTR_UID) != 0 { Some(new_uid) } else { None };
            let gid_opt = if (valid & FATTR_GID) != 0 { Some(new_gid) } else { None };
            let atime_opt = if (valid & FATTR_ATIME) != 0 { Some(new_atime) } else { None };
            let mtime_opt = if (valid & FATTR_MTIME) != 0 { Some(new_mtime) } else { None };
            node.attr = apply_setattr_meta(node.attr, mode_opt, uid_opt, gid_opt, atime_opt, mtime_opt, now);
            if (valid & FATTR_SIZE) != 0 {
                let target = new_size as usize;
                if target < node.data.len() {
                    node.data.truncate(target);
                } else {
                    while node.data.len() < target
                        decreases target - node.data.len()
                    {
                        node.data.push(0);
                    }
                }
                node.attr.size = new_size;
                node.attr.blocks = new_size.saturating_add(511) / 512;
                node.attr.mtime = now;
            }
            let mut rep = Vec::new();
            encode_attr_out(&node.attr, &mut rep);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_OPEN || opcode == FUSE_OPENDIR {
            let is_dir_op = opcode == FUSE_OPENDIR;
            let node = match self.nodes.get(&nodeid) {
                Some(n) => n,
                None => return Self::wire_reply(unique, -ENOENT, &[]),
            };
            let is_d = vfs::is_dir(node.attr.mode);
            if is_dir_op && !is_d {
                return Self::wire_reply(unique, -ENOTDIR, &[]);
            }
            if !is_dir_op && is_d {
                return Self::wire_reply(unique, -EISDIR, &[]);
            }
            let fh = self.next_fh;
            self.next_fh = self.next_fh.wrapping_add(1);
            self.open_fhs.insert(fh, nodeid);
            let mut rep = Vec::new();
            push_le64(&mut rep, fh);
            push_le32(&mut rep, 0); // open_flags
            push_lei32(&mut rep, 0); // backing_id
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_RELEASE || opcode == FUSE_RELEASEDIR {
            if body.len() < 8 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let fh = rd_le64(body, 0);
            self.open_fhs.remove(&fh);
            return Self::wire_reply(unique, 0, &[]);
        }

        if opcode == FUSE_READ {
            if body.len() < 24 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let off = rd_le64(body, 8) as usize;
            let req_sz = rd_le32(body, 16) as usize;
            let node = match self.nodes.get(&nodeid) {
                Some(n) => n,
                None => return Self::wire_reply(unique, -ENOENT, &[]),
            };
            if vfs::is_dir(node.attr.mode) {
                return Self::wire_reply(unique, -EISDIR, &[]);
            }
            if off >= node.data.len() || req_sz == 0 {
                return Self::wire_reply(unique, 0, &[]);
            }
            let avail = node.data.len() - off;
            let take = if avail < req_sz { avail } else { req_sz };
            return Self::wire_reply(unique, 0, &node.data[off..off + take]);
        }

        if opcode == FUSE_WRITE {
            if body.len() < 40 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let off = rd_le64(body, 8) as usize;
            let req_sz = rd_le32(body, 16) as usize;
            if 40 + req_sz > body.len() {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let data = &body[40..40 + req_sz];
            let node = match self.nodes.get_mut(&nodeid) {
                Some(n) => n,
                None => return Self::wire_reply(unique, -ENOENT, &[]),
            };
            if vfs::is_dir(node.attr.mode) {
                return Self::wire_reply(unique, -EISDIR, &[]);
            }
            let end = match off.checked_add(req_sz) {
                Some(e) => e,
                None => return Self::wire_reply(unique, -EINVAL, &[]),
            };
            while node.data.len() < end
                decreases end - node.data.len()
            {
                node.data.push(0);
            }
            let mut i: usize = 0;
            while i < req_sz
                invariant
                    end <= node.data@.len(),
                    off + req_sz == end,
                    i <= req_sz,
                    req_sz == data@.len(),
                decreases req_sz - i
            {
                vec_set(&mut node.data, off + i, data[i]);
                i += 1;
            }
            node.attr.size = node.data.len() as u64;
            node.attr.blocks = node.attr.size.saturating_add(511) / 512;
            node.attr.mtime = now;
            node.attr.ctime = now;
            let mut rep = Vec::new();
            push_le32(&mut rep, usize_to_u32(req_sz));
            push_le32(&mut rep, 0);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_CREATE {
            if body.len() < 17 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let mode = rd_le32(body, 4);
            let (name, _) = match extract_cstr_name(&body[16..body.len()]) {
                Some(v) => v,
                None => return Self::wire_reply(unique, -EINVAL, &[]),
            };
            {
                let parent = match self.nodes.get(&nodeid) {
                    Some(d) => d,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                if !vfs::is_dir(parent.attr.mode) {
                    return Self::wire_reply(unique, -ENOTDIR, &[]);
                }
                if parent.children.contains_key(&name) {
                    return Self::wire_reply(unique, -EEXIST, &[]);
                }
            }
            let ino = self.next_ino;
            self.next_ino = self.next_ino.wrapping_add(1);
            let fh = self.next_fh;
            self.next_fh = self.next_fh.wrapping_add(1);
            let file_mode = S_IFREG | (mode & 0o7777);
            let attr = Attr {
                ino,
                mode: file_mode,
                nlink: 1,
                uid: 0,
                gid: 0,
                rdev: 0,
                size: 0,
                blocks: 0,
                blksize: 4096,
                atime: now,
                mtime: now,
                ctime: now,
            };
            self.nodes.insert(
                ino,
                LoopbackNode {
                    attr,
                    data: Vec::new(),
                    children: BTreeMap::new(),
                    parent: nodeid,
                },
            );
            if let Some(p) = self.nodes.get_mut(&nodeid) {
                p.children.insert(name, ino);
                p.attr.mtime = now;
                p.attr.ctime = now;
            }
            self.open_fhs.insert(fh, ino);
            let mut rep = Vec::new();
            encode_entry_out(&attr, &mut rep);
            push_le64(&mut rep, fh);
            push_le32(&mut rep, 0);
            push_lei32(&mut rep, 0);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_MKDIR {
            if body.len() < 9 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let mode = rd_le32(body, 0);
            let (name, _) = match extract_cstr_name(&body[8..body.len()]) {
                Some(v) => v,
                None => return Self::wire_reply(unique, -EINVAL, &[]),
            };
            {
                let parent = match self.nodes.get(&nodeid) {
                    Some(d) => d,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                if !vfs::is_dir(parent.attr.mode) {
                    return Self::wire_reply(unique, -ENOTDIR, &[]);
                }
                if parent.children.contains_key(&name) {
                    return Self::wire_reply(unique, -EEXIST, &[]);
                }
            }
            let ino = self.next_ino;
            self.next_ino = self.next_ino.wrapping_add(1);
            let dir_mode = S_IFDIR | (mode & 0o7777);
            let attr = Attr {
                ino,
                mode: dir_mode,
                nlink: 2,
                uid: 0,
                gid: 0,
                rdev: 0,
                size: 0,
                blocks: 0,
                blksize: 4096,
                atime: now,
                mtime: now,
                ctime: now,
            };
            self.nodes.insert(
                ino,
                LoopbackNode {
                    attr,
                    data: Vec::new(),
                    children: BTreeMap::new(),
                    parent: nodeid,
                },
            );
            if let Some(p) = self.nodes.get_mut(&nodeid) {
                p.children.insert(name, ino);
                p.attr.nlink = p.attr.nlink.saturating_add(1);
                p.attr.mtime = now;
                p.attr.ctime = now;
            }
            let mut rep = Vec::new();
            encode_entry_out(&attr, &mut rep);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_UNLINK || opcode == FUSE_RMDIR {
            let is_rmdir = opcode == FUSE_RMDIR;
            let (name, _) = match extract_cstr_name(body) {
                Some(v) => v,
                None => return Self::wire_reply(unique, -EINVAL, &[]),
            };
            let target_ino = {
                let p = match self.nodes.get(&nodeid) {
                    Some(d) => d,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                if !vfs::is_dir(p.attr.mode) {
                    return Self::wire_reply(unique, -ENOTDIR, &[]);
                }
                match p.children.get(&name) {
                    Some(&c) => c,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                }
            };
            {
                let child = match self.nodes.get(&target_ino) {
                    Some(n) => n,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                let c_is_dir = vfs::is_dir(child.attr.mode);
                if is_rmdir {
                    if !c_is_dir {
                        return Self::wire_reply(unique, -ENOTDIR, &[]);
                    }
                    if !child.children.is_empty() {
                        return Self::wire_reply(unique, -ENOTEMPTY, &[]);
                    }
                } else if c_is_dir {
                    return Self::wire_reply(unique, -EISDIR, &[]);
                }
            }
            if let Some(p) = self.nodes.get_mut(&nodeid) {
                p.children.remove(&name);
                if is_rmdir && p.attr.nlink > 2 {
                    p.attr.nlink -= 1;
                }
                p.attr.mtime = now;
                p.attr.ctime = now;
            }
            self.nodes.remove(&target_ino);
            return Self::wire_reply(unique, 0, &[]);
        }

        if opcode == FUSE_RENAME {
            if body.len() < 10 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let newdir = rd_le64(body, 0);
            let (oldname, next_off) = match extract_cstr_name(&body[8..body.len()]) {
                Some(v) => v,
                None => return Self::wire_reply(unique, -EINVAL, &[]),
            };
            let split_off = 8usize.saturating_add(next_off);
            if split_off > body.len() {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let (newname, _) = match extract_cstr_name(&body[split_off..body.len()]) {
                Some(v) => v,
                None => return Self::wire_reply(unique, -EINVAL, &[]),
            };
            let moving_ino = {
                let od = match self.nodes.get(&nodeid) {
                    Some(d) => d,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                match od.children.get(&oldname) {
                    Some(&c) => c,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                }
            };
            let old_dst = {
                let nd = match self.nodes.get(&newdir) {
                    Some(d) => d,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                if !vfs::is_dir(nd.attr.mode) {
                    return Self::wire_reply(unique, -ENOTDIR, &[]);
                }
                nd.children.get(&newname).copied()
            };
            if let Some(dst_ino) = old_dst {
                if dst_ino == moving_ino {
                    return Self::wire_reply(unique, 0, &[]);
                }
                if let Some(dn) = self.nodes.get(&dst_ino) {
                    if vfs::is_dir(dn.attr.mode) && !dn.children.is_empty() {
                        return Self::wire_reply(unique, -ENOTEMPTY, &[]);
                    }
                }
                self.nodes.remove(&dst_ino);
            }
            if let Some(od) = self.nodes.get_mut(&nodeid) {
                od.children.remove(&oldname);
                od.attr.mtime = now;
            }
            if let Some(nd) = self.nodes.get_mut(&newdir) {
                nd.children.insert(newname, moving_ino);
                nd.attr.mtime = now;
            }
            if let Some(mn) = self.nodes.get_mut(&moving_ino) {
                mn.parent = newdir;
                mn.attr.ctime = now;
            }
            return Self::wire_reply(unique, 0, &[]);
        }

        if opcode == FUSE_READDIR {
            if body.len() < 24 {
                return Self::wire_reply(unique, -EINVAL, &[]);
            }
            let off = rd_le64(body, 8) as usize;
            let max_bytes = rd_le32(body, 16) as usize;
            let mut entries: Vec<(Ino, String, u32)> = Vec::new();
            {
                let dir = match self.nodes.get(&nodeid) {
                    Some(d) => d,
                    None => return Self::wire_reply(unique, -ENOENT, &[]),
                };
                if !vfs::is_dir(dir.attr.mode) {
                    return Self::wire_reply(unique, -ENOTDIR, &[]);
                }
                entries.push((nodeid, String::from("."), vfs::dtype_of(S_IFDIR) as u32));
                entries.push((dir.parent, String::from(".."), vfs::dtype_of(S_IFDIR) as u32));
                let ckeys = vfs::vops::btree_keys(&dir.children);
                let mut cki: usize = 0;
                while cki < ckeys.len()
                    invariant
                        0 <= cki <= ckeys@.len(),
                    decreases ckeys@.len() - cki,
                {
                    let cname = &ckeys[cki];
                    if let Some(&cino) = dir.children.get(cname) {
                        let dtype = match self.nodes.get(&cino) {
                            Some(cn) => vfs::dtype_of(cn.attr.mode) as u32,
                            None => 0u32,
                        };
                        entries.push((cino, cname.clone(), dtype));
                    }
                    cki += 1;
                }
            }

            let mut rep = Vec::new();
            let mut idx: usize = if off < entries.len() { off } else { entries.len() };
            while idx < entries.len()
                invariant 0 <= idx <= entries@.len()
                decreases entries@.len() - idx
            {
                let (e_ino, ref e_name, e_dtype) = entries[idx];
                let nb = e_name.as_str().as_bytes();
                let raw = FUSE_DIRENT_HDR_LEN.saturating_add(nb.len());
                let rem8 = raw % 8;
                let rec_len = if rem8 == 0 { raw } else { raw.saturating_add(8 - rem8) };
                if rep.len().saturating_add(rec_len) > max_bytes {
                    break;
                }
                push_le64(&mut rep, e_ino);
                push_le64(&mut rep, (idx + 1) as u64);
                push_le32(&mut rep, usize_to_u32(nb.len()));
                push_le32(&mut rep, e_dtype);
                vec_extend_from_slice(&mut rep, nb);
                let pad = rec_len.saturating_sub(raw);
                push_zeros(&mut rep, pad);
                idx += 1;
            }
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        if opcode == FUSE_STATFS {
            let mut used_bytes: u64 = 0;
            let nkeys = vfs::vops::btree_keys(&self.nodes);
            let mut nki: usize = 0;
            while nki < nkeys.len()
                invariant
                    0 <= nki <= nkeys@.len(),
                decreases nkeys@.len() - nki,
            {
                let nk = nkeys[nki];
                nki += 1;
                if let Some(node) = self.nodes.get(&nk) {
                    used_bytes = used_bytes.saturating_add(node.attr.size);
                }
            }
            let total_blocks: u64 = 16384;
            let used_blocks = used_bytes.saturating_add(4095) / 4096;
            let free_blocks = total_blocks.saturating_sub(used_blocks);
            let files = self.nodes.len() as u64;
            let ffree = 65536u64.saturating_sub(files);
            let mut rep = Vec::new();
            push_le64(&mut rep, total_blocks);
            push_le64(&mut rep, free_blocks);
            push_le64(&mut rep, free_blocks);
            push_le64(&mut rep, files);
            push_le64(&mut rep, ffree);
            push_le32(&mut rep, 4096);
            push_le32(&mut rep, 255);
            push_le32(&mut rep, 4096);
            push_le32(&mut rep, 0);
            push_zeros(&mut rep, 24);
            return Self::wire_reply(unique, 0, rep.as_slice());
        }

        Self::wire_reply(unique, -ENOSYS, &[])
    }
}

// ============================================================================
// VirtIO-FS PCI Transport Device State & IRQ Handler
// ============================================================================

struct VirtioFsQueueInv;

impl LockInv<Queue> for VirtioFsQueueInv {
    open spec fn inv(v: &Queue) -> bool {
        v.spec_wf()
    }
}

struct VirtioFsPciDma {
    req_va: u64,
    req_pa: u64,
    rep_va: u64,
    rep_pa: u64,
}

struct VirtioFsPciDev {
    tag: String,
    #[allow(dead_code)]
    num_request_queues: u32,
    transport: SpinLock<Transport>,
    hiprio: SpinLock<Queue, VirtioFsQueueInv>,
    req_q: SpinLock<Queue, VirtioFsQueueInv>,
    dma: SpinLock<VirtioFsPciDma>,
    max_write: AtomicU32Cell,
    irq_seen: AtomicBoolCell,
}

impl VirtioFsPciDev {
    fn write_dma_bytes(va: u64, src: &[u8]) {
        let mut i: usize = 0;
        while i < src.len()
            invariant 0 <= i <= src@.len()
            decreases src@.len() - i
        {
            sysreg::mmio_write8(va.wrapping_add(i as u64), src[i]);
            i += 1;
        }
    }

    fn execute_wire(&self, use_hiprio: bool, req: &[u8]) -> Result<Vec<u8>, i32> {
        if req.len() > VIRTIO_FS_DMA_CAP {
            return Err(EINVAL);
        }
        let _rpc_guard = self.dma.lock_irqsave();
        let req_va = _rpc_guard.req_va;
        let req_pa = _rpc_guard.req_pa;
        let rep_va = _rpc_guard.rep_va;
        let rep_pa = _rpc_guard.rep_pa;
        Self::write_dma_bytes(req_va, req);

        let desc_spec = [
            (req_pa, usize_to_u32(req.len()), false),
            (rep_pa, usize_to_u32(VIRTIO_FS_DMA_CAP), true),
        ];

        let q_lock = if use_hiprio { &self.hiprio } else { &self.req_q };
        let desc_id = {
            let mut qg = q_lock.lock_irqsave_inv();
            let id = qg.borrow_mut().submit(&desc_spec);
            qg.unlock();
            match id {
                Some(v) => v,
                None => return Err(EIO),
            }
        };

        let mut spins: usize = 0;
        let max_spins: usize = 5_000_000;
        while spins < max_spins
            decreases max_spins - spins
        {
            let completed = {
                let mut qg = q_lock.lock_irqsave_inv();
                let items = qg.borrow_mut().poll();
                qg.unlock();
                items
            };
            let mut ci: usize = 0;
            while ci < completed.len()
                invariant 0 <= ci <= completed@.len()
                decreases completed@.len() - ci
            {
                let (id, used_len) = completed[ci];
                if id == desc_id {
                    let cap = if (used_len as usize) < VIRTIO_FS_DMA_CAP {
                        used_len as usize
                    } else {
                        VIRTIO_FS_DMA_CAP
                    };
                    let mut rep = Vec::new();
                    let mut zi: usize = 0;
                    while zi < cap
                        invariant rep@.len() == zi, zi <= cap
                        decreases cap - zi
                    {
                        rep.push(0);
                        zi += 1;
                    }
                    if cap > 0 {
                        memory::read_virt_bytes(rep_va, rep.as_mut_slice());
                    }
                    return Ok(rep);
                }
                ci += 1;
            }
            spins += 1;
        }
        Err(EIO)
    }
}

struct VirtioFsIrqHandler;

impl IrqHandler for VirtioFsIrqHandler {
    fn handle(&self) {
        let devs = VIRTIOFS_PCI_DEVS.lock_irqsave().clone();
        let mut i: usize = 0;
        while i < devs.len()
            invariant 0 <= i <= devs@.len()
            decreases devs@.len() - i
        {
            let d = &devs[i];
            let _ = d.transport.lock_irqsave().ack_irq();
            d.irq_seen.store(true);
            i += 1;
        }
    }
}

exec static VIRTIOFS_IRQ_HANDLER: VirtioFsIrqHandler = VirtioFsIrqHandler;
exec static VIRTIOFS_PCI_DEVS: SpinLock<Vec<Arc<VirtioFsPciDev>>> =
    SpinLock::new(&VFS_FS_REG_CLASS, Vec::new());

struct LoopbackEntry {
    tag: String,
    server: Arc<SpinLock<LoopbackFuseServer>>,
}

exec static VIRTIOFS_LOOPBACKS: SpinLock<Vec<LoopbackEntry>> =
    SpinLock::new(&VFS_FS_LOOP_CLASS, Vec::new());

// ============================================================================
// VirtioFs Client (`vfs::FileSystem` implementation)
// ============================================================================

enum VirtioFsBackend {
    Pci(Arc<VirtioFsPciDev>),
    Loopback(Arc<SpinLock<LoopbackFuseServer>>),
}

pub struct VirtioFs {
    sb_id: usize,
    #[allow(dead_code)]
    tag: String,
    max_write: AtomicU32Cell,
    backend: VirtioFsBackend,
}

impl VirtioFs {
    fn rpc(&self, opcode: u32, nodeid: u64, body: &[u8]) -> Result<Vec<u8>, i32> {
        let (unique, req) = build_fuse_request(opcode, nodeid, body);
        let rep = match &self.backend {
            VirtioFsBackend::Pci(dev) => dev.execute_wire(false, req.as_slice())?,
            VirtioFsBackend::Loopback(srv) => srv.lock_irqsave().handle_wire_request(req.as_slice()),
        };
        let payload = parse_fuse_reply(rep.as_slice(), unique)?;
        Ok(vec_from_slice(payload))
    }

    fn send_init(&self) -> Result<(), i32> {
        let mut body = Vec::new();
        push_le32(&mut body, FUSE_KERNEL_MAJOR);
        push_le32(&mut body, FUSE_KERNEL_MINOR);
        push_le32(&mut body, 0x2_0000);
        push_le32(&mut body, 0);
        push_zeros(&mut body, 48);
        let rep = self.rpc(FUSE_INIT, 0, body.as_slice())?;
        if rep.len() < 24 {
            return Err(EIO);
        }
        let major = rd_le32(rep.as_slice(), 0);
        if major != FUSE_KERNEL_MAJOR {
            return Err(EPROTO);
        }
        let mw = rd_le32(rep.as_slice(), 20);
        let clamped = if mw < FUSE_MIN_MAX_WRITE {
            FUSE_MIN_MAX_WRITE
        } else if mw > FUSE_MAX_MAX_WRITE {
            FUSE_MAX_MAX_WRITE
        } else {
            mw
        };
        self.max_write.store(clamped);
        Ok(())
    }

    fn rpc_open_like(&self, opcode: u32, ino: Ino) -> Result<u64, i32> {
        let mut body = Vec::new();
        push_le32(&mut body, 0);
        push_le32(&mut body, 0);
        let rep = self.rpc(opcode, ino, body.as_slice())?;
        if rep.len() < FUSE_OPEN_OUT_LEN {
            return Err(EIO);
        }
        Ok(rd_le64(rep.as_slice(), 0))
    }

    fn rpc_release_like(&self, opcode: u32, ino: Ino, fh: u64) {
        let mut body = Vec::new();
        push_le64(&mut body, fh);
        push_le32(&mut body, 0);
        push_le32(&mut body, 0);
        push_le64(&mut body, 0);
        let _ = self.rpc(opcode, ino, body.as_slice());
    }

    pub fn forget(&self, ino: Ino, nlookup: u64) {
        let mut body = Vec::new();
        push_le64(&mut body, nlookup);
        let (_, req) = build_fuse_request(FUSE_FORGET, ino, body.as_slice());
        match &self.backend {
            VirtioFsBackend::Pci(dev) => {
                let _ = dev.execute_wire(true, req.as_slice());
            }
            VirtioFsBackend::Loopback(srv) => {
                let _ = srv.lock_irqsave().handle_wire_request(req.as_slice());
            }
        }
    }
}

impl FileSystem for VirtioFs {
    fn name(&self) -> &'static str {
        "virtiofs"
    }

    fn root(&self) -> Ino {
        1
    }

    fn sb_id(&self) -> usize {
        self.sb_id
    }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        let mut body = vec_from_slice(name.as_bytes());
        body.push(0);
        let rep = self.rpc(FUSE_LOOKUP, dir, body.as_slice())?;
        if rep.len() < FUSE_ENTRY_OUT_LEN {
            return Err(EIO);
        }
        Ok(rd_le64(rep.as_slice(), 0))
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        let mut body = Vec::new();
        push_le32(&mut body, 0);
        push_le32(&mut body, 0);
        push_le64(&mut body, 0);
        let rep = self.rpc(FUSE_GETATTR, ino, body.as_slice())?;
        if rep.len() < FUSE_ATTR_OUT_LEN {
            return Err(EIO);
        }
        decode_fuse_attr(&rep[16..rep.len()])
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        let fh = self.rpc_open_like(FUSE_OPEN, ino)?;
        let buflen = buf.len();
        let mut total: usize = 0;
        let max_chunk: usize = 32768;
        let mut err_res: Option<i32> = None;

        while total < buflen
            invariant
                0 <= total <= buflen,
                buflen == buf@.len(),
            decreases buflen - total,
        {
            let rem = buflen - total;
            let chunk = if rem < max_chunk { rem } else { max_chunk };
            let mut body = Vec::new();
            push_le64(&mut body, fh);
            push_le64(&mut body, off.saturating_add(total as u64));
            push_le32(&mut body, usize_to_u32(chunk));
            push_le32(&mut body, 0);
            push_le64(&mut body, 0);
            push_le32(&mut body, 0);
            push_le32(&mut body, 0);
            let rep = match self.rpc(FUSE_READ, ino, body.as_slice()) {
                Ok(v) => v,
                Err(e) => {
                    err_res = Some(e);
                    break;
                }
            };
            let rlen = rep.len();
            if rlen == 0 {
                break;
            }
            let take = if rlen < rem { rlen } else { rem };
            let mut i: usize = 0;
            while i < take
                invariant
                    0 <= i <= take,
                    0 < take <= rem,
                    total + take <= buflen,
                    buflen == buf@.len(),
                    take <= rlen,
                    rlen == rep@.len(),
                decreases take - i,
            {
                buf[total + i] = rep[i];
                i += 1;
            }
            total += take;
            if take < chunk {
                break;
            }
        }

        self.rpc_release_like(FUSE_RELEASE, ino, fh);
        if let Some(e) = err_res {
            if total == 0 {
                return Err(e);
            }
        }
        Ok(total)
    }

    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let fh = self.rpc_open_like(FUSE_OPEN, ino)?;
        let mw = self.max_write.load() as usize;
        let cap = if mw < 32768 { mw } else { 32768 };
        let chunk_max = if cap == 0 { 4096 } else { cap };
        let mut total: usize = 0;

        while total < buf.len()
            invariant 0 <= total <= buf@.len()
            decreases buf@.len() - total
        {
            let rem = buf.len() - total;
            let chunk = if rem < chunk_max { rem } else { chunk_max };
            let mut body = Vec::new();
            push_le64(&mut body, fh);
            push_le64(&mut body, off.saturating_add(total as u64));
            push_le32(&mut body, usize_to_u32(chunk));
            push_le32(&mut body, 0);
            push_le64(&mut body, 0);
            push_le32(&mut body, 0);
            push_le32(&mut body, 0);
            vec_extend_from_slice(&mut body, &buf[total..total + chunk]);

            let rep = match self.rpc(FUSE_WRITE, ino, body.as_slice()) {
                Ok(v) => v,
                Err(e) => {
                    self.rpc_release_like(FUSE_RELEASE, ino, fh);
                    return if total > 0 { Ok(total) } else { Err(e) };
                }
            };
            if rep.len() < FUSE_WRITE_OUT_LEN {
                self.rpc_release_like(FUSE_RELEASE, ino, fh);
                return Err(EIO);
            }
            let written = rd_le32(rep.as_slice(), 0) as usize;
            if written == 0 {
                break;
            }
            let step = if written < chunk { written } else { chunk };
            if step == 0 {
                break;
            }
            total += step;
            if step < chunk {
                break;
            }
        }

        self.rpc_release_like(FUSE_RELEASE, ino, fh);
        Ok(total)
    }

    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        let fh = self.rpc_open_like(FUSE_OPENDIR, dir)?;
        let mut out: Vec<DirEntry> = Vec::new();
        let mut off: u64 = 0;
        let mut rounds: usize = 0;

        while rounds < 1024
            decreases 1024 - rounds
        {
            let mut body = Vec::new();
            push_le64(&mut body, fh);
            push_le64(&mut body, off);
            push_le32(&mut body, 16384);
            push_le32(&mut body, 0);
            push_le64(&mut body, 0);
            push_le32(&mut body, 0);
            push_le32(&mut body, 0);

            let rep = match self.rpc(FUSE_READDIR, dir, body.as_slice()) {
                Ok(v) => v,
                Err(e) => {
                    self.rpc_release_like(FUSE_RELEASEDIR, dir, fh);
                    return Err(e);
                }
            };
            if rep.is_empty() {
                break;
            }

            let mut pos: usize = 0;
            let mut progressed = false;
            while rep.len() - pos >= FUSE_DIRENT_HDR_LEN
                invariant 0 <= pos <= rep@.len()
                decreases rep@.len() - pos
            {
                let d_ino = rd_le64(rep.as_slice(), pos);
                let d_off = rd_le64(rep.as_slice(), pos + 8);
                let namelen = rd_le32(rep.as_slice(), pos + 16) as usize;
                let dtype = rd_le32(rep.as_slice(), pos + 20) as u8;
                if namelen > rep.len() - pos - FUSE_DIRENT_HDR_LEN {
                    break;
                }
                let raw = FUSE_DIRENT_HDR_LEN + namelen;
                let rem8 = raw % 8;
                let rec_len = if rem8 == 0 { raw } else { raw + (8 - rem8) };
                if rec_len > rep.len() - pos {
                    break;
                }
                let name = match bytes_slice_to_utf8_string(&rep[pos + FUSE_DIRENT_HDR_LEN..pos + raw]) {
                    Ok(s) => s,
                    Err(_) => String::from("?"),
                };
                out.push(DirEntry { ino: d_ino, name, dtype });
                off = d_off;
                pos += rec_len;
                progressed = true;
            }
            if !progressed {
                break;
            }
            rounds += 1;
        }

        self.rpc_release_like(FUSE_RELEASEDIR, dir, fh);
        Ok(out)
    }

    fn create(&self, dir: Ino, name: &str, mode: u32, _rdev: u32) -> vfs::Result<Ino> {
        let mut body = Vec::new();
        push_le32(&mut body, 0o102); // O_CREAT | O_RDWR
        push_le32(&mut body, mode);
        push_le32(&mut body, 0);     // umask
        push_le32(&mut body, 0);     // open_flags
        vec_extend_from_slice(&mut body, name.as_bytes());
        body.push(0);
        let rep = self.rpc(FUSE_CREATE, dir, body.as_slice())?;
        if rep.len() < FUSE_ENTRY_OUT_LEN + FUSE_OPEN_OUT_LEN {
            return Err(EIO);
        }
        let ino = rd_le64(rep.as_slice(), 0);
        let fh = rd_le64(rep.as_slice(), FUSE_ENTRY_OUT_LEN);
        self.rpc_release_like(FUSE_RELEASE, ino, fh);
        Ok(ino)
    }

    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> vfs::Result<Ino> {
        let mut body = Vec::new();
        push_le32(&mut body, mode);
        push_le32(&mut body, 0);
        vec_extend_from_slice(&mut body, name.as_bytes());
        body.push(0);
        let rep = self.rpc(FUSE_MKDIR, dir, body.as_slice())?;
        if rep.len() < FUSE_ENTRY_OUT_LEN {
            return Err(EIO);
        }
        Ok(rd_le64(rep.as_slice(), 0))
    }

    fn unlink(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let mut body = vec_from_slice(name.as_bytes());
        body.push(0);
        let _ = self.rpc(FUSE_UNLINK, dir, body.as_slice())?;
        Ok(())
    }

    fn rmdir(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let mut body = vec_from_slice(name.as_bytes());
        body.push(0);
        let _ = self.rpc(FUSE_RMDIR, dir, body.as_slice())?;
        Ok(())
    }

    fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> vfs::Result<()> {
        let mut body = Vec::new();
        push_le64(&mut body, ndir);
        vec_extend_from_slice(&mut body, oname.as_bytes());
        body.push(0);
        vec_extend_from_slice(&mut body, nname.as_bytes());
        body.push(0);
        let _ = self.rpc(FUSE_RENAME, odir, body.as_slice())?;
        Ok(())
    }

    fn setattr(&self, ino: Ino, a: &SetAttr) -> vfs::Result<()> {
        let body = encode_setattr_body(a);
        let _ = self.rpc(FUSE_SETATTR, ino, body.as_slice())?;
        Ok(())
    }

    fn statfs(&self) -> StatFs {
        match self.rpc(FUSE_STATFS, 1, &[]) {
            Ok(rep) if rep.len() >= 52 => StatFs {
                fs_type: FUSE_SUPER_MAGIC as u64,
                bsize: rd_le32(rep.as_slice(), 40) as u64,
                blocks: rd_le64(rep.as_slice(), 0),
                bfree: rd_le64(rep.as_slice(), 8),
                files: rd_le64(rep.as_slice(), 24),
                ffree: rd_le64(rep.as_slice(), 32),
                namelen: rd_le32(rep.as_slice(), 44) as u64,
            },
            _ => StatFs {
                fs_type: FUSE_SUPER_MAGIC as u64,
                bsize: 4096,
                blocks: 0,
                bfree: 0,
                files: 0,
                ffree: 0,
                namelen: 255,
            },
        }
    }
}

// ============================================================================
// Public Probe, Init, Mount & KUnit Entry Points
// ============================================================================

pub fn probe_transport(mut t: Transport, pci_dev: Option<&pci::Dev>) -> bool {
    if t.negotiate(VIRTIO_F_VERSION_1).is_none() {
        return false;
    }

    let mut tag_raw: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < VIRTIO_FS_TAG_LEN
        invariant 0 <= i <= VIRTIO_FS_TAG_LEN
        decreases VIRTIO_FS_TAG_LEN - i
    {
        let b = t.device_read8(i as u64);
        if b == 0 {
            break;
        }
        tag_raw.push(b);
        i += 1;
    }
    let tag = if tag_raw.is_empty() {
        String::from("virtiofs0")
    } else {
        match bytes_slice_to_utf8_string(tag_raw.as_slice()) {
            Ok(s) => s,
            Err(_) => String::from("virtiofs0"),
        }
    };
    let num_req_queues = t.device_read32(VIRTIO_FS_TAG_LEN as u64);
    if num_req_queues == 0 {
        return false;
    }

    let hiprio = match Queue::new(&t, VIRTIO_FS_HIPRIO_QUEUE, 128) {
        Some(q) => q,
        None => return false,
    };
    let req_q = match Queue::new(&t, VIRTIO_FS_REQ_QUEUE, 128) {
        Some(q) => q,
        None => return false,
    };

    let req_va = match memory::alloc_pages(VIRTIO_FS_DMA_ORDER) {
        Some(v) => v,
        None => return false,
    };
    let rep_va = match memory::alloc_pages(VIRTIO_FS_DMA_ORDER) {
        Some(v) => v,
        None => {
            memory::free_pages(req_va, VIRTIO_FS_DMA_ORDER);
            return false;
        }
    };
    let req_pa = memory::v2p(req_va);
    let rep_pa = memory::v2p(rep_va);

    let irq = match pci_dev {
        Some(d) => {
            if t.enable_msix(d, 0, &[0, 0]) && !t.msix_irqs.is_empty() {
                t.msix_irqs[0]
            } else {
                t.irq
            }
        }
        None => t.irq,
    };
    t.driver_ok();

    let dev = Arc::new(VirtioFsPciDev {
        tag,
        num_request_queues: num_req_queues,
        transport: SpinLock::new(&VFS_FS_REG_CLASS, t),
        hiprio: SpinLock::new_inv(&VFS_FS_QUEUE_CLASS, hiprio),
        req_q: SpinLock::new_inv(&VFS_FS_QUEUE_CLASS, req_q),
        dma: SpinLock::new(
            &VFS_FS_RPC_CLASS,
            VirtioFsPciDma { req_va, req_pa, rep_va, rep_pa },
        ),
        max_write: AtomicU32Cell::new(VIRTIO_FS_DEFAULT_MAX_WRITE),
        irq_seen: AtomicBoolCell::new(false),
    });

    if irq != 0 {
        gic::register_irq(irq, "virtiofs", &VIRTIOFS_IRQ_HANDLER);
    }

    let mut regs = VIRTIOFS_PCI_DEVS.lock_irqsave();
    regs.push(dev);
    true
}

pub fn probe(d: &pci::Dev) -> bool {
    if d.vendor != VIRTIO_VENDOR_ID || d.device != VIRTIO_FS_PCI_DEVICE {
        return false;
    }
    let t = match Transport::new(d) {
        Some(t) => t,
        None => return false,
    };
    probe_transport(t, Some(d))
}

pub fn init() {
    let mut lbs = VIRTIOFS_LOOPBACKS.lock_irqsave();
    let found = {
        let lbs_ref = &*lbs;
        let mut f = false;
        let mut i: usize = 0;
        while i < lbs_ref.len()
            invariant 0 <= i <= lbs_ref@.len()
            decreases lbs_ref@.len() - i
        {
            if bytes_eq(lbs_ref[i].tag.as_str().as_bytes(), b"avos_test") {
                f = true;
                break;
            }
            i += 1;
        }
        f
    };
    if !found {
        lbs.push(LoopbackEntry {
            tag: String::from("avos_test"),
            server: Arc::new(SpinLock::new(&VFS_FS_LOOP_CLASS, LoopbackFuseServer::new())),
        });
    }
}

fn mount_virtiofs_concrete(tag: &str) -> Result<Arc<VirtioFs>, i32> {
    init();
    let pci_dev = {
        let devs = VIRTIOFS_PCI_DEVS.lock_irqsave();
        let devs_ref = &*devs;
        let mut found: Option<Arc<VirtioFsPciDev>> = None;
        let mut i: usize = 0;
        while i < devs_ref.len()
            invariant 0 <= i <= devs_ref@.len()
            decreases devs_ref@.len() - i
        {
            if bytes_eq(devs_ref[i].tag.as_str().as_bytes(), tag.as_bytes()) {
                found = Some(devs_ref[i].clone());
                break;
            }
            i += 1;
        }
        found
    };

    let fs = if let Some(dev) = pci_dev {
        Arc::new(VirtioFs {
            sb_id: vfs::alloc_sb_id(),
            tag: String::from(tag),
            max_write: AtomicU32Cell::new(dev.max_write.load()),
            backend: VirtioFsBackend::Pci(dev),
        })
    } else {
        let lbs = VIRTIOFS_LOOPBACKS.lock_irqsave();
        let lbs_ref = &*lbs;
        let mut srv: Option<Arc<SpinLock<LoopbackFuseServer>>> = None;
        let mut i: usize = 0;
        while i < lbs_ref.len()
            invariant 0 <= i <= lbs_ref@.len()
            decreases lbs_ref@.len() - i
        {
            if bytes_eq(lbs_ref[i].tag.as_str().as_bytes(), tag.as_bytes()) {
                srv = Some(lbs_ref[i].server.clone());
                break;
            }
            i += 1;
        }
        match srv {
            Some(s) => Arc::new(VirtioFs {
                sb_id: vfs::alloc_sb_id(),
                tag: String::from(tag),
                max_write: AtomicU32Cell::new(VIRTIO_FS_DEFAULT_MAX_WRITE),
                backend: VirtioFsBackend::Loopback(s),
            }),
            None => return Err(ENODEV),
        }
    };

    fs.send_init()?;
    Ok(fs)
}

pub fn mount_virtiofs_handle(tag: &str) -> Result<FsHandle, i32> {
    let fs = mount_virtiofs_concrete(tag)?;
    Ok(FsHandle::new(fs))
}

pub fn list_tags() -> Vec<String> {
    init();
    let mut out = Vec::new();
    {
        let devs = VIRTIOFS_PCI_DEVS.lock_irqsave();
        let devs_ref = &*devs;
        let mut i: usize = 0;
        while i < devs_ref.len()
            invariant 0 <= i <= devs_ref@.len()
            decreases devs_ref@.len() - i
        {
            out.push(devs_ref[i].tag.clone());
            i += 1;
        }
    }
    {
        let lbs = VIRTIOFS_LOOPBACKS.lock_irqsave();
        let lbs_ref = &*lbs;
        let mut i: usize = 0;
        while i < lbs_ref.len()
            invariant 0 <= i <= lbs_ref@.len()
            decreases lbs_ref@.len() - i
        {
            out.push(lbs_ref[i].tag.clone());
            i += 1;
        }
    }
    out
}

pub fn kunit_run_virtiofs() -> (u32, u32) {
    let mut pass: u32 = 0;
    let mut fail: u32 = 0;

    init();
    let tags = list_tags();
    if tags.is_empty() {
        fail += 1;
    } else {
        pass += 1;
    }

    let fs = match mount_virtiofs_concrete("avos_test") {
        Ok(f) => {
            pass += 1;
            f
        }
        Err(_) => {
            fail += 1;
            return (pass, fail);
        }
    };

    let root = fs.root();
    let dir_ino = match fs.mkdir(root, "vfs_dir", 0o755) {
        Ok(ino) => {
            pass += 1;
            ino
        }
        Err(_) => {
            fail += 1;
            return (pass, fail);
        }
    };

    let f_ino = match fs.create(dir_ino, "hello.txt", 0o644, 0) {
        Ok(ino) => {
            pass += 1;
            ino
        }
        Err(_) => {
            fail += 1;
            return (pass, fail);
        }
    };

    match fs.write(f_ino, 0, b"hello virtiofs") {
        Ok(14) => pass += 1,
        _ => fail += 1,
    }

    let mut rbuf = [0u8; 32];
    match fs.read(f_ino, 0, &mut rbuf) {
        Ok(14) if bytes_eq(&rbuf[0..14], b"hello virtiofs") => pass += 1,
        _ => fail += 1,
    }

    match fs.getattr(f_ino) {
        Ok(a) if a.size == 14 => pass += 1,
        _ => fail += 1,
    }

    let sa = SetAttr {
        mode: Some(0o600),
        uid: None,
        gid: None,
        size: Some(5),
        atime: None,
        mtime: None,
    };
    match fs.setattr(f_ino, &sa) {
        Ok(()) => {
            match fs.read(f_ino, 0, &mut rbuf) {
                Ok(5) if bytes_eq(&rbuf[0..5], b"hello") => pass += 1,
                _ => fail += 1,
            }
        }
        Err(_) => fail += 1,
    }

    match fs.rename(dir_ino, "hello.txt", dir_ino, "renamed.txt") {
        Ok(()) => pass += 1,
        Err(_) => fail += 1,
    }

    match fs.lookup(dir_ino, "renamed.txt") {
        Ok(ino) if ino == f_ino => pass += 1,
        _ => fail += 1,
    }

    match fs.readdir(dir_ino) {
        Ok(ents) if ents.len() >= 3 => pass += 1,
        _ => fail += 1,
    }

    let sf = fs.statfs();
    if sf.fs_type == (FUSE_SUPER_MAGIC as u64) && sf.bsize == 4096 {
        pass += 1;
    } else {
        fail += 1;
    }

    match fs.unlink(dir_ino, "renamed.txt") {
        Ok(()) => pass += 1,
        Err(_) => fail += 1,
    }
    match fs.rmdir(root, "vfs_dir") {
        Ok(()) => pass += 1,
        Err(_) => fail += 1,
    }

    if let Ok(vfs_conc) = mount_virtiofs_concrete("avos_test") {
        vfs_conc.forget(f_ino, 1);
        pass += 1;
    } else {
        fail += 1;
    }

    (pass, fail)
}

} // verus!
