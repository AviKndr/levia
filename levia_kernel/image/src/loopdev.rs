// SPDX-License-Identifier: Apache-2.0
//! Loop block device driver (`drivers/block/loop.c`):
//! `/dev/loop-control` (misc 10:237) and `/dev/loop0..N` (blk 7:N).
extern crate alloc;
use crate::process::{File, Kind};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::AtomicU32Cell;
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::{mkdev, CharDevice, CharDeviceNode, Vfs, S_IFBLK};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const LO_FLAGS_READ_ONLY: u32 = 1;
pub const LO_FLAGS_AUTOCLEAR: u32 = 4;
pub const LO_FLAGS_PARTSCAN: u32 = 8;
pub const LO_FLAGS_DIRECT_IO: u32 = 16;

pub const LOOP_MIN_BSZ: u32 = 512;
pub const LOOP_MAX_BSZ: u32 = 4096;
pub const LOOP_SECTOR_SZ: u64 = 512;
pub const LOOP_MAX_CTL_ADD: u32 = 1024;
pub const LOOP_AUTO_LIMIT: u32 = 256;

#[repr(C)]
#[derive(Clone, Copy)]
struct LoopInfo {
    lo_number: i32,
    lo_device: u32,
    lo_inode: u64,
    lo_rdevice: u32,
    lo_offset: i32,
    lo_encrypt_type: i32,
    lo_encrypt_key_size: i32,
    lo_flags: i32,
    lo_name: [u8; 64],
    lo_encrypt_key: [u8; 32],
    lo_init: [u64; 2],
    reserved: [u8; 4],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct LoopInfo64 {
    lo_device: u64,
    lo_inode: u64,
    lo_rdevice: u64,
    lo_offset: u64,
    lo_sizelimit: u64,
    lo_number: u32,
    lo_encrypt_type: u32,
    lo_encrypt_key_size: u32,
    lo_flags: u32,
    lo_file_name: [u8; 64],
    lo_crypt_name: [u8; 64],
    lo_encrypt_key: [u8; 32],
    lo_init: [u64; 2],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct LoopConfig {
    fd: u32,
    block_size: u32,
    info: LoopInfo64,
    __reserved: [u64; 8],
}

impl LoopInfo64 {
    pub const fn zeroed() -> Self {
        LoopInfo64 {
            lo_device: 0,
            lo_inode: 0,
            lo_rdevice: 0,
            lo_offset: 0,
            lo_sizelimit: 0,
            lo_number: 0,
            lo_encrypt_type: 0,
            lo_encrypt_key_size: 0,
            lo_flags: 0,
            lo_file_name: [0; 64],
            lo_crypt_name: [0; 64],
            lo_encrypt_key: [0; 32],
            lo_init: [0; 2],
        }
    }
}

pub open spec fn spec_valid_block_size(bs: u32) -> bool {
    bs == 512u32 || bs == 1024u32 || bs == 2048u32 || bs == 4096u32
}

fn loop_info64_from_bytes(b: &[u8], off: usize) -> (info: LoopInfo64)
    requires
        off + 232usize <= b@.len(),
{
    let _ = b.len();
    let mut lo_file_name = [0u8; 64];
    let mut lo_crypt_name = [0u8; 64];
    let mut lo_encrypt_key = [0u8; 32];
    crate::uaccess::ub_get_bytes(b, off + 56, &mut lo_file_name);
    crate::uaccess::ub_get_bytes(b, off + 120, &mut lo_crypt_name);
    crate::uaccess::ub_get_bytes(b, off + 184, &mut lo_encrypt_key);
    LoopInfo64 {
        lo_device: crate::uaccess::ub_get_u64(b, off),
        lo_inode: crate::uaccess::ub_get_u64(b, off + 8),
        lo_rdevice: crate::uaccess::ub_get_u64(b, off + 16),
        lo_offset: crate::uaccess::ub_get_u64(b, off + 24),
        lo_sizelimit: crate::uaccess::ub_get_u64(b, off + 32),
        lo_number: crate::uaccess::ub_get_u32(b, off + 40),
        lo_encrypt_type: crate::uaccess::ub_get_u32(b, off + 44),
        lo_encrypt_key_size: crate::uaccess::ub_get_u32(b, off + 48),
        lo_flags: crate::uaccess::ub_get_u32(b, off + 52),
        lo_file_name,
        lo_crypt_name,
        lo_encrypt_key,
        lo_init: [
            crate::uaccess::ub_get_u64(b, off + 216),
            crate::uaccess::ub_get_u64(b, off + 224),
        ],
    }
}

fn loop_info64_to_bytes(info: &LoopInfo64, b: &mut [u8], off: usize)
    requires
        off + 232usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let _ = b.len();
    crate::uaccess::ub_put_u64(b, off, info.lo_device);
    crate::uaccess::ub_put_u64(b, off + 8, info.lo_inode);
    crate::uaccess::ub_put_u64(b, off + 16, info.lo_rdevice);
    crate::uaccess::ub_put_u64(b, off + 24, info.lo_offset);
    crate::uaccess::ub_put_u64(b, off + 32, info.lo_sizelimit);
    crate::uaccess::ub_put_u32(b, off + 40, info.lo_number);
    crate::uaccess::ub_put_u32(b, off + 44, info.lo_encrypt_type);
    crate::uaccess::ub_put_u32(b, off + 48, info.lo_encrypt_key_size);
    crate::uaccess::ub_put_u32(b, off + 52, info.lo_flags);
    crate::uaccess::ub_put_bytes(b, off + 56, &info.lo_file_name);
    crate::uaccess::ub_put_bytes(b, off + 120, &info.lo_crypt_name);
    crate::uaccess::ub_put_bytes(b, off + 184, &info.lo_encrypt_key);
    crate::uaccess::ub_put_u64(b, off + 216, info.lo_init[0]);
    crate::uaccess::ub_put_u64(b, off + 224, info.lo_init[1]);
}

impl crate::uaccess::UserBytes for LoopInfo {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 160];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        let mut lo_name = [0u8; 64];
        let mut lo_encrypt_key = [0u8; 32];
        let mut reserved = [0u8; 4];
        crate::uaccess::ub_get_bytes(&b, 36, &mut lo_name);
        crate::uaccess::ub_get_bytes(&b, 100, &mut lo_encrypt_key);
        crate::uaccess::ub_get_bytes(&b, 152, &mut reserved);
        Ok(LoopInfo {
            lo_number: crate::uaccess::ub_get_i32(&b, 0),
            lo_device: crate::uaccess::ub_get_u32(&b, 4),
            lo_inode: crate::uaccess::ub_get_u64(&b, 8),
            lo_rdevice: crate::uaccess::ub_get_u32(&b, 16),
            lo_offset: crate::uaccess::ub_get_i32(&b, 20),
            lo_encrypt_type: crate::uaccess::ub_get_i32(&b, 24),
            lo_encrypt_key_size: crate::uaccess::ub_get_i32(&b, 28),
            lo_flags: crate::uaccess::ub_get_i32(&b, 32),
            lo_name,
            lo_encrypt_key,
            lo_init: [crate::uaccess::ub_get_u64(&b, 136), crate::uaccess::ub_get_u64(&b, 144)],
            reserved,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 160];
        crate::uaccess::ub_put_i32(&mut b, 0, self.lo_number);
        crate::uaccess::ub_put_u32(&mut b, 4, self.lo_device);
        crate::uaccess::ub_put_u64(&mut b, 8, self.lo_inode);
        crate::uaccess::ub_put_u32(&mut b, 16, self.lo_rdevice);
        crate::uaccess::ub_put_i32(&mut b, 20, self.lo_offset);
        crate::uaccess::ub_put_i32(&mut b, 24, self.lo_encrypt_type);
        crate::uaccess::ub_put_i32(&mut b, 28, self.lo_encrypt_key_size);
        crate::uaccess::ub_put_i32(&mut b, 32, self.lo_flags);
        crate::uaccess::ub_put_bytes(&mut b, 36, &self.lo_name);
        crate::uaccess::ub_put_bytes(&mut b, 100, &self.lo_encrypt_key);
        crate::uaccess::ub_put_u64(&mut b, 136, self.lo_init[0]);
        crate::uaccess::ub_put_u64(&mut b, 144, self.lo_init[1]);
        crate::uaccess::ub_put_bytes(&mut b, 152, &self.reserved);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

impl crate::uaccess::UserBytes for LoopInfo64 {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 232];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(loop_info64_from_bytes(&b, 0))
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 232];
        loop_info64_to_bytes(self, &mut b, 0);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

impl crate::uaccess::UserBytes for LoopConfig {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 304];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        let info = loop_info64_from_bytes(&b, 8);
        let mut resv = [0u64; 8];
        let mut i: usize = 0;
        while i < 8
            invariant
                0 <= i <= 8usize,
                b@.len() == 304,
            decreases 8usize - i,
        {
            resv[i] = crate::uaccess::ub_get_u64(&b, 240 + i * 8);
            i += 1;
        }
        Ok(LoopConfig {
            fd: crate::uaccess::ub_get_u32(&b, 0),
            block_size: crate::uaccess::ub_get_u32(&b, 4),
            info,
            __reserved: resv,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 304];
        crate::uaccess::ub_put_u32(&mut b, 0, self.fd);
        crate::uaccess::ub_put_u32(&mut b, 4, self.block_size);
        loop_info64_to_bytes(&self.info, &mut b, 8);
        let mut i: usize = 0;
        while i < 8
            invariant
                0 <= i <= 8usize,
                b@.len() == 304,
            decreases 8usize - i,
        {
            crate::uaccess::ub_put_u64(&mut b, 240 + i * 8, self.__reserved[i]);
            i += 1;
        }
        crate::uaccess::copy_to_user(addr, &b)
    }
}

pub open spec fn spec_effective_size(backing_sz: u64, offset: u64, sizelimit: u64) -> u64 {
    let avail: u64 = if backing_sz > offset { (backing_sz - offset) as u64 } else { 0u64 };
    if sizelimit > 0u64 && sizelimit < avail { sizelimit } else { avail }
}

pub const fn is_valid_block_size(bs: u32) -> (ok: bool)
    ensures
        ok == spec_valid_block_size(bs),
{
    let ok = bs >= LOOP_MIN_BSZ && bs <= LOOP_MAX_BSZ && (bs & (bs - 1u32)) == 0u32;
    proof {
        assert(
            (bs >= 512u32 && bs <= 4096u32 && (bs & sub(bs, 1u32)) == 0u32)
                <==> (bs == 512u32 || bs == 1024u32 || bs == 2048u32 || bs == 4096u32)
        ) by (bit_vector);
    }
    ok
}

pub const fn effective_size_bytes(backing_sz: u64, offset: u64, sizelimit: u64) -> (eff: u64)
    ensures
        eff == spec_effective_size(backing_sz, offset, sizelimit),
        offset >= backing_sz ==> eff == 0u64,
        offset < backing_sz ==> (
            eff <= backing_sz - offset
            && (offset as int) + (eff as int) <= (backing_sz as int)
            && (sizelimit > 0u64 ==> eff <= sizelimit)
        ),
{
    let avail = if backing_sz > offset { backing_sz - offset } else { 0u64 };
    if sizelimit > 0u64 && sizelimit < avail {
        sizelimit
    } else {
        avail
    }
}

pub const fn is_dio_aligned(offset: u64, block_size: u32) -> (ok: bool)
    requires
        spec_valid_block_size(block_size),
    ensures
        ok <==> (offset % (block_size as u64)) == 0u64,
{
    (offset % (block_size as u64)) == 0u64
}

pub fn loop_io_plan(
    backing_sz: u64,
    offset: u64,
    sizelimit: u64,
    off: u64,
    buf_len: usize,
) -> (res: Option<(u64, usize)>)
    ensures
        res.is_none() <==> (off >= spec_effective_size(backing_sz, offset, sizelimit) || buf_len == 0usize),
        res.is_some() ==> ({
            let (boff, want) = res.unwrap();
            let eff = spec_effective_size(backing_sz, offset, sizelimit);
            want > 0usize
                && want <= buf_len
                && (boff as int) == (offset as int) + (off as int)
                && (boff as int) + (want as int) <= (offset as int) + (eff as int)
                && (boff as int) + (want as int) <= (backing_sz as int)
        }),
{
    let eff = effective_size_bytes(backing_sz, offset, sizelimit);
    if off >= eff || buf_len == 0 {
        return None;
    }
    let avail = (eff - off) as usize;
    let want = if buf_len < avail { buf_len } else { avail };
    let boff = offset + off;
    Some((boff, want))
}

#[allow(unused_variables)]
pub const fn loop_io_step_off(boff: u64, want: usize, done: usize) -> (pos: u64)
    requires
        (boff as int) + (want as int) <= (u64::MAX as int),
        done < want,
    ensures
        (pos as int) == (boff as int) + (done as int),
        (pos as int) < (boff as int) + (want as int),
{
    boff + (done as u64)
}

pub const fn loop_geometry_cyls(eff_bytes: u64) -> (cyls: u16)
    ensures
        (cyls as u64) <= eff_bytes / LOOP_SECTOR_SZ / 64u64,
{
    let sects = eff_bytes / LOOP_SECTOR_SZ;
    let c = sects / 64u64;
    if c > u16::MAX as u64 {
        u16::MAX
    } else {
        c as u16
    }
}

pub const fn can_fit_lo_offset_i32(offset: u64) -> (ok: bool)
    ensures
        ok <==> offset <= (i32::MAX as u64),
{
    offset <= i32::MAX as u64
}

pub const fn valid_loop_add_idx(idx: u32) -> (ok: bool)
    ensures
        ok <==> idx < LOOP_MAX_CTL_ADD,
{
    idx < LOOP_MAX_CTL_ADD
}

pub fn cstr_len_64(b: &[u8; 64]) -> (n: usize)
    ensures
        n <= 64usize,
{
    let mut i: usize = 0;
    while i < 64
        invariant
            0 <= i <= 64usize,
        decreases 64usize - i,
    {
        if b[i] == 0 {
            return i;
        }
        i += 1;
    }
    64
}

pub fn fill_name_64_bytes(dst: &mut [u8; 64], src: &[u8])
    ensures
        final(dst)[63] == 0u8,
{
    let mut i: usize = 0;
    while i < 64
        invariant
            0 <= i <= 64usize,
            forall|k: int| 0 <= k < i ==> #[trigger] dst[k] == 0u8,
        decreases 64usize - i,
    {
        dst[i] = 0;
        i += 1;
    }
    let n = if src.len() < 63 { src.len() } else { 63 };
    let mut j: usize = 0;
    while j < n
        invariant
            0 <= j <= n <= 63usize,
            n <= src@.len(),
            dst[63] == 0u8,
        decreases n - j,
    {
        dst[j] = src[j];
        j += 1;
    }
}

pub const fn filter_bind_flags(writable: bool, req_flags: u32) -> (flags: u32)
    ensures
        !writable ==> (flags & LO_FLAGS_READ_ONLY) != 0u32,
{
    let ro_bit = if !writable { LO_FLAGS_READ_ONLY } else { 0u32 };
    let allowed = LO_FLAGS_READ_ONLY | LO_FLAGS_AUTOCLEAR | LO_FLAGS_PARTSCAN | LO_FLAGS_DIRECT_IO;
    let out = ro_bit | (req_flags & allowed);
    proof {
        assert(!writable ==> (out & 1u32) != 0u32) by (bit_vector)
            requires
                !writable ==> ro_bit == 1u32,
                out == (ro_bit | (req_flags & allowed));
    }
    out
}

pub const fn filter_status_flags(cur_flags: u32, req_flags: u32) -> (flags: u32)
    ensures
        (flags & LO_FLAGS_READ_ONLY) == (cur_flags & LO_FLAGS_READ_ONLY),
{
    let keep = cur_flags & (LO_FLAGS_READ_ONLY | LO_FLAGS_DIRECT_IO | LO_FLAGS_PARTSCAN);
    let settable = req_flags & (LO_FLAGS_AUTOCLEAR | LO_FLAGS_PARTSCAN);
    let out = keep | settable;
    proof {
        assert((out & 1u32) == (cur_flags & 1u32)) by (bit_vector)
            requires
                keep == (cur_flags & (1u32 | 16u32 | 8u32)),
                settable == (req_flags & (4u32 | 8u32)),
                out == (keep | settable);
    }
    out
}

const LOOP_SET_FD: u32 = 0x4C00;
const LOOP_CLR_FD: u32 = 0x4C01;
const LOOP_SET_STATUS: u32 = 0x4C02;
const LOOP_GET_STATUS: u32 = 0x4C03;
const LOOP_SET_STATUS64: u32 = 0x4C04;
const LOOP_GET_STATUS64: u32 = 0x4C05;
const LOOP_CHANGE_FD: u32 = 0x4C06;
const LOOP_SET_CAPACITY: u32 = 0x4C07;
const LOOP_SET_DIRECT_IO: u32 = 0x4C08;
const LOOP_SET_BLOCK_SIZE: u32 = 0x4C09;
const LOOP_CONFIGURE: u32 = 0x4C0A;

const LOOP_CTL_ADD: u32 = 0x4C80;
const LOOP_CTL_REMOVE: u32 = 0x4C81;
const LOOP_CTL_GET_FREE: u32 = 0x4C82;

const BLKROSET: u32 = 0x125d;
const BLKROGET: u32 = 0x125e;
const BLKGETSIZE: u32 = 0x1260;
const BLKFLSBUF: u32 = 0x1261;
const BLKRASET: u32 = 0x1262;
const BLKRAGET: u32 = 0x1263;
const BLKSSZGET: u32 = 0x1268;
const BLKBSZGET: u32 = 0x8008_1270;
const BLKBSZSET: u32 = 0x4008_1271;
const BLKGETSIZE64: u32 = 0x8008_1272;
const BLKPBSZGET: u32 = 0x127b;
const HDIO_GETGEO: u32 = 0x0301;

#[repr(C)]
#[derive(Clone, Copy)]
struct HdGeometry {
    heads: u8,
    sectors: u8,
    cylinders: u16,
    start: u64,
}

impl crate::uaccess::UserBytes for HdGeometry {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 16];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(HdGeometry {
            heads: b[0],
            sectors: b[1],
            cylinders: crate::uaccess::ub_get_u16(&b, 2),
            start: crate::uaccess::ub_get_u64(&b, 8),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 16];
        b[0] = self.heads;
        b[1] = self.sectors;
        crate::uaccess::ub_put_u16(&mut b, 2, self.cylinders);
        crate::uaccess::ub_put_u64(&mut b, 8, self.start);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

struct LoopInner {
    backing: Option<Shared<File>>,
    backing_path: String,
    backing_size_ro: u64,
    offset: u64,
    sizelimit: u64,
    flags: u32,
    block_size: u32,
    file_name: [u8; 64],
    crypt_name: [u8; 64],
    encrypt_type: u32,
    encrypt_key_size: u32,
    encrypt_key: [u8; 32],
    init: [u64; 2],
    device: u64,
    ino: u64,
    rdevice: u64,
    ra_sectors: u64,
}

impl LoopInner {
    fn new() -> Self {
        Self {
            backing: None,
            backing_path: String::new(),
            backing_size_ro: 0,
            offset: 0,
            sizelimit: 0,
            flags: 0,
            block_size: LOOP_MIN_BSZ,
            file_name: [0; 64],
            crypt_name: [0; 64],
            encrypt_type: 0,
            encrypt_key_size: 0,
            encrypt_key: [0; 32],
            init: [0; 2],
            device: 0,
            ino: 0,
            rdevice: 0,
            ra_sectors: 256,
        }
    }

    fn reset(&mut self) -> Option<Shared<File>> {
        let old = self.backing.take();
        self.backing_path.clear();
        self.backing_size_ro = 0;
        self.offset = 0;
        self.sizelimit = 0;
        self.flags = 0;
        self.block_size = LOOP_MIN_BSZ;
        vfs::vops::slice_fill(&mut self.file_name, 0);
        vfs::vops::slice_fill(&mut self.crypt_name, 0);
        self.encrypt_type = 0;
        self.encrypt_key_size = 0;
        vfs::vops::slice_fill(&mut self.encrypt_key, 0);
        self.init = [0; 2];
        self.device = 0;
        self.ino = 0;
        self.rdevice = 0;
        self.ra_sectors = 256;
        old
    }
}

pub struct LoopDev {
    pub idx: u32,
    inner: SpinLock<LoopInner>,
    openers: AtomicU32Cell,
}

exec static LOOP_TBL_CLASS: LockClass = LockClass::new("loop_table");
exec static LOOP_DEV_CLASS: LockClass = LockClass::new("loop_dev");
exec static LOOPS: SpinLock<BTreeMap<u32, Arc<LoopDev>>> = SpinLock::new(&LOOP_TBL_CLASS, BTreeMap::new());

fn backing_size(f: &File) -> u64 {
    match &f.kind {
        Kind::Inode { fs, loc, .. } => match fs.getattr(loc.ino) {
            Ok(a) => a.size,
            Err(_) => 0,
        },
        Kind::Chr { dev, .. } => match dev.seek_size() {
            Some(s) => s,
            None => 0,
        },
        _ => 0,
    }
}

fn cstr_from_64(b: &[u8; 64]) -> String {
    let n = cstr_len_64(b);
    if vfs::vops::is_valid_utf8(&b[..n]) {
        if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(&b[..n]) {
            return s;
        }
    }
    let mut out = String::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n <= 64,
        decreases n - i,
    {
        let c = b[i];
        if c >= 0x20 && c <= 0x7e {
            out.push(c as char);
        } else {
            out.push('?');
        }
        i += 1;
    }
    out
}

fn fill_name_64(dst: &mut [u8; 64], s: &str) {
    fill_name_64_bytes(dst, s.as_bytes());
}

fn loop_dev_name(idx: u32) -> String {
    let mut s = String::from("loop");
    vfs::vops::push_dec_u64(&mut s, idx as u64);
    s
}

fn loop_dev_path(idx: u32) -> String {
    let mut s = String::from("/dev/loop");
    vfs::vops::push_dec_u64(&mut s, idx as u64);
    s
}

fn loop_sysfs_devpath(idx: u32) -> String {
    let mut s = String::from("devices/virtual/block/loop");
    vfs::vops::push_dec_u64(&mut s, idx as u64);
    s
}

fn emit_loop_change(idx: u32) {
    let dp = loop_sysfs_devpath(idx);
    let dn = loop_dev_name(idx);
    crate::devmodel::emit_uevent_event("change", &dp, "block", Some(&dn), Some((7, idx)), &[("DEVTYPE", "disk")]);
}

impl LoopDev {
    fn new(idx: u32) -> Arc<Self> {
        Arc::new(Self {
            idx,
            inner: SpinLock::new(&LOOP_DEV_CLASS, LoopInner::new()),
            openers: AtomicU32Cell::new(0),
        })
    }

    pub fn is_bound(&self) -> bool {
        self.inner.lock_irqsave().backing.is_some()
    }

    pub fn effective_size(&self) -> u64 {
        let (backing, offset, sizelimit) = {
            let g = self.inner.lock_irqsave();
            (g.backing.clone(), g.offset, g.sizelimit)
        };
        let Some(f) = backing else { return 0 };
        effective_size_bytes(backing_size(&*f), offset, sizelimit)
    }

    pub fn read_bytes(&self, off: u64, buf: &mut [u8]) -> (res: vfs::Result<usize>)
        ensures
            final(buf)@.len() == old(buf)@.len(),
            res.is_ok() ==> res.unwrap() <= old(buf)@.len(),
    {
        let (backing, base_off, sizelimit, flags, cached_bsz) = {
            let g = self.inner.lock_irqsave();
            (g.backing.clone(), g.offset, g.sizelimit, g.flags, g.backing_size_ro)
        };
        let Some(f) = backing else { return Err(ENXIO) };
        let bsz = if (flags & LO_FLAGS_READ_ONLY) != 0 && cached_bsz > 0 {
            cached_bsz
        } else {
            backing_size(&*f)
        };
        let Some((boff, want)) = loop_io_plan(bsz, base_off, sizelimit, off, buf.len()) else {
            return Ok(0);
        };
        if want > 0 && crate::cgroup::throttle_io(7, self.idx, false, want as u64).is_err() {
            return Err(EINTR);
        }
        match &f.kind {
            Kind::Inode { fs, loc, .. } => {
                let mut done = 0usize;
                while done < want
                    invariant
                        0 <= done <= want,
                        want <= buf@.len(),
                        buf@.len() == old(buf)@.len(),
                        (boff as int) + (want as int) <= (u64::MAX as int),
                    decreases want - done,
                {
                    let pos = loop_io_step_off(boff, want, done);
                    let n = fs.read(loc.ino, pos, &mut buf[done..want])?;
                    if n == 0 {
                        break;
                    }
                    if n > want - done {
                        break;
                    }
                    done += n;
                }
                if done < want {
                    vfs::vops::slice_fill(&mut buf[done..want], 0);
                }
                Ok(want)
            }
            Kind::Chr { dev, .. } => {
                vfs::vops::slice_fill(&mut buf[..want], 0);
                let n = dev.read(boff, &mut buf[..want], false)?;
                if n > want { Err(EIO) } else { Ok(n) }
            }
            _ => Err(EINVAL),
        }
    }

    pub fn write_bytes(&self, off: u64, buf: &[u8]) -> (res: vfs::Result<usize>)
        ensures
            res.is_ok() ==> res.unwrap() <= buf@.len(),
    {
        let (backing, base_off, sizelimit, flags) = {
            let g = self.inner.lock_irqsave();
            (g.backing.clone(), g.offset, g.sizelimit, g.flags)
        };
        let Some(f) = backing else { return Err(ENXIO) };
        if flags & LO_FLAGS_READ_ONLY != 0 {
            return Err(EROFS);
        }
        let bsz = backing_size(&*f);
        let eff = effective_size_bytes(bsz, base_off, sizelimit);
        if off >= eff {
            return Err(ENOSPC);
        }
        let Some((boff, want)) = loop_io_plan(bsz, base_off, sizelimit, off, buf.len()) else {
            return Ok(0);
        };
        if want > 0 && crate::cgroup::throttle_io(7, self.idx, true, want as u64).is_err() {
            return Err(EINTR);
        }
        match &f.kind {
            Kind::Inode { ns, fs, loc } => {
                if ns.is_ro(*loc) {
                    return Err(EROFS);
                }
                if !f.writable() {
                    return Err(EROFS);
                }
                let mut done = 0usize;
                while done < want
                    invariant
                        0 <= done <= want,
                        want <= buf@.len(),
                        (boff as int) + (want as int) <= (u64::MAX as int),
                    decreases want - done,
                {
                    let pos = loop_io_step_off(boff, want, done);
                    let n = fs.write(loc.ino, pos, &buf[done..want])?;
                    if n == 0 {
                        break;
                    }
                    if n > want - done {
                        break;
                    }
                    done += n;
                }
                Ok(done)
            }
            Kind::Chr { dev, .. } => {
                if !f.writable() {
                    return Err(EROFS);
                }
                let n = dev.write(boff, &buf[..want])?;
                if n > want { Err(EIO) } else { Ok(n) }
            }
            _ => Err(EINVAL),
        }
    }

    pub fn flush(&self) -> vfs::Result<()> {
        let backing = self.inner.lock_irqsave().backing.clone();
        if let Some(f) = backing {
            if let Kind::Inode { fs, .. } = &f.kind {
                fs.sync()?;
            }
        }
        Ok(())
    }

    fn bind_fd(&self, fd: i32, cfg: Option<&LoopInfo64>, block_size: Option<u32>) -> vfs::Result<()> {
        let f = crate::syscall::file(fd)?;
        if !f.readable() {
            return Err(EBADF);
        }
        let (fs_dev, ino, rdev, path, init_sz, ro_backing) = match &f.kind {
            Kind::Inode { ns, fs, loc } => {
                let a = fs.getattr(loc.ino)?;
                if vfs::is_dir(a.mode) || a.mode & vfs::S_IFMT != vfs::S_IFREG {
                    return Err(EINVAL);
                }
                let p = match f.path {
                    Some(ref s) => s.clone(),
                    None => match ns.path_of(*loc) {
                        Ok(s) => s,
                        Err(_) => String::new(),
                    },
                };
                (ns.mount_dev(*loc), a.ino, a.rdev as u64, p, a.size, ns.is_ro(*loc))
            }
            Kind::Chr { ns, loc, .. } => {
                let a = ns.stat(*loc)?;
                let p = match f.path {
                    Some(ref s) => s.clone(),
                    None => match ns.path_of(*loc) {
                        Ok(s) => s,
                        Err(_) => String::new(),
                    },
                };
                (ns.mount_dev(*loc), a.ino, a.rdev as u64, p, 0u64, false)
            }
            _ => return Err(EINVAL),
        };
        if let Some(bs) = block_size {
            if bs != 0 && !is_valid_block_size(bs) {
                return Err(EINVAL);
            }
        }
        let mut g = self.inner.lock_irqsave();
        if g.backing.is_some() {
            return Err(EBUSY);
        }
        g.backing = Some(f.clone());
        g.backing_path = path.clone();
        g.device = fs_dev;
        g.ino = ino;
        g.rdevice = rdev;
        g.offset = match cfg { Some(c) => c.lo_offset, None => 0 };
        g.sizelimit = match cfg { Some(c) => c.lo_sizelimit, None => 0 };
        let cfg_flags = match cfg { Some(c) => c.lo_flags, None => 0 };
        g.flags = filter_bind_flags(f.writable() && !ro_backing, cfg_flags);
        g.backing_size_ro = if (g.flags & LO_FLAGS_READ_ONLY) != 0 { init_sz } else { 0 };
        g.block_size = match block_size {
            Some(b) if b != 0 => b,
            _ => LOOP_MIN_BSZ,
        };
        if let Some(c) = cfg {
            if c.lo_file_name[0] != 0 {
                g.file_name = c.lo_file_name;
            } else {
                fill_name_64(&mut g.file_name, &path);
            }
            g.crypt_name = c.lo_crypt_name;
            g.encrypt_type = c.lo_encrypt_type;
            g.encrypt_key_size = c.lo_encrypt_key_size;
            g.encrypt_key = c.lo_encrypt_key;
            g.init = c.lo_init;
        } else {
            fill_name_64(&mut g.file_name, &path);
        }
        Ok(())
    }

    fn is_mounted(&self) -> bool {
        if crate::storage::is_dev_mounted(7, self.idx) {
            return true;
        }
        if crate::dm::is_loop_in_use(self.idx) {
            return true;
        }
        let dev_path = loop_dev_path(self.idx);
        let mounts = crate::storage::ns().mounts();
        let mut i: usize = 0;
        while i < mounts.len()
            invariant
                0 <= i <= mounts@.len(),
            decreases mounts@.len() - i,
        {
            let m = &mounts[i];
            if vfs::vops::str_eq(&m.source, &dev_path)
                && (vfs::vops::str_eq(&m.fstype, "ext4") || vfs::vops::str_eq(&m.fstype, "erofs"))
            {
                return true;
            }
            i += 1;
        }
        false
    }

    fn info64(&self) -> vfs::Result<LoopInfo64> {
        let g = self.inner.lock_irqsave();
        if g.backing.is_none() {
            return Err(ENXIO);
        }
        let mut i = LoopInfo64::zeroed();
        i.lo_device = g.device;
        i.lo_inode = g.ino;
        i.lo_rdevice = g.rdevice;
        i.lo_offset = g.offset;
        i.lo_sizelimit = g.sizelimit;
        i.lo_number = self.idx;
        i.lo_encrypt_type = g.encrypt_type;
        i.lo_encrypt_key_size = g.encrypt_key_size;
        i.lo_flags = g.flags;
        i.lo_file_name = g.file_name;
        i.lo_crypt_name = g.crypt_name;
        i.lo_init = g.init;
        Ok(i)
    }
}

struct LoopNode(Arc<LoopDev>);

impl CharDeviceNode for LoopNode {
    fn open(&self, _flags: u32) -> vfs::Result<Option<vfs::CharDeviceHandle>> {
        self.0.openers.fetch_add(1);
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(LoopHandle(self.0.clone())))))
    }
}

impl CharDevice for LoopNode {
    fn read(&self, off: u64, buf: &mut [u8], _: bool) -> vfs::Result<usize> { self.0.read_bytes(off, buf) }
    fn write(&self, off: u64, buf: &[u8]) -> vfs::Result<usize> { self.0.write_bytes(off, buf) }
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(self.0.effective_size()) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> { loop_ioctl(&self.0, cmd, arg) }
}

struct LoopHandle(Arc<LoopDev>);

impl CharDevice for LoopHandle {
    fn close(&self) {
        let prev = self.0.openers.fetch_sub(1);
        if prev == 1 {
            let autoclear = self.0.inner.lock_irqsave().flags & LO_FLAGS_AUTOCLEAR != 0;
            if autoclear && !self.0.is_mounted() {
                let old = self.0.inner.lock_irqsave().reset();
                vfs::vops::drop_val(old);
                emit_loop_change(self.0.idx);
            }
        }
    }
    fn read(&self, off: u64, buf: &mut [u8], _: bool) -> vfs::Result<usize> { self.0.read_bytes(off, buf) }
    fn write(&self, off: u64, buf: &[u8]) -> vfs::Result<usize> { self.0.write_bytes(off, buf) }
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(self.0.effective_size()) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> { loop_ioctl(&self.0, cmd, arg) }
}

fn write_val_efault<T: crate::uaccess::UserBytes>(arg: u64, v: &T) -> vfs::Result<i64> {
    if crate::uaccess::write_val(arg, v).is_err() {
        Err(EFAULT)
    } else {
        Ok(0)
    }
}

fn loop_ioctl(dev: &Arc<LoopDev>, cmd: u32, arg: u64) -> vfs::Result<i64> {
    match cmd {
        LOOP_SET_FD => {
            dev.bind_fd(arg as i32, None, None)?;
            emit_loop_change(dev.idx);
            Ok(0)
        }
        LOOP_CLR_FD => {
            if !dev.is_bound() {
                return Err(ENXIO);
            }
            if dev.is_mounted() {
                return Err(EBUSY);
            }
            dev.flush()?;
            let old = dev.inner.lock_irqsave().reset();
            vfs::vops::drop_val(old);
            emit_loop_change(dev.idx);
            Ok(0)
        }
        LOOP_SET_STATUS => {
            let Ok(i) = crate::uaccess::read_val::<LoopInfo>(arg) else { return Err(EFAULT); };
            let mut g = dev.inner.lock_irqsave();
            if g.backing.is_none() {
                return Err(ENXIO);
            }
            if i.lo_offset < 0 {
                return Err(EINVAL);
            }
            g.offset = i.lo_offset as u64;
            g.encrypt_type = i.lo_encrypt_type as u32;
            g.encrypt_key_size = i.lo_encrypt_key_size as u32;
            g.flags = filter_status_flags(g.flags, i.lo_flags as u32);
            g.file_name = i.lo_name;
            g.encrypt_key = i.lo_encrypt_key;
            g.init = i.lo_init;
            Ok(0)
        }
        LOOP_GET_STATUS => {
            let i64 = dev.info64()?;
            if !can_fit_lo_offset_i32(i64.lo_offset) {
                return Err(EOVERFLOW);
            }
            let out = LoopInfo {
                lo_number: i64.lo_number as i32,
                lo_device: i64.lo_device as u32,
                lo_inode: i64.lo_inode,
                lo_rdevice: i64.lo_rdevice as u32,
                lo_offset: i64.lo_offset as i32,
                lo_encrypt_type: i64.lo_encrypt_type as i32,
                lo_encrypt_key_size: i64.lo_encrypt_key_size as i32,
                lo_flags: i64.lo_flags as i32,
                lo_name: i64.lo_file_name,
                lo_encrypt_key: [0; 32],
                lo_init: i64.lo_init,
                reserved: [0; 4],
            };
            write_val_efault(arg, &out)
        }
        LOOP_SET_STATUS64 => {
            let Ok(i) = crate::uaccess::read_val::<LoopInfo64>(arg) else { return Err(EFAULT); };
            let mut g = dev.inner.lock_irqsave();
            if g.backing.is_none() {
                return Err(ENXIO);
            }
            g.offset = i.lo_offset;
            g.sizelimit = i.lo_sizelimit;
            g.encrypt_type = i.lo_encrypt_type;
            g.encrypt_key_size = i.lo_encrypt_key_size;
            g.flags = filter_status_flags(g.flags, i.lo_flags);
            g.file_name = i.lo_file_name;
            g.crypt_name = i.lo_crypt_name;
            g.encrypt_key = i.lo_encrypt_key;
            g.init = i.lo_init;
            Ok(0)
        }
        LOOP_GET_STATUS64 => {
            let out = dev.info64()?;
            write_val_efault(arg, &out)
        }
        LOOP_CHANGE_FD => {
            let f = crate::syscall::file(arg as i32)?;
            if !f.readable() {
                return Err(EBADF);
            }
            let Kind::Inode { ns, fs, loc } = &f.kind else { return Err(EINVAL) };
            let a = fs.getattr(loc.ino)?;
            if vfs::is_dir(a.mode) || a.mode & vfs::S_IFMT != vfs::S_IFREG {
                return Err(EINVAL);
            }
            let p = match f.path {
                Some(ref s) => s.clone(),
                None => match ns.path_of(*loc) {
                    Ok(s) => s,
                    Err(_) => String::new(),
                },
            };
            let dev_id = ns.mount_dev(*loc);
            let old_backing = {
                let g = dev.inner.lock_irqsave();
                let Some(ref ob) = g.backing else { return Err(ENXIO); };
                if g.flags & LO_FLAGS_READ_ONLY == 0 {
                    return Err(EINVAL);
                }
                ob.clone()
            };
            if a.size != backing_size(&*old_backing) {
                return Err(EINVAL);
            }
            let old = {
                let mut g = dev.inner.lock_irqsave();
                if g.backing.is_none() {
                    return Err(ENXIO);
                }
                if g.flags & LO_FLAGS_READ_ONLY == 0 {
                    return Err(EINVAL);
                }
                g.backing_path = p;
                g.backing_size_ro = a.size;
                g.ino = a.ino;
                g.device = dev_id;
                vfs::vops::option_replace(&mut g.backing, f)
            };
            vfs::vops::drop_val(old);
            Ok(0)
        }
        LOOP_SET_CAPACITY => {
            let mut g = dev.inner.lock_irqsave();
            if g.backing.is_none() { return Err(ENXIO); }
            g.backing_size_ro = 0;
            Ok(0)
        }
        LOOP_SET_DIRECT_IO => {
            let mut gg = dev.inner.lock_irqsave();
            let g = gg.borrow_mut();
            if g.backing.is_none() { return Err(ENXIO); }
            if arg != 0 {
                let cur_bs = g.block_size;
                let bs = if is_valid_block_size(cur_bs) { cur_bs } else { LOOP_MIN_BSZ };
                proof {
                    assert(spec_valid_block_size(512u32));
                }
                if !is_dio_aligned(g.offset, bs) {
                    return Err(EINVAL);
                }
                g.flags |= LO_FLAGS_DIRECT_IO;
            } else {
                g.flags &= !LO_FLAGS_DIRECT_IO;
            }
            Ok(0)
        }
        LOOP_SET_BLOCK_SIZE => {
            let bs = arg as u32;
            if !is_valid_block_size(bs) {
                return Err(EINVAL);
            }
            let mut g = dev.inner.lock_irqsave();
            if g.backing.is_none() { return Err(ENXIO); }
            g.block_size = bs;
            Ok(0)
        }
        LOOP_CONFIGURE => {
            let Ok(cfg) = crate::uaccess::read_val::<LoopConfig>(arg) else { return Err(EFAULT); };
            dev.bind_fd(cfg.fd as i32, Some(&cfg.info), Some(cfg.block_size))?;
            emit_loop_change(dev.idx);
            Ok(0)
        }
        BLKGETSIZE64 => {
            let sz = dev.effective_size();
            write_val_efault(arg, &sz)
        }
        BLKGETSIZE => {
            let sects = dev.effective_size() / LOOP_SECTOR_SZ;
            write_val_efault(arg, &sects)
        }
        BLKSSZGET => {
            let bs = dev.inner.lock_irqsave().block_size as i32;
            write_val_efault(arg, &bs)
        }
        BLKBSZGET => {
            let bs = LOOP_MAX_BSZ as usize;
            write_val_efault(arg, &bs)
        }
        BLKPBSZGET => {
            let bs = dev.inner.lock_irqsave().block_size;
            write_val_efault(arg, &bs)
        }
        BLKROGET => {
            let ro = if dev.inner.lock_irqsave().flags & LO_FLAGS_READ_ONLY != 0 { 1i32 } else { 0i32 };
            write_val_efault(arg, &ro)
        }
        BLKROSET => {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(EPERM);
            }
            let Ok(ro) = crate::uaccess::read_val::<i32>(arg) else { return Err(EFAULT); };
            if ro != 0 {
                let mut g = dev.inner.lock_irqsave();
                g.flags |= LO_FLAGS_READ_ONLY;
            } else {
                let backing = dev.inner.lock_irqsave().backing.clone();
                if let Some(ref f) = backing {
                    let ro_backing = match &f.kind {
                        Kind::Inode { ns, loc, .. } => ns.is_ro(*loc),
                        _ => false,
                    };
                    if !f.writable() || ro_backing {
                        return Err(EROFS);
                    }
                }
                let mut g = dev.inner.lock_irqsave();
                if let Some(ref f) = g.backing {
                    if !f.writable() {
                        return Err(EROFS);
                    }
                }
                g.flags &= !LO_FLAGS_READ_ONLY;
            }
            Ok(0)
        }
        BLKFLSBUF => {
            dev.flush()?;
            Ok(0)
        }
        BLKRASET => {
            dev.inner.lock_irqsave().ra_sectors = arg;
            Ok(0)
        }
        BLKRAGET => {
            let ra = dev.inner.lock_irqsave().ra_sectors;
            write_val_efault(arg, &ra)
        }
        BLKBSZSET => {
            let Ok(_bs) = crate::uaccess::read_val::<u32>(arg) else { return Err(EFAULT); };
            Ok(0)
        }
        HDIO_GETGEO => {
            let eff = dev.effective_size();
            let geo = HdGeometry {
                heads: 4,
                sectors: 16,
                cylinders: loop_geometry_cyls(eff),
                start: 0,
            };
            write_val_efault(arg, &geo)
        }
        _ => Err(ENOTTY),
    }
}

fn ensure_dev_node(idx: u32, dev: &Arc<LoopDev>) {
    let ns = crate::storage::ns();
    ns.register_chrdev(mkdev(7, idx) | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(LoopNode(dev.clone()))));
    let name = loop_dev_name(idx);
    if let Ok(dl) = ns.resolve(ns.root(), "/dev", true) {
        let fs = ns.fs(dl);
        if fs.lookup(dl.ino, &name).is_err() {
            let _ = fs.create(dl.ino, &name, S_IFBLK | 0o660, mkdev(7, idx));
        }
    }
    let dp = loop_sysfs_devpath(idx);
    let mut extra = Vec::new();
    extra.push((String::from("DEVTYPE"), String::from("disk")));
    crate::devmodel::register(crate::devmodel::Device {
        devpath: dp,
        subsystem: "block",
        is_bus: false,
        devname: Some(name),
        devnum: Some((7, idx)),
        is_block: true,
        driver: None,
        modalias: None,
        parent_devpath: None,
        extra_uevent: extra,
    });
}

fn remove_dev_node(idx: u32) {
    let ns = crate::storage::ns();
    ns.unregister_chrdev(mkdev(7, idx) | 0x8000_0000);
    if let Ok(dl) = ns.resolve(ns.root(), "/dev", true) {
        let fs = ns.fs(dl);
        let name = loop_dev_name(idx);
        let _ = fs.unlink(dl.ino, &name);
    }
    crate::devmodel::unregister_device(&loop_sysfs_devpath(idx));
}

struct LoopControl;

impl CharDeviceNode for LoopControl {}

impl CharDevice for LoopControl {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        match cmd {
            LOOP_CTL_GET_FREE => {
                let mut i = 0u32;
                while i < LOOP_AUTO_LIMIT
                    invariant
                        0 <= i <= LOOP_AUTO_LIMIT,
                    decreases LOOP_AUTO_LIMIT - i,
                {
                    let existing = LOOPS.lock_irqsave().get(&i).cloned();
                    match existing {
                        Some(d) => {
                            if !d.is_bound() {
                                return Ok(i as i64);
                            }
                        }
                        None => {
                            let d = LoopDev::new(i);
                            LOOPS.lock_irqsave().insert(i, d.clone());
                            ensure_dev_node(i, &d);
                            return Ok(i as i64);
                        }
                    }
                    i += 1;
                }
                Err(ENOMEM)
            }
            LOOP_CTL_ADD => {
                let idx = arg as u32;
                if !valid_loop_add_idx(idx) {
                    return Err(EINVAL);
                }
                let d = {
                    let mut tbl = LOOPS.lock_irqsave();
                    if tbl.contains_key(&idx) {
                        return Err(EEXIST);
                    }
                    let d = LoopDev::new(idx);
                    tbl.insert(idx, d.clone());
                    d
                };
                ensure_dev_node(idx, &d);
                Ok(idx as i64)
            }
            LOOP_CTL_REMOVE => {
                let idx = arg as u32;
                let Some(d) = LOOPS.lock_irqsave().get(&idx).cloned() else { return Err(ENODEV); };
                if d.is_bound() || d.is_mounted() {
                    return Err(EBUSY);
                }
                let removed = LOOPS.lock_irqsave().remove(&idx);
                vfs::vops::drop_val(removed);
                remove_dev_node(idx);
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

pub struct LoopDisk(pub Arc<LoopDev>);

impl ext4::Disk for LoopDisk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> ext4::Result<()> {
        let mut done = 0usize;
        while done < buf.len()
            invariant
                0 <= done <= buf@.len(),
                buf@.len() == old(buf)@.len(),
            decreases buf@.len() - done,
        {
            let Some(pos) = off.checked_add(done as u64) else { return Err(ext4::Error::Io); };
            let Ok(n) = self.0.read_bytes(pos, &mut buf[done..]) else { return Err(ext4::Error::Io); };
            if n == 0 {
                return Err(ext4::Error::Io);
            }
            done += n;
        }
        Ok(())
    }

    fn write_at(&self, off: u64, buf: &[u8]) -> ext4::Result<()> {
        let mut done = 0usize;
        while done < buf.len()
            invariant
                0 <= done <= buf@.len(),
            decreases buf@.len() - done,
        {
            let Some(pos) = off.checked_add(done as u64) else { return Err(ext4::Error::Io); };
            let Ok(n) = self.0.write_bytes(pos, &buf[done..]) else { return Err(ext4::Error::Io); };
            if n == 0 {
                return Err(ext4::Error::Io);
            }
            done += n;
        }
        Ok(())
    }

    fn flush(&self) -> ext4::Result<()> {
        match self.0.flush() {
            Ok(()) => Ok(()),
            Err(_) => Err(ext4::Error::Io),
        }
    }

    fn size_bytes(&self) -> u64 {
        self.0.effective_size()
    }
}

pub fn register(ns: &Vfs) {
    ns.register_chrdev(mkdev(10, 237), vfs::CharDeviceNodeHandle::new(Arc::new(LoopControl)));
    let mut devs: Vec<(u32, Arc<LoopDev>)> = Vec::with_capacity(8);
    {
        let mut tbl = LOOPS.lock_irqsave();
        let mut i: u32 = 0;
        while i < 8
            invariant
                0 <= i <= 8,
            decreases 8 - i,
        {
            let d = match tbl.get(&i) {
                Some(ex) => ex.clone(),
                None => {
                    let nd = LoopDev::new(i);
                    tbl.insert(i, nd.clone());
                    nd
                }
            };
            devs.push((i, d));
            i += 1;
        }
    }
    let mut di: usize = 0;
    while di < devs.len()
        invariant
            0 <= di <= devs@.len(),
        decreases devs@.len() - di,
    {
        let (i, d) = (devs[di].0, devs[di].1.clone());
        ns.register_chrdev(mkdev(7, i) | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(LoopNode(d))));
        di += 1;
    }
}

pub fn indices() -> Vec<u32> {
    let tbl = LOOPS.lock_irqsave();
    vfs::vops::btree_keys(&*tbl)
}

pub fn get(idx: u32) -> Option<Arc<LoopDev>> {
    LOOPS.lock_irqsave().get(&idx).cloned()
}

pub fn on_unmount(idx: u32) {
    let Some(d) = get(idx) else { return; };
    if d.openers.load() != 0 {
        return;
    }
    let autoclear = (d.inner.lock_irqsave().flags & LO_FLAGS_AUTOCLEAR) != 0;
    if autoclear && !d.is_mounted() {
        let old = d.inner.lock_irqsave().reset();
        vfs::vops::drop_val(old);
        emit_loop_change(idx);
    }
}

pub fn size_sectors(idx: u32) -> u64 {
    match get(idx) {
        Some(d) => d.effective_size() / LOOP_SECTOR_SZ,
        None => 0,
    }
}

fn push_u64_line(v: u64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s.push_str("\n");
    s
}

pub fn sysfs_attr(idx: u32, attr: &str) -> Option<String> {
    let d = get(idx)?;
    let g = d.inner.lock_irqsave();
    Some(if vfs::vops::str_eq(attr, "backing_file") {
        if g.backing.is_none() {
            String::new()
        } else {
            let mut s = if !g.backing_path.is_empty() { g.backing_path.clone() } else { cstr_from_64(&g.file_name) };
            if !s.is_empty() {
                s.push_str("\n");
            }
            s
        }
    } else if vfs::vops::str_eq(attr, "autoclear") {
        push_u64_line(if g.flags & LO_FLAGS_AUTOCLEAR != 0 { 1 } else { 0 })
    } else if vfs::vops::str_eq(attr, "offset") {
        push_u64_line(g.offset)
    } else if vfs::vops::str_eq(attr, "sizelimit") {
        push_u64_line(g.sizelimit)
    } else if vfs::vops::str_eq(attr, "block_size") {
        let mut s = String::new();
        vfs::vops::push_dec_u64(&mut s, g.block_size as u64);
        s
    } else if vfs::vops::str_eq(attr, "ro") {
        push_u64_line(if g.flags & LO_FLAGS_READ_ONLY != 0 { 1 } else { 0 })
    } else if vfs::vops::str_eq(attr, "partscan") {
        push_u64_line(if g.flags & LO_FLAGS_PARTSCAN != 0 { 1 } else { 0 })
    } else if vfs::vops::str_eq(attr, "dio") {
        push_u64_line(if g.flags & LO_FLAGS_DIRECT_IO != 0 { 1 } else { 0 })
    } else {
        return None;
    })
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = {
    use core::mem::size_of;
    assert!(size_of::<LoopInfo>() == 160);
    assert!(size_of::<LoopInfo64>() == 232);
    assert!(size_of::<LoopConfig>() == 304);
    assert!(size_of::<HdGeometry>() == 16);
};
