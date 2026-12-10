// SPDX-License-Identifier: Apache-2.0
//! pstore/ramoops persistent crash & message store (`/sys/fs/pstore`, `/dev/pmsg0`)
//! and VFS Disk Quotas (`quotactl(2)`, `quotactl_fd(2)`, `EDQUOT` enforcement).

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::AtomicBoolCell;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::gzip::crc32;
use vfs::vops::{bytes_eq, push_dec_u64, vec_from_slice};
use vfs::{
    Attr, CharDevice, CharDeviceHandle, CharDeviceNode, CharDeviceNodeHandle, DirEntry,
    FileSystem, FsHandle, Ino, SetAttr, StatFs, S_IFDIR, S_IFREG,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ============================================================================
// Part 1: pstore / ramoops (`/sys/fs/pstore` and `/dev/pmsg0`)
// ============================================================================

pub const PSTOREFS_MAGIC: u64 = 0x6165_676c;
pub const PSTORE_MAX_RECORDS: usize = 64;
pub const PSTORE_MAX_BYTES: usize = 262_144;

exec static PSTORE_CLASS: LockClass = LockClass::new("pstore_ring");
exec static PANIC_NOALLOC_CLASS: LockClass = LockClass::new("pstore_panic_noalloc");
exec static PSTORE_FS_CLASS: LockClass = LockClass::new("pstore_fs");
exec static QUOTA_CLASS: LockClass = LockClass::new("vfs_quota");

const PANIC_OOPS_CAP: usize = 4096;
const PANIC_OOPS_INO: Ino = u64::MAX;

struct PanicNoAllocBuf {
    data: [u8; PANIC_OOPS_CAP],
    len: usize,
}

impl PanicNoAllocBuf {
    const fn new() -> Self {
        PanicNoAllocBuf { data: [0u8; PANIC_OOPS_CAP], len: 0 }
    }

    fn append(&mut self, text: &[u8]) {
        if self.len >= PANIC_OOPS_CAP {
            return;
        }
        let cap_rem = PANIC_OOPS_CAP - self.len;
        let take = if text.len() < cap_rem { text.len() } else { cap_rem };
        let mut i: usize = 0;
        while i < take
            invariant
                0 <= i <= take <= text@.len(),
                self.len + take <= PANIC_OOPS_CAP,
            decreases take - i,
        {
            self.data[self.len + i] = text[i];
            i += 1;
        }
        self.len += take;
        if self.len < PANIC_OOPS_CAP {
            self.data[self.len] = b'\n';
            self.len += 1;
        }
    }
}

exec static PANIC_OOPS_BUF: SpinLock<PanicNoAllocBuf> =
    SpinLock::new(&PANIC_NOALLOC_CLASS, PanicNoAllocBuf::new());

struct KernelPanicSinkHook;
impl crate::memory::PanicSinkHook for KernelPanicSinkHook {
    fn on_panic(&self, line: &[u8]) {
        record_panic_noalloc(line);
        crate::procfs::flush_kmsg_console_panic();
    }
}
exec static PANIC_SINK_HOOK_IMPL: KernelPanicSinkHook = KernelPanicSinkHook;

pub fn register_panic_sink() {
    crate::memory::set_panic_sink_hook(&PANIC_SINK_HOOK_IMPL);
}

pub fn record_panic_noalloc(text: &[u8]) {
    if let Some(mut g) = PANIC_OOPS_BUF.try_lock_irqsave() {
        g.append(text);
    }
}

pub exec static QUOTA_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PstoreType {
    Dmesg = 0,
    Console = 1,
    Pmsg = 2,
    Ftrace = 3,
}

impl PstoreType {
    pub fn prefix(&self) -> &'static str {
        match self {
            PstoreType::Dmesg => "dmesg-ramoops-",
            PstoreType::Console => "console-ramoops-",
            PstoreType::Pmsg => "pmsg-ramoops-",
            PstoreType::Ftrace => "ftrace-ramoops-",
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct PstoreRecord {
    pub id: u64,
    pub ptype: PstoreType,
    pub timestamp_ns: u64,
    pub data: Vec<u8>,
    pub crc32_sum: u32,
}

impl PstoreRecord {
    pub fn filename(&self) -> String {
        let mut s = String::from(self.ptype.prefix());
        push_dec_u64(&mut s, self.id);
        s
    }

    pub fn verify_crc(&self) -> bool {
        crc32(0, self.data.as_slice()) == self.crc32_sum
    }
}

pub struct PstoreRing {
    pub next_id: u64,
    pub total_bytes: usize,
    pub max_records: usize,
    pub max_bytes: usize,
    pub records: Vec<PstoreRecord>,
}

impl PstoreRing {
    pub const fn new_const() -> Self {
        PstoreRing {
            next_id: 0,
            total_bytes: 0,
            max_records: PSTORE_MAX_RECORDS,
            max_bytes: PSTORE_MAX_BYTES,
            records: Vec::new(),
        }
    }

    pub fn append(&mut self, ptype: PstoreType, text: &[u8]) -> u64 {
        let take = if text.len() > self.max_bytes { self.max_bytes } else { text.len() };
        let start = text.len() - take;
        let payload = vec_from_slice(&text[start..text.len()]);
        let csum = crc32(0, payload.as_slice());

        while !self.records.is_empty()
            && (self.records.len() >= self.max_records
                || self.total_bytes.saturating_add(payload.len()) > self.max_bytes)
            decreases self.records@.len()
        {
            let evicted = self.records.remove(0);
            self.total_bytes = self.total_bytes.saturating_sub(evicted.data.len());
        }

        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1);
        let ts = crate::time::now_ns();
        self.total_bytes = self.total_bytes.saturating_add(payload.len());
        self.records.push(PstoreRecord {
            id,
            ptype,
            timestamp_ns: ts,
            data: payload,
            crc32_sum: csum,
        });
        id
    }

    pub fn find_by_name(&self, name: &str) -> (r: Option<usize>)
        ensures
            match r {
                Some(idx) => idx < self.records@.len(),
                None => true,
            },
    {
        let mut i: usize = 0;
        while i < self.records.len()
            invariant 0 <= i <= self.records@.len()
            decreases self.records@.len() - i
        {
            let fname = self.records[i].filename();
            if bytes_eq(fname.as_str().as_bytes(), name.as_bytes()) {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn find_by_ino(&self, ino: Ino) -> (r: Option<usize>)
        ensures
            match r {
                Some(idx) => idx < self.records@.len(),
                None => true,
            },
    {
        if ino < 2 {
            return None;
        }
        let target_id = ino - 2;
        let mut i: usize = 0;
        while i < self.records.len()
            invariant 0 <= i <= self.records@.len()
            decreases self.records@.len() - i
        {
            if self.records[i].id == target_id {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn remove_by_name(&mut self, name: &str) -> bool {
        if let Some(idx) = self.find_by_name(name) {
            let removed = self.records.remove(idx);
            self.total_bytes = self.total_bytes.saturating_sub(removed.data.len());
            true
        } else {
            false
        }
    }

    pub fn clear(&mut self) {
        self.records.clear();
        self.total_bytes = 0;
    }
}

exec static PSTORE_RING: SpinLock<PstoreRing> =
    SpinLock::new(&PSTORE_CLASS, PstoreRing::new_const());

pub fn pstore_record(ptype: PstoreType, data: &[u8]) -> u64 {
    PSTORE_RING.lock_irqsave().append(ptype, data)
}

pub fn pstore_record_oops(text: &[u8]) {
    let _ = pstore_record(PstoreType::Dmesg, text);
}

pub struct PstoreFs {
    sb_id: usize,
}

impl PstoreFs {
    pub fn new() -> Self {
        PstoreFs { sb_id: vfs::alloc_sb_id() }
    }
}

impl FileSystem for PstoreFs {
    fn name(&self) -> &'static str {
        "pstore"
    }

    fn root(&self) -> Ino {
        1
    }

    fn sb_id(&self) -> usize {
        self.sb_id
    }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        if dir != 1 {
            return Err(ENOTDIR);
        }
        if bytes_eq(name.as_bytes(), b".") || bytes_eq(name.as_bytes(), b"..") {
            return Ok(1);
        }
        if bytes_eq(name.as_bytes(), b"dmesg-ramoops-panic") {
            let pb = PANIC_OOPS_BUF.lock_irqsave();
            if pb.len > 0 {
                return Ok(PANIC_OOPS_INO);
            }
            return Err(ENOENT);
        }
        let g = PSTORE_RING.lock_irqsave();
        let recs = &g.records;
        let mut found: Option<usize> = None;
        let mut i: usize = 0;
        while i < recs.len()
            invariant
                0 <= i <= recs@.len(),
                found.is_none() || found.unwrap() < recs@.len(),
            decreases recs@.len() - i,
        {
            let fname = recs[i].filename();
            if bytes_eq(fname.as_str().as_bytes(), name.as_bytes()) {
                found = Some(i);
                break;
            }
            i += 1;
        }
        match found {
            Some(idx) => Ok(2u64.saturating_add(recs[idx].id)),
            None => Err(ENOENT),
        }
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        if ino == 1 {
            return Ok(Attr {
                ino: 1,
                mode: S_IFDIR | 0o755,
                nlink: 2,
                uid: 0,
                gid: 0,
                rdev: 0,
                size: 0,
                blocks: 0,
                blksize: 4096,
                atime: 0,
                mtime: 0,
                ctime: 0,
            });
        }
        if ino == PANIC_OOPS_INO {
            let pb = PANIC_OOPS_BUF.lock_irqsave();
            if pb.len == 0 {
                return Err(ENOENT);
            }
            let sz = pb.len as u64;
            return Ok(Attr {
                ino,
                mode: S_IFREG | 0o444,
                nlink: 1,
                uid: 0,
                gid: 0,
                rdev: 0,
                size: sz,
                blocks: sz.saturating_add(511) / 512,
                blksize: 4096,
                atime: 0,
                mtime: 0,
                ctime: 0,
            });
        }
        if ino < 2 {
            return Err(ENOENT);
        }
        let target_id = ino - 2;
        let g = PSTORE_RING.lock_irqsave();
        let recs = &g.records;
        let mut found: Option<usize> = None;
        let mut i: usize = 0;
        while i < recs.len()
            invariant
                0 <= i <= recs@.len(),
                found.is_none() || found.unwrap() < recs@.len(),
            decreases recs@.len() - i,
        {
            if recs[i].id == target_id {
                found = Some(i);
                break;
            }
            i += 1;
        }
        match found {
            Some(idx) => {
                let rec = &recs[idx];
                let ts = rec.timestamp_ns / 1_000_000_000u64;
                let sz = rec.data.len() as u64;
                Ok(Attr {
                    ino,
                    mode: S_IFREG | 0o444,
                    nlink: 1,
                    uid: 0,
                    gid: 0,
                    rdev: 0,
                    size: sz,
                    blocks: sz.saturating_add(511) / 512,
                    blksize: 4096,
                    atime: ts,
                    mtime: ts,
                    ctime: ts,
                })
            }
            None => Err(ENOENT),
        }
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        if ino == 1 {
            return Err(EISDIR);
        }
        if ino == PANIC_OOPS_INO {
            let pb_g = PANIC_OOPS_BUF.lock_irqsave();
            let pb = pb_g.borrow();
            if pb.len == 0 {
                return Err(ENOENT);
            }
            let rlen = if pb.len <= PANIC_OOPS_CAP { pb.len } else { PANIC_OOPS_CAP };
            let buflen = buf.len();
            if off >= (rlen as u64) || buflen == 0 {
                return Ok(0);
            }
            let start = off as usize;
            if start >= rlen {
                return Ok(0);
            }
            let avail = rlen - start;
            let take = if avail < buflen { avail } else { buflen };
            let mut i: usize = 0;
            while i < take
                invariant
                    0 <= i <= take,
                    buflen == buf@.len(),
                    start + take <= rlen,
                    rlen <= PANIC_OOPS_CAP,
                    take <= buflen,
                decreases take - i,
            {
                buf[i] = pb.data[start + i];
                i += 1;
            }
            return Ok(take);
        }
        if ino < 2 {
            return Err(ENOENT);
        }
        let target_id = ino - 2;
        let g = PSTORE_RING.lock_irqsave();
        let recs = &g.records;
        let mut idx_opt: Option<usize> = None;
        let mut fi: usize = 0;
        while fi < recs.len()
            invariant
                0 <= fi <= recs@.len(),
                idx_opt.is_none() || idx_opt.unwrap() < recs@.len(),
            decreases recs@.len() - fi,
        {
            if recs[fi].id == target_id {
                idx_opt = Some(fi);
                break;
            }
            fi += 1;
        }
        let idx = match idx_opt {
            Some(i) => i,
            None => return Err(ENOENT),
        };
        let rec = &recs[idx];
        if !rec.verify_crc() {
            return Err(EIO);
        }
        let rdata = rec.data.as_slice();
        let rlen = rdata.len();
        let buflen = buf.len();
        if off >= (rlen as u64) || buflen == 0 {
            return Ok(0);
        }
        let start = off as usize;
        let avail = rlen - start;
        let take = if avail < buflen { avail } else { buflen };
        let mut i: usize = 0;
        while i < take
            invariant
                0 <= i <= take,
                rlen == rdata@.len(),
                buflen == buf@.len(),
                start <= rlen,
                take <= rlen - start,
                take <= buflen,
            decreases take - i,
        {
            buf[i] = rdata[start + i];
            i += 1;
        }
        Ok(take)
    }

    fn write(&self, ino: Ino, _off: u64, _buf: &[u8]) -> vfs::Result<usize> {
        if ino == 1 { Err(EISDIR) } else { Err(EACCES) }
    }

    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        if dir != 1 {
            return Err(ENOTDIR);
        }
        let mut out = Vec::new();
        out.push(DirEntry {
            ino: 1,
            name: String::from("."),
            dtype: vfs::dtype_of(S_IFDIR),
        });
        out.push(DirEntry {
            ino: 1,
            name: String::from(".."),
            dtype: vfs::dtype_of(S_IFDIR),
        });
        let g = PSTORE_RING.lock_irqsave();
        let recs = &g.records;
        let mut i: usize = 0;
        while i < recs.len()
            invariant 0 <= i <= recs@.len()
            decreases recs@.len() - i
        {
            let rec = &recs[i];
            out.push(DirEntry {
                ino: 2u64.saturating_add(rec.id),
                name: rec.filename(),
                dtype: vfs::dtype_of(S_IFREG),
            });
            i += 1;
        }
        if PANIC_OOPS_BUF.lock_irqsave().len > 0 {
            out.push(DirEntry {
                ino: PANIC_OOPS_INO,
                name: String::from("dmesg-ramoops-panic"),
                dtype: vfs::dtype_of(S_IFREG),
            });
        }
        Ok(out)
    }

    fn create(&self, _dir: Ino, _name: &str, _mode: u32, _rdev: u32) -> vfs::Result<Ino> {
        Err(EOPNOTSUPP)
    }

    fn mkdir(&self, _dir: Ino, _name: &str, _mode: u32) -> vfs::Result<Ino> {
        Err(EOPNOTSUPP)
    }

    fn unlink(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        if dir != 1 {
            return Err(ENOTDIR);
        }
        let mut g = PSTORE_RING.lock_irqsave();
        if g.remove_by_name(name) {
            Ok(())
        } else {
            Err(ENOENT)
        }
    }

    fn rmdir(&self, _dir: Ino, _name: &str) -> vfs::Result<()> {
        Err(EOPNOTSUPP)
    }

    fn rename(&self, _odir: Ino, _oname: &str, _ndir: Ino, _nname: &str) -> vfs::Result<()> {
        Err(EOPNOTSUPP)
    }

    fn setattr(&self, _ino: Ino, _a: &SetAttr) -> vfs::Result<()> {
        Err(EPERM)
    }

    fn statfs(&self) -> StatFs {
        let g = PSTORE_RING.lock_irqsave();
        let used_blocks = (g.total_bytes as u64).saturating_add(4095) / 4096;
        let max_blocks = (PSTORE_MAX_BYTES as u64) / 4096;
        let files = g.records.len() as u64;
        StatFs {
            fs_type: PSTOREFS_MAGIC,
            bsize: 4096,
            blocks: max_blocks,
            bfree: max_blocks.saturating_sub(used_blocks),
            files,
            ffree: (PSTORE_MAX_RECORDS as u64).saturating_sub(files),
            namelen: 255,
        }
    }
}

pub struct PmsgCharDevice;

impl CharDeviceNode for PmsgCharDevice {
    fn open(&self, _flags: u32) -> vfs::Result<Option<CharDeviceHandle>> {
        Ok(Some(CharDeviceHandle::new(Arc::new(PmsgCharDevice))))
    }
}

impl CharDevice for PmsgCharDevice {
    fn poll(&self) -> u16 {
        4 // POLLOUT
    }

    fn read(&self, _off: u64, _buf: &mut [u8], _nonblock: bool) -> vfs::Result<usize> {
        Err(EINVAL)
    }

    fn write(&self, _off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let _ = pstore_record(PstoreType::Pmsg, buf);
        Ok(buf.len())
    }
}

exec static PSTORE_FS_SINGLETON: SpinLock<Option<Arc<PstoreFs>>> =
    SpinLock::new(&PSTORE_FS_CLASS, None);

fn get_or_init_pstore_fs() -> Arc<PstoreFs> {
    let mut g = PSTORE_FS_SINGLETON.lock_irqsave();
    if let Some(fs) = &*g {
        return fs.clone();
    }
    let fs = Arc::new(PstoreFs::new());
    *g = Some(fs.clone());
    fs
}

pub fn pstore_fs_handle() -> FsHandle {
    FsHandle::new(get_or_init_pstore_fs())
}

pub fn pmsg_cdev_node() -> CharDeviceNodeHandle {
    CharDeviceNodeHandle::new(Arc::new(PmsgCharDevice))
}

// ============================================================================
// Part 2: VFS Disk Quotas (`quotactl(2)`, `quotactl_fd(2)`, `EDQUOT`)
// ============================================================================

pub const EDQUOT: i32 = 122;

pub const USRQUOTA: u32 = 0;
pub const GRPQUOTA: u32 = 1;
pub const PRJQUOTA: u32 = 2;
pub const MAXQUOTAS: u32 = 3;

pub const Q_SYNC: u32 = 0x800001;
pub const Q_QUOTAON: u32 = 0x800002;
pub const Q_QUOTAOFF: u32 = 0x800003;
pub const Q_GETFMT: u32 = 0x800004;
pub const Q_GETINFO: u32 = 0x800005;
pub const Q_SETINFO: u32 = 0x800006;
pub const Q_GETQUOTA: u32 = 0x800007;
pub const Q_SETQUOTA: u32 = 0x800008;
pub const Q_GETNEXTQUOTA: u32 = 0x800009;

pub const QFMT_VFS_OLD: u32 = 1;
pub const QFMT_VFS_V0: u32 = 2;
pub const QFMT_OCFS2: u32 = 3;
pub const QFMT_VFS_V1: u32 = 4;

pub const DQF_ROOT_SQUASH: u32 = 1 << 0;
pub const DQF_SYS_FILE: u32 = 1 << 16;
pub const DQF_PRIVATE: u32 = 1 << 17;

pub const IIF_BGRACE: u32 = 1 << 0;
pub const IIF_IGRACE: u32 = 1 << 1;
pub const IIF_FLAGS: u32 = 1 << 2;
pub const IIF_ALL: u32 = IIF_BGRACE | IIF_IGRACE | IIF_FLAGS;

pub const QIF_BLIMITS: u32 = 1 << 0;
pub const QIF_SPACE: u32 = 1 << 1;
pub const QIF_ILIMITS: u32 = 1 << 2;
pub const QIF_INODES: u32 = 1 << 3;
pub const QIF_BTIME: u32 = 1 << 4;
pub const QIF_ITIME: u32 = 1 << 5;
pub const QIF_LIMITS: u32 = QIF_BLIMITS | QIF_ILIMITS;
pub const QIF_USAGE: u32 = QIF_SPACE | QIF_INODES;
pub const QIF_TIMES: u32 = QIF_BTIME | QIF_ITIME;
pub const QIF_ALL: u32 = QIF_LIMITS | QIF_USAGE | QIF_TIMES;

pub const QUOTA_BLOCK_BYTES: u64 = 1024;
pub const DEFAULT_GRACE_SECS: u64 = 7 * 24 * 3600;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IfDqblk {
    pub dqb_bhardlimit: u64,
    pub dqb_bsoftlimit: u64,
    pub dqb_curspace: u64,
    pub dqb_ihardlimit: u64,
    pub dqb_isoftlimit: u64,
    pub dqb_curinodes: u64,
    pub dqb_btime: u64,
    pub dqb_itime: u64,
    pub dqb_valid: u32,
    pub dqb_id: u32,
}

impl crate::uaccess::UserBytes for IfDqblk {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 72];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(IfDqblk {
            dqb_bhardlimit: crate::uaccess::ub_get_u64(&b, 0),
            dqb_bsoftlimit: crate::uaccess::ub_get_u64(&b, 8),
            dqb_curspace: crate::uaccess::ub_get_u64(&b, 16),
            dqb_ihardlimit: crate::uaccess::ub_get_u64(&b, 24),
            dqb_isoftlimit: crate::uaccess::ub_get_u64(&b, 32),
            dqb_curinodes: crate::uaccess::ub_get_u64(&b, 40),
            dqb_btime: crate::uaccess::ub_get_u64(&b, 48),
            dqb_itime: crate::uaccess::ub_get_u64(&b, 56),
            dqb_valid: crate::uaccess::ub_get_u32(&b, 64),
            dqb_id: crate::uaccess::ub_get_u32(&b, 68),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 72];
        crate::uaccess::ub_put_u64(&mut b, 0, self.dqb_bhardlimit);
        crate::uaccess::ub_put_u64(&mut b, 8, self.dqb_bsoftlimit);
        crate::uaccess::ub_put_u64(&mut b, 16, self.dqb_curspace);
        crate::uaccess::ub_put_u64(&mut b, 24, self.dqb_ihardlimit);
        crate::uaccess::ub_put_u64(&mut b, 32, self.dqb_isoftlimit);
        crate::uaccess::ub_put_u64(&mut b, 40, self.dqb_curinodes);
        crate::uaccess::ub_put_u64(&mut b, 48, self.dqb_btime);
        crate::uaccess::ub_put_u64(&mut b, 56, self.dqb_itime);
        crate::uaccess::ub_put_u32(&mut b, 64, self.dqb_valid);
        crate::uaccess::ub_put_u32(&mut b, 68, self.dqb_id);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

impl IfDqblk {
    pub const fn zero(id: u32) -> Self {
        IfDqblk {
            dqb_bhardlimit: 0,
            dqb_bsoftlimit: 0,
            dqb_curspace: 0,
            dqb_ihardlimit: 0,
            dqb_isoftlimit: 0,
            dqb_curinodes: 0,
            dqb_btime: 0,
            dqb_itime: 0,
            dqb_valid: QIF_ALL,
            dqb_id: id,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IfDqinfo {
    pub dqi_bgrace: u64,
    pub dqi_igrace: u64,
    pub dqi_flags: u32,
    pub dqi_valid: u32,
}

impl crate::uaccess::UserBytes for IfDqinfo {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 24];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(IfDqinfo {
            dqi_bgrace: crate::uaccess::ub_get_u64(&b, 0),
            dqi_igrace: crate::uaccess::ub_get_u64(&b, 8),
            dqi_flags: crate::uaccess::ub_get_u32(&b, 16),
            dqi_valid: crate::uaccess::ub_get_u32(&b, 20),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 24];
        crate::uaccess::ub_put_u64(&mut b, 0, self.dqi_bgrace);
        crate::uaccess::ub_put_u64(&mut b, 8, self.dqi_igrace);
        crate::uaccess::ub_put_u32(&mut b, 16, self.dqi_flags);
        crate::uaccess::ub_put_u32(&mut b, 20, self.dqi_valid);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

impl IfDqinfo {
    pub const fn default_info() -> Self {
        IfDqinfo {
            dqi_bgrace: DEFAULT_GRACE_SECS,
            dqi_igrace: DEFAULT_GRACE_SECS,
            dqi_flags: 0,
            dqi_valid: IIF_ALL,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct SbQuotaTypeState {
    enabled: bool,
    fmt: u32,
    info: IfDqinfo,
    entries: BTreeMap<u32, IfDqblk>,
}

impl SbQuotaTypeState {
    fn new(fmt: u32) -> Self {
        SbQuotaTypeState {
            enabled: false,
            fmt,
            info: IfDqinfo::default_info(),
            entries: BTreeMap::new(),
        }
    }
}

pub struct QuotaManager {
    states: BTreeMap<(u64, u32), SbQuotaTypeState>,
}

impl QuotaManager {
    pub const fn new_const() -> Self {
        QuotaManager { states: BTreeMap::new() }
    }

    fn has_any_enabled(&self) -> bool {
        let keys = vfs::vops::btree_keys(&self.states);
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            if let Some(st) = self.states.get(&keys[ki]) {
                if st.enabled {
                    return true;
                }
            }
            ki += 1;
        }
        false
    }

    fn refresh_active_flag(&self) {
        QUOTA_ACTIVE.store(self.has_any_enabled());
    }

    pub fn quota_on(&mut self, sb_id: u64, qtype: u32, fmt: u32) -> Result<(), i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        let norm_fmt = if fmt == 0 { QFMT_VFS_V1 } else { fmt };
        if norm_fmt != QFMT_VFS_OLD
            && norm_fmt != QFMT_VFS_V0
            && norm_fmt != QFMT_OCFS2
            && norm_fmt != QFMT_VFS_V1
        {
            return Err(EINVAL);
        }
        if self.states.get(&(sb_id, qtype)).is_none() {
            self.states.insert((sb_id, qtype), SbQuotaTypeState::new(norm_fmt));
        }
        if let Some(st) = self.states.get_mut(&(sb_id, qtype)) {
            st.enabled = true;
            st.fmt = norm_fmt;
        }
        self.refresh_active_flag();
        Ok(())
    }

    pub fn quota_off(&mut self, sb_id: u64, qtype: u32) -> Result<(), i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        if let Some(st) = self.states.get_mut(&(sb_id, qtype)) {
            st.enabled = false;
        }
        self.refresh_active_flag();
        Ok(())
    }

    pub fn get_fmt(&self, sb_id: u64, qtype: u32) -> Result<u32, i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        match self.states.get(&(sb_id, qtype)) {
            Some(st) if st.enabled => Ok(st.fmt),
            _ => Err(ESRCH),
        }
    }

    pub fn get_info(&self, sb_id: u64, qtype: u32) -> Result<IfDqinfo, i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        match self.states.get(&(sb_id, qtype)) {
            Some(st) if st.enabled => Ok(st.info),
            _ => Err(ESRCH),
        }
    }

    pub fn set_info(&mut self, sb_id: u64, qtype: u32, req: &IfDqinfo) -> Result<(), i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        let st = match self.states.get_mut(&(sb_id, qtype)) {
            Some(s) if s.enabled => s,
            _ => return Err(ESRCH),
        };
        if (req.dqi_valid & IIF_BGRACE) != 0 {
            st.info.dqi_bgrace = req.dqi_bgrace;
        }
        if (req.dqi_valid & IIF_IGRACE) != 0 {
            st.info.dqi_igrace = req.dqi_igrace;
        }
        if (req.dqi_valid & IIF_FLAGS) != 0 {
            st.info.dqi_flags = req.dqi_flags;
        }
        st.info.dqi_valid = IIF_ALL;
        Ok(())
    }

    pub fn get_quota(&self, sb_id: u64, qtype: u32, id: u32) -> Result<IfDqblk, i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        let st = match self.states.get(&(sb_id, qtype)) {
            Some(s) if s.enabled => s,
            _ => return Err(ESRCH),
        };
        match st.entries.get(&id) {
            Some(dq) => {
                let mut out = *dq;
                out.dqb_valid = QIF_ALL;
                out.dqb_id = id;
                Ok(out)
            }
            None => Ok(IfDqblk::zero(id)),
        }
    }

    pub fn get_next_quota(&self, sb_id: u64, qtype: u32, min_id: u32) -> Result<IfDqblk, i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        let st = match self.states.get(&(sb_id, qtype)) {
            Some(s) if s.enabled => s,
            _ => return Err(ESRCH),
        };
        let keys = vfs::vops::btree_keys(&st.entries);
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            let kid = keys[ki];
            if kid >= min_id {
                if let Some(dq) = st.entries.get(&kid) {
                    let mut out = *dq;
                    out.dqb_id = kid;
                    out.dqb_valid = QIF_ALL;
                    return Ok(out);
                }
            }
            ki += 1;
        }
        Err(ESRCH)
    }

    pub fn set_quota(&mut self, sb_id: u64, qtype: u32, id: u32, req: &IfDqblk) -> Result<(), i32> {
        if qtype >= MAXQUOTAS {
            return Err(EINVAL);
        }
        let st = match self.states.get_mut(&(sb_id, qtype)) {
            Some(s) if s.enabled => s,
            _ => return Err(ESRCH),
        };
        if st.entries.get(&id).is_none() {
            st.entries.insert(id, IfDqblk::zero(id));
        }
        let cur = match st.entries.get_mut(&id) {
            Some(c) => c,
            None => return Err(ENOMEM),
        };
        cur.dqb_id = id;
        if (req.dqb_valid & QIF_BLIMITS) != 0 {
            cur.dqb_bhardlimit = req.dqb_bhardlimit;
            cur.dqb_bsoftlimit = req.dqb_bsoftlimit;
        }
        if (req.dqb_valid & QIF_SPACE) != 0 {
            cur.dqb_curspace = req.dqb_curspace;
        }
        if (req.dqb_valid & QIF_ILIMITS) != 0 {
            cur.dqb_ihardlimit = req.dqb_ihardlimit;
            cur.dqb_isoftlimit = req.dqb_isoftlimit;
        }
        if (req.dqb_valid & QIF_INODES) != 0 {
            cur.dqb_curinodes = req.dqb_curinodes;
        }
        if (req.dqb_valid & QIF_BTIME) != 0 {
            cur.dqb_btime = req.dqb_btime;
        }
        if (req.dqb_valid & QIF_ITIME) != 0 {
            cur.dqb_itime = req.dqb_itime;
        }
        cur.dqb_valid = QIF_ALL;
        Ok(())
    }

    fn can_add_bytes(&self, sb_id: u64, qtype: u32, id: u32, bytes: u64) -> bool {
        let st = match self.states.get(&(sb_id, qtype)) {
            Some(s) if s.enabled => s,
            _ => return true,
        };
        let root_squash = (st.info.dqi_flags & DQF_ROOT_SQUASH) != 0;
        if id == 0 && !root_squash {
            return true;
        }
        if let Some(dq) = st.entries.get(&id) {
            if dq.dqb_bhardlimit > 0 {
                let hard_bytes = dq.dqb_bhardlimit.saturating_mul(QUOTA_BLOCK_BYTES);
                if dq.dqb_curspace.saturating_add(bytes) > hard_bytes {
                    return false;
                }
            }
        }
        true
    }

    fn add_bytes(&mut self, sb_id: u64, qtype: u32, id: u32, bytes: u64, now_sec: u64) {
        if let Some(st) = self.states.get_mut(&(sb_id, qtype)) {
            if !st.enabled {
                return;
            }
            let bgrace = st.info.dqi_bgrace;
            if st.entries.get(&id).is_none() {
                st.entries.insert(id, IfDqblk::zero(id));
            }
            if let Some(dq) = st.entries.get_mut(&id) {
                dq.dqb_curspace = dq.dqb_curspace.saturating_add(bytes);
                if dq.dqb_bsoftlimit > 0 {
                    let soft_bytes = dq.dqb_bsoftlimit.saturating_mul(QUOTA_BLOCK_BYTES);
                    if dq.dqb_curspace > soft_bytes && dq.dqb_btime == 0 {
                        dq.dqb_btime = now_sec.saturating_add(bgrace);
                    }
                }
            }
        }
    }

    fn can_add_inode(&self, sb_id: u64, qtype: u32, id: u32) -> bool {
        let st = match self.states.get(&(sb_id, qtype)) {
            Some(s) if s.enabled => s,
            _ => return true,
        };
        let root_squash = (st.info.dqi_flags & DQF_ROOT_SQUASH) != 0;
        if id == 0 && !root_squash {
            return true;
        }
        if let Some(dq) = st.entries.get(&id) {
            if dq.dqb_ihardlimit > 0 && dq.dqb_curinodes.saturating_add(1) > dq.dqb_ihardlimit {
                return false;
            }
        }
        true
    }

    fn add_inode(&mut self, sb_id: u64, qtype: u32, id: u32, now_sec: u64) {
        if let Some(st) = self.states.get_mut(&(sb_id, qtype)) {
            if !st.enabled {
                return;
            }
            let igrace = st.info.dqi_igrace;
            if st.entries.get(&id).is_none() {
                st.entries.insert(id, IfDqblk::zero(id));
            }
            if let Some(dq) = st.entries.get_mut(&id) {
                dq.dqb_curinodes = dq.dqb_curinodes.saturating_add(1);
                if dq.dqb_isoftlimit > 0 && dq.dqb_curinodes > dq.dqb_isoftlimit && dq.dqb_itime == 0 {
                    dq.dqb_itime = now_sec.saturating_add(igrace);
                }
            }
        }
    }

    fn sub_usage(&mut self, sb_id: u64, qtype: u32, id: u32, freed_bytes: u64, freed_inodes: u64) {
        if let Some(st) = self.states.get_mut(&(sb_id, qtype)) {
            if !st.enabled {
                return;
            }
            if let Some(dq) = st.entries.get_mut(&id) {
                dq.dqb_curspace = dq.dqb_curspace.saturating_sub(freed_bytes);
                dq.dqb_curinodes = dq.dqb_curinodes.saturating_sub(freed_inodes);
                if dq.dqb_bsoftlimit > 0 {
                    let soft_bytes = dq.dqb_bsoftlimit.saturating_mul(QUOTA_BLOCK_BYTES);
                    if dq.dqb_curspace <= soft_bytes {
                        dq.dqb_btime = 0;
                    }
                }
                if dq.dqb_isoftlimit > 0 && dq.dqb_curinodes <= dq.dqb_isoftlimit {
                    dq.dqb_itime = 0;
                }
            }
        }
    }

    pub fn check_and_account_write(
        &mut self,
        sb_id: u64,
        uid: u32,
        gid: u32,
        bytes: u64,
        now_sec: u64,
    ) -> Result<(), i32> {
        if bytes == 0 {
            return Ok(());
        }
        if !self.can_add_bytes(sb_id, USRQUOTA, uid, bytes)
            || !self.can_add_bytes(sb_id, GRPQUOTA, gid, bytes)
        {
            return Err(EDQUOT);
        }
        self.add_bytes(sb_id, USRQUOTA, uid, bytes, now_sec);
        self.add_bytes(sb_id, GRPQUOTA, gid, bytes, now_sec);
        Ok(())
    }

    pub fn check_and_account_inode(
        &mut self,
        sb_id: u64,
        uid: u32,
        gid: u32,
        now_sec: u64,
    ) -> Result<(), i32> {
        if !self.can_add_inode(sb_id, USRQUOTA, uid) || !self.can_add_inode(sb_id, GRPQUOTA, gid) {
            return Err(EDQUOT);
        }
        self.add_inode(sb_id, USRQUOTA, uid, now_sec);
        self.add_inode(sb_id, GRPQUOTA, gid, now_sec);
        Ok(())
    }

    pub fn on_unlink_truncate(
        &mut self,
        sb_id: u64,
        uid: u32,
        gid: u32,
        freed_bytes: u64,
        freed_inodes: u64,
    ) {
        self.sub_usage(sb_id, USRQUOTA, uid, freed_bytes, freed_inodes);
        self.sub_usage(sb_id, GRPQUOTA, gid, freed_bytes, freed_inodes);
    }
}

exec static QUOTA_MGR: SpinLock<QuotaManager> =
    SpinLock::new(&QUOTA_CLASS, QuotaManager::new_const());

pub fn quota_check_write(sb_id: u64, uid: u32, gid: u32, bytes: u64) -> Result<(), i32> {
    if !QUOTA_ACTIVE.load() || bytes == 0 {
        return Ok(());
    }
    let now = crate::time::now_ns() / 1_000_000_000u64;
    QUOTA_MGR.lock_irqsave().check_and_account_write(sb_id, uid, gid, bytes, now)
}

pub fn quota_check_inode(sb_id: u64, uid: u32, gid: u32) -> Result<(), i32> {
    if !QUOTA_ACTIVE.load() {
        return Ok(());
    }
    let now = crate::time::now_ns() / 1_000_000_000u64;
    QUOTA_MGR.lock_irqsave().check_and_account_inode(sb_id, uid, gid, now)
}

pub fn quota_on_unlink_truncate(
    sb_id: u64,
    uid: u32,
    gid: u32,
    freed_bytes: u64,
    freed_inodes: u64,
) {
    if !QUOTA_ACTIVE.load() {
        return;
    }
    QUOTA_MGR.lock_irqsave().on_unlink_truncate(sb_id, uid, gid, freed_bytes, freed_inodes);
}

fn decode_qcmd(cmd: u32) -> (u32, u32) {
    if (cmd >> 8) >= 0x800001 {
        (cmd >> 8, cmd & 0xff)
    } else {
        (cmd, USRQUOTA)
    }
}

fn check_quota_perm(subcmd: u32, qtype: u32, id: u32) -> Result<(), i32> {
    if subcmd == Q_GETFMT || subcmd == Q_GETINFO || subcmd == Q_SYNC {
        return Ok(());
    }
    if subcmd == Q_GETQUOTA {
        let cred = crate::perm::current();
        if (qtype == USRQUOTA && id == cred.uid) || (qtype == GRPQUOTA && id == cred.gid) {
            return Ok(());
        }
    }
    if crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        Ok(())
    } else {
        Err(EPERM)
    }
}

fn resolve_special_sb_id(special_ptr: u64) -> Result<u64, i32> {
    if special_ptr == 0 {
        return Ok(0);
    }
    let sp = crate::syscall::read_cstr_pub(special_ptr)?;
    if sp.is_empty() {
        return Err(ENOENT);
    }
    let proc_arc = match crate::process::current_process() {
        Some(p) => p,
        None => return Ok(0),
    };
    let (root, cwd) = {
        let fs_g = proc_arc.fs.lock_irqsave();
        (fs_g.root, fs_g.cwd)
    };
    let v = crate::storage::ns();
    let mounts = v.mounts();
    let mut mi: usize = 0;
    while mi < mounts.len()
        invariant 0 <= mi <= mounts@.len()
        decreases mounts@.len() - mi
    {
        let m = &mounts[mi];
        if bytes_eq(m.source.as_str().as_bytes(), sp.as_str().as_bytes())
            || bytes_eq(m.target.as_str().as_bytes(), sp.as_str().as_bytes())
        {
            if let Ok(loc) = v.resolve(root, m.target.as_str(), true) {
                return Ok(v.fs_id(loc) as u64);
            }
        }
        mi += 1;
    }
    let base = if vfs::vops::str_starts_with(sp.as_str(), "/") { root } else { cwd };
    let loc = v.resolve(base, sp.as_str(), true)?;
    Ok(v.fs_id(loc) as u64)
}

fn dispatch_quotactl(subcmd: u32, qtype: u32, sb_id: u64, id: u32, addr: u64) -> Result<i64, i32> {
    if qtype >= MAXQUOTAS {
        return Err(EINVAL);
    }
    check_quota_perm(subcmd, qtype, id)?;

    if subcmd == Q_SYNC {
        return Ok(0);
    }

    if subcmd == Q_QUOTAON {
        if addr != 0 {
            let _ = crate::syscall::read_cstr_pub(addr)?;
        }
        QUOTA_MGR.lock_irqsave().quota_on(sb_id, qtype, id)?;
        return Ok(0);
    }

    if subcmd == Q_QUOTAOFF {
        QUOTA_MGR.lock_irqsave().quota_off(sb_id, qtype)?;
        return Ok(0);
    }

    if addr == 0 {
        return Err(EFAULT);
    }

    if subcmd == Q_GETFMT {
        let fmt = QUOTA_MGR.lock_irqsave().get_fmt(sb_id, qtype)?;
        crate::uaccess::write_val(addr, &fmt).map_err(|_| EFAULT)?;
        return Ok(0);
    }

    if subcmd == Q_GETINFO {
        let info = QUOTA_MGR.lock_irqsave().get_info(sb_id, qtype)?;
        crate::uaccess::write_val(addr, &info).map_err(|_| EFAULT)?;
        return Ok(0);
    }

    if subcmd == Q_SETINFO {
        let info: IfDqinfo = crate::uaccess::read_val(addr).map_err(|_| EFAULT)?;
        QUOTA_MGR.lock_irqsave().set_info(sb_id, qtype, &info)?;
        return Ok(0);
    }

    if subcmd == Q_GETQUOTA {
        let dq = QUOTA_MGR.lock_irqsave().get_quota(sb_id, qtype, id)?;
        crate::uaccess::write_val(addr, &dq).map_err(|_| EFAULT)?;
        return Ok(0);
    }

    if subcmd == Q_GETNEXTQUOTA {
        let dq = QUOTA_MGR.lock_irqsave().get_next_quota(sb_id, qtype, id)?;
        crate::uaccess::write_val(addr, &dq).map_err(|_| EFAULT)?;
        return Ok(0);
    }

    if subcmd == Q_SETQUOTA {
        let dq: IfDqblk = crate::uaccess::read_val(addr).map_err(|_| EFAULT)?;
        QUOTA_MGR.lock_irqsave().set_quota(sb_id, qtype, id, &dq)?;
        return Ok(0);
    }

    Err(EINVAL)
}

pub fn sys_quotactl(cmd: u32, special_ptr: u64, id: u32, addr: u64) -> Result<i64, i32> {
    let (subcmd, qtype) = decode_qcmd(cmd);
    let sb_id = resolve_special_sb_id(special_ptr)?;
    dispatch_quotactl(subcmd, qtype, sb_id, id, addr)
}

pub fn sys_quotactl_fd(fd: i32, cmd: u32, id: u32, addr: u64) -> Result<i64, i32> {
    let (subcmd, qtype) = decode_qcmd(cmd);
    let f = crate::syscall::file(fd)?;
    let sb_id = match &f.kind {
        crate::process::Kind::Inode { ns, loc, .. }
        | crate::process::Kind::Chr { ns, loc, .. } => ns.fs_id(*loc) as u64,
        _ => return Err(EINVAL),
    };
    dispatch_quotactl(subcmd, qtype, sb_id, id, addr)
}

// ============================================================================
// Part 3: KUnit Tail Suite (pstore/ramoops + VFS Quota + VirtIO-FS loopback)
// ============================================================================

fn kunit_test_pstore() -> (u32, u32) {
    let mut pass: u32 = 0;
    let mut fail: u32 = 0;

    PSTORE_RING.lock_irqsave().clear();
    pstore_record_oops(b"kernel panic: kunit oops line 1\n");
    let cdev = PmsgCharDevice;
    match cdev.write(0, b"user pmsg hello") {
        Ok(15) => pass = pass.saturating_add(1),
        _ => fail = fail.saturating_add(1),
    }
    let _ = pstore_record(PstoreType::Console, b"console log line");
    let _ = pstore_record(PstoreType::Ftrace, b"ftrace event");

    let fs = get_or_init_pstore_fs();
    let root = fs.root();
    match fs.readdir(root) {
        Ok(ents) if ents.len() == 6 => pass = pass.saturating_add(1),
        _ => fail = fail.saturating_add(1),
    }
    match fs.lookup(root, "dmesg-ramoops-0") {
        Ok(ino) => {
            let mut rbuf = [0u8; 64];
            match fs.read(ino, 0, &mut rbuf) {
                Ok(n) if n > 0 && n <= 64 && bytes_eq(&rbuf[0..n], b"kernel panic: kunit oops line 1\n") => {
                    pass = pass.saturating_add(1);
                }
                _ => fail = fail.saturating_add(1),
            }
            match fs.getattr(ino) {
                Ok(a) if a.size == 32 => pass = pass.saturating_add(1),
                _ => fail = fail.saturating_add(1),
            }
        }
        Err(_) => fail = fail.saturating_add(1),
    }
    match fs.lookup(root, "pmsg-ramoops-1") {
        Ok(ino) => {
            let mut rbuf = [0u8; 32];
            match fs.read(ino, 0, &mut rbuf) {
                Ok(15) if bytes_eq(&rbuf[0..15], b"user pmsg hello") => pass = pass.saturating_add(1),
                _ => fail = fail.saturating_add(1),
            }
        }
        Err(_) => fail = fail.saturating_add(1),
    }
    match fs.unlink(root, "dmesg-ramoops-0") {
        Ok(()) => {
            if fs.lookup(root, "dmesg-ramoops-0").is_err() {
                pass = pass.saturating_add(1);
            } else {
                fail = fail.saturating_add(1);
            }
        }
        Err(_) => fail = fail.saturating_add(1),
    }
    let sf = fs.statfs();
    if sf.fs_type == PSTOREFS_MAGIC {
        pass = pass.saturating_add(1);
    } else {
        fail = fail.saturating_add(1);
    }
    PSTORE_RING.lock_irqsave().clear();
    (pass, fail)
}

fn kunit_test_quota() -> (u32, u32) {
    let mut pass: u32 = 0;
    let mut fail: u32 = 0;

    let test_sb: u64 = 0xfeed_faceu64;
    let uid: u32 = 1000;
    let gid: u32 = 1000;
    let now_s: u64 = 100;

    {
        let mut qm = QUOTA_MGR.lock_irqsave();
        match qm.quota_on(test_sb, USRQUOTA, QFMT_VFS_V1) {
            Ok(()) => pass = pass.saturating_add(1),
            Err(_) => fail = fail.saturating_add(1),
        }
        match qm.quota_on(test_sb, GRPQUOTA, QFMT_VFS_V1) {
            Ok(()) => pass = pass.saturating_add(1),
            Err(_) => fail = fail.saturating_add(1),
        }
        let mut blk = IfDqblk::zero(uid);
        blk.dqb_bhardlimit = 4; // 4 KiB
        blk.dqb_bsoftlimit = 2; // 2 KiB
        blk.dqb_ihardlimit = 2;
        blk.dqb_isoftlimit = 1;
        blk.dqb_valid = QIF_LIMITS;
        match qm.set_quota(test_sb, USRQUOTA, uid, &blk) {
            Ok(()) => pass = pass.saturating_add(1),
            Err(_) => fail = fail.saturating_add(1),
        }
        match qm.get_fmt(test_sb, USRQUOTA) {
            Ok(f) if f == QFMT_VFS_V1 => pass = pass.saturating_add(1),
            _ => fail = fail.saturating_add(1),
        }
        match qm.check_and_account_inode(test_sb, uid, gid, now_s) {
            Ok(()) => pass = pass.saturating_add(1),
            Err(_) => fail = fail.saturating_add(1),
        }
        match qm.check_and_account_inode(test_sb, uid, gid, now_s) {
            Ok(()) => pass = pass.saturating_add(1),
            Err(_) => fail = fail.saturating_add(1),
        }
        match qm.check_and_account_inode(test_sb, uid, gid, now_s) {
            Err(e) if e == EDQUOT => pass = pass.saturating_add(1),
            _ => fail = fail.saturating_add(1),
        }
    }

    if QUOTA_ACTIVE.load() {
        pass = pass.saturating_add(1);
    } else {
        fail = fail.saturating_add(1);
    }

    match quota_check_write(test_sb, uid, gid, 3072) {
        Ok(()) => pass = pass.saturating_add(1),
        Err(_) => fail = fail.saturating_add(1),
    }
    match quota_check_write(test_sb, uid, gid, 2048) {
        Err(e) if e == EDQUOT => pass = pass.saturating_add(1),
        _ => fail = fail.saturating_add(1),
    }

    quota_on_unlink_truncate(test_sb, uid, gid, 2048, 1);
    match quota_check_write(test_sb, uid, gid, 2048) {
        Ok(()) => pass = pass.saturating_add(1),
        Err(_) => fail = fail.saturating_add(1),
    }

    {
        let mut qm = QUOTA_MGR.lock_irqsave();
        match qm.get_next_quota(test_sb, USRQUOTA, 500) {
            Ok(dq) if dq.dqb_id == uid && dq.dqb_curspace == 3072 && dq.dqb_curinodes == 1 => {
                pass = pass.saturating_add(1);
            }
            _ => fail = fail.saturating_add(1),
        }
        let mut info = IfDqinfo::default_info();
        info.dqi_flags = DQF_ROOT_SQUASH;
        info.dqi_bgrace = 3600;
        info.dqi_valid = IIF_BGRACE | IIF_FLAGS;
        let _ = qm.set_info(test_sb, USRQUOTA, &info);
        match qm.get_info(test_sb, USRQUOTA) {
            Ok(got) if got.dqi_flags == DQF_ROOT_SQUASH && got.dqi_bgrace == 3600 => {
                pass = pass.saturating_add(1);
            }
            _ => fail = fail.saturating_add(1),
        }
        let _ = qm.quota_off(test_sb, USRQUOTA);
        let _ = qm.quota_off(test_sb, GRPQUOTA);
    }
    (pass, fail)
}

pub fn kunit_run_fs_net_tail() -> (u32, u32) {
    let (ps_p, ps_f) = kunit_test_pstore();
    let (qt_p, qt_f) = kunit_test_quota();
    let (vfs_p, vfs_f) = crate::virtio_fs::kunit_run_virtiofs();
    let pass = ps_p.saturating_add(qt_p).saturating_add(vfs_p);
    let fail = ps_f.saturating_add(qt_f).saturating_add(vfs_f);
    (pass, fail)
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = {
    use core::mem::size_of;
    assert!(size_of::<IfDqblk>() == 72);
    assert!(size_of::<IfDqinfo>() == 24);
};
