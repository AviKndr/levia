// SPDX-License-Identifier: Apache-2.0
//! zram compressed RAM block device (/dev/zram0) + swapon/swapoff (/proc/swaps).
extern crate alloc;
use crate::perm;
use crate::uaccess::{read_cstr, read_val, write_val};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU16Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::{dev_major, dev_minor, mkdev, CharDevice, CharDeviceNode, FileSystem, Ino, S_IFBLK, S_IFMT, S_IFREG};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub use image_io::zram::*;

fn zram_read_val<T: crate::uaccess::UserBytes>(arg: u64) -> vfs::Result<T> {
    match read_val(arg) {
        Ok(v) => Ok(v),
        Err(_) => Err(EFAULT),
    }
}

fn zram_write_val_zero<T: crate::uaccess::UserBytes>(arg: u64, v: &T) -> vfs::Result<i64> {
    match write_val(arg, v) {
        Ok(()) => Ok(0),
        Err(_) => Err(EFAULT),
    }
}

fn zram_devpath(id: u32) -> String {
    let mut s = String::new();
    s.push_str("devices/virtual/block/zram");
    vfs::vops::push_dec_u64(&mut s, id as u64);
    s
}

fn zram_devname(id: u32) -> String {
    let mut s = String::new();
    s.push_str("zram");
    vfs::vops::push_dec_u64(&mut s, id as u64);
    s
}

fn zram_devnode(id: u32) -> String {
    let mut s = String::new();
    s.push_str("/dev/zram");
    vfs::vops::push_dec_u64(&mut s, id as u64);
    s
}

#[derive(Clone)]
enum ZramSlot {
    Same(u64),
    Compressed { algo: u8, data: Vec<u8> },
    Huge(Vec<u8>),
}

impl ZramSlot {
    fn decompress(&self, dst: &mut [u8; PAGE_SZ]) -> bool {
        match self {
            ZramSlot::Same(v) => {
                fill_same_page(dst, *v);
                true
            }
            ZramSlot::Compressed { algo, data } => zram_decompress_algo(*algo, data, dst),
            ZramSlot::Huge(raw) => {
                if raw.len() != PAGE_SZ {
                    return false;
                }
                vfs::vops::slice_copy(dst, raw.as_slice());
                true
            }
        }
    }

    fn byte_len(&self) -> u64 {
        match self {
            ZramSlot::Same(_) => 0,
            ZramSlot::Compressed { data, .. } => data.len() as u64,
            ZramSlot::Huge(raw) => raw.len() as u64,
        }
    }
}

struct ZramState {
    disksize: u64,
    pages: BTreeMap<u64, ZramSlot>,
    active_swap: bool,
    comp_algo: u8,
    compr_bytes: u64,
    same_pages: u64,
    huge_pages: u64,
    huge_pages_since: u64,
    pages_compacted: u64,
    mem_limit: u64,
    mem_used_max: u64,
    reads: u64,
    writes: u64,
    read_sectors: u64,
    write_sectors: u64,
    failed_reads: u64,
    failed_writes: u64,
    invalid_io: u64,
    notify_free: u64,
}

impl ZramState {
    const fn new() -> Self {
        Self {
            disksize: 0,
            pages: BTreeMap::new(),
            active_swap: false,
            comp_algo: ALGO_LZORLE,
            compr_bytes: 0,
            same_pages: 0,
            huge_pages: 0,
            huge_pages_since: 0,
            pages_compacted: 0,
            mem_limit: 0,
            mem_used_max: 0,
            reads: 0,
            writes: 0,
            read_sectors: 0,
            write_sectors: 0,
            failed_reads: 0,
            failed_writes: 0,
            invalid_io: 0,
            notify_free: 0,
        }
    }

    fn reset_fields(&mut self) {
        self.pages.clear();
        self.compr_bytes = 0;
        self.same_pages = 0;
        self.huge_pages = 0;
        self.huge_pages_since = 0;
        self.pages_compacted = 0;
        self.mem_used_max = 0;
        self.reads = 0;
        self.writes = 0;
        self.read_sectors = 0;
        self.write_sectors = 0;
        self.failed_reads = 0;
        self.failed_writes = 0;
        self.invalid_io = 0;
        self.notify_free = 0;
    }

    fn drop_slot_accounting(&mut self, slot: &ZramSlot) {
        self.compr_bytes = self.compr_bytes.saturating_sub(slot.byte_len());
        match slot {
            ZramSlot::Same(_) => self.same_pages = self.same_pages.saturating_sub(1),
            ZramSlot::Compressed { .. } => {}
            ZramSlot::Huge(_) => self.huge_pages = self.huge_pages.saturating_sub(1),
        }
    }

    fn store_page(&mut self, pg: u64, page: &[u8; PAGE_SZ]) -> vfs::Result<()> {
        let (slot, is_same, is_huge) = if let Some(val) = page_same_value(page) {
            (ZramSlot::Same(val), true, false)
        } else {
            let mut comp = [0u8; PAGE_SZ];
            let clen = zram_compress_algo(self.comp_algo, page, &mut comp);
            if clen > 0 && clen < PAGE_SZ {
                (ZramSlot::Compressed { algo: self.comp_algo, data: vfs::vops::vec_from_slice(&comp[..clen]) }, false, false)
            } else {
                (ZramSlot::Huge(vfs::vops::vec_from_slice(page)), false, true)
            }
        };
        let new_bytes = slot.byte_len();
        let old = self.pages.remove(&pg);
        if let Some(ref o) = old {
            self.drop_slot_accounting(o);
        }
        let next_stored = self.pages.len().saturating_add(1);
        let aligned_ds = align_down_page_u64(self.disksize);
        let next_compr = self.compr_bytes.saturating_add(new_bytes);
        let next_mem = zram_mm_stat_calc(zram_usize_min(next_stored, (aligned_ds / PAGE_SZ_U64) as usize), next_compr, aligned_ds).2;
        if self.mem_limit > 0 && next_mem > self.mem_limit {
            if let Some(o) = old {
                self.compr_bytes = self.compr_bytes.saturating_add(o.byte_len());
                match &o {
                    ZramSlot::Same(_) => self.same_pages = self.same_pages.saturating_add(1),
                    ZramSlot::Compressed { .. } => {}
                    ZramSlot::Huge(_) => self.huge_pages = self.huge_pages.saturating_add(1),
                }
                self.pages.insert(pg, o);
            }
            self.failed_writes = self.failed_writes.saturating_add(1);
            return Err(ENOMEM);
        }
        self.compr_bytes = next_compr;
        if is_same {
            self.same_pages = self.same_pages.saturating_add(1);
        }
        if is_huge {
            self.huge_pages = self.huge_pages.saturating_add(1);
            self.huge_pages_since = self.huge_pages_since.saturating_add(1);
        }
        self.pages.insert(pg, slot);
        let nr_pages = (aligned_ds / PAGE_SZ_U64) as usize;
        let cur_mem = zram_mm_stat_calc(zram_usize_min(self.pages.len(), nr_pages), self.compr_bytes, aligned_ds).2;
        if cur_mem > self.mem_used_max {
            self.mem_used_max = cur_mem;
        }
        Ok(())
    }

    fn free_slot(&mut self, pg: u64) -> bool {
        if let Some(o) = self.pages.remove(&pg) {
            self.drop_slot_accounting(&o);
            self.notify_free = self.notify_free.saturating_add(1);
            true
        } else {
            false
        }
    }
}

exec static ZRAM_CLASS: LockClass = LockClass::new("zram");
exec static ZRAM_DEVS: SpinLock<BTreeMap<u32, ZramState>> = SpinLock::new(&ZRAM_CLASS, BTreeMap::new());
exec static INIT_DEV0: AtomicBoolCell = AtomicBoolCell::new(false);

fn ensure_dev0(map: &mut BTreeMap<u32, ZramState>) {
    if !INIT_DEV0.swap(true) && !map.contains_key(&0) {
        map.insert(0, ZramState::new());
    }
}

pub fn ids() -> Vec<u32> {
    let mut map = ZRAM_DEVS.lock_irqsave();
    ensure_dev0(&mut map);
    vfs::vops::btree_keys(&*map)
}

fn zram_extra_uevent() -> Vec<(String, String)> {
    let mut v = Vec::new();
    v.push((String::from("DEVTYPE"), String::from("disk")));
    v
}

pub fn init_sys() {
    let ids_list = ids();
    let mut i: usize = 0;
    while i < ids_list.len()
        invariant 0 <= i <= ids_list@.len(),
        decreases ids_list@.len() - i,
    {
        let id = ids_list[i];
        crate::devmodel::register(crate::devmodel::Device {
            devpath: zram_devpath(id),
            subsystem: "block",
            is_bus: false,
            devname: Some(zram_devname(id)),
            devnum: Some((ZRAM_MAJOR, id)),
            is_block: true,
            driver: None,
            modalias: None,
            parent_devpath: None,
            extra_uevent: zram_extra_uevent(),
        });
        i += 1;
    }
}

pub fn hot_add() -> vfs::Result<u32> {
    if !perm::has(perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    let id = {
        let mut map = ZRAM_DEVS.lock_irqsave();
        ensure_dev0(&mut map);
        let mut chosen = None;
        let mut cand: u32 = 0;
        while cand < MAX_ZRAM_DEVS
            invariant 0 <= cand <= MAX_ZRAM_DEVS,
            decreases MAX_ZRAM_DEVS - cand,
        {
            if !map.contains_key(&cand) {
                chosen = Some(cand);
                break;
            }
            cand += 1;
        }
        let Some(id) = chosen else { return Err(ENOMEM); };
        map.insert(id, ZramState::new());
        id
    };
    let ns = crate::storage::ns();
    ns.register_chrdev(mkdev(ZRAM_MAJOR, id) | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(ZramUnit(id))));
    let dev_path = zram_devnode(id);
    let _ = ns.unlink(ns.root(), &dev_path);
    let _ = ns.mknod(ns.root(), &dev_path, S_IFBLK | 0o660, mkdev(ZRAM_MAJOR, id));
    crate::devmodel::register(crate::devmodel::Device {
        devpath: zram_devpath(id),
        subsystem: "block",
        is_bus: false,
        devname: Some(zram_devname(id)),
        devnum: Some((ZRAM_MAJOR, id)),
        is_block: true,
        driver: None,
        modalias: None,
        parent_devpath: None,
        extra_uevent: zram_extra_uevent(),
    });
    Ok(id)
}

pub fn hot_remove_str(raw: &[u8]) -> vfs::Result<usize> {
    if !perm::has(perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    let Ok(s_owned) = vfs::vops::bytes_slice_to_utf8_string(raw) else { return Err(EINVAL); };
    let trimmed = vfs::vops::str_trim(s_owned.as_str());
    let Some(v) = vfs::vops::parse_u64_dec(trimmed.as_bytes()) else { return Err(EINVAL); };
    if v >= MAX_ZRAM_DEVS as u64 {
        return Err(EINVAL);
    }
    let id = v as u32;
    {
        let mut map = ZRAM_DEVS.lock_irqsave();
        ensure_dev0(&mut map);
        let Some(st) = map.get(&id) else { return Err(ENODEV); };
        if st.disksize > 0 || st.active_swap {
            return Err(EBUSY);
        }
        map.remove(&id);
    }
    let ns = crate::storage::ns();
    let dn = zram_devnode(id);
    let _ = ns.unlink(ns.root(), &dn);
    ns.unregister_chrdev(mkdev(ZRAM_MAJOR, id) | 0x8000_0000);
    let fs = zram_block_fs();
    crate::usermm::evict_file_cache(&fs, ZRAM_INO_BASE + id as Ino, 0, u64::MAX);
    let dp = zram_devpath(id);
    crate::devmodel::unregister_device(&dp);
    Ok(raw.len())
}

pub fn get_disksize_id(id: u32) -> u64 {
    let mut map = ZRAM_DEVS.lock_irqsave();
    ensure_dev0(&mut map);
    match map.get(&id) {
        Some(s) => s.disksize,
        None => 0,
    }
}

fn push_u64_nl(v: u64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

pub fn sysfs_attr_read(id: u32, kind: u8) -> String {
    let mut map = ZRAM_DEVS.lock_irqsave();
    ensure_dev0(&mut map);
    let Some(g) = map.get(&id) else {
        return if kind == 6 { String::from("0 0 0 0 0 0 0 0 0\n") } else { String::new() };
    };
    match kind {
        0 => String::from(format_comp_algo(g.comp_algo)),
        1 => push_u64_nl(g.mem_limit),
        2 => push_u64_nl(g.mem_used_max),
        3 => {
            let mut s = String::new();
            vfs::vops::push_dec_u64(&mut s, g.failed_reads);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.failed_writes);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.invalid_io);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.notify_free);
            s.push('\n');
            s
        }
        4 => {
            let mut s = String::new();
            s.push_str("reads=");
            vfs::vops::push_dec_u64(&mut s, g.reads);
            s.push_str(" writes=");
            vfs::vops::push_dec_u64(&mut s, g.writes);
            s.push_str(" pages=");
            vfs::vops::push_dec_u64(&mut s, g.pages.len() as u64);
            s.push_str(" compr=");
            vfs::vops::push_dec_u64(&mut s, g.compr_bytes);
            s.push_str(" same=");
            vfs::vops::push_dec_u64(&mut s, g.same_pages);
            s.push_str(" huge=");
            vfs::vops::push_dec_u64(&mut s, g.huge_pages);
            s.push('\n');
            s
        }
        5 => String::from(if g.disksize > 0 { "1\n" } else { "0\n" }),
        6 => {
            let aligned_ds = align_down_page_u64(g.disksize);
            let nr_pages = (aligned_ds / PAGE_SZ_U64) as usize;
            let stored = zram_usize_min(g.pages.len(), nr_pages);
            let (orig, comp, mem_used) = zram_mm_stat_calc(stored, g.compr_bytes, aligned_ds);
            let mut s = String::new();
            vfs::vops::push_dec_u64(&mut s, orig);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, comp);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, mem_used);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.mem_limit);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.mem_used_max);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.same_pages);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.pages_compacted);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.huge_pages);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, g.huge_pages_since);
            s.push('\n');
            s
        }
        _ => String::new(),
    }
}

pub fn sysfs_attr_write(id: u32, kind: u8, raw: &[u8]) -> vfs::Result<usize> {
    if !perm::has(perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    match kind {
        0 => {
            let Some(algo) = parse_comp_algo(raw) else { return Err(EINVAL); };
            let mut map = ZRAM_DEVS.lock_irqsave();
            ensure_dev0(&mut map);
            let Some(g) = map.get_mut(&id) else { return Err(ENODEV); };
            if g.disksize > 0 {
                return Err(EBUSY);
            }
            g.comp_algo = algo;
            Ok(raw.len())
        }
        1 => {
            let sz = parse_size_bytes(raw)?;
            let mut map = ZRAM_DEVS.lock_irqsave();
            ensure_dev0(&mut map);
            let Some(g) = map.get_mut(&id) else { return Err(ENODEV); };
            g.mem_limit = sz;
            Ok(raw.len())
        }
        2 => {
            let Ok(s_owned) = vfs::vops::bytes_slice_to_utf8_string(raw) else { return Err(EINVAL); };
            if !vfs::vops::str_eq(vfs::vops::str_trim(s_owned.as_str()), "0") {
                return Err(EINVAL);
            }
            let mut map = ZRAM_DEVS.lock_irqsave();
            ensure_dev0(&mut map);
            let Some(g) = map.get_mut(&id) else { return Err(ENODEV); };
            let aligned_ds = align_down_page_u64(g.disksize);
            let nr_pages = (aligned_ds / PAGE_SZ_U64) as usize;
            g.mem_used_max = zram_mm_stat_calc(zram_usize_min(g.pages.len(), nr_pages), g.compr_bytes, aligned_ds).2;
            Ok(raw.len())
        }
        3 => {
            parse_reset_flag(raw)?;
            let mut map = ZRAM_DEVS.lock_irqsave();
            ensure_dev0(&mut map);
            let Some(g) = map.get_mut(&id) else { return Err(ENODEV); };
            let pg_keys = vfs::vops::btree_keys(&g.pages);
            let mut same_zero: Vec<u64> = Vec::new();
            let mut pki: usize = 0;
            while pki < pg_keys.len()
                invariant 0 <= pki <= pg_keys@.len(),
                decreases pg_keys@.len() - pki,
            {
                let pg = pg_keys[pki];
                if let Some(ZramSlot::Same(0)) = g.pages.get(&pg) {
                    same_zero.push(pg);
                }
                pki += 1;
            }
            let compacted = same_zero.len() as u64;
            let mut si: usize = 0;
            while si < same_zero.len()
                invariant 0 <= si <= same_zero@.len(),
                decreases same_zero@.len() - si,
            {
                let _ = g.free_slot(same_zero[si]);
                si += 1;
            }
            g.pages_compacted = g.pages_compacted.saturating_add(compacted);
            Ok(raw.len())
        }
        4 => {
            if !vfs::vops::is_valid_utf8(raw) { return Err(EINVAL); }
            let sz = parse_size_bytes(raw)?;
            {
                let mut map = ZRAM_DEVS.lock_irqsave();
                ensure_dev0(&mut map);
                let Some(g) = map.get_mut(&id) else { return Err(ENODEV); };
                if !can_set_disksize(g.active_swap, g.disksize, sz) {
                    return Err(EBUSY);
                }
                g.disksize = sz;
                if sz == 0 {
                    g.reset_fields();
                }
            }
            if sz == 0 {
                let fs = zram_block_fs();
                crate::usermm::evict_file_cache(&fs, ZRAM_INO_BASE + id as Ino, 0, u64::MAX);
            }
            Ok(raw.len())
        }
        5 => {
            if !vfs::vops::is_valid_utf8(raw) { return Err(EINVAL); }
            parse_reset_flag(raw)?;
            {
                let mut map = ZRAM_DEVS.lock_irqsave();
                ensure_dev0(&mut map);
                let Some(g) = map.get_mut(&id) else { return Err(ENODEV); };
                if g.active_swap { return Err(EBUSY); }
                g.disksize = 0;
                g.reset_fields();
            }
            let fs = zram_block_fs();
            crate::usermm::evict_file_cache(&fs, ZRAM_INO_BASE + id as Ino, 0, u64::MAX);
            Ok(raw.len())
        }
        _ => Err(EINVAL),
    }
}

const ZRAM_INO_BASE: Ino = 100;

struct ZramBlockFs {
    sb_id: usize,
}

impl ZramBlockFs {
    fn new() -> Self {
        Self { sb_id: vfs::alloc_sb_id() }
    }
}

impl FileSystem for ZramBlockFs {
    fn name(&self) -> &'static str { "zram" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { 1 }
    fn getattr(&self, ino: Ino) -> vfs::Result<vfs::Attr> {
        if ino < ZRAM_INO_BASE { return Err(ENOENT); }
        let id = (ino - ZRAM_INO_BASE) as u32;
        let mut map = ZRAM_DEVS.lock_irqsave();
        ensure_dev0(&mut map);
        let Some(g) = map.get(&id) else { return Err(ENOENT); };
        let sz = g.disksize;
        Ok(vfs::Attr {
            ino,
            mode: S_IFREG | 0o660,
            nlink: 1,
            uid: 0,
            gid: 0,
            rdev: mkdev(ZRAM_MAJOR, id),
            size: sz,
            blocks: sz / 512,
            blksize: PAGE_SZ as u32,
            atime: 0,
            mtime: 0,
            ctime: 0,
        })
    }
    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        if ino < ZRAM_INO_BASE { return Err(ENOENT); }
        zram_rw_io_id((ino - ZRAM_INO_BASE) as u32, off, Some(buf), None)
    }
    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        if ino < ZRAM_INO_BASE { return Err(ENOENT); }
        zram_rw_io_id((ino - ZRAM_INO_BASE) as u32, off, None, Some(buf))
    }
}

exec static ZRAM_FS_CLASS: LockClass = LockClass::new("zram_block_fs");
exec static ZRAM_BLOCK_FS: SpinLock<Option<vfs::FsHandle>> = SpinLock::new(&ZRAM_FS_CLASS, None);

fn zram_block_fs() -> vfs::FsHandle {
    let mut g = ZRAM_BLOCK_FS.lock_irqsave();
    if let Some(ref fs) = *g {
        return fs.clone();
    }
    let fs = vfs::FsHandle::new(Arc::new(ZramBlockFs::new()));
    *g = Some(fs.clone());
    fs
}

pub fn mmap_file_ref(id: u32, path: String) -> vfs::Result<Arc<crate::usermm::FileRef>> {
    let found = {
        let mut map = ZRAM_DEVS.lock_irqsave();
        ensure_dev0(&mut map);
        map.contains_key(&id)
    };
    if !found {
        return Err(ENODEV);
    }
    let fs = zram_block_fs();
    Ok(crate::usermm::FileRef::new(fs, ZRAM_INO_BASE + id as Ino, 0, path, true))
}

pub fn stats_for_diskstats() -> Vec<(u32, u64, u64, u64, u64)> {
    let mut map = ZRAM_DEVS.lock_irqsave();
    ensure_dev0(&mut map);
    let mut out = Vec::new();
    let ids = vfs::vops::btree_keys(&*map);
    let mut ii: usize = 0;
    while ii < ids.len()
        invariant 0 <= ii <= ids@.len(),
        decreases ids@.len() - ii,
    {
        let id = ids[ii];
        if let Some(g) = map.get(&id) {
            if g.disksize > 0 {
                out.push((id, g.reads, g.read_sectors, g.writes, g.write_sectors));
            }
        }
        ii += 1;
    }
    out
}

pub fn zram_rw_io_id(id: u32, off: u64, out: Option<&mut [u8]>, src: Option<&[u8]>) -> vfs::Result<usize> {
    if let Some(buf) = out {
        let mut map = ZRAM_DEVS.lock_irqsave();
        ensure_dev0(&mut map);
        let Some(g) = map.get_mut(&id) else { return Err(ENXIO); };
        if off >= g.disksize {
            g.invalid_io = g.invalid_io.saturating_add(1);
            return Ok(0);
        }
        let aligned_ds = align_down_page_u64(g.disksize);
        if off >= aligned_ds {
            g.invalid_io = g.invalid_io.saturating_add(1);
            return Ok(0);
        }
        let n = zram_rw_len(aligned_ds, off, buf.len());
        let mut done: usize = 0;
        let mut scratch = [0u8; PAGE_SZ];
        while done < n
            invariant
                0 <= done <= n <= buf@.len(),
                spec_page_aligned(aligned_ds),
                off < aligned_ds,
                (n as u64) <= aligned_ds - off,
            decreases n - done,
        {
            let step = zram_page_step(aligned_ds, off, done, n);
            match g.pages.get(&step.pg) {
                Some(slot) => {
                    if !slot.decompress(&mut scratch) {
                        g.failed_reads = g.failed_reads.saturating_add(1);
                        return Err(EIO);
                    }
                    vfs::vops::slice_copy(&mut buf[done..done + step.chunk], &scratch[step.po..step.po + step.chunk]);
                }
                None => vfs::vops::slice_fill(&mut buf[done..done + step.chunk], 0),
            }
            done += step.chunk;
        }
        g.reads = g.reads.saturating_add(1);
        g.read_sectors = g.read_sectors.saturating_add((n as u64 + 511) / 512);
        return Ok(n);
    }

    let empty_src: &[u8] = &[];
    let buf = match src {
        Some(s) => s,
        None => empty_src,
    };
    let mut map = ZRAM_DEVS.lock_irqsave();
    ensure_dev0(&mut map);
    let Some(g) = map.get_mut(&id) else { return Err(ENXIO); };
    if off >= g.disksize {
        g.invalid_io = g.invalid_io.saturating_add(1);
        return Err(ENOSPC);
    }
    let aligned_ds = align_down_page_u64(g.disksize);
    if off >= aligned_ds {
        g.invalid_io = g.invalid_io.saturating_add(1);
        return Err(ENOSPC);
    }
    let n = zram_rw_len(aligned_ds, off, buf.len());
    let mut done: usize = 0;
    let mut page_buf = [0u8; PAGE_SZ];
    while done < n
        invariant
            0 <= done <= n <= buf@.len(),
            spec_page_aligned(aligned_ds),
            off < aligned_ds,
            (n as u64) <= aligned_ds - off,
        decreases n - done,
    {
        let step = zram_page_step(aligned_ds, off, done, n);
        if step.chunk == PAGE_SZ && step.po == 0 {
            vfs::vops::slice_copy(&mut page_buf, &buf[done..done + PAGE_SZ]);
        } else {
            match g.pages.get(&step.pg) {
                Some(slot) => {
                    if !slot.decompress(&mut page_buf) {
                        g.failed_writes = g.failed_writes.saturating_add(1);
                        return Err(EIO);
                    }
                }
                None => vfs::vops::slice_fill(&mut page_buf, 0),
            }
            vfs::vops::slice_copy(&mut page_buf[step.po..step.po + step.chunk], &buf[done..done + step.chunk]);
        }
        g.store_page(step.pg, &page_buf)?;
        done += step.chunk;
    }
    g.writes = g.writes.saturating_add(1);
    g.write_sectors = g.write_sectors.saturating_add((n as u64 + 511) / 512);
    Ok(n)
}

pub struct ZramUnit(pub u32);

impl CharDeviceNode for ZramUnit {}

impl CharDevice for ZramUnit {
    fn read(&self, off: u64, buf: &mut [u8], _: bool) -> vfs::Result<usize> {
        zram_rw_io_id(self.0, off, Some(buf), None)
    }

    fn write(&self, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        zram_rw_io_id(self.0, off, None, Some(buf))
    }

    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(get_disksize_id(self.0)) }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        const BLKGETSIZE64: u32 = 0x8008_1272;
        const BLKGETSIZE: u32 = 0x1260;
        const BLKSSZGET: u32 = 0x1268;
        const BLKBSZGET: u32 = 0x8008_1270;
        const BLKPBSZGET: u32 = 0x127b;
        const BLKFLSBUF: u32 = 0x1261;
        const BLKDISCARD: u32 = 0x1277;
        const BLKZEROOUT: u32 = 0x127f;
        let sz = get_disksize_id(self.0);
        let aligned = align_down_page_u64(sz);
        match cmd {
            BLKGETSIZE64 => zram_write_val_zero(arg, &sz),
            BLKGETSIZE => zram_write_val_zero(arg, &zram_disksize_sectors(aligned)),
            BLKSSZGET => zram_write_val_zero(arg, &(PAGE_SZ as i32)),
            BLKBSZGET => zram_write_val_zero(arg, &(PAGE_SZ as u64)),
            BLKPBSZGET => zram_write_val_zero(arg, &(PAGE_SZ as u32)),
            BLKFLSBUF => Ok(0),
            BLKDISCARD | BLKZEROOUT => {
                let range: [u64; 2] = zram_read_val(arg)?;
                let (start, len, zero_edges) = (range[0], range[1], cmd == BLKZEROOUT);
                let mut map = ZRAM_DEVS.lock_irqsave();
                ensure_dev0(&mut map);
                let Some(g) = map.get_mut(&self.0) else { return Err(ENXIO); };
                let aligned = align_down_page_u64(g.disksize);
                let Some(end) = start.checked_add(len) else { return Err(EINVAL) };
                if end > aligned {
                    return Err(EINVAL);
                }
                if len > 0 {
                    let rem = start % PAGE_SZ_U64;
                    let pg_full_start = if rem == 0 { start / PAGE_SZ_U64 } else { start / PAGE_SZ_U64 + 1 };
                    let pg_full_end = end / PAGE_SZ_U64;
                    if zero_edges && rem != 0 {
                        let pg = start / PAGE_SZ_U64;
                        let po = rem as usize;
                        let rem_u = if len > PAGE_SZ_U64 { PAGE_SZ } else { len as usize };
                        let chunk = zram_usize_min(PAGE_SZ - po, rem_u);
                        if let Some(slot) = g.pages.get(&pg).cloned() {
                            let mut pb = [0u8; PAGE_SZ];
                            if slot.decompress(&mut pb) {
                                vfs::vops::slice_fill(&mut pb[po..po + chunk], 0);
                                g.store_page(pg, &pb)?;
                            }
                        }
                    }
                    if pg_full_start < pg_full_end {
                        let mut pg = pg_full_start;
                        while pg < pg_full_end
                            invariant pg <= pg_full_end,
                            decreases pg_full_end - pg,
                        {
                            let _ = g.free_slot(pg);
                            pg += 1;
                        }
                    }
                    if zero_edges && end % PAGE_SZ_U64 != 0 && end / PAGE_SZ_U64 >= pg_full_start {
                        let pg = end / PAGE_SZ_U64;
                        let tail = (end % PAGE_SZ_U64) as usize;
                        if let Some(slot) = g.pages.get(&pg).cloned() {
                            let mut pb = [0u8; PAGE_SZ];
                            if slot.decompress(&mut pb) {
                                vfs::vops::slice_fill(&mut pb[..tail], 0);
                                g.store_page(pg, &pb)?;
                            }
                        }
                    }
                }
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

pub struct ZramDev;

impl CharDeviceNode for ZramDev {}

impl CharDevice for ZramDev {
    fn read(&self, off: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        ZramUnit(0).read(off, buf, nonblock)
    }

    fn write(&self, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        ZramUnit(0).write(off, buf)
    }

    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(get_disksize_id(0)) }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        ZramUnit(0).ioctl(cmd, arg)
    }
}

// ---- swapon / swapoff / /proc/swaps ----------------------------------------------------

#[derive(Clone)]
enum SwapBackend {
    Zram(u32),
    File(vfs::FsHandle, Ino),
    Blk(usize),
}

#[derive(Clone)]
struct SwapArea {
    id: u16,
    path: String,
    kind: &'static str,
    size_kb: u64,
    used_kb: u64,
    prio: i32,
    #[allow(dead_code)]
    is_zram: bool,
    backend: SwapBackend,
    max_slots: u64,
    next_slot: u64,
    free_slots: Vec<u64>,
    stopping: bool,
}

pub trait SwapoffHook: Send + Sync {
    fn migrate(&self, swap_id: u16) -> Result<(), i32>;
}

exec static SWAPS_CLASS: LockClass = LockClass::new("swaps");
exec static SWAPS: SpinLock<Vec<SwapArea>> = SpinLock::new(&SWAPS_CLASS, Vec::new());
exec static NEXT_SWAP_ID: AtomicU16Cell = AtomicU16Cell::new(1);
pub exec static SWAPOFF_HOOK: SpinLock<Option<&'static dyn SwapoffHook>> = SpinLock::new(&SWAPS_CLASS, None);

fn swap_u64_vec_contains(v: &Vec<u64>, x: u64) -> bool {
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

fn swap_find_idx_by_id(sw: &Vec<SwapArea>, area_id: u16) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < sw@.len(),
{
    let mut i: usize = 0;
    while i < sw.len()
        invariant 0 <= i <= sw@.len(),
        decreases sw@.len() - i,
    {
        if sw[i].id == area_id { return Some(i); }
        i += 1;
    }
    None
}

fn swap_find_idx_by_path(sw: &Vec<SwapArea>, canon: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < sw@.len(),
{
    let mut i: usize = 0;
    while i < sw.len()
        invariant 0 <= i <= sw@.len(),
        decreases sw@.len() - i,
    {
        if vfs::vops::str_eq(sw[i].path.as_str(), canon) { return Some(i); }
        i += 1;
    }
    None
}

pub fn sys_swapon(path_ptr: u64, flags: u32) -> Result<i64, i32> {
    if !perm::has(perm::CAP_SYS_ADMIN) { return Err(EPERM); }
    let raw_path = read_cstr(path_ptr, 4096)?;
    if raw_path.is_empty() { return Err(ENOENT); }
    let v = crate::storage::ns();
    let cwd = match crate::process::current_process() {
        Some(p) => p.fs.lock_irqsave().cwd,
        None => v.root(),
    };
    let loc = v.resolve(cwd, &raw_path, true)?;
    let canon = match v.path_of(loc) {
        Ok(p) => p,
        Err(_) => raw_path.clone(),
    };
    let attr = v.stat(loc)?;
    let mut hdr = [0u8; PAGE_SZ];
    let (kind, dev_bytes, zram_id, backend) = match attr.mode & S_IFMT {
        S_IFBLK => {
            let maj = dev_major(attr.rdev);
            if maj == ZRAM_MAJOR {
                let zid = dev_minor(attr.rdev);
                let dsz = get_disksize_id(zid);
                if dsz < PAGE_SZ as u64 * 2 { return Err(EINVAL); }
                zram_rw_io_id(zid, 0, Some(&mut hdr), None)?;
                ("partition", dsz, Some(zid), SwapBackend::Zram(zid))
            } else if maj == VIRTBLK_MAJOR {
                let idx = (dev_minor(attr.rdev) / 16) as usize;
                let disks = crate::virtio_blk::disks();
                if idx >= disks.len() { return Err(ENXIO); }
                let disk = disks[idx].clone();
                let dsz = disk.capacity.saturating_mul(SECTOR_SZ_U64);
                if dsz < PAGE_SZ as u64 * 2 { return Err(EINVAL); }
                if ext4::Disk::read_at(&crate::virtio_blk::BlkDisk(disk), 0, &mut hdr).is_err() {
                    return Err(EIO);
                }
                ("partition", dsz, None, SwapBackend::Blk(idx))
            } else {
                return Err(ENODEV);
            }
        }
        S_IFREG => {
            if attr.size < PAGE_SZ as u64 * 2 { return Err(EINVAL); }
            let fs = v.fs(loc);
            let n = fs.read(loc.ino, 0, &mut hdr)?;
            if n < PAGE_SZ { return Err(EINVAL); }
            ("file", attr.size, None, SwapBackend::File(fs, loc.ino))
        }
        _ => return Err(EINVAL),
    };
    let info = parse_swap_header(&hdr, dev_bytes)?;
    let size_kb = info.size_kb;
    let max_slots = zram_u64_max(size_kb / 4, 1);

    let mut swg = SWAPS.lock_irqsave();
    let sw = swg.borrow_mut();
    if swap_find_idx_by_path(sw, &canon).is_some() { return Err(EBUSY); }
    let mut min_neg: i32 = -1;
    let mut has_neg = false;
    let mut si: usize = 0;
    while si < sw.len()
        invariant 0 <= si <= sw@.len(),
        decreases sw@.len() - si,
    {
        let p = sw[si].prio;
        if p < 0 && (!has_neg || p < min_neg) {
            min_neg = p;
            has_neg = true;
        }
        si += 1;
    }
    let prio = calc_swap_prio(flags, min_neg);
    let raw_id = NEXT_SWAP_ID.fetch_add(1);
    let rem_id = raw_id % 16383;
    let id = if rem_id > 1 { rem_id } else { 1 };
    sw.push(SwapArea {
        id,
        path: canon,
        kind,
        size_kb,
        used_kb: 0,
        prio,
        is_zram: zram_id.is_some(),
        backend,
        max_slots,
        next_slot: 1,
        free_slots: Vec::new(),
        stopping: false,
    });
    vfs::vops::drop_val(swg);
    if let Some(zid) = zram_id {
        let mut map = ZRAM_DEVS.lock_irqsave();
        if let Some(g) = map.get_mut(&zid) {
            g.active_swap = true;
        }
    }
    Ok(0)
}

pub fn sys_swapoff(path_ptr: u64) -> Result<i64, i32> {
    if !perm::has(perm::CAP_SYS_ADMIN) { return Err(EPERM); }
    let raw_path = read_cstr(path_ptr, 4096)?;
    if raw_path.is_empty() { return Err(ENOENT); }
    let v = crate::storage::ns();
    let cwd = match crate::process::current_process() {
        Some(p) => p.fs.lock_irqsave().cwd,
        None => v.root(),
    };
    let loc = v.resolve(cwd, &raw_path, true)?;
    let canon = match v.path_of(loc) {
        Ok(p) => p,
        Err(_) => raw_path,
    };
    let (target_id, has_used) = {
        let mut swg = SWAPS.lock_irqsave();
        let sw = swg.borrow_mut();
        let Some(pos) = swap_find_idx_by_path(sw, &canon) else { return Err(EINVAL) };
        sw[pos].stopping = true;
        (sw[pos].id, sw[pos].used_kb > 0)
    };
    if has_used {
        let cb = *SWAPOFF_HOOK.lock_irqsave();
        if let Some(f) = cb {
            if let Err(e) = f.migrate(target_id) {
                let mut swg = SWAPS.lock_irqsave();
                let sw = swg.borrow_mut();
                if let Some(pos) = swap_find_idx_by_id(sw, target_id) {
                    sw[pos].stopping = false;
                }
                return Err(e);
            }
        }
    }
    let removed = {
        let mut swg = SWAPS.lock_irqsave();
        let sw = swg.borrow_mut();
        let Some(pos) = swap_find_idx_by_path(sw, &canon) else { return Err(EINVAL) };
        if sw[pos].used_kb > 0 {
            sw[pos].stopping = false;
            return Err(EBUSY);
        }
        sw.remove(pos)
    };
    if let SwapBackend::Zram(zid) = removed.backend {
        let swg = SWAPS.lock_irqsave();
        let sw = swg.borrow();
        let mut still_zram = false;
        let mut si: usize = 0;
        while si < sw.len()
            invariant 0 <= si <= sw@.len(),
            decreases sw@.len() - si,
        {
            if let SwapBackend::Zram(x) = sw[si].backend {
                if x == zid {
                    still_zram = true;
                    break;
                }
            }
            si += 1;
        }
        vfs::vops::drop_val(swg);
        if !still_zram {
            if let Some(g) = ZRAM_DEVS.lock_irqsave().get_mut(&zid) {
                g.active_swap = false;
            }
        }
    }
    Ok(0)
}

fn push_padded_str(out: &mut String, s: &str, width: usize) {
    out.push_str(s);
    let mut pad = s.len();
    while pad < width
        decreases width - pad,
    {
        out.push(' ');
        pad += 1;
    }
}

fn push_padded_u64(out: &mut String, v: u64, width: usize) {
    let start = out.as_str().len();
    vfs::vops::push_dec_u64(out, v);
    let cur = out.as_str().len();
    let written = if cur >= start { cur - start } else { 0 };
    let mut pad = written;
    while pad < width
        decreases width - pad,
    {
        out.push(' ');
        pad += 1;
    }
}

pub fn proc_swaps() -> String {
    let swg = SWAPS.lock_irqsave();
    let sw = swg.borrow();
    let mut s = String::from("Filename\t\t\t\tType\t\tSize\t\tUsed\t\tPriority\n");
    let mut i: usize = 0;
    while i < sw.len()
        invariant 0 <= i <= sw@.len(),
        decreases sw@.len() - i,
    {
        let a = &sw[i];
        push_padded_str(&mut s, a.path.as_str(), 40);
        push_padded_str(&mut s, a.kind, 16);
        push_padded_u64(&mut s, a.size_kb, 16);
        push_padded_u64(&mut s, a.used_kb, 16);
        vfs::vops::push_dec_i64(&mut s, a.prio as i64);
        s.push('\n');
        i += 1;
    }
    s
}

pub fn swap_totals_kb() -> (u64, u64) {
    let swg = SWAPS.lock_irqsave();
    let sw = swg.borrow();
    let mut total: u64 = 0;
    let mut used: u64 = 0;
    let mut i: usize = 0;
    while i < sw.len()
        invariant 0 <= i <= sw@.len(),
        decreases sw@.len() - i,
    {
        total = total.saturating_add(sw[i].size_kb);
        used = used.saturating_add(sw[i].used_kb);
        i += 1;
    }
    (total, total.saturating_sub(used))
}

exec static ZSWAP_EN_CLASS: LockClass = LockClass::new("zswap_en");
exec static ZSWAP_ENABLED: SpinLock<bool> = SpinLock::new(&ZSWAP_EN_CLASS, false);

pub fn zswap_enabled_read() -> String {
    if *ZSWAP_ENABLED.lock_irqsave() {
        String::from("Y\n")
    } else {
        String::from("N\n")
    }
}

pub fn zswap_enabled_write(b: &[u8]) -> vfs::Result<usize> {
    if !perm::has(perm::CAP_SYS_ADMIN) { return Err(EPERM); }
    if !vfs::vops::is_valid_utf8(b) { return Err(EINVAL); }
    let en = parse_zswap_enabled(b)?;
    *ZSWAP_ENABLED.lock_irqsave() = en;
    Ok(b.len())
}

/// Swap out one 4 KiB page to the highest-priority active swap area (zram compressed or backing store).
/// Returns an encoded non-present swap PTE on success.
pub fn swap_alloc_out(page: &[u8; PAGE_SZ]) -> Option<u64> {
    let (area_id, slot, backend) = {
        let mut swg = SWAPS.lock_irqsave();
        let sw = swg.borrow_mut();
        let mut best_opt: Option<usize> = None;
        let mut best_prio: i32 = 0;
        let mut i: usize = 0;
        while i < sw.len()
            invariant
                0 <= i <= sw@.len(),
                best_opt.is_some() ==> best_opt.unwrap() < sw@.len(),
            decreases sw@.len() - i,
        {
            let a = &sw[i];
            if !a.stopping && a.used_kb < a.size_kb && (!a.free_slots.is_empty() || a.next_slot <= a.max_slots) {
                if best_opt.is_none() || a.prio >= best_prio {
                    best_opt = Some(i);
                    best_prio = a.prio;
                }
            }
            i += 1;
        }
        let Some(best_idx) = best_opt else { return None; };
        let a = &mut sw[best_idx];
        let slot = if let Some(s) = a.free_slots.pop() {
            s
        } else {
            let s = a.next_slot;
            a.next_slot = a.next_slot.saturating_add(1);
            s
        };
        a.used_kb = a.used_kb.saturating_add(4);
        (a.id, slot, a.backend.clone())
    };
    let ok = match backend {
        SwapBackend::Zram(zid) => {
            let mut map = ZRAM_DEVS.lock_irqsave();
            ensure_dev0(&mut map);
            if let Some(z) = map.get_mut(&zid) {
                match slot.checked_mul(PAGE_SZ_U64) {
                    Some(off) if off < z.disksize => z.store_page(slot, page).is_ok(),
                    _ => false,
                }
            } else {
                false
            }
        }
        SwapBackend::File(fs, ino) => match slot.checked_mul(PAGE_SZ_U64) {
            Some(off) => match fs.write(ino, off, page) {
                Ok(n) => n == PAGE_SZ,
                Err(_) => false,
            },
            None => false,
        },
        SwapBackend::Blk(idx) => {
            let disks = crate::virtio_blk::disks();
            if idx < disks.len() {
                match slot.checked_mul(PAGE_SZ_U64) {
                    Some(off) => ext4::Disk::write_at(&crate::virtio_blk::BlkDisk(disks[idx].clone()), off, page).is_ok(),
                    None => false,
                }
            } else {
                false
            }
        }
    };
    if !ok {
        let mut swg = SWAPS.lock_irqsave();
        let sw = swg.borrow_mut();
        if let Some(i) = swap_find_idx_by_id(sw, area_id) {
            sw[i].free_slots.push(slot);
            sw[i].used_kb = sw[i].used_kb.saturating_sub(4);
        }
        return None;
    }
    Some(crate::usermm::encode_swap_pte(area_id, slot))
}

/// Read (when `dst` is `Some`) and/or release (when `release_slot` is `true`)
/// a swap slot referenced by an encoded non-present swap PTE.
pub fn swap_slot_io(pte: u64, dst: Option<&mut [u8; PAGE_SZ]>, release_slot: bool) -> bool {
    let Some((area_id, slot)) = crate::usermm::decode_swap_pte(pte) else {
        return false;
    };
    let backend = {
        let swg = SWAPS.lock_irqsave();
        let sw = swg.borrow();
        let Some(pos) = swap_find_idx_by_id(sw, area_id) else {
            return false;
        };
        sw[pos].backend.clone()
    };
    let mut ok = true;
    if let Some(buf) = dst {
        ok = match &backend {
            SwapBackend::Zram(zid) => {
                let mut map = ZRAM_DEVS.lock_irqsave();
                ensure_dev0(&mut map);
                let slot_opt = match map.get(zid) {
                    Some(z) => z.pages.get(&slot),
                    None => None,
                };
                match slot_opt {
                    Some(s) => s.decompress(buf),
                    None => {
                        vfs::vops::slice_fill(buf, 0);
                        true
                    }
                }
            }
            SwapBackend::File(fs, ino) => match slot.checked_mul(PAGE_SZ_U64) {
                Some(off) => match fs.read(*ino, off, buf) {
                    Ok(n) => n == PAGE_SZ,
                    Err(_) => false,
                },
                None => false,
            },
            SwapBackend::Blk(idx) => {
                let disks = crate::virtio_blk::disks();
                if *idx < disks.len() {
                    match slot.checked_mul(PAGE_SZ_U64) {
                        Some(off) => ext4::Disk::read_at(&crate::virtio_blk::BlkDisk(disks[*idx].clone()), off, buf).is_ok(),
                        None => false,
                    }
                } else {
                    false
                }
            }
        };
    }
    if ok && release_slot {
        let zram_id = {
            let mut swg = SWAPS.lock_irqsave();
            let sw = swg.borrow_mut();
            if let Some(pos) = swap_find_idx_by_id(sw, area_id) {
                if !swap_u64_vec_contains(&sw[pos].free_slots, slot) {
                    sw[pos].free_slots.push(slot);
                    sw[pos].used_kb = sw[pos].used_kb.saturating_sub(4);
                }
                match sw[pos].backend {
                    SwapBackend::Zram(zid) => Some(zid),
                    _ => None,
                }
            } else {
                None
            }
        };
        if let Some(zid) = zram_id {
            if let Some(z) = ZRAM_DEVS.lock_irqsave().get_mut(&zid) {
                let _ = z.free_slot(slot);
            }
        }
    }
    ok
}

} // verus!
