// SPDX-License-Identifier: Apache-2.0
//! M5, Lane B: the namespace the kernel boots into. A ramfs root, the
//! initramfs unpacked into it, /proc and /sys skeletons, and the virtio disk
//! mounted at /mnt/disk -- the same path and the same disk.ext4 the C
//! kernel's boot suite uses.
extern crate alloc;
use crate::console::KLine;
use crate::virtio_blk::VirtioBlk;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::{ramfs::RamFs, synthfs::SynthFs, Attr, DirEntry, FileSystem, Ino, SetAttr, StatFs, Vfs, S_IFDIR, S_IFLNK, S_IFREG};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub use image_io::storage::*;

fn fmt_pci_bdf(d: &crate::pci::Dev) -> String {
    let mut s = String::from("0000:");
    vfs::vops::push_hex_u64_padded(&mut s, d.bus as u64, 2, false);
    s.push(':');
    vfs::vops::push_hex_u64_padded(&mut s, d.slot as u64, 2, false);
    s.push('.');
    vfs::vops::push_dec_u64(&mut s, d.func as u64);
    s
}

fn fmt_pci_devpath(d: &crate::pci::Dev) -> String {
    let bdf = fmt_pci_bdf(d);
    if d.bus == 0 {
        fmt_concat2("devices/pci0000:00/", bdf.as_str())
    } else {
        let mut s = String::from("devices/pci0000:00/bus");
        vfs::vops::push_hex_u64_padded(&mut s, d.bus as u64, 2, false);
        s.push('/');
        s.push_str(bdf.as_str());
        s
    }
}

fn fmt_pci_modalias(v: u16, dv: u16, sv: u16, sd: u16, c: u32) -> String {
    let mut s = String::from("pci:v");
    vfs::vops::push_hex_u64_padded(&mut s, v as u64, 8, true);
    s.push('d');
    vfs::vops::push_hex_u64_padded(&mut s, dv as u64, 8, true);
    s.push_str("sv");
    vfs::vops::push_hex_u64_padded(&mut s, sv as u64, 8, true);
    s.push_str("sd");
    vfs::vops::push_hex_u64_padded(&mut s, sd as u64, 8, true);
    s.push_str("bc");
    vfs::vops::push_hex_u64_padded(&mut s, ((c >> 16) & 0xff) as u64, 2, true);
    s.push_str("sc");
    vfs::vops::push_hex_u64_padded(&mut s, ((c >> 8) & 0xff) as u64, 2, true);
    s.push('i');
    vfs::vops::push_hex_u64_padded(&mut s, (c & 0xff) as u64, 2, true);
    s
}

fn fmt_virtio_modalias(vid: u32) -> String {
    let mut s = String::from("virtio:d");
    vfs::vops::push_hex_u64_padded(&mut s, vid as u64, 8, true);
    s.push('v');
    vfs::vops::push_hex_u64_padded(&mut s, 0x554d4551u64, 8, true);
    s
}

fn fmt_vd_name(disk_idx: usize) -> String {
    let mut s = String::from("vd");
    if disk_idx < 26 {
        s.push((b'a' + (disk_idx as u8)) as char);
    } else {
        s.push('?');
    }
    s
}

fn fmt_vd_part_name(disk_idx: usize, part: u32) -> String {
    let mut s = fmt_vd_name(disk_idx);
    if part != 0 {
        vfs::vops::push_dec_u64(&mut s, part as u64);
    }
    s
}

fn fmt_dev_colon(maj: u32, min: u32) -> String {
    let mut s = fmt_u64(maj as u64);
    s.push(':');
    vfs::vops::push_dec_u64(&mut s, min as u64);
    s
}

fn fmt_dev_colon_nl(maj: u32, min: u32) -> String {
    let mut s = fmt_dev_colon(maj, min);
    s.push('\n');
    s
}

fn push_kv_str_nl(out: &mut String, k: &str, v: &str) {
    out.push_str(k);
    out.push('=');
    out.push_str(v);
    out.push('\n');
}

fn push_kv_u64_nl(out: &mut String, k: &str, v: u64) {
    out.push_str(k);
    out.push('=');
    vfs::vops::push_dec_u64(out, v);
    out.push('\n');
}

fn log_line(msg: &str) {
    let mut kl = KLine::new();
    kl.push_str(msg);
    kl.print_line();
}

fn log_prefix_u64(pfx: &str, val: u64, sfx: &str) {
    let mut kl = KLine::new();
    kl.push_str(pfx);
    kl.push_dec_u64(val);
    kl.push_str(sfx);
    kl.print_line();
}

fn log_initramfs_unpacked(u: &vfs::cpio::Unpacked) {
    let mut kl = KLine::new();
    kl.push_str("Unpacking initramfs... ");
    kl.push_dec_u64(u.files as u64);
    kl.push_str(" files, ");
    kl.push_dec_u64(u.dirs as u64);
    kl.push_str(" dirs, ");
    kl.push_dec_u64(u.links as u64);
    kl.push_str(" symlinks, ");
    kl.push_dec_u64(u.nodes as u64);
    kl.push_str(" nodes, ");
    kl.push_dec_u64(u.bytes as u64);
    kl.push_str(" bytes");
    kl.print_line();
}

fn log_initramfs_err(err: i32) {
    let mut kl = KLine::new();
    kl.push_str("initramfs unpacking failed: errno ");
    let s = fmt_i32_nl(err);
    let sb = s.as_str().as_bytes();
    if sb.len() > 0 {
        if let Ok(t) = vfs::vops::bytes_slice_to_utf8_string(&sb[..sb.len() - 1]) {
            kl.push_str(t.as_str());
        }
    }
    kl.print_line();
}

fn sysfs_attr(ino: Ino, mode: u32, nlink: u32, size: u64) -> Attr {
    Attr {
        ino,
        mode,
        nlink,
        uid: 0,
        gid: 0,
        rdev: 0,
        size,
        blocks: 0,
        blksize: 4096,
        atime: 0,
        mtime: 0,
        ctime: 0,
    }
}

fn sysfs_ent(ino: Ino, name: String, dtype: u8) -> DirEntry {
    DirEntry { ino, name, dtype }
}

fn sysfs_dir_dots(dir: Ino, parent: Ino) -> Vec<DirEntry> {
    let mut v: Vec<DirEntry> = Vec::new();
    v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
    v.push(DirEntry { ino: parent, name: String::from(".."), dtype: 4 });
    v
}

fn read_hugetlb_pool(is_1g: bool) -> crate::usermm::HugetlbPool {
    match crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::Pool { is_1g, set_total: None, set_oc: None }) {
        Ok(hp) => hp,
        Err(_) => crate::usermm::HugetlbPool::new(),
    }
}

fn read_hugetlb_field(is_1g: bool, field: u8) -> String {
    let hp = read_hugetlb_pool(is_1g);
    let v = match field {
        0 => hp.total,
        1 => hp.free,
        2 => hp.resv,
        3 => hp.surp,
        _ => hp.nr_overcommit,
    };
    fmt_u64_nl(v)
}

fn write_hugetlb_pool(is_1g: bool, is_oc: bool, b: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(vfs::errno::EPERM);
    }
    let x = parse_trimmed_u64(b)?;
    let op = if is_oc {
        crate::usermm::HugetlbOp::Pool { is_1g, set_total: None, set_oc: Some(x) }
    } else {
        crate::usermm::HugetlbOp::Pool { is_1g, set_total: Some(x), set_oc: None }
    };
    crate::usermm::hugetlb_op(op)?;
    Ok(b.len())
}

fn write_u32_sysctl(v: &'static AtomicU32Cell, max: u32, b: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(vfs::errno::EPERM);
    }
    let x = parse_trimmed_u32(b)?;
    if !validate_u32_max(x, max) {
        return Err(vfs::errno::EINVAL);
    }
    v.store(x);
    Ok(b.len())
}

exec static NS_CLASS: LockClass = LockClass::new("namespace");
exec static BOOT_ID_CLASS: LockClass = LockClass::new("boot_id");
exec static PRINTK_CLASS: LockClass = LockClass::new("sysctl_printk");
exec static CORE_PATTERN_CLASS: LockClass = LockClass::new("sysctl_core_pattern");
exec static MODPROBE_CLASS: LockClass = LockClass::new("sysctl_modprobe");
pub exec static NR_OPEN: AtomicU32Cell = AtomicU32Cell::new(1_048_576);
exec static PRINTK_VAL: SpinLock<Option<String>> = SpinLock::new(&PRINTK_CLASS, None);
exec static CORE_PATTERN_VAL: SpinLock<Option<String>> = SpinLock::new(&CORE_PATTERN_CLASS, None);
exec static MODPROBE_VAL: SpinLock<Option<String>> = SpinLock::new(&MODPROBE_CLASS, None);

pub fn core_pattern() -> String {
    let cur = CORE_PATTERN_VAL.lock_irqsave().clone();
    let raw = match cur {
        Some(s) => s,
        None => String::from("core\n"),
    };
    match trim_crlf_bytes(raw.as_str().as_bytes()) {
        Ok(s) => s,
        Err(_) => String::from("core"),
    }
}

exec static BOOT_ID: SpinLock<Option<[u8; 16]>> = SpinLock::new(&BOOT_ID_CLASS, None);
pub exec static NS: SpinLock<Option<Arc<Vfs>>> = SpinLock::new(&NS_CLASS, None);
exec static MEMFD_RAM: SpinLock<Option<Arc<RamFs>>> = SpinLock::new(&NS_CLASS, None);
exec static MEMFD_MNT: AtomicUsizeCell = AtomicUsizeCell::new(usize::MAX);
exec static HUGETLB_RAM: SpinLock<Option<vfs::FsHandle>> = SpinLock::new(&NS_CLASS, None);
exec static HUGETLB_MNT: AtomicUsizeCell = AtomicUsizeCell::new(usize::MAX);
pub exec static PERF_EVENT_PARANOID: AtomicI32Cell = AtomicI32Cell::new(2);
pub exec static DISK: SpinLock<Option<Arc<VirtioBlk>>> = SpinLock::new(&NS_CLASS, None);
exec static DTB: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static INITRD: SpinLock<Option<(u64, u64)>> = SpinLock::new(&NS_CLASS, None);
exec static BOOTARGS: SpinLock<Option<&'static str>> = SpinLock::new(&NS_CLASS, None);
exec static INOTIFY_INST: AtomicU32Cell = AtomicU32Cell::new(128);
exec static INOTIFY_WATCH: AtomicU32Cell = AtomicU32Cell::new(65536);
exec static PIPE_USER_SOFT: AtomicU32Cell = AtomicU32Cell::new(16384);
exec static PIPE_USER_HARD: AtomicU32Cell = AtomicU32Cell::new(0);
exec static SYSRQ_ENABLE: AtomicU32Cell = AtomicU32Cell::new(1);
exec static MMAP_RND_BITS: AtomicU32Cell = AtomicU32Cell::new(28);
exec static MMAP_RND_COMPAT_BITS: AtomicU32Cell = AtomicU32Cell::new(11);
pub exec static MMAP_MIN_ADDR: AtomicU32Cell = AtomicU32Cell::new(65536);

pub fn set_boot_info(dtb: usize, initrd: Option<(u64, u64)>, bootargs: Option<&'static str>) {
    DTB.store(dtb);
    *INITRD.lock_irqsave() = initrd;
    *BOOTARGS.lock_irqsave() = bootargs;
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn init_ns() -> Arc<Vfs> {
    if let Some(v) = crate::sched::get_init_vfs() {
        return v;
    }
    match NS.lock_irqsave().clone() {
        Some(v) => v,
        None => crate::memory::fatal_halt("namespace"),
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn ns() -> Arc<Vfs> {
    if crate::sched::current_is_init_mnt_ns() {
        return init_ns();
    }
    if let Some(p) = crate::process::current_process() {
        let m_opt = p.ns.lock_irqsave().mnt.clone();
        if let Some(m) = m_opt {
            return m.vfs.clone();
        }
    }
    init_ns()
}

/// Non-blocking shrink across all live mounted filesystems in `NS`.
pub fn shrink_mounted_fs_caches(target_pages: usize) -> usize {
    if target_pages == 0 {
        return 0;
    }
    let v_opt = if let Some(v) = crate::sched::get_init_vfs() {
        Some(v)
    } else if let Some(g) = NS.try_lock_irqsave() {
        g.clone()
    } else {
        None
    };
    match v_opt {
        Some(v) => v.shrink_caches(target_pages),
        None => 0,
    }
}

pub fn memfd_fs() -> (Arc<Vfs>, Arc<RamFs>, usize) {
    let ram = match MEMFD_RAM.lock_irqsave().clone() {
        Some(r) => r,
        None => crate::memory::fatal_halt("memfd"),
    };
    (ns(), ram, MEMFD_MNT.load())
}

pub fn hugetlb_fs() -> (Arc<Vfs>, vfs::FsHandle, usize) {
    let ram = match HUGETLB_RAM.lock_irqsave().clone() {
        Some(r) => r,
        None => crate::memory::fatal_halt("hugetlbfs"),
    };
    (ns(), ram, HUGETLB_MNT.load())
}

pub fn disk() -> Option<Arc<VirtioBlk>> {
    DISK.lock_irqsave().clone()
}

fn raw_fdt_bytes() -> Option<Vec<u8>> {
    let p = DTB.load();
    if p == 0 {
        return None;
    }
    let mut hdr = vfs::vops::vec_zeroed(40);
    crate::memory::read_virt_bytes(p as u64, hdr.as_mut_slice());
    let total = match fdt_total_size(hdr.as_slice()) {
        Some(n) => n,
        None => return None,
    };
    let mut blob = vfs::vops::vec_zeroed(total);
    crate::memory::read_virt_bytes(p as u64, blob.as_mut_slice());
    Some(blob)
}

pub trait CryptoProcHook: Send + Sync {
    fn call(&self) -> String;
}
pub trait SynthFsHook: Send + Sync {
    fn call(&self, fs: &SynthFs);
}
pub trait NetProcHook: Send + Sync {
    fn call(&self, name: &str) -> String;
}

exec static HOOK_CLASS: LockClass = LockClass::new("storage_hooks");
exec static CRYPTO_PROC_HOOK: SpinLock<Option<&'static dyn CryptoProcHook>> = SpinLock::new(&HOOK_CLASS, None);
exec static MODULE_SYSFS_HOOK: SpinLock<Option<&'static dyn SynthFsHook>> = SpinLock::new(&HOOK_CLASS, None);
exec static DRM_SYSFS_HOOK: SpinLock<Option<&'static dyn SynthFsHook>> = SpinLock::new(&HOOK_CLASS, None);
exec static NET_PROC_HOOK: SpinLock<Option<&'static dyn NetProcHook>> = SpinLock::new(&HOOK_CLASS, None);
exec static GED_IRQ: AtomicU32Cell = AtomicU32Cell::new(0);
exec static VIRTIO_DEVS: SpinLock<alloc::vec::Vec<(String, String, u32, u64)>> = SpinLock::new(&HOOK_CLASS, alloc::vec::Vec::new());

pub fn set_crypto_proc_fn(f: &'static dyn CryptoProcHook) {
    *CRYPTO_PROC_HOOK.lock_irqsave() = Some(f);
}
pub fn set_net_proc_fn(f: &'static dyn NetProcHook) {
    *NET_PROC_HOOK.lock_irqsave() = Some(f);
}

struct Pl031Irq;
exec static PL031_IRQ_HANDLER: Pl031Irq = Pl031Irq;
exec static PL031_WAKEUP_EN: AtomicBoolCell = AtomicBoolCell::new(true);

impl crate::gic::IrqHandler for Pl031Irq {
    fn handle(&self) {
        if crate::rtc::handle_alarm_irq() {
            crate::kexec_pm::record_wakeup_event("rtc_pl031");
        }
    }
}

struct AcpiGedIrq;
exec static ACPI_GED_IRQ: AcpiGedIrq = AcpiGedIrq;

impl crate::gic::IrqHandler for AcpiGedIrq {
    fn handle(&self) {
        let gsi = GED_IRQ.load();
        if let Some((_path, notify_val)) = crate::acpi::ged_handle_irq(gsi) {
            if notify_val == 0x80 {
                log_prefix_u64("acpi-ged: power button pressed (GSI ", gsi as u64, ")");
            }
        }
    }
}

fn probe_pl031_acpi() -> Option<(u64, u32)> {
    if let Some(ac) = crate::acpi::info() {
        if let Some((pa, _sz, irq)) = ac.aml.pl031 {
            return Some((pa, irq));
        }
    }
    let pl031_pa: u64 = 0x0901_0000;
    let va = crate::memory::p2v(pl031_pa);
    let id0 = crate::sysreg::mmio_read(va.wrapping_add(0xfe0)) & 0xff;
    let id1 = crate::sysreg::mmio_read(va.wrapping_add(0xfe4)) & 0xff;
    let id2 = crate::sysreg::mmio_read(va.wrapping_add(0xfe8)) & 0x0f;
    let cid0 = crate::sysreg::mmio_read(va.wrapping_add(0xff0)) & 0xff;
    if id0 == 0x31 && id1 == 0x10 && id2 == 0x04 && cid0 == 0x0d {
        Some((pl031_pa, 34))
    } else {
        None
    }
}

pub fn populate_devtmpfs(fs: &vfs::FsHandle) {
    crate::devices::populate(fs);
    let root = fs.root();
    let extra_ttys: [&str; 6] = ["tty7", "tty8", "tty9", "tty10", "tty11", "tty12"];
    let mut ti: usize = 0;
    while ti < 6
        invariant 0 <= ti <= 6usize,
        decreases 6usize - ti,
    {
        let name = extra_ttys[ti];
        let min = (7 + ti) as u32;
        if fs.lookup(root, name).is_err() {
            let _ = fs.create(root, name, vfs::S_IFCHR | 0o620, vfs::mkdev(4, min));
        }
        ti += 1;
    }
    let ports = crate::virtio_console::ports();
    let mut pi: usize = 0;
    while pi < ports.len()
        invariant 0 <= pi <= ports@.len(),
        decreases ports@.len() - pi,
    {
        let pid = ports[pi].port_id;
        if pid > 0 {
            let name = fmt_prefix_u64("hvc", pid as u64);
            if fs.lookup(root, name.as_str()).is_err() {
                let _ = fs.create(root, name.as_str(), vfs::S_IFCHR | 0o600, vfs::mkdev(229, pid));
            }
        }
        pi += 1;
    }
}

pub fn clock() -> u64 { crate::time::realtime_sec_fast() }

pub fn clock_ns() -> (u64, u32) {
    let ns = crate::time::realtime_ns();
    (ns / 1_000_000_000u64, (ns % 1_000_000_000u64) as u32)
}

pub struct Report {
    pub initramfs: Option<vfs::cpio::Unpacked>,
    pub initramfs_note: Option<&'static str>,
    pub disk: bool,
    pub mounted: Result<(), i32>,
}

/// Mount a fresh ext4 instance on the disk at `path`.
pub fn mount_disk(v: &Vfs, path: &str) -> Result<(), i32> {
    let at = v.resolve(v.root(), path, true)?;
    mount_disk_at(v, at, 0, "/dev/vda")
}

/// Mount disk `idx` (vda = 0) as ext4 at `at`. Two mounts of one disk would
/// be two caches of one filesystem: EBUSY, as sget() finds the live super.
pub fn mount_disk_at(v: &Vfs, at: vfs::Loc, idx: usize, source: &str) -> Result<(), i32> {
    mount_disk_ro(v, at, idx, source, false)
}

pub fn mount_disk_ro(v: &Vfs, at: vfs::Loc, idx: usize, source: &str, ro: bool) -> Result<(), i32> {
    mount_disk_flags(v, at, idx, source, vfs::MNT_RELATIME | if ro { vfs::MNT_RDONLY } else { 0 })
}

exec static MOUNTED_DEVS_CLASS: LockClass = LockClass::new("mounted_devs");
exec static MOUNTED_DEVS: SpinLock<BTreeMap<(u32, u32), u64>> = SpinLock::new(&MOUNTED_DEVS_CLASS, BTreeMap::new());
exec static MOUNTED_DEV_GEN: AtomicU64Cell = AtomicU64Cell::new(1);

struct MountedDevGuard {
    key: (u32, u32),
    token: u64,
}

impl MountedDevGuard {
    fn acquire(key: (u32, u32)) -> Result<Self, i32> {
        let mut devs = MOUNTED_DEVS.lock_irqsave();
        if devs.contains_key(&key) {
            return Err(vfs::errno::EBUSY);
        }
        if key.0 == 254 {
            let base = key.1 & !15;
            if key.1 % 16 == 0 {
                let mut m: u32 = 1;
                while m < 16
                    invariant 1 <= m <= 16u32,
                    decreases 16u32 - m,
                {
                    if devs.contains_key(&(254, base.saturating_add(m))) {
                        return Err(vfs::errno::EBUSY);
                    }
                    m += 1;
                }
            } else if devs.contains_key(&(254, base)) {
                return Err(vfs::errno::EBUSY);
            }
        }
        let token = MOUNTED_DEV_GEN.fetch_add(1);
        devs.insert(key, token);
        Ok(Self { key, token })
    }

    fn drop_inner(&mut self) {
        let notify_loop = {
            let mut devs = MOUNTED_DEVS.lock_irqsave();
            let match_tok = match devs.get(&self.key) {
                Some(&t) => t == self.token,
                None => false,
            };
            if match_tok {
                let _ = devs.remove(&self.key);
            }
            match_tok && self.key.0 == 7
        };
        if notify_loop {
            crate::loopdev::on_unmount(self.key.1);
        }
    }
}

pub fn is_dev_mounted(maj: u32, min: u32) -> bool {
    MOUNTED_DEVS.lock_irqsave().contains_key(&(maj, min))
}

#[cfg(not(verus_keep_ghost))]
impl Drop for MountedDevGuard {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

struct WrapperFs {
    inner: vfs::FsHandle,
    _guard: Option<MountedDevGuard>,
    is_hugetlb: bool,
}

pub fn new_hugetlbfs() -> vfs::FsHandle {
    vfs::FsHandle::new(Arc::new(WrapperFs {
        inner: vfs::FsHandle::new(Arc::new(RamFs::with_clock("hugetlbfs", clock))),
        _guard: None,
        is_hugetlb: true,
    }))
}

impl WrapperFs {
    fn drop_inner(&mut self) {
        if self.is_hugetlb {
            let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::DestroyFs(self.sb_id()));
        }
        if self._guard.is_some() {
            crate::usermm::page_cache_flush_evict_fs(self.sb_id(), Some(&self.inner), true);
            let _ = self.inner.unmount();
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for WrapperFs {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl FileSystem for WrapperFs {
    fn name(&self) -> &'static str { self.inner.name() }
    fn sb_id(&self) -> usize { self.inner.sb_id() }
    fn root(&self) -> Ino { self.inner.root() }
    fn default_permissions(&self) -> bool { self.inner.default_permissions() }
    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> { self.inner.lookup(dir, name) }
    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> { self.inner.getattr(ino) }
    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> { self.inner.read(ino, off, buf) }
    fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<(usize, Attr)> {
        self.inner.read_with_attr(ino, off, buf)
    }
    fn read_page_arc(&self, ino: Ino, pg: usize) -> vfs::Result<Option<(Option<Arc<Vec<u8>>>, usize, Attr)>> {
        if self.is_hugetlb { return Ok(None); }
        self.inner.read_page_arc(ino, pg)
    }
    fn write_pages_from_arcs(&self, ino: Ino, off: u64, pages: &[Option<Arc<Vec<u8>>>], first_off: usize, len: usize) -> vfs::Result<Option<usize>> {
        if self.is_hugetlb { return Ok(None); }
        self.inner.write_pages_from_arcs(ino, off, pages, first_off, len)
    }
    fn read_pages_arc_fast(&self, ino: Ino, start_pg: usize, out: &mut [Option<Arc<Vec<u8>>>]) -> vfs::Result<Option<(usize, usize, u64)>> {
        if self.is_hugetlb { return Ok(None); }
        self.inner.read_pages_arc_fast(ino, start_pg, out)
    }
    fn shrink_cache(&self, target_pages: usize) -> usize {
        if self.is_hugetlb { return 0; }
        self.inner.shrink_cache(target_pages)
    }
    fn swap_page_arc(&self, ino: Ino, pg: usize, page: Arc<Vec<u8>>) -> vfs::Result<Option<Option<Arc<Vec<u8>>>>> {
        if self.is_hugetlb { return Ok(None); }
        self.inner.swap_page_arc(ino, pg, page)
    }
    fn swap_pages_arc_slice(&self, ino: Ino, start_pg: usize, pages: &mut [Option<Arc<Vec<u8>>>]) -> vfs::Result<bool> {
        if self.is_hugetlb { return Ok(false); }
        self.inner.swap_pages_arc_slice(ino, start_pg, pages)
    }
    fn walk_same_fs(&self, start: Ino, path: &str, submounts: &[Ino], mount_prefix: Option<&str>, add_open_ref: bool, follow_final: bool) -> vfs::WalkFastRes {
        self.inner.walk_same_fs(start, path, submounts, mount_prefix, add_open_ref, follow_final)
    }
    fn has_atime(&self) -> bool { self.inner.has_atime() }
    fn dir_is_eof(&self, dir: Ino, idx: usize) -> bool {
        self.inner.dir_is_eof(dir, idx)
    }
    fn getdents64_into(&self, dir: Ino, start_idx: usize, dst: &mut [u8]) -> vfs::Result<Option<(usize, usize, Attr)>> {
        self.inner.getdents64_into(dir, start_idx, dst)
    }
    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> vfs::Result<usize> { self.inner.write(ino, off, buf) }
    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> { self.inner.readdir(dir) }
    fn find_child_name(&self, dir: Ino, child: Ino) -> vfs::Result<Option<String>> {
        self.inner.find_child_name(dir, child)
    }
    fn create(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> vfs::Result<Ino> {
        self.inner.create(dir, name, mode, rdev)
    }
    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> vfs::Result<Ino> { self.inner.mkdir(dir, name, mode) }
    fn unlink(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let ino = if self.is_hugetlb {
            match self.inner.lookup(dir, name) {
                Ok(x) => Some(x),
                Err(_) => None,
            }
        } else {
            None
        };
        self.inner.unlink(dir, name)?;
        if let Some(ino) = ino {
            if self.inner.getattr(ino).is_err() {
                let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::TruncateInode(self.sb_id(), ino, 0, u64::MAX));
            }
        }
        Ok(())
    }
    fn unlink_ino(&self, dir: Ino, name: &str) -> vfs::Result<Option<Ino>> {
        let res = self.inner.unlink_ino(dir, name)?;
        if self.is_hugetlb {
            if let Some(ino) = res {
                if self.inner.getattr(ino).is_err() {
                    let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::TruncateInode(self.sb_id(), ino, 0, u64::MAX));
                }
            }
        }
        Ok(res)
    }
    fn rmdir(&self, dir: Ino, name: &str) -> vfs::Result<()> { self.inner.rmdir(dir, name) }
    fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> vfs::Result<()> {
        let need_pc_evict = crate::usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0
            && crate::usermm::fs_may_have_page_cache(self.inner.name());
        let victim = if (self.is_hugetlb || need_pc_evict)
            && (odir != ndir || !vfs::vops::str_eq(oname, nname))
        {
            match self.inner.lookup(ndir, nname) {
                Ok(x) => Some(x),
                Err(_) => None,
            }
        } else {
            None
        };
        self.inner.rename(odir, oname, ndir, nname)?;
        if let Some(ino) = victim {
            if self.is_hugetlb {
                if self.inner.getattr(ino).is_err() {
                    let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::TruncateInode(self.sb_id(), ino, 0, u64::MAX));
                }
            } else if crate::usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0
                && crate::usermm::pc_inode_maybe_cached(self.sb_id(), ino)
                && crate::usermm::fs_may_have_page_cache(self.inner.name())
            {
                let evicted = match self.inner.getattr(ino) {
                    Err(_) => true,
                    Ok(a) => a.nlink == 0 && a.size == 0,
                };
                if evicted {
                    crate::usermm::evict_file_cache(&self.inner, ino, 0, u64::MAX);
                }
            }
        }
        Ok(())
    }
    fn rename_exchange(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> vfs::Result<()> {
        self.inner.rename_exchange(odir, oname, ndir, nname)
    }
    fn symlink(&self, dir: Ino, name: &str, target: &str) -> vfs::Result<Ino> {
        self.inner.symlink(dir, name, target)
    }
    fn readlink(&self, ino: Ino) -> vfs::Result<String> { self.inner.readlink(ino) }
    fn link(&self, ino: Ino, dir: Ino, name: &str) -> vfs::Result<()> { self.inner.link(ino, dir, name) }
    fn setattr(&self, ino: Ino, a: &SetAttr) -> vfs::Result<()> {
        if self.is_hugetlb {
            if let Some(new_sz) = a.size {
                let hp = crate::usermm::HUGE_PAGE_SIZE;
                if (new_sz & (hp - 1)) != 0 {
                    return Err(vfs::errno::EINVAL);
                }
                let old_sz = self.inner.getattr(ino)?.size;
                self.inner.setattr(ino, a)?;
                if new_sz < old_sz {
                    let key = self.sb_id();
                    let start_idx = new_sz / hp;
                    let end_idx = u64_div_ceil(old_sz, hp);
                    let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::UnmapInode(key, ino, new_sz, old_sz));
                    let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::TruncateInode(key, ino, start_idx, end_idx));
                }
                return Ok(());
            }
        }
        self.inner.setattr(ino, a)
    }

    fn fallocate(&self, ino: Ino, mode: u32, off: u64, len: u64) -> vfs::Result<()> {
        if !self.is_hugetlb {
            return self.inner.fallocate(ino, mode, off, len);
        }
        let keep = crate::usermm::FALLOC_FL_KEEP_SIZE;
        let punch = crate::usermm::FALLOC_FL_PUNCH_HOLE;
        if (mode & !(keep | punch)) != 0 || ((mode & punch) != 0 && (mode & keep) == 0) {
            return Err(vfs::errno::EOPNOTSUPP);
        }
        let attr = self.inner.getattr(ino)?;
        if (attr.mode & vfs::S_IFMT) == vfs::S_IFDIR { return Err(vfs::errno::EISDIR); }
        if (attr.mode & vfs::S_IFMT) != vfs::S_IFREG { return Err(vfs::errno::EINVAL); }
        let key = self.sb_id();
        let hp = crate::usermm::HUGE_PAGE_SIZE;
        if hp == 0 {
            return Err(vfs::errno::EINVAL);
        }
        if mode & punch != 0 {
            let (start_idx, end_idx) = crate::usermm::hugetlb_punch_hole_page_range(off, len);
            let end = off.saturating_add(len);
            if off < end {
                let mut cur = off;
                while cur < end
                    invariant
                        off <= cur <= end,
                        hp > 0u64,
                    decreases end - cur,
                {
                    let next_hp = (cur / hp).saturating_add(1).saturating_mul(hp);
                    let hi = if end < next_hp { end } else { next_hp };
                    let hp_idx = cur / hp;
                    if hp_idx < start_idx || hp_idx >= end_idx {
                        let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::ZeroSubrange(key, ino, cur, hi));
                    }
                    if hi <= cur {
                        break;
                    }
                    cur = if hi < end { hi } else { end };
                }
            }
            if start_idx < end_idx {
                let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::UnmapInode(key, ino, start_idx.saturating_mul(hp), end_idx.saturating_mul(hp)));
                let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::TruncateInode(key, ino, start_idx, end_idx));
            }
            return Ok(());
        }
        let (start_idx, end_idx) = match crate::usermm::hugetlb_fallocate_page_range(off, len) {
            Some(pair) => pair,
            None => return Err(vfs::errno::EINVAL),
        };
        match crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::FallocateInode(key, ino, start_idx, end_idx)) {
            Ok(_) => {}
            Err(_) => return Err(vfs::errno::ENOSPC),
        }
        if mode & keep == 0 {
            let end = match off.checked_add(len) {
                Some(e) => e,
                None => return Err(vfs::errno::EFBIG),
            };
            if end > attr.size {
                let sa = SetAttr { mode: None, uid: None, gid: None, size: Some(end), atime: None, mtime: None };
                self.inner.setattr(ino, &sa)?;
            }
        }
        Ok(())
    }
    fn create_tmpfile(&self, dir: Ino, mode: u32) -> vfs::Result<Ino> { self.inner.create_tmpfile(dir, mode) }
    fn seek_data(&self, ino: Ino, off: u64) -> vfs::Result<u64> { self.inner.seek_data(ino, off) }
    fn seek_hole(&self, ino: Ino, off: u64) -> vfs::Result<u64> { self.inner.seek_hole(ino, off) }
    fn allocated_pages_in_range(&self, ino: Ino, start: u64, end: u64) -> vfs::Result<u64> {
        self.inner.allocated_pages_in_range(ino, start, end)
    }
    fn sync(&self) -> vfs::Result<()> {
        crate::usermm::page_cache_flush_evict_fs(self.sb_id(), Some(&self.inner), false);
        self.inner.sync()
    }
    fn unmount(&self) -> vfs::Result<()> {
        crate::usermm::page_cache_flush_evict_fs(self.sb_id(), Some(&self.inner), true);
        self.inner.unmount()
    }
    fn has_open_refs(&self) -> bool { self.inner.has_open_refs() }
    fn on_mount_add(&self) { self.inner.on_mount_add() }
    fn on_mount_remove(&self) { self.inner.on_mount_remove() }
    fn mount_refs(&self) -> usize { self.inner.mount_refs() }
    fn statfs(&self) -> StatFs { self.inner.statfs() }
    fn magic(&self, ino: Ino) -> Option<vfs::Magic> { self.inner.magic(ino) }
    fn backing_fs(&self, ino: Ino) -> Option<(usize, Ino)> { self.inner.backing_fs(ino) }
    fn open_ref(&self, ino: Ino) { self.inner.open_ref(ino) }
    fn inode_gen(&self, ino: Ino) -> u32 { self.inner.inode_gen(ino) }
    fn release(&self, ino: Ino) {
        self.inner.release(ino);
        if self.is_hugetlb && self.inner.getattr(ino).is_err() {
            let _ = crate::usermm::hugetlb_op(crate::usermm::HugetlbOp::TruncateInode(self.sb_id(), ino, 0, u64::MAX));
        } else if !self.is_hugetlb
            && crate::usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0
            && crate::usermm::pc_inode_maybe_cached(self.sb_id(), ino)
            && crate::usermm::fs_may_have_page_cache(self.inner.name())
        {
            let evicted = match self.inner.getattr(ino) {
                Err(_) => true,
                Ok(a) => a.nlink == 0 && a.size == 0,
            };
            if evicted {
                crate::usermm::evict_file_cache(&self.inner, ino, 0, u64::MAX);
            }
        }
        if self._guard.is_some() && self.inner.mount_refs() == 0 && !self.inner.has_open_refs() {
            crate::usermm::page_cache_flush_evict_fs(self.sb_id(), Some(&self.inner), true);
        }
    }
    fn fs_ctl(&self, ino: Ino, op: vfs::FsOp<'_>) -> vfs::Result<vfs::FsOpReply> {
        if self.is_hugetlb {
            match op {
                vfs::FsOp::Fallocate { mode, off, len } => {
                    self.fallocate(ino, mode, off, len)?;
                    return Ok(vfs::FsOpReply::Ok);
                }
                vfs::FsOp::SetAttrExt(s) if s.base.size.is_some() => {
                    self.setattr(ino, &s.base)?;
                    return Ok(vfs::FsOpReply::Ok);
                }
                _ => {}
            }
        }
        self.inner.fs_ctl(ino, op)
    }
}

struct KernelExt4Env;

impl ext4::Ext4Env for KernelExt4Env {
    fn now_ns(&self) -> (i64, u32) {
        crate::time::realtime_coarse_sec_nsec()
    }

    fn on_fs_panic(&self) {
        crate::memory::fatal_halt("EXT4-fs error (errors=panic)");
    }

    fn decode_utf8_lossy(&self, bytes: &[u8]) -> String {
        bytes_slice_to_string_lossy(bytes)
    }
}

pub fn open_ext4_for_blockdev(rdev: u32, flags: u32, opts_str: &str) -> Result<vfs::FsHandle, i32> {
    let mo = vfs::parse_mount_opts("ext4", opts_str)?;
    let ro = (flags & vfs::MNT_RDONLY) != 0 || (mo.set_flags & vfs::MNT_RDONLY) != 0;
    let sync_mnt = (flags & vfs::MNT_SYNCHRONOUS) != 0 || (mo.set_flags & vfs::MNT_SYNCHRONOUS) != 0;
    let commit_s = match mo.commit_secs {
        Some(v) => v as u32,
        None => 5u32,
    };
    let ext_opts = ext4::Ext4MountOpts {
        data_mode: match mo.data_mode {
            vfs::EXT4_DATA_JOURNAL => ext4::JournalDataMode::Journal,
            vfs::EXT4_DATA_WRITEBACK => ext4::JournalDataMode::Writeback,
            _ => ext4::JournalDataMode::Ordered,
        },
        errors: if str_contains(opts_str, "errors=") {
            Some(match mo.errors_mode {
                vfs::EXT4_ERR_RO => ext4::ErrorsBehavior::RemountRo,
                vfs::EXT4_ERR_PANIC => ext4::ErrorsBehavior::Panic,
                _ => ext4::ErrorsBehavior::Continue,
            })
        } else {
            None
        },
        journal_checksum: true,
        journal_async_commit: mo.journal_async_commit,
        barrier: !mo.nobarrier,
        commit_secs: commit_s,
        read_only: ro,
        discard: mo.discard,
        defer_commit: !sync_mnt,
        buffered_iomap: mo.buffered_iomap,
    };
    let env = Arc::new(KernelExt4Env);
    let maj = vfs::dev_major(rdev);
    let min = vfs::dev_minor(rdev);
    match maj {
        254 => {
            let idx = (min / 16) as usize;
            let part = min % 16;
            let disks = crate::virtio_blk::disks();
            let d = if idx < disks.len() { disks[idx].clone() } else { return Err(vfs::errno::ENXIO); };
            let guard = MountedDevGuard::acquire((254, min))?;
            let inner: vfs::FsHandle = if part == 0 {
                let mut fs = match ext4::Ext4::mount_with_opts(crate::virtio_blk::BlkDisk(d), ext_opts) {
                    Ok(fs) => fs,
                    Err(_) => return Err(vfs::errno::EINVAL),
                };
                if !ro && fs.is_read_only() {
                    return Err(vfs::errno::EROFS);
                }
                fs.set_cache_max_blocks(ext4_cache_max_blocks(ro, false));
                fs.set_env(env);
                vfs::FsHandle::new(Arc::new(vfs::ext4fs::Ext4Fs::new(fs)))
            } else {
                let cap = d.capacity;
                let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(d.clone()), cap);
                let mut found = false;
                let mut p_index: u32 = 0;
                let mut p_start: u64 = 0;
                let mut p_count: u64 = 0;
                let mut pi: usize = 0;
                while pi < parts.len()
                    invariant 0 <= pi <= parts@.len(),
                    decreases parts@.len() - pi,
                {
                    if parts[pi].index == part {
                        found = true;
                        p_index = parts[pi].index;
                        p_start = parts[pi].start_lba;
                        p_count = parts[pi].sector_count;
                        break;
                    }
                    pi += 1;
                }
                if !found {
                    return Err(vfs::errno::ENXIO);
                }
                let mut pd = crate::blk::PartDisk::new(Arc::new(crate::virtio_blk::BlkDisk(d)), p_start, p_count);
                pd.part_index = p_index;
                let mut fs = match ext4::Ext4::mount_with_opts(pd, ext_opts) {
                    Ok(fs) => fs,
                    Err(_) => return Err(vfs::errno::EINVAL),
                };
                if !ro && fs.is_read_only() {
                    return Err(vfs::errno::EROFS);
                }
                fs.set_cache_max_blocks(ext4_cache_max_blocks(ro, false));
                fs.set_env(env);
                vfs::FsHandle::new(Arc::new(vfs::ext4fs::Ext4Fs::new(fs)))
            };
            Ok(vfs::FsHandle::new(Arc::new(WrapperFs {
                inner,
                _guard: Some(guard),
                is_hugetlb: false,
            })))
        }
        7 => {
            let d = match crate::loopdev::get(min) {
                Some(d) => d,
                None => return Err(vfs::errno::ENXIO),
            };
            if !d.is_bound() { return Err(vfs::errno::EINVAL); }
            let guard = MountedDevGuard::acquire((7, min))?;
            let mut fs = match ext4::Ext4::mount_with_opts(crate::loopdev::LoopDisk(d), ext_opts) {
                Ok(fs) => fs,
                Err(_) => return Err(vfs::errno::EINVAL),
            };
            if !ro && fs.is_read_only() {
                return Err(vfs::errno::EROFS);
            }
            fs.set_cache_max_blocks(ext4_cache_max_blocks(ro, true));
            fs.set_env(env);
            Ok(vfs::FsHandle::new(Arc::new(WrapperFs {
                inner: vfs::FsHandle::new(Arc::new(vfs::ext4fs::Ext4Fs::new_nested(fs))),
                _guard: Some(guard),
                is_hugetlb: false,
            })))
        }
        _ if maj == 253 => {
            let d = match crate::dm::get(min) {
                Some(d) => d,
                None => return Err(vfs::errno::ENXIO),
            };
            if !ro {
                return Err(vfs::errno::EROFS);
            }
            let guard = MountedDevGuard::acquire((253, min))?;
            let mut fs = match ext4::Ext4::mount_with_opts(crate::dm::DmDisk(d), ext_opts) {
                Ok(fs) => fs,
                Err(_) => return Err(vfs::errno::EINVAL),
            };
            fs.set_cache_max_blocks(ext4_cache_max_blocks(ro, true));
            fs.set_env(env);
            Ok(vfs::FsHandle::new(Arc::new(WrapperFs {
                inner: vfs::FsHandle::new(Arc::new(vfs::ext4fs::Ext4Fs::new_dm(fs))),
                _guard: Some(guard),
                is_hugetlb: false,
            })))
        }
        _ => Err(vfs::errno::ENXIO),
    }
}

/// Size each ext4 mount's private block cache sensibly: read-write block devices
/// keep a generous writeback/metadata cache, while read-only partitions and nested
/// loop/dm-verity APEX mounts keep a compact metadata cache so file data is not
/// double-cached alongside the global VFS `PAGE_CACHE`.
fn ext4_cache_max_blocks(ro: bool, nested: bool) -> usize {
    let total_pages = crate::memory::total_kb() / 4;
    if nested && ro {
        if total_pages >= 524_288usize { 1024usize } else { 512usize }
    } else if ro {
        if total_pages >= 524_288usize { 4096usize } else { 2048usize }
    } else if nested {
        4096usize
    } else {
        let q = total_pages / 32;
        if q < 4096usize { 4096usize } else if q > 16_384usize { 16_384usize } else { q }
    }
}

fn erofs_blk_cache_max() -> usize {
    if crate::memory::total_kb() >= 2_097_152 { 4096usize } else { 2048usize }
}
exec static EROFS_BLK_CACHE_CLASS: LockClass = LockClass::new("erofs_blk_cache");

struct ErofsBlkCache {
    map: BTreeMap<u64, Arc<Vec<u8>>>,
    order: VecDeque<u64>,
}

fn erofs_slice_copy(dst: &mut [u8], d_off: usize, src: &[u8], s_off: usize, len: usize)
    requires
        d_off + len <= old(dst)@.len(),
        s_off + len <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _dmax = dst.len();
    let _smax = src.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            d_off + len <= dst@.len() == old(dst)@.len() == _dmax,
            s_off + len <= src@.len() == _smax,
        decreases len - i,
    {
        dst[d_off + i] = src[s_off + i];
        i += 1;
    }
}

struct BlkdevErofsReader {
    rdev: u32,
    bytes: u64,
    blk_dev: Option<(Arc<crate::virtio_blk::VirtioBlk>, u64)>,
    dm_dev: Option<Arc<crate::dm::DmDevice>>,
    blk_cache: Mutex<ErofsBlkCache>,
}

impl image_fs::erofs::ErofsReader for BlkdevErofsReader {
    fn read_at(&self, off: u64, out: &mut [u8]) -> Result<usize, i32> {
        if off >= self.bytes || out.is_empty() {
            return Ok(0);
        }
        let rem_avail = self.bytes - off;
        let take = if (out.len() as u64) < rem_avail { out.len() } else { rem_avail as usize };
        if let Some(ref dm) = self.dm_dev {
            return dm.read_verified(off, &mut out[..take]);
        }
        if let Some((ref disk, part_off)) = self.blk_dev {
            let full_blks = self.bytes / 4096u64;
            let mut done: usize = 0;
            while done < take
                invariant 0 <= done <= take <= out@.len(),
                decreases take - done,
            {
                let cur = off.saturating_add(done as u64);
                let blk_idx = cur / 4096u64;
                if blk_idx >= full_blks {
                    crate::dm::read_virtio_disk_bytes(disk, part_off.saturating_add(cur), &mut out[done..take])?;
                    return Ok(take);
                }
                let in_blk = (cur % 4096u64) as usize;
                let rem = take - done;
                let step = if rem < 4096usize - in_blk { rem } else { 4096usize - in_blk };
                let (cached_hit, n_blks) = {
                    let g = self.blk_cache.lock();
                    if let Some(v) = g.map.get(&blk_idx) {
                        (Some(v.clone()), 0usize)
                    } else {
                        let rem_blks_u64 = ((rem as u64).saturating_add(in_blk as u64).saturating_add(4095u64)) / 4096u64;
                        let want_u64 = if rem_blks_u64 <= 8u64 {
                            8u64
                        } else if rem_blks_u64 >= 16u64 {
                            16u64
                        } else {
                            rem_blks_u64
                        };
                        let avail_blks = full_blks - blk_idx;
                        let mut max_blks = if avail_blks < want_u64 { avail_blks as usize } else { want_u64 as usize };
                        if max_blks == 0 {
                            max_blks = 1usize;
                        }
                        if max_blks > 16usize {
                            max_blks = 16usize;
                        }
                        let mut k: usize = 1;
                        while k < max_blks
                            invariant 1usize <= k <= max_blks <= 16usize,
                            decreases max_blks - k,
                        {
                            if g.map.contains_key(&(blk_idx.saturating_add(k as u64))) {
                                break;
                            }
                            k += 1;
                        }
                        (None, k)
                    }
                };
                if let Some(cblk) = cached_hit {
                    if cblk.len() == 4096usize && step > 0 && in_blk <= 4096usize && step <= 4096usize - in_blk {
                        erofs_slice_copy(out, done, cblk.as_slice(), in_blk, step);
                        done += step;
                        continue;
                    }
                    crate::dm::read_virtio_disk_bytes(disk, part_off.saturating_add(cur), &mut out[done..done + step])?;
                    done += step;
                    continue;
                }
                let batch_bytes = n_blks.saturating_mul(4096usize);
                let mut raw = vfs::vops::vec_zeroed(batch_bytes);
                crate::dm::read_virtio_disk_bytes(
                    disk,
                    part_off.saturating_add(blk_idx.saturating_mul(4096u64)),
                    raw.as_mut_slice(),
                )?;
                if raw.len() != batch_bytes || raw.len() < 4096usize {
                    return Err(vfs::errno::EIO);
                }
                let raw_s = raw.as_slice();
                if step == 0 || in_blk > 4096usize || step > 4096usize - in_blk {
                    return Err(vfs::errno::EIO);
                }
                erofs_slice_copy(out, done, raw_s, in_blk, step);
                let mut ins_blocks: Vec<(u64, Arc<Vec<u8>>)> = Vec::with_capacity(n_blks);
                let mut bi: usize = 0;
                while bi < n_blks
                    invariant
                        0 <= bi <= n_blks,
                        n_blks >= 1 && n_blks <= 16usize,
                        raw_s@.len() == n_blks * 4096usize,
                    decreases n_blks - bi,
                {
                    let boff = bi * 4096usize;
                    let mut cvec = Vec::with_capacity(4096usize);
                    vfs::vops::vec_extend_from_slice(&mut cvec, &raw_s[boff..boff + 4096usize]);
                    ins_blocks.push((blk_idx.saturating_add(bi as u64), Arc::new(cvec)));
                    bi += 1;
                }
                if !ins_blocks.is_empty() {
                    let cap = erofs_blk_cache_max();
                    let mut g = self.blk_cache.lock();
                    let mut ii: usize = 0;
                    while ii < ins_blocks.len()
                        invariant 0 <= ii <= ins_blocks@.len(),
                        decreases ins_blocks@.len() - ii,
                    {
                        let (iblk, ref arc_blk) = ins_blocks[ii];
                        if !g.map.contains_key(&iblk) {
                            let mut ev_lim: usize = cap.saturating_add(4);
                            while ev_lim > 0 && g.map.len() >= cap
                                decreases ev_lim,
                            {
                                ev_lim -= 1;
                                let Some(old_k) = g.order.pop_front() else {
                                    g.map.clear();
                                    break;
                                };
                                g.map.remove(&old_k);
                            }
                            if g.map.len() >= cap {
                                g.map.clear();
                                g.order.clear();
                            }
                            g.order.push_back(iblk);
                            g.map.insert(iblk, arc_blk.clone());
                        }
                        ii += 1;
                    }
                }
                done += step;
            }
            return Ok(take);
        }
        crate::dm::read_raw_rdev(self.rdev, off, &mut out[..take])?;
        Ok(take)
    }

    fn size(&self) -> u64 {
        self.bytes
    }

    fn shrink(&self, target_pages: usize) -> usize {
        if target_pages == 0 {
            return 0;
        }
        let Some(mut g) = self.blk_cache.try_lock() else {
            return 0;
        };
        let mut freed: usize = 0;
        let mut lim: usize = target_pages;
        while lim > 0 && freed < target_pages && !g.map.is_empty()
            invariant 0usize <= freed,
            decreases lim,
        {
            lim -= 1;
            if let Some(old_k) = g.order.pop_front() {
                if g.map.remove(&old_k).is_some() {
                    freed = freed.saturating_add(1);
                }
            } else {
                let n = g.map.len();
                g.map.clear();
                freed = freed.saturating_add(n);
                break;
            }
        }
        freed
    }
}

pub fn open_erofs_for_blockdev(rdev: u32) -> Result<vfs::FsHandle, i32> {
    let maj = vfs::dev_major(rdev);
    let min = vfs::dev_minor(rdev);
    let mut blk_dev: Option<(Arc<crate::virtio_blk::VirtioBlk>, u64)> = None;
    let mut dm_dev: Option<Arc<crate::dm::DmDevice>> = None;
    let total_bytes = match maj {
        254 => {
            let idx = (min / 16) as usize;
            let part = min % 16;
            let disks = crate::virtio_blk::disks();
            let d = if idx < disks.len() { disks[idx].clone() } else { return Err(vfs::errno::ENXIO); };
            if part == 0 {
                let sz = d.capacity.saturating_mul(512);
                blk_dev = Some((d, 0u64));
                sz
            } else {
                let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(d.clone()), d.capacity);
                let mut p_off: u64 = 0;
                let mut sz: u64 = 0;
                let mut found = false;
                let mut pi: usize = 0;
                while pi < parts.len()
                    invariant 0 <= pi <= parts@.len(),
                    decreases parts@.len() - pi,
                {
                    if parts[pi].index == part {
                        p_off = parts[pi].start_lba.saturating_mul(512);
                        sz = parts[pi].sector_count.saturating_mul(512);
                        found = true;
                        break;
                    }
                    pi += 1;
                }
                if !found { return Err(vfs::errno::ENXIO); }
                blk_dev = Some((d, p_off));
                sz
            }
        }
        7 => match crate::loopdev::get(min) {
            Some(d) if d.is_bound() => d.effective_size(),
            Some(_) => return Err(vfs::errno::EINVAL),
            None => return Err(vfs::errno::ENXIO),
        },
        253 => match crate::dm::get(min) {
            Some(d) => {
                let sz = d.size_bytes();
                dm_dev = Some(d);
                sz
            }
            None => return Err(vfs::errno::ENXIO),
        },
        _ => return Err(vfs::errno::ENXIO),
    };
    let guard = MountedDevGuard::acquire((maj, min))?;
    let erofs_fs = image_fs::erofs::ErofsFs::mount_reader(Arc::new(BlkdevErofsReader {
        rdev,
        bytes: total_bytes,
        blk_dev,
        dm_dev,
        blk_cache: Mutex::new(
            &EROFS_BLK_CACHE_CLASS,
            ErofsBlkCache {
                map: BTreeMap::new(),
                order: VecDeque::new(),
            },
        ),
    }))?;
    Ok(vfs::FsHandle::new(Arc::new(WrapperFs {
        inner: vfs::FsHandle::new(erofs_fs),
        _guard: Some(guard),
        is_hugetlb: false,
    })))
}

pub fn mount_disk_flags(v: &Vfs, at: vfs::Loc, idx: usize, source: &str, flags: u32) -> Result<(), i32> {
    #[verifier::truncate]
    let d_idx = (idx as u32) & 0x0fff_ffff;
    let fs = open_ext4_for_blockdev(vfs::mkdev(254, 16u32.saturating_mul(d_idx)), flags, "")?;
    v.mount_with_flags(at, fs, source, flags)
}

fn fmt_hex_width(v: u64, width: usize, upper: bool) -> String {
    let mut s = String::new();
    vfs::vops::push_hex_u64_padded(&mut s, v, width, upper);
    s
}

fn fmt_quoted(v: &str) -> String {
    fmt_concat3("\"", v, "\"")
}

fn fmt_pci_id_pair(a: u16, b: u16) -> String {
    let mut s = String::new();
    vfs::vops::push_hex_u64_padded(&mut s, a as u64, 4, true);
    s.push(':');
    vfs::vops::push_hex_u64_padded(&mut s, b as u64, 4, true);
    s
}

fn fmt_input_modalias(ids: [u16; 4], ev_bits: &str) -> String {
    let mut s = String::from("input:b");
    vfs::vops::push_hex_u64_padded(&mut s, ids[0] as u64, 4, true);
    s.push('v');
    vfs::vops::push_hex_u64_padded(&mut s, ids[1] as u64, 4, true);
    s.push('p');
    vfs::vops::push_hex_u64_padded(&mut s, ids[2] as u64, 4, true);
    s.push('e');
    vfs::vops::push_hex_u64_padded(&mut s, ids[3] as u64, 4, true);
    s.push_str("-e");
    s.push_str(ev_bits);
    s.push(',');
    s
}

fn fmt_input_product(ids: [u16; 4]) -> String {
    let mut s = String::new();
    vfs::vops::push_hex_u64(&mut s, ids[0] as u64);
    s.push('/');
    vfs::vops::push_hex_u64(&mut s, ids[1] as u64);
    s.push('/');
    vfs::vops::push_hex_u64(&mut s, ids[2] as u64);
    s.push('/');
    vfs::vops::push_hex_u64(&mut s, ids[3] as u64);
    s
}

fn log_mount_ext4_root(root_ro: bool, idx: usize) {
    let mut kl = KLine::new();
    kl.push_str("VFS: Mounted root (ext4 filesystem)");
    if root_ro {
        kl.push_str(" readonly");
    }
    kl.push_str(" on device ");
    let vn = fmt_vd_name(idx);
    kl.push_str(vn.as_str());
    kl.push_byte(b'.');
    kl.print_line();
}

fn log_ext4_vda_err(err: i32) {
    let mut kl = KLine::new();
    kl.push_str("EXT4-fs (vda): mount failed: errno ");
    let mut s = String::new();
    vfs::vops::push_dec_i64(&mut s, err as i64);
    kl.push_str(s.as_str());
    kl.print_line();
}

fn register_virtual_node(name: &str, maj: u32, min: u32) {
    let (subsys, is_block) = match maj {
        1 => ("mem", false),
        10 => ("misc", false),
        7 | 252 => ("block", true),
        _ => ("tty", false),
    };
    crate::devmodel::register(crate::devmodel::Device {
        devpath: fmt_concat4("devices/virtual/", subsys, "/", name),
        subsystem: subsys,
        is_bus: false,
        devname: Some(String::from(name)),
        devnum: Some((maj, min)),
        is_block,
        driver: None,
        modalias: None,
        parent_devpath: None,
        extra_uevent: Vec::new(),
    });
}

pub struct PhysByteSource {
    pub pa: u64,
    pub len: usize,
}

impl vfs::gzip::ByteSource for PhysByteSource {
    open spec fn source_len(&self) -> nat {
        self.len as nat
    }

    fn source_len_exec(&self) -> (n: usize) {
        self.len
    }

    fn copy_range(&self, off: usize, dst: &mut [u8]) {
        crate::memory::read_phys_bytes(self.pa.wrapping_add(off as u64), dst);
    }
}

pub struct CpioSink<'a> {
    pub unpacker: vfs::cpio::StreamUnpacker<'a>,
}

impl<'a> vfs::gzip::ByteSink for CpioSink<'a> {
    open spec fn sink_inv(&self) -> bool {
        self.unpacker.inv()
    }

    fn write_chunk(&mut self, chunk: &[u8]) -> (res: vfs::Result<()>) {
        self.unpacker.feed(chunk)
    }
}

fn unpack_raw_cpio_phys(v: &Vfs, r: vfs::Loc, pa: u64, len: usize) -> vfs::Result<vfs::cpio::Unpacked> {
    let mut unpacker = vfs::cpio::StreamUnpacker::new(v, r);
    let mut off: usize = 0;
    let mut buf = vfs::vops::vec_zeroed(4096);
    while off < len
        invariant
            0 <= off <= len,
            buf@.len() == 4096usize,
            unpacker.inv(),
        decreases len - off,
    {
        let rem = len - off;
        let chunk = if rem > 4096 { 4096 } else { rem };
        if chunk == 4096 {
            crate::memory::read_phys_bytes(pa.wrapping_add(off as u64), buf.as_mut_slice());
            unpacker.feed(buf.as_slice())?;
        } else {
            let mut tail = vfs::vops::vec_zeroed(chunk);
            crate::memory::read_phys_bytes(pa.wrapping_add(off as u64), tail.as_mut_slice());
            unpacker.feed(tail.as_slice())?;
        }
        off += chunk;
    }
    unpacker.finish()
}

exec static PCI_CLASS: LockClass = LockClass::new("pci_devs");
exec static PCI: SpinLock<alloc::vec::Vec<crate::pci::Dev>> = SpinLock::new(&PCI_CLASS, alloc::vec::Vec::new());
exec static BLK_PARENTS: SpinLock<alloc::vec::Vec<String>> = SpinLock::new(&PCI_CLASS, alloc::vec::Vec::new());
exec static NET_PARENTS: SpinLock<alloc::vec::Vec<String>> = SpinLock::new(&PCI_CLASS, alloc::vec::Vec::new());
exec static CON_PARENT: SpinLock<Option<String>> = SpinLock::new(&PCI_CLASS, None);
exec static RNG_PARENT: SpinLock<Option<String>> = SpinLock::new(&PCI_CLASS, None);
exec static INPUT_PARENTS: SpinLock<alloc::vec::Vec<String>> = SpinLock::new(&PCI_CLASS, alloc::vec::Vec::new());
exec static GPU_PCI_PARENT: SpinLock<Option<String>> = SpinLock::new(&PCI_CLASS, None);
exec static SND_PCI_PARENT: SpinLock<Option<String>> = SpinLock::new(&PCI_CLASS, None);

/// `mount_disk`: the M5 self-test's own mount of vda at /mnt/disk. Off when
/// a user init runs: init.sh mounts the disk itself, and a second mount is EBUSY.
pub fn init(mount_disk_at_boot: bool, root_dev: Option<&str>, root_ro: bool) -> Report {
    crate::devmodel::clear_and_reinit();
    BLK_PARENTS.lock_irqsave().clear();
    NET_PARENTS.lock_irqsave().clear();
    INPUT_PARENTS.lock_irqsave().clear();
    VIRTIO_DEVS.lock_irqsave().clear();
    *CON_PARENT.lock_irqsave() = None;
    *RNG_PARENT.lock_irqsave() = None;
    *GPU_PCI_PARENT.lock_irqsave() = None;
    *SND_PCI_PARENT.lock_irqsave() = None;

    let fdt_blob = raw_fdt_bytes();
    let fdt = match fdt_blob {
        Some(ref b) => match dt::Fdt::new(b.as_slice()) {
            Ok(f) => Some(f),
            Err(_) => None,
        },
        None => None,
    };
    if let Some(ref f) = fdt {
        if let Some(chosen) = f.find("/chosen") {
            if let Some(p) = f.prop(chosen, "kaslr-seed") {
                let dl = p.data.len();
                let capped = if dl > 0x1fff_ffff { 0x1fff_ffffu32 } else { dl as u32 };
                crate::random::add_entropy(p.data, capped * 8);
            }
            if let Some(p) = f.prop(chosen, "rng-seed") {
                let dl = p.data.len();
                let capped = if dl > 0x1fff_ffff { 0x1fff_ffffu32 } else { dl as u32 };
                crate::random::add_entropy(p.data, capped * 8);
            }
        }
    }
    let ac = crate::acpi::info();
    let mut rtc_res: Option<(u64, u32)> = None;
    if let Some(ref f) = fdt {
        if let Some(n) = f.find_compatible("arm,pl031") {
            if let Some((b, _)) = f.reg(n, 0) {
                let irq = match f.prop(n, "interrupts") {
                    Some(p) => match p.nth_gic_interrupt(0) {
                        Some(g) => g.intid(),
                        None => 34u32,
                    },
                    None => 34u32,
                };
                rtc_res = Some((b, irq));
            }
        }
    }
    if rtc_res.is_none() && ac.is_some() {
        rtc_res = probe_pl031_acpi();
    }
    if let Some((base, rtc_irq)) = rtc_res {
        let s = crate::rtc::init(crate::memory::p2v(base));
        if rtc_irq > 0 {
            crate::gic::register_irq(rtc_irq, "rtc-pl031", &PL031_IRQ_HANDLER);
            crate::gic::register_irq_name(rtc_irq, "rtc-pl031");
        }
        log_prefix_u64("rtc-pl031: setting system clock to ", s, " (seconds since the epoch)");
        let _ = crate::time::realtime_base();
        crate::vdso::update(0);
    } else {
        crate::time::set_realtime_ns(0);
    }

    // Probe GICv2m MSI, fw_cfg, ACPI GED, and PCI/virtio devices first so `root=/dev/vdX` can mount.
    let mut rep = Report { initramfs: None, initramfs_note: None, disk: false, mounted: Err(vfs::errno::ENODEV) };
    let v2m_acpi = match ac {
        Some(ref a) => match a.v2m {
            Some(ref m) => Some((m.base, m.spi_base, m.spi_count)),
            None => None,
        },
        None => None,
    };
    crate::gic::init_v2m(fdt.as_ref(), v2m_acpi);
    if let Some(ref f) = fdt {
        crate::fw_cfg::init(f);
    } else if let Some(ref a) = ac {
        if let Some((pa, sz)) = a.aml.fw_cfg {
            let _ = crate::fw_cfg::probe(pa, sz);
        }
        if let Some(girq) = a.aml.ged_irq {
            GED_IRQ.store(girq);
            crate::gic::register_irq(girq, "acpi-ged", &ACPI_GED_IRQ);
            crate::gic::register_irq_name(girq, "acpi-ged");
        }
    }
    let mcfg_ecam = match ac {
        Some(ref a) => a.mcfg_ecam,
        None => None,
    };
    let devs = crate::pci::probe_host(fdt.as_ref(), mcfg_ecam);
    // UEFI/ACPI boots may lack AML fw_cfg descriptor; probe QEMU `virt` standard MMIO fw_cfg safely.
    if !crate::fw_cfg::is_probed() && ac.is_some() {
        let _ = crate::fw_cfg::probe(crate::fw_cfg::QEMU_FW_CFG_PA, crate::fw_cfg::QEMU_FW_CFG_SIZE);
    }
    {
        let mut vn = 0usize;
        let mut di: usize = 0;
        while di < devs.len()
            invariant 0 <= di <= devs@.len(),
            decreases devs@.len() - di,
        {
            let d = devs[di];
            let bdf = fmt_pci_bdf(&d);
            let pci_dp = fmt_pci_devpath(&d);
            let is_virtio = d.vendor == crate::virtio::VENDOR;
            let modalias = fmt_pci_modalias(d.vendor, d.device, d.subsys_vendor, d.subsys_device, d.class);
            let mut extra_uevent: Vec<(String, String)> = Vec::new();
            extra_uevent.push((String::from("PCI_CLASS"), fmt_hex_width(d.class as u64, 6, true)));
            extra_uevent.push((String::from("PCI_ID"), fmt_pci_id_pair(d.vendor, d.device)));
            extra_uevent.push((String::from("PCI_SUBSYS_ID"), fmt_pci_id_pair(d.subsys_vendor, d.subsys_device)));
            extra_uevent.push((String::from("PCI_SLOT_NAME"), bdf.clone()));
            crate::devmodel::register(crate::devmodel::Device {
                devpath: pci_dp.clone(),
                subsystem: "pci",
                is_bus: true,
                devname: None,
                devnum: None,
                is_block: false,
                driver: if is_virtio { Some("virtio-pci") } else { None },
                modalias: Some(modalias),
                parent_devpath: None,
                extra_uevent,
            });
            if is_virtio && d.header_type == 0 {
                let vid = if d.device >= 0x1040 {
                    d.device - 0x1040
                } else {
                    match d.device { 0x1000 => 1, 0x1001 => 2, 0x1002 => 5, 0x1003 => 3, 0x1004 => 8, 0x1005 => 4, 0x1009 => 9, 0x1012 => 18, _ => 0 }
                };
                let vname = fmt_prefix_u64("virtio", vn as u64);
                vn = vn.saturating_add(1);
                let virt_dp = fmt_path2(pci_dp.as_str(), vname.as_str());
                let mut vdrv: Option<&'static str> = None;
                let mut vfeats: u64 = 0;
                if d.device == 0x1001 || d.device == 0x1042 {
                    if let Some(t) = crate::virtio::Transport::new(&d) {
                        if let Some(b) = VirtioBlk::probe_transport(t, Some(&d)) {
                            vfeats = b.t.features.load();
                            let is_none = DISK.lock_irqsave().is_none();
                            if is_none {
                                *DISK.lock_irqsave() = Some(b);
                            }
                            rep.disk = true;
                            vdrv = Some("virtio_blk");
                            BLK_PARENTS.lock_irqsave().push(virt_dp.clone());
                        }
                    }
                } else if d.device == 0x1005 || d.device == 0x1044 {
                    if let Some(t) = crate::virtio::Transport::new(&d) {
                        if let Some(r) = crate::virtio_rng::VirtioRng::probe_transport(t, Some(&d)) {
                            vfeats = r.t.features.load();
                            vdrv = Some("virtio_rng");
                            *RNG_PARENT.lock_irqsave() = Some(virt_dp.clone());
                        }
                    }
                } else if d.device == 0x1000 || d.device == 0x1041 {
                    if let Some(t) = crate::virtio::Transport::new(&d) {
                        if let Some(n) = crate::virtio_net::VirtioNet::probe_transport(t, Some(&d)) {
                            vfeats = n.feats;
                            vdrv = Some("virtio_net");
                            NET_PARENTS.lock_irqsave().push(virt_dp.clone());
                        }
                    }
                } else if d.device == 0x1003 || d.device == 0x1043 {
                    if let Some(t) = crate::virtio::Transport::new(&d) {
                        if let Some(c) = crate::virtio_console::VirtioConsole::probe_transport(t, Some(&d)) {
                            vfeats = c.feats;
                            vdrv = Some("virtio_console");
                            *CON_PARENT.lock_irqsave() = Some(virt_dp.clone());
                        }
                    }
                } else if d.device == 0x1002 || d.device == 0x1045 {
                    if let Some(t) = crate::virtio::Transport::new(&d) {
                        if let Some(bl) = crate::virtio_balloon::VirtioBalloon::probe_transport(t, Some(&d)) {
                            vfeats = bl.t.features.load();
                            vdrv = Some("virtio_balloon");
                        }
                    }
                } else if d.device == 0x1052 || d.device == 0x1012 {
                    if crate::input::VirtioInput::probe(&d, virt_dp.as_str()).is_some() {
                        vdrv = Some("virtio_input");
                        INPUT_PARENTS.lock_irqsave().push(virt_dp.clone());
                    }
                } else if d.device == 0x1050 {
                    if crate::virtio_gpu::VirtioGpu::probe(&d, pci_dp.as_str()).is_some() {
                        vdrv = Some("virtio_gpu");
                        *GPU_PCI_PARENT.lock_irqsave() = Some(pci_dp.clone());
                    }
                } else if d.device == 0x1059 {
                    if crate::virtio_snd::VirtioSnd::probe(&d, pci_dp.as_str()).is_some() {
                        vdrv = Some("virtio_snd");
                        *SND_PCI_PARENT.lock_irqsave() = Some(pci_dp.clone());
                    }
                } else if d.device == 0x105a {
                    if crate::virtio_fs::probe(&d) {
                        vdrv = Some("virtiofs");
                    }
                }
                let vdrv_str = match vdrv {
                    Some(s) => s,
                    None => "",
                };
                VIRTIO_DEVS.lock_irqsave().push((virt_dp.clone(), String::from(vdrv_str), vid as u32, vfeats));
                crate::devmodel::register(crate::devmodel::Device {
                    devpath: virt_dp,
                    subsystem: "virtio",
                    is_bus: true,
                    devname: None,
                    devnum: None,
                    is_block: false,
                    driver: vdrv,
                    modalias: Some(fmt_virtio_modalias(vid as u32)),
                    parent_devpath: Some(pci_dp),
                    extra_uevent: Vec::new(),
                });
            }
            di += 1;
        }
        if let Some(ref f) = fdt {
            let mut ns = f.nodes();
            while let Some(node) = f.next_compatible(&mut ns, "virtio,mmio")
                invariant
                    ns.spec_fdt() == *f,
                    ns.spec_wf(),
                decreases f.spec_structs_len() - ns.spec_pos(),
            {
                let (pa, sz) = match f.reg(node, 0) {
                    Some(pair) => pair,
                    None => continue,
                };
                let irq = match f.prop(node, "interrupts") {
                    Some(p) => match p.nth_gic_interrupt(0) {
                        Some(g) => g.intid(),
                        None => 0u32,
                    },
                    None => 0u32,
                };
                let t = match crate::virtio::Transport::new_mmio(pa, sz, irq) {
                    Some(tr) => tr,
                    None => continue,
                };
                let vid = t.device_id;
                let mut plat_dp = String::from("devices/platform/");
                vfs::vops::push_hex_u64(&mut plat_dp, pa);
                plat_dp.push_str(".virtio_mmio");
                crate::devmodel::register(crate::devmodel::Device {
                    devpath: plat_dp.clone(),
                    subsystem: "platform",
                    is_bus: true,
                    devname: None,
                    devnum: None,
                    is_block: false,
                    driver: Some("virtio-mmio"),
                    modalias: Some(String::from("of:Nvirtio_mmioT<NULL>Cvirtio,mmio")),
                    parent_devpath: None,
                    extra_uevent: Vec::new(),
                });
                let vname = fmt_prefix_u64("virtio", vn as u64);
                vn = vn.saturating_add(1);
                let virt_dp = fmt_path2(plat_dp.as_str(), vname.as_str());
                let mut vdrv: Option<&'static str> = None;
                let mut vfeats: u64 = 0;
                match vid {
                    1 => if let Some(n) = crate::virtio_net::VirtioNet::probe_transport(t, None) {
                        vfeats = n.feats;
                        vdrv = Some("virtio_net");
                        NET_PARENTS.lock_irqsave().push(virt_dp.clone());
                    },
                    2 => if let Some(b) = VirtioBlk::probe_transport(t, None) {
                        vfeats = b.t.features.load();
                        let is_none = DISK.lock_irqsave().is_none();
                        if is_none {
                            *DISK.lock_irqsave() = Some(b);
                        }
                        rep.disk = true;
                        vdrv = Some("virtio_blk");
                        BLK_PARENTS.lock_irqsave().push(virt_dp.clone());
                    },
                    3 => if let Some(c) = crate::virtio_console::VirtioConsole::probe_transport(t, None) {
                        vfeats = c.feats;
                        vdrv = Some("virtio_console");
                        *CON_PARENT.lock_irqsave() = Some(virt_dp.clone());
                    },
                    4 => if let Some(r) = crate::virtio_rng::VirtioRng::probe_transport(t, None) {
                        vfeats = r.t.features.load();
                        vdrv = Some("virtio_rng");
                        *RNG_PARENT.lock_irqsave() = Some(virt_dp.clone());
                    },
                    5 => if let Some(bl) = crate::virtio_balloon::VirtioBalloon::probe_transport(t, None) {
                        vfeats = bl.t.features.load();
                        vdrv = Some("virtio_balloon");
                    },
                    _ => {}
                }
                let vdrv_str = match vdrv {
                    Some(s) => s,
                    None => "",
                };
                VIRTIO_DEVS.lock_irqsave().push((virt_dp.clone(), String::from(vdrv_str), vid, vfeats));
                crate::devmodel::register(crate::devmodel::Device {
                    devpath: virt_dp,
                    subsystem: "virtio",
                    is_bus: true,
                    devname: None,
                    devnum: None,
                    is_block: false,
                    driver: vdrv,
                    modalias: Some(fmt_virtio_modalias(vid)),
                    parent_devpath: Some(plat_dp),
                    extra_uevent: Vec::new(),
                });
            }
        }
        *PCI.lock_irqsave() = devs;
    }

    let v = if let Some(dev) = root_dev {
        let rest = match str_strip_prefix(dev, "/dev/vd") {
            Some(s) => s,
            None => String::from("a"),
        };
        let rb = rest.as_str().as_bytes();
        let idx = if rb.len() > 0 && rb[0] >= b'a' {
            (rb[0] - b'a') as usize
        } else {
            0usize
        };
        let part: u32 = if rb.len() > 1 {
            match vfs::vops::parse_u64_dec(&rb[1..]) {
                Some(p) if p <= (u32::MAX as u64) => p as u32,
                _ => 0u32,
            }
        } else {
            0u32
        };
        let b_idx = if idx <= 0x0fff_ffff { idx as u32 } else { 0x0fff_ffffu32 };
        let rootfs = match open_ext4_for_blockdev(
            vfs::mkdev(254, (16u32 * b_idx).saturating_add(part)),
            vfs::MNT_RELATIME | if root_ro { vfs::MNT_RDONLY } else { 0 },
            "",
        ) {
            Ok(fs) => fs,
            Err(_) => crate::memory::fatal_halt("mount root ext4 failed"),
        };
        let v = Arc::new(Vfs::new_ro(rootfs, root_ro));
        log_mount_ext4_root(root_ro, idx);
        let _ = v.mkdir(v.root(), "/dev", 0o755);
        if let Ok(da) = v.resolve(v.root(), "/dev", true) {
            let devfs = vfs::FsHandle::new(Arc::new(RamFs::with_ns_clock_limit("devtmpfs", clock_ns, None)));
            let _ = v.mount(da, devfs.clone(), "devtmpfs");
            populate_devtmpfs(&devfs);
        }
        v
    } else {
        let v = Arc::new(Vfs::new(vfs::FsHandle::new(Arc::new(RamFs::with_ns_clock_limit("rootfs", clock_ns, None)))));
        let r = v.root();

        // The initramfs, if the loader gave us one: uncompressed newc cpio or gzip-compressed.
        let initrd = *INITRD.lock_irqsave(); // not in the if-let: its guard would live through the unpack
        if let Some((s, e)) = initrd {
            let initrd_len = match valid_initrd_span(s, e) {
                Some(n) => n,
                None => 0,
            };
            let magic_len = if initrd_len < 6 { initrd_len } else { 6 };
            let mut magic = vfs::vops::vec_zeroed(magic_len);
            if magic_len > 0 {
                crate::memory::read_phys_bytes(s, magic.as_mut_slice());
            }
            if magic.len() >= 2 && magic[0] == 0x1f && magic[1] == 0x8b {
                let src = PhysByteSource { pa: s, len: initrd_len };
                let mut sink = CpioSink { unpacker: vfs::cpio::StreamUnpacker::new(&v, r) };
                let dec_res = vfs::gzip::decompress_source_with_sink(&src, &mut sink);
                let fin_res = match dec_res {
                    Ok(()) => sink.unpacker.finish(),
                    Err(err) => Err(err),
                };
                match fin_res {
                    Ok(u) => {
                        log_initramfs_unpacked(&u);
                        rep.initramfs = Some(u);
                    }
                    Err(err) => {
                        rep.initramfs_note = Some("gzip/cpio unpack failed");
                        log_initramfs_err(err);
                    }
                }
            } else if magic.len() >= 6
                && (vfs::vops::bytes_eq(magic.as_slice(), b"070701")
                    || vfs::vops::bytes_eq(magic.as_slice(), b"070702"))
            {
                match unpack_raw_cpio_phys(&v, r, s, initrd_len) {
                    Ok(u) => {
                        log_initramfs_unpacked(&u);
                        rep.initramfs = Some(u);
                    }
                    Err(err) => log_initramfs_err(err),
                }
            } else {
                rep.initramfs_note = Some("not a newc cpio");
                log_line("initramfs: not a newc cpio");
            }
        }
        v
    };

    let r = v.root();
    let boot_dirs: [&str; 6] = ["/proc", "/sys", "/dev", "/mnt", "/mnt/disk", "/tmp"];
    let mut bdi: usize = 0;
    while bdi < 6
        invariant 0 <= bdi <= 6usize,
        decreases 6usize - bdi,
    {
        let _ = v.mkdir(r, boot_dirs[bdi], 0o755);
        bdi += 1;
    }

    // M7: the interfaces (lo, and eth0 for each virtio-net), and the stack's thread
    crate::net::iface::init();
    let ifaces = crate::net::iface::all();
    let mut ii: usize = 0;
    while ii < ifaces.len()
        invariant 0 <= ii <= ifaces@.len(),
        decreases ifaces@.len() - ii,
    {
        if let Some(ref d) = ifaces[ii].dev {
            d.ifindex.store(ifaces[ii].index);
        }
        ii += 1;
    }
    crate::net::ip::start();

    // Register block, net, console, misc, rtc and virtual tty/mem devices in devmodel.
    {
        let blk_ps = BLK_PARENTS.lock_irqsave().clone();
        let disks = crate::virtio_blk::disks();
        let mut bi: usize = 0;
        while bi < disks.len()
            invariant 0 <= bi <= disks@.len(),
            decreases disks@.len() - bi,
        {
            let name = fmt_vd_name(bi);
            let p = if bi < blk_ps.len() { Some(blk_ps[bi].clone()) } else { None };
            let dp = match p {
                Some(ref x) => fmt_concat3(x.as_str(), "/block/", name.as_str()),
                None => fmt_concat2("devices/virtual/block/", name.as_str()),
            };
            let mut ex: Vec<(String, String)> = Vec::new();
            ex.push((String::from("DEVTYPE"), String::from("disk")));
            crate::devmodel::register(crate::devmodel::Device {
                devpath: dp,
                subsystem: "block",
                is_bus: false,
                devname: Some(name),
                devnum: Some((254, (16u32).saturating_mul(if bi <= 0x0fff_ffff { bi as u32 } else { 0x0fff_ffffu32 }))),
                is_block: true,
                driver: None,
                modalias: None,
                parent_devpath: p,
                extra_uevent: ex,
            });
            bi += 1;
        }
        let net_ps = NET_PARENTS.lock_irqsave().clone();
        let mut eth_i = 0usize;
        let all_ifaces = crate::net::iface::all();
        let mut ni: usize = 0;
        while ni < all_ifaces.len()
            invariant 0 <= ni <= all_ifaces@.len(),
            decreases all_ifaces@.len() - ni,
        {
            let i_ref = &all_ifaces[ni];
            let iname = i_ref.name();
            let p = if i_ref.is_loopback() {
                None
            } else {
                let r = if eth_i < net_ps.len() { Some(net_ps[eth_i].clone()) } else { None };
                eth_i = eth_i.saturating_add(1);
                r
            };
            let dp = match p {
                Some(ref x) => fmt_concat3(x.as_str(), "/net/", iname.as_str()),
                None => fmt_concat2("devices/virtual/net/", iname.as_str()),
            };
            let mut ex: Vec<(String, String)> = Vec::new();
            ex.push((String::from("INTERFACE"), iname));
            ex.push((String::from("IFINDEX"), fmt_u64(i_ref.index as u64)));
            crate::devmodel::register(crate::devmodel::Device {
                devpath: dp,
                subsystem: "net",
                is_bus: false,
                devname: None,
                devnum: None,
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: p,
                extra_uevent: ex,
            });
            ni += 1;
        }
        if crate::virtio_console::get().is_some() {
            let p = CON_PARENT.lock_irqsave().clone();
            let ports = crate::virtio_console::ports();
            let mut ci: usize = 0;
            while ci < ports.len()
                invariant 0 <= ci <= ports@.len(),
                decreases ports@.len() - ci,
            {
                let port = &ports[ci];
                if port.port_id > 0 {
                    v.register_chrdev(vfs::mkdev(229, port.port_id), vfs::CharDeviceNodeHandle::new(port.clone()));
                }
                let nm = fmt_prefix_u64("hvc", port.port_id as u64);
                let dp = match p {
                    Some(ref x) => fmt_concat3(x.as_str(), "/tty/", nm.as_str()),
                    None => fmt_concat2("devices/virtual/tty/", nm.as_str()),
                };
                crate::devmodel::register(crate::devmodel::Device {
                    devpath: dp,
                    subsystem: "tty",
                    is_bus: false,
                    devname: Some(nm),
                    devnum: Some((229, port.port_id)),
                    is_block: false,
                    driver: None,
                    modalias: None,
                    parent_devpath: p.clone(),
                    extra_uevent: Vec::new(),
                });
                ci += 1;
            }
        }
        crate::zram::init_sys();
        if crate::virtio_rng::get().is_some() {
            let p = RNG_PARENT.lock_irqsave().clone();
            crate::devmodel::register(crate::devmodel::Device {
                devpath: String::from("devices/virtual/misc/hw_random"),
                subsystem: "misc",
                is_bus: false,
                devname: Some(String::from("hwrng")),
                devnum: Some((10, 183)),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: p,
                extra_uevent: Vec::new(),
            });
        }
        crate::devmodel::register(crate::devmodel::Device {
            devpath: String::from("devices/virtual/misc/vsock"),
            subsystem: "misc",
            is_bus: false,
            devname: Some(String::from("vsock")),
            devnum: Some((10, 125)),
            is_block: false,
            driver: None,
            modalias: None,
            parent_devpath: None,
            extra_uevent: Vec::new(),
        });
        crate::devmodel::register(crate::devmodel::Device {
            devpath: String::from("devices/platform/9000000.pl011"),
            subsystem: "platform",
            is_bus: true,
            devname: None,
            devnum: None,
            is_block: false,
            driver: Some("uart-pl011"),
            modalias: Some(String::from("of:Npl011T\0Carm,pl011")),
            parent_devpath: None,
            extra_uevent: Vec::new(),
        });
        if crate::pci::windows().1 > crate::pci::windows().0 {
            crate::devmodel::register(crate::devmodel::Device {
                devpath: String::from("devices/platform/4010000000.pcie"),
                subsystem: "platform",
                is_bus: true,
                devname: None,
                devnum: None,
                is_block: false,
                driver: Some("pci-host-generic"),
                modalias: Some(String::from("of:NpcieT\0Cpci-host-ecam-generic")),
                parent_devpath: None,
                extra_uevent: Vec::new(),
            });
        }
        if crate::rtc::present() {
            crate::devmodel::register(crate::devmodel::Device {
                devpath: String::from("devices/platform/9010000.pl031"),
                subsystem: "platform",
                is_bus: true,
                devname: None,
                devnum: None,
                is_block: false,
                driver: Some("rtc-pl031"),
                modalias: Some(String::from("of:Npl031T\0Carm,pl031")),
                parent_devpath: None,
                extra_uevent: Vec::new(),
            });
            crate::devmodel::register(crate::devmodel::Device {
                devpath: String::from("devices/platform/9010000.pl031/rtc/rtc0"),
                subsystem: "rtc",
                is_bus: false,
                devname: Some(String::from("rtc0")),
                devnum: Some((253, 0)),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: None,
                extra_uevent: Vec::new(),
            });
        }
        let inp_ps = INPUT_PARENTS.lock_irqsave().clone();
        let inp_devs = crate::input::devices();
        let mut ini: usize = 0;
        while ini < inp_devs.len()
            invariant 0 <= ini <= inp_devs@.len(),
            decreases inp_devs@.len() - ini,
        {
            let d = &inp_devs[ini];
            let p = if ini < inp_ps.len() { Some(inp_ps[ini].clone()) } else { None };
            let inp_idx_s = fmt_u64(d.idx as u64);
            let inp_dp = match p {
                Some(ref x) => fmt_concat3(x.as_str(), "/input/input", inp_idx_s.as_str()),
                None => fmt_concat2("devices/virtual/input/input", inp_idx_s.as_str()),
            };
            let ev_dp = fmt_concat3(inp_dp.as_str(), "/event", inp_idx_s.as_str());
            let ev_bmp = crate::input::format_bitmap(&d.ev_bits);
            let modalias = fmt_input_modalias(d.ids, ev_bmp.as_str());
            let mut extra_uevent: Vec<(String, String)> = Vec::new();
            extra_uevent.push((String::from("PRODUCT"), fmt_input_product(d.ids)));
            extra_uevent.push((String::from("NAME"), fmt_quoted(d.name.as_str())));
            extra_uevent.push((String::from("PHYS"), fmt_quoted(d.phys.as_str())));
            extra_uevent.push((String::from("PROP"), crate::input::format_bitmap(&d.prop_bits)));
            extra_uevent.push((String::from("EV"), ev_bmp));
            if d.ev_bits[0] & (1 << 1) != 0 { extra_uevent.push((String::from("KEY"), crate::input::format_bitmap(&d.key_bits))); }
            if d.ev_bits[0] & (1 << 2) != 0 { extra_uevent.push((String::from("REL"), crate::input::format_bitmap(&d.rel_bits))); }
            if d.ev_bits[0] & (1 << 3) != 0 { extra_uevent.push((String::from("ABS"), crate::input::format_bitmap(&d.abs_bits))); }
            if d.ev_bits[0] & (1 << 4) != 0 { extra_uevent.push((String::from("MSC"), crate::input::format_bitmap(&d.msc_bits))); }
            if d.ev_bits[2] & (1 << 1) != 0 { extra_uevent.push((String::from("LED"), crate::input::format_bitmap(&d.led_bits))); }
            if d.ev_bits[0] & (1 << 5) != 0 { extra_uevent.push((String::from("SW"), crate::input::format_bitmap(&d.sw_bits))); }
            crate::devmodel::register(crate::devmodel::Device {
                devpath: inp_dp.clone(),
                subsystem: "input",
                is_bus: false,
                devname: None,
                devnum: None,
                is_block: false,
                driver: None,
                modalias: Some(modalias),
                parent_devpath: p,
                extra_uevent,
            });
            crate::devmodel::register(crate::devmodel::Device {
                devpath: ev_dp,
                subsystem: "input",
                is_bus: false,
                devname: Some(fmt_concat2("input/event", inp_idx_s.as_str())),
                devnum: Some((13, 64u32.saturating_add({ #[verifier::truncate] let x = d.idx as u32; x }))),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: Some(inp_dp),
                extra_uevent: Vec::new(),
            });
            ini += 1;
        }
        if crate::virtio_gpu::get().is_some() {
            let p = match GPU_PCI_PARENT.lock_irqsave().clone() {
                Some(s) => s,
                None => String::from("devices/platform"),
            };
            let drm_base = fmt_concat2(p.as_str(), "/drm");
            let card_dp = fmt_concat2(drm_base.as_str(), "/card0");
            let rend_dp = fmt_concat2(drm_base.as_str(), "/renderD128");
            let mut ex1: Vec<(String, String)> = Vec::new();
            ex1.push((String::from("DEVTYPE"), String::from("drm_minor")));
            crate::devmodel::register(crate::devmodel::Device {
                devpath: card_dp.clone(),
                subsystem: "drm",
                is_bus: false,
                devname: Some(String::from("dri/card0")),
                devnum: Some((226, 0)),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: Some(p.clone()),
                extra_uevent: ex1,
            });
            let mut ex2: Vec<(String, String)> = Vec::new();
            ex2.push((String::from("DEVTYPE"), String::from("drm_minor")));
            crate::devmodel::register(crate::devmodel::Device {
                devpath: rend_dp,
                subsystem: "drm",
                is_bus: false,
                devname: Some(String::from("dri/renderD128")),
                devnum: Some((226, 128)),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: Some(p),
                extra_uevent: ex2,
            });
            crate::devmodel::register(crate::devmodel::Device {
                devpath: fmt_concat2(card_dp.as_str(), "/card0-Virtual-1"),
                subsystem: "drm",
                is_bus: false,
                devname: None,
                devnum: None,
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: Some(card_dp),
                extra_uevent: Vec::new(),
            });
        }
        if crate::virtio_snd::present() {
            let p = match SND_PCI_PARENT.lock_irqsave().clone() {
                Some(s) => s,
                None => String::from("devices/platform"),
            };
            let snd_base = fmt_concat2(p.as_str(), "/sound");
            let card_dp = fmt_concat2(snd_base.as_str(), "/card0");
            crate::devmodel::register(crate::devmodel::Device {
                devpath: card_dp.clone(),
                subsystem: "sound",
                is_bus: false,
                devname: None,
                devnum: None,
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: Some(p),
                extra_uevent: Vec::new(),
            });
            crate::devmodel::register(crate::devmodel::Device {
                devpath: fmt_concat2(card_dp.as_str(), "/controlC0"),
                subsystem: "sound",
                is_bus: false,
                devname: Some(String::from("snd/controlC0")),
                devnum: Some((116, 0)),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: Some(card_dp.clone()),
                extra_uevent: Vec::new(),
            });
            crate::devmodel::register(crate::devmodel::Device {
                devpath: fmt_concat2(card_dp.as_str(), "/pcmC0D0p"),
                subsystem: "sound",
                is_bus: false,
                devname: Some(String::from("snd/pcmC0D0p")),
                devnum: Some((116, 16)),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: Some(card_dp.clone()),
                extra_uevent: Vec::new(),
            });
            if crate::virtio_snd::has_capture() {
                crate::devmodel::register(crate::devmodel::Device {
                    devpath: fmt_concat2(card_dp.as_str(), "/pcmC0D0c"),
                    subsystem: "sound",
                    is_bus: false,
                    devname: Some(String::from("snd/pcmC0D0c")),
                    devnum: Some((116, 24)),
                    is_block: false,
                    driver: None,
                    modalias: None,
                    parent_devpath: Some(card_dp),
                    extra_uevent: Vec::new(),
                });
            }
            crate::devmodel::register(crate::devmodel::Device {
                devpath: String::from("devices/virtual/sound/timer"),
                subsystem: "sound",
                is_bus: false,
                devname: Some(String::from("snd/timer")),
                devnum: Some((116, 33)),
                is_block: false,
                driver: None,
                modalias: None,
                parent_devpath: None,
                extra_uevent: Vec::new(),
            });
        }
        crate::devmodel::register(crate::devmodel::Device {
            devpath: String::from("devices/virtual/vtconsole/vtcon0"),
            subsystem: "vtconsole",
            is_bus: false,
            devname: None,
            devnum: None,
            is_block: false,
            driver: None,
            modalias: None,
            parent_devpath: None,
            extra_uevent: Vec::new(),
        });
        let nodes = crate::devices::NODES;
        let mut noi: usize = 0;
        while noi < nodes.len()
            invariant 0 <= noi <= nodes@.len(),
            decreases nodes@.len() - noi,
        {
            let (name, _, maj, min) = nodes[noi];
            register_virtual_node(name, maj, min);
            noi += 1;
        }
        let extra_ttys: [(&str, u32); 6] = [
            ("tty7", 7), ("tty8", 8), ("tty9", 9), ("tty10", 10), ("tty11", 11), ("tty12", 12),
        ];
        let mut eti: usize = 0;
        while eti < 6
            invariant 0 <= eti <= 6usize,
            decreases 6usize - eti,
        {
            let (name, min) = extra_ttys[eti];
            register_virtual_node(name, 4, min);
            eti += 1;
        }
    }
    // /proc and /sys after the probe: sysfs lists what it found
    let proc_ = new_proc(v.clone());
    let sys = new_sys();
    let pa = match v.resolve(r, "/proc", true) {
        Ok(loc) => loc,
        Err(_) => crate::memory::fatal_halt("/proc"),
    };
    let _ = v.mount(pa, vfs::FsHandle::new(proc_), "proc");
    let sa = match v.resolve(r, "/sys", true) {
        Ok(loc) => loc,
        Err(_) => crate::memory::fatal_halt("/sys"),
    };
    let _ = v.mount(sa, sys, "sysfs");
    if let Ok(psa) = v.resolve(r, "/sys/fs/pstore", true) {
        let _ = v.mount(psa, crate::pstore_quota::pstore_fs_handle(), "pstore");
    }
    crate::selinux::init();
    if let Ok(sla) = v.resolve(r, "/sys/fs/selinux", true) {
        let _ = v.mount(sla, vfs::FsHandle::new(crate::selinux::new_selinuxfs()), "selinuxfs");
    }
    let mlim = (crate::memory::total_kb() as u64).saturating_mul(512).max(16 * 1024 * 1024);
    let memfd = Arc::new(RamFs::with_ns_clock_limit("memfd", clock_ns, Some(mlim)));
    let mloc = v.mount_detached(vfs::FsHandle::new(memfd.clone()), memfd.root(), "memfd:", false);
    *MEMFD_RAM.lock_irqsave() = Some(memfd);
    MEMFD_MNT.store(mloc.mnt);
    let hugetlb = new_hugetlbfs();
    let hloc = v.mount_detached(hugetlb.clone(), hugetlb.root(), "hugetlbfs", false);
    *HUGETLB_RAM.lock_irqsave() = Some(hugetlb);
    HUGETLB_MNT.store(hloc.mnt);
    *NS.lock_irqsave() = Some(v.clone());
    crate::sched::set_init_vfs(v.clone());
    if root_dev.is_none() && rep.disk && mount_disk_at_boot {
        rep.mounted = mount_disk(&v, "/mnt/disk");
        match rep.mounted {
            Ok(()) => log_line("EXT4-fs (vda): mounted filesystem at /mnt/disk"),
            Err(e) => log_ext4_vda_err(e),
        }
    }
    rep
}

/// The configuration this kernel is, as kernel/configs.c's IKCONFIG shows
/// it: only what Lane B really implements, so a test that needs something
/// else reads its absence here and says TCONF instead of failing.
pub const KCONFIG: &str = "\
CONFIG_ARM64=y
CONFIG_64BIT=y
CONFIG_MMU=y
CONFIG_SMP=y
CONFIG_NR_CPUS=8
CONFIG_PREEMPT=y
CONFIG_HZ_250=y
CONFIG_HZ=250
CONFIG_HIGH_RES_TIMERS=y
CONFIG_MULTIUSER=y
CONFIG_FUTEX=y
CONFIG_EPOLL=y
CONFIG_EVENTFD=y
CONFIG_TIMERFD=y
CONFIG_ANON_INODES=y
CONFIG_PROC_FS=y
CONFIG_SYSCTL=y
CONFIG_PROC_SYSCTL=y
CONFIG_SYSFS=y
CONFIG_TMPFS=y
CONFIG_TMPFS_XATTR=y
CONFIG_HUGETLBFS=y
CONFIG_TRANSPARENT_HUGEPAGE=y
CONFIG_TRANSPARENT_HUGEPAGE_MADVISE=y
CONFIG_KSM=y
CONFIG_SWAP=y
CONFIG_ZRAM=y
CONFIG_ZSWAP=y
CONFIG_DEVTMPFS=y
CONFIG_EXT4_FS=y
CONFIG_BLOCK=y
CONFIG_BLK_DEV_LOOP=y
CONFIG_VIRTIO=y
CONFIG_VIRTIO_PCI=y
CONFIG_VIRTIO_BLK=y
CONFIG_HW_RANDOM_VIRTIO=y
CONFIG_RTC_DRV_PL031=y
CONFIG_SERIAL_AMBA_PL011=y
CONFIG_PCI=y
CONFIG_PCI_HOST_GENERIC=y
CONFIG_ARM_GIC_V3=y
CONFIG_ARM_PSCI_FW=y
CONFIG_EFI=y
CONFIG_EFI_STUB=y
CONFIG_ACPI=y
CONFIG_HOTPLUG_CPU=y
CONFIG_PRINTK=y
CONFIG_LOCKDEP=y
CONFIG_BINFMT_ELF=y
CONFIG_BINFMT_SCRIPT=y
CONFIG_UNIX=y
CONFIG_NET=y
CONFIG_INET=y
CONFIG_IPV6=y
CONFIG_PACKET=y
CONFIG_VETH=y
CONFIG_DUMMY=y
CONFIG_VLAN_8021Q=y
CONFIG_MACVLAN=y
CONFIG_TUN=y
CONFIG_NET_RX_BUSY_POLL=y
CONFIG_INET_DIAG=y
CONFIG_INET_TCP_DIAG=y
CONFIG_INET_UDP_DIAG=y
CONFIG_NAMESPACES=y
CONFIG_USER_NS=y
CONFIG_UTS_NS=y
CONFIG_NET_NS=y
CONFIG_PID_NS=y
CONFIG_TIME_NS=y
CONFIG_SYSVIPC=y
CONFIG_CHECKPOINT_RESTORE=y
CONFIG_AIO=y
CONFIG_VIRTIO_NET=y
CONFIG_NETLINK=y
CONFIG_VSOCKETS=y
CONFIG_VT=y
CONFIG_VT_CONSOLE=y
CONFIG_UNIX98_PTYS=y
CONFIG_DEVPTS_FS=y
CONFIG_CGROUPS=y
CONFIG_CGROUP_PIDS=y
CONFIG_MEMCG=y
CONFIG_VIRTIO_CONSOLE=y
CONFIG_VIRTIO_BALLOON=y
CONFIG_FW_CFG_SYSFS=y
CONFIG_VIRTIO_INPUT=y
CONFIG_INPUT_EVDEV=y
CONFIG_INOTIFY_USER=y
CONFIG_DNOTIFY=y
CONFIG_FANOTIFY=y
CONFIG_FANOTIFY_ACCESS_PERMISSIONS=y
CONFIG_MEMFD_CREATE=y
CONFIG_OVERLAY_FS=y
CONFIG_FUSE_FS=y
CONFIG_USERFAULTFD=y
CONFIG_HAVE_ARCH_USERFAULTFD_WP=y
CONFIG_BSD_PROCESS_ACCT=y
CONFIG_BSD_PROCESS_ACCT_V3=y
CONFIG_SECCOMP=y
CONFIG_SECCOMP_FILTER=y
CONFIG_KEYS=y
CONFIG_SECURITY=y
CONFIG_SECURITYFS=y
CONFIG_SECURITY_LANDLOCK=y
CONFIG_MAGIC_SYSRQ=y
CONFIG_DRM=y
CONFIG_DRM_KMS_HELPER=y
CONFIG_DRM_VIRTIO_GPU=y
CONFIG_DRM_VIRTIO_GPU_KMS=y
CONFIG_DMA_SHARED_BUFFER=y
CONFIG_MODULES=y
CONFIG_MODULE_UNLOAD=y
CONFIG_TRACING=y
CONFIG_FTRACE=y
CONFIG_FUNCTION_TRACER=y
CONFIG_DEBUG_FS=y
CONFIG_KALLSYMS=y
CONFIG_BPF=y
CONFIG_BPF_SYSCALL=y
CONFIG_BPF_JIT=y
CONFIG_IO_URING=y
CONFIG_VIRTIO_MMIO=y
CONFIG_PCI_MSI=y
CONFIG_CRYPTO_LZ4=y
CONFIG_CRYPTO_LZO=y
CONFIG_NUMA=y
CONFIG_KEXEC=y
CONFIG_KEXEC_FILE=y
CONFIG_CRASH_DUMP=y
CONFIG_PM=y
CONFIG_SUSPEND=y
CONFIG_HIBERNATION=y
CONFIG_COMPAT=y
CONFIG_XFRM=y
CONFIG_XFRM_USER=y
CONFIG_INET_ESP=y
CONFIG_INET_AH=y
CONFIG_INET_IPCOMP=y
CONFIG_INET6_ESP=y
CONFIG_INET6_AH=y
CONFIG_INET6_IPCOMP=y
CONFIG_VIRTIO_FS=y
CONFIG_PSTORE=y
CONFIG_PSTORE_RAM=y
CONFIG_PSTORE_PMSG=y
CONFIG_QUOTA=y
CONFIG_QFMT_V2=y
CONFIG_CGROUP_NET_CLASSID=y
CONFIG_CGROUP_NET_PRIO=y
CONFIG_GPIOLIB=y
CONFIG_GPIO_CDEV=y
CONFIG_I2C=y
CONFIG_I2C_CHARDEV=y
CONFIG_COMMON_CLK=y
CONFIG_IOMMU_API=y
CONFIG_VIRTIO_IOMMU=y
CONFIG_NVMEM=y
CONFIG_FW_LOADER=y
CONFIG_MEMORY_FAILURE=y
CONFIG_MEMORY_HOTPLUG=y
CONFIG_SWIOTLB=y
CONFIG_ARM64_BTI=y
# CONFIG_ARM64_MTE is not set
CONFIG_ARCH_HAS_PKEYS=y
";

fn push_u64_space(out: &mut String, v: u64, width: usize) {
    vfs::vops::push_dec_u64_padded(out, v, width, ' ');
}

fn push_meminfo_kb(out: &mut String, prefix: &str, v: u64) {
    out.push_str(prefix);
    push_u64_space(out, v, 8);
    out.push_str(" kB\n");
}

fn push_meminfo_hp(out: &mut String, prefix: &str, v: u64) {
    out.push_str(prefix);
    push_u64_space(out, v, 5);
    out.push('\n');
}

fn fmt_proc_uptime() -> String {
    let now_i = crate::time::now_ns() as i128;
    let off_i = crate::nsproxy::timens_offset_ns(7);
    let boot_ns = if off_i > 0 && now_i > i128::MAX - off_i {
        i128::MAX
    } else if off_i < 0 && now_i < i128::MIN - off_i {
        i128::MIN
    } else {
        now_i + off_i
    };
    let mut sec = boot_ns / 1_000_000_000i128;
    let mut rem = boot_ns % 1_000_000_000i128;
    if rem < 0 {
        rem += 1_000_000_000i128;
        if sec > i128::MIN {
            sec -= 1;
        }
    }
    let centis = (rem / 10_000_000i128) as u64;
    let mut s = String::new();
    if sec < 0 {
        s.push('-');
        let abs_sec = if sec == i128::MIN { u64::MAX } else { (-sec) as u64 };
        vfs::vops::push_dec_u64(&mut s, abs_sec);
    } else {
        vfs::vops::push_dec_u64(&mut s, sec as u64);
    }
    s.push('.');
    vfs::vops::push_dec_u64_padded(&mut s, centis, 2, '0');
    s.push_str(" 0.00\n");
    s
}

fn fmt_proc_meminfo() -> String {
    let st = crate::usermm::meminfo_stats();
    let hp = read_hugetlb_pool(false);
    // Anonymous and shmem pages are not aged: all of them are active.
    let active_anon_kb = st.anon_pages_kb.saturating_add(st.shmem_kb);
    let active_kb = active_anon_kb.saturating_add(st.active_file_kb);
    let mut s = vfs::vops::string_with_capacity(1536);
    push_meminfo_kb(&mut s, "MemTotal:       ", st.total_kb);
    push_meminfo_kb(&mut s, "MemFree:        ", st.free_kb);
    push_meminfo_kb(&mut s, "MemAvailable:   ", st.available_kb);
    push_meminfo_kb(&mut s, "Buffers:        ", st.buffers_kb);
    push_meminfo_kb(&mut s, "Cached:         ", st.cached_kb);
    s.push_str("SwapCached:            0 kB\n");
    push_meminfo_kb(&mut s, "Active:         ", active_kb);
    push_meminfo_kb(&mut s, "Inactive:       ", st.inactive_file_kb);
    push_meminfo_kb(&mut s, "Active(anon):   ", active_anon_kb);
    s.push_str("Inactive(anon):        0 kB\n");
    push_meminfo_kb(&mut s, "Active(file):   ", st.active_file_kb);
    push_meminfo_kb(&mut s, "Inactive(file): ", st.inactive_file_kb);
    push_meminfo_kb(&mut s, "Dirty:          ", st.dirty_kb);
    s.push_str("Writeback:             0 kB\n");
    push_meminfo_kb(&mut s, "AnonPages:      ", st.anon_pages_kb);
    push_meminfo_kb(&mut s, "Mapped:         ", st.mapped_kb);
    push_meminfo_kb(&mut s, "Shmem:          ", st.shmem_kb);
    push_meminfo_kb(&mut s, "Slab:           ", st.slab_kb);
    push_meminfo_kb(&mut s, "SReclaimable:   ", st.slab_kb);
    s.push_str("SUnreclaim:            0 kB\n");
    push_meminfo_kb(&mut s, "PageTables:     ", st.page_tables_kb);
    push_meminfo_kb(&mut s, "CommitLimit:    ", st.commit_limit_kb);
    push_meminfo_kb(&mut s, "Committed_AS:   ", st.committed_as_kb);
    push_meminfo_kb(&mut s, "SwapTotal:      ", st.swap_total_kb);
    push_meminfo_kb(&mut s, "SwapFree:       ", st.swap_free_kb);
    push_meminfo_kb(&mut s, "AnonHugePages:  ", st.anon_hugepages_kb);
    push_meminfo_hp(&mut s, "HugePages_Total:   ", hp.total);
    push_meminfo_hp(&mut s, "HugePages_Free:    ", hp.free);
    push_meminfo_hp(&mut s, "HugePages_Rsvd:    ", hp.resv);
    push_meminfo_hp(&mut s, "HugePages_Surp:    ", hp.surp);
    s.push_str("Hugepagesize:       2048 kB\n");
    s
}

fn fmt_proc_cpuinfo() -> String {
    let ids = crate::exceptions::arm64_id_regs();
    let (hw1, hw2) = crate::exceptions::compute_arm64_hwcaps(&ids);
    let fvec = crate::exceptions::cpuinfo_feature_names(hw1, hw2);
    let mut feats = String::new();
    let mut fi: usize = 0;
    while fi < fvec.len()
        invariant 0 <= fi <= fvec@.len(),
        decreases fvec@.len() - fi,
    {
        if fi > 0 {
            feats.push(' ');
        }
        feats.push_str(fvec[fi]);
        fi += 1;
    }
    let bogomips = crate::time::freq() / 500_000;
    let impl_byte = (ids.midr >> 24) & 0xff;
    let poss = crate::smp::possible();
    let mut s = String::new();
    let mut c: usize = 0;
    while c < poss
        invariant 0 <= c <= poss,
        decreases poss - c,
    {
        if crate::smp::is_online(c) {
            s.push_str("processor\t: ");
            vfs::vops::push_dec_u64(&mut s, c as u64);
            s.push_str("\nBogoMIPS\t: ");
            vfs::vops::push_dec_u64(&mut s, bogomips);
            s.push_str(".00\nFeatures\t: ");
            s.push_str(feats.as_str());
            s.push_str("\nCPU implementer\t: 0x");
            vfs::vops::push_hex_u64_padded(&mut s, impl_byte, 2, false);
            s.push_str("\n\n");
        }
        c += 1;
    }
    s
}

fn fmt_proc_loadavg() -> String {
    let (n, last) = {
        let p = crate::process::PROCS.lock_irqsave();
        let keys = vfs::vops::btree_keys(&*p);
        let last_pid = if keys.is_empty() { 1 } else { keys[keys.len() - 1] };
        (p.len(), last_pid)
    };
    let mut s = String::from("0.00 0.00 0.00 1/");
    vfs::vops::push_dec_u64(&mut s, n as u64);
    s.push(' ');
    vfs::vops::push_dec_u64(&mut s, last as u64);
    s.push('\n');
    s
}

fn fmt_proc_buddyinfo() -> String {
    let o = crate::memory::with_zone!(|z| z.free_per_order());
    let mut s = String::from("Node 0, zone   Normal");
    let mut i: usize = 0;
    while i < 11
        invariant 0 <= i <= 11usize,
        decreases 11usize - i,
    {
        s.push(' ');
        push_u64_space(&mut s, o[i] as u64, 6);
        i += 1;
    }
    s.push('\n');
    s
}

fn fmt_proc_diskstats() -> String {
    let mut s = String::new();
    let disks = crate::virtio_blk::disks();
    let mut di: usize = 0;
    while di < disks.len()
        invariant 0 <= di <= disks@.len(),
        decreases disks@.len() - di,
    {
        let d = &disks[di];
        let rd = d.reads.load();
        let wr = d.writes.load();
        let fl = d.flushes.load();
        let dc = d.discards.load();
        s.push_str(" 254 ");
        push_u64_space(&mut s, (16u64).saturating_mul(di as u64), 7);
        s.push(' ');
        let vn = fmt_vd_name(di);
        s.push_str(vn.as_str());
        s.push(' ');
        vfs::vops::push_dec_u64(&mut s, rd);
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, rd.saturating_mul(8));
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, wr);
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, wr.saturating_mul(8));
        s.push_str(" 0 0 0 0 0 0 0 0 ");
        vfs::vops::push_dec_u64(&mut s, fl);
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, dc);
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, dc.saturating_mul(8));
        s.push_str(" 0\n");
        di += 1;
    }
    let zstats = crate::zram::stats_for_diskstats();
    let mut zi: usize = 0;
    while zi < zstats.len()
        invariant 0 <= zi <= zstats@.len(),
        decreases zstats@.len() - zi,
    {
        let (id, rd, rsec, wr, wsec) = zstats[zi];
        s.push_str(" 252 ");
        push_u64_space(&mut s, id as u64, 7);
        s.push_str(" zram");
        vfs::vops::push_dec_u64(&mut s, id as u64);
        s.push(' ');
        vfs::vops::push_dec_u64(&mut s, rd);
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, rsec);
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, wr);
        s.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut s, wsec);
        s.push_str(" 0 0 0 0 0 0 0 0 0 0\n");
        zi += 1;
    }
    let lidxs = crate::loopdev::indices();
    let mut li: usize = 0;
    while li < lidxs.len()
        invariant 0 <= li <= lidxs@.len(),
        decreases lidxs@.len() - li,
    {
        let idx = lidxs[li];
        let sz = crate::loopdev::size_sectors(idx);
        if sz > 0 {
            s.push_str("   7 ");
            push_u64_space(&mut s, idx as u64, 7);
            s.push_str(" loop");
            vfs::vops::push_dec_u64(&mut s, idx as u64);
            s.push_str(" 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n");
        }
        li += 1;
    }
    s
}

fn push_hex_range_label(out: &mut String, indent: &str, lo: u64, hi: u64, width: usize, label: &str) {
    out.push_str(indent);
    vfs::vops::push_hex_u64_padded(out, lo, width, false);
    out.push('-');
    vfs::vops::push_hex_u64_padded(out, hi, width, false);
    out.push_str(" : ");
    out.push_str(label);
    out.push('\n');
}

fn fmt_proc_iomem() -> String {
    let total_b = (crate::memory::total_kb() as u64).saturating_mul(1024);
    let (m32_base, m32_end, m64_base, m64_end, _, _, _) = crate::pci::windows();
    let mut s = String::from("08000000-080bffff : GIC\n09000000-09000fff : pl011\n");
    if crate::rtc::present() {
        s.push_str("09010000-09010fff : pl031\n");
    }
    if crate::fw_cfg::is_probed() {
        s.push_str("09020000-09020017 : fw_cfg\n");
    }
    if m32_end > m32_base {
        push_hex_range_label(&mut s, "", m32_base, m32_end - 1, 8, "PCI Bus 0000:00");
        let pci = PCI.lock_irqsave().clone();
        let mut pi: usize = 0;
        while pi < pci.len()
            invariant 0 <= pi <= pci@.len(),
            decreases pci@.len() - pi,
        {
            let d = pci[pi];
            let bdf = fmt_pci_bdf(&d);
            let mut bi: usize = 0;
            while bi < 6
                invariant 0 <= bi <= 6usize,
                decreases 6usize - bi,
            {
                if !d.is_io[bi] && d.bar_sizes[bi] > 0 {
                    push_hex_range_label(&mut s, "  ", d.bars[bi], d.bars[bi].saturating_add(d.bar_sizes[bi]).saturating_sub(1), 8, bdf.as_str());
                }
                bi += 1;
            }
            pi += 1;
        }
    }
    let ram_end = 0x4000_0000u64.saturating_add(total_b).saturating_sub(1);
    push_hex_range_label(&mut s, "", 0x4000_0000u64, ram_end, 8, "System RAM");
    if m64_end > m64_base {
        push_hex_range_label(&mut s, "", m64_base, m64_end - 1, 8, "PCI Bus 0000:00 (64-bit)");
    }
    s
}

fn fmt_proc_ioports() -> String {
    let (_, _, _, _, _io_cpu, io_pci, io_sz) = crate::pci::windows();
    if io_sz == 0 {
        return String::new();
    }
    let mut s = String::new();
    push_hex_range_label(&mut s, "", io_pci, io_pci.saturating_add(io_sz).saturating_sub(1), 4, "PCI Bus 0000:00");
    let pci = PCI.lock_irqsave().clone();
    let mut pi: usize = 0;
    while pi < pci.len()
        invariant 0 <= pi <= pci@.len(),
        decreases pci@.len() - pi,
    {
        let d = pci[pi];
        let bdf = fmt_pci_bdf(&d);
        let mut bi: usize = 0;
        while bi < 6
            invariant 0 <= bi <= 6usize,
            decreases 6usize - bi,
        {
            if d.is_io[bi] && d.bar_sizes[bi] > 0 {
                push_hex_range_label(&mut s, "  ", d.bars[bi], d.bars[bi].saturating_add(d.bar_sizes[bi]).saturating_sub(1), 4, bdf.as_str());
            }
            bi += 1;
        }
        pi += 1;
    }
    s
}

fn fmt_proc_kpage(kind: u8) -> Vec<u8> {
    let mut out = Vec::with_capacity(64 * 8);
    let st = crate::usermm::meminfo_stats();
    let active_raw = st.mapped_kb / 4;
    let active = if active_raw < 1 { 1u64 } else { active_raw };
    let active_cap = if active < 64 { active } else { 64 };
    let slab_raw = st.slab_kb / 4;
    let slab = if slab_raw < 16 { slab_raw } else { 16 };
    let anon_raw = st.anon_pages_kb / 4;
    let anon = if anon_raw < 32 { anon_raw } else { 32 };
    let mut idx: u64 = 0;
    while idx < 64
        invariant
            0 <= idx <= 64u64,
            slab <= 16u64,
            anon <= 32u64,
        decreases 64u64 - idx,
    {
        let val: u64 = if kind == 0 {
            1u64
        } else if kind == 1 {
            if idx < active_cap { 1u64 } else { 0u64 }
        } else if idx < slab {
            1u64 << 7u64
        } else if idx < slab + anon {
            (1u64 << 2u64) | (1u64 << 5u64) | (1u64 << 12u64)
        } else {
            0u64
        };
        let le = vfs::vops::u64_to_le(val);
        vfs::vops::vec_extend_from_slice(&mut out, &le);
        idx += 1;
    }
    out
}

fn fmt_proc_partitions() -> String {
    let mut s = String::from("major minor  #blocks  name\n\n");
    let disks = crate::virtio_blk::disks();
    let mut di: usize = 0;
    while di < disks.len()
        invariant 0 <= di <= disks@.len(),
        decreases disks@.len() - di,
    {
        let d = &disks[di];
        let vname = fmt_vd_name(di);
        s.push_str(" 254 ");
        push_u64_space(&mut s, (16u64).saturating_mul(di as u64), 8);
        s.push(' ');
        push_u64_space(&mut s, d.capacity / 2, 10);
        s.push(' ');
        s.push_str(vname.as_str());
        s.push('\n');
        let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(d.clone()), d.capacity);
        let mut pi: usize = 0;
        while pi < parts.len()
            invariant 0 <= pi <= parts@.len(),
            decreases parts@.len() - pi,
        {
            let p = &parts[pi];
            if p.index >= 1 && p.index < 16 {
                s.push_str(" 254 ");
                push_u64_space(&mut s, (16u64).saturating_mul(di as u64).saturating_add(p.index as u64), 8);
                s.push(' ');
                push_u64_space(&mut s, p.sector_count / 2, 10);
                s.push(' ');
                s.push_str(vname.as_str());
                vfs::vops::push_dec_u64(&mut s, p.index as u64);
                s.push('\n');
            }
            pi += 1;
        }
        di += 1;
    }
    s
}

fn push_slab_row(out: &mut String, head: &str, mid: &str, a: u64, b: u64, c: u64, d: u64) {
    out.push_str(head);
    push_u64_space(out, a, 6);
    out.push(' ');
    push_u64_space(out, b, 6);
    out.push_str(mid);
    push_u64_space(out, c, 6);
    out.push(' ');
    push_u64_space(out, d, 6);
    out.push_str("      0\n");
}

fn fmt_proc_slabinfo() -> String {
    let st = crate::usermm::meminfo_stats();
    let n_procs_raw = crate::process::PROCS.lock_irqsave().len() as u64;
    let n_procs = if n_procs_raw < 1 { 1u64 } else { n_procs_raw };
    let sb8 = st.slab_kb.saturating_mul(8);
    let np4 = n_procs.saturating_mul(4);
    let slab_objs = if sb8 > np4 { sb8 } else { np4 };
    let np6 = n_procs.saturating_mul(6);
    let vm_slabs = np6.saturating_add(20) / 21;
    let fc_slabs = n_procs.saturating_add(10) / 11;
    let d_slabs = if slab_objs / 42 > 1 { slab_objs / 42 } else { 1u64 };
    let i_slabs = if slab_objs / 48 > 1 { slab_objs / 48 } else { 1u64 };
    let k_slabs = if slab_objs / 32 > 1 { slab_objs / 32 } else { 1u64 };
    let mut s = String::from(
        "slabinfo - version: 2.1\n\
         # name            <active_objs> <num_objs> <objsize> <objperslab> <pagesperslab> : tunables <limit> <batchcount> <sharedfactor> : slabdata <active_slabs> <num_slabs> <sharedavail>\n",
    );
    push_slab_row(&mut s, "task_struct       ", "  4096    1    1 : tunables    0    0    0 : slabdata ", n_procs, n_procs, n_procs, n_procs);
    push_slab_row(&mut s, "vm_area_struct    ", "   192   21    1 : tunables    0    0    0 : slabdata ", np6, vm_slabs.saturating_mul(21), vm_slabs, vm_slabs);
    push_slab_row(&mut s, "files_cache       ", "   704   11    2 : tunables    0    0    0 : slabdata ", n_procs, fc_slabs.saturating_mul(11), fc_slabs, fc_slabs);
    push_slab_row(&mut s, "dentry            ", "   192   21    1 : tunables    0    0    0 : slabdata ", slab_objs / 2, slab_objs / 2, d_slabs, d_slabs);
    push_slab_row(&mut s, "inode_cache       ", "   640   12    2 : tunables    0    0    0 : slabdata ", slab_objs / 4, slab_objs / 4, i_slabs, i_slabs);
    push_slab_row(&mut s, "kmalloc-128       ", "   128   32    1 : tunables    0    0    0 : slabdata ", slab_objs, slab_objs, k_slabs, k_slabs);
    s
}

fn push_vmalloc_row(out: &mut String, va: u64, sz: u64, phys: u64, tag: &str) {
    out.push_str("0x");
    vfs::vops::push_hex_u64_padded(out, va, 16, false);
    out.push_str("-0x");
    vfs::vops::push_hex_u64_padded(out, va.saturating_add(sz), 16, false);
    out.push(' ');
    push_u64_space(out, sz, 8);
    out.push(' ');
    out.push_str(tag);
    out.push_str(" phys=0x");
    vfs::vops::push_hex_u64(out, phys);
    out.push_str(" ioremap\n");
}

fn fmt_proc_vmallocinfo() -> String {
    let mut s = String::new();
    push_vmalloc_row(&mut s, crate::memory::p2v(0x0800_0000), 786432, 0x0800_0000, "__ioremap_caller+0x0/0x80");
    push_vmalloc_row(&mut s, crate::memory::p2v(0x0900_0000), 4096, 0x0900_0000, "__ioremap_caller+0x0/0x80");
    let pci = PCI.lock_irqsave().clone();
    let mut pi: usize = 0;
    while pi < pci.len()
        invariant 0 <= pi <= pci@.len(),
        decreases pci@.len() - pi,
    {
        let d = pci[pi];
        let mut bi: usize = 0;
        while bi < 6
            invariant 0 <= bi <= 6usize,
            decreases 6usize - bi,
        {
            if !d.is_io[bi] && d.bar_sizes[bi] > 0 {
                let va = crate::memory::p2v(d.bars[bi]);
                push_vmalloc_row(&mut s, va, d.bar_sizes[bi], d.bars[bi], "pci_iomap+0x0/0x40");
            }
            bi += 1;
        }
        pi += 1;
    }
    s
}

/// The LRU sizes and refaults that /proc/vmstat and /proc/zoneinfo both show.
fn push_lru_stats(s: &mut String, st: &crate::usermm::MeminfoStats, sep: &str) {
    let ev = &crate::usermm::VM_EVENTS;
    let rows: [(&str, u64); 8] = [
        ("nr_inactive_anon ", 0),
        ("nr_active_anon ", st.anon_pages_kb.saturating_add(st.shmem_kb) / 4),
        ("nr_inactive_file ", st.inactive_file_kb / 4),
        ("nr_active_file ", st.active_file_kb / 4),
        ("workingset_refault_anon ", ev.refault_anon.load_relaxed()),
        ("workingset_refault_file ", ev.refault_file.load_relaxed()),
        ("nr_file_pages ", st.cached_kb / 4),
        ("nr_shmem ", st.shmem_kb / 4),
    ];
    let mut i: usize = 0;
    while i < 8
        invariant 0 <= i <= 8,
        decreases 8 - i,
    {
        s.push_str(sep);
        s.push_str(rows[i].0);
        vfs::vops::push_dec_u64(s, rows[i].1);
        i += 1;
    }
}

fn fmt_proc_vmstat() -> String {
    let st = crate::usermm::meminfo_stats();
    let mut s = String::new();
    s.push_str("nr_free_pages ");
    vfs::vops::push_dec_u64(&mut s, st.free_kb / 4);
    push_lru_stats(&mut s, &st, "\n");
    s.push_str("\nnr_anon_pages ");
    vfs::vops::push_dec_u64(&mut s, st.anon_pages_kb / 4);
    s.push_str("\nnr_dirty ");
    vfs::vops::push_dec_u64(&mut s, st.dirty_kb / 4);
    s.push_str("\nnr_mapped ");
    vfs::vops::push_dec_u64(&mut s, st.mapped_kb / 4);
    s.push_str("\nnr_slab_reclaimable ");
    vfs::vops::push_dec_u64(&mut s, st.slab_kb / 4);
    s.push_str("\nnr_slab_unreclaimable 0\nnr_page_table_pages ");
    vfs::vops::push_dec_u64(&mut s, st.page_tables_kb / 4);
    s.push_str("\nnr_anon_transparent_hugepages ");
    vfs::vops::push_dec_u64(&mut s, st.anon_hugepages_kb / 2048);
    s.push_str("\npgalloc_normal ");
    vfs::vops::push_dec_u64(&mut s, crate::usermm::VM_EVENTS.pgalloc.load_relaxed());
    s.push_str("\npgfree ");
    vfs::vops::push_dec_u64(&mut s, crate::usermm::VM_EVENTS.pgfree.load_relaxed());
    s.push_str("\npgfault ");
    vfs::vops::push_dec_u64(&mut s, crate::usermm::VM_EVENTS.pgfault.load_relaxed());
    s.push_str("\npgmajfault ");
    vfs::vops::push_dec_u64(&mut s, crate::usermm::VM_EVENTS.pgmajfault.load_relaxed());
    // there is no kswapd: whoever needs the memory reclaims it
    s.push_str("\npgsteal_kswapd 0\npgscan_kswapd 0\npgscan_direct ");
    vfs::vops::push_dec_u64(&mut s, crate::usermm::VM_EVENTS.pgscan.load_relaxed());
    s.push_str("\npgsteal_direct ");
    vfs::vops::push_dec_u64(&mut s, crate::usermm::VM_EVENTS.pgsteal.load_relaxed());
    s.push('\n');
    s
}

fn fmt_proc_zoneinfo() -> String {
    let st = crate::usermm::meminfo_stats();
    let (base_pfn, total_pages) = crate::memory::with_zone!(|z| (z.base_pfn(), z.nr_pages()));
    // the levels the allocator itself goes by
    let (min_p, low_p, high_p) = crate::usermm::zone_watermarks();
    let mut s = String::from("Node 0, zone   Normal\n  per-node stats");
    push_lru_stats(&mut s, &st, "\n      ");
    s.push_str("\n  pages free     ");
    vfs::vops::push_dec_u64(&mut s, st.free_kb / 4);
    let rows: [(&str, u64); 6] = [
        ("\n        min      ", min_p as u64),
        ("\n        low      ", low_p as u64),
        ("\n        high     ", high_p as u64),
        ("\n        spanned  ", total_pages as u64),
        ("\n        present  ", total_pages as u64),
        ("\n        managed  ", total_pages as u64),
    ];
    let mut i: usize = 0;
    while i < 6
        invariant 0 <= i <= 6,
        decreases 6 - i,
    {
        s.push_str(rows[i].0);
        vfs::vops::push_dec_u64(&mut s, rows[i].1);
        i += 1;
    }
    s.push_str("\n        protection: (0)\n      nr_free_pages ");
    vfs::vops::push_dec_u64(&mut s, st.free_kb / 4);
    s.push_str("\n      nr_free_cma  0\n  pagesets\n  start_pfn:           ");
    vfs::vops::push_dec_u64(&mut s, base_pfn as u64);
    s.push('\n');
    s
}

fn write_uts_sysctl(is_host: bool, b: &[u8]) -> vfs::Result<usize> {
    let uts = crate::nsproxy::current().uts;
    if !crate::nsproxy::ns_capable(&uts.owner, crate::perm::CAP_SYS_ADMIN) {
        return Err(vfs::errno::EPERM);
    }
    let s = trim_crlf_bytes(b)?;
    if !validate_uts_sysctl_len(s.as_str().len()) {
        return Err(vfs::errno::EINVAL);
    }
    if is_host {
        *uts.hostname.lock_irqsave() = s;
        crate::procfs::bump_host_gen();
    } else {
        *uts.domainname.lock_irqsave() = s;
    }
    Ok(b.len())
}

fn fmt_proc_stat() -> String {
    let up = crate::time::now_ns();
    let mut lines = String::new();
    let (mut tu, mut ts, mut ti) = (0u64, 0u64, 0u64);
    let mut total_ctxt: u64 = 0;
    let mut running: u64 = 0;
    let poss = crate::smp::possible();
    let mut c: usize = 0;
    while c < poss
        invariant 0 <= c <= poss,
        decreases poss - c,
    {
        let cs = crate::sched::CPUS.on(c);
        let b = cs.busy_ns.load_relaxed();
        let sys_raw = cs.sys_ns.load_relaxed();
        let sys = if sys_raw < b { sys_raw } else { b };
        let usr = b.saturating_sub(sys);
        let idl = up.saturating_sub(b);
        tu = tu.saturating_add(usr);
        ts = ts.saturating_add(sys);
        ti = ti.saturating_add(idl);
        total_ctxt = total_ctxt.saturating_add(cs.switches.load_relaxed());
        let busy_one = if cs.cur_busy.load_relaxed() { 1u64 } else { 0u64 };
        running = running.saturating_add(busy_one.saturating_add(cs.rq_len.load_relaxed() as u64));
        lines.push_str("cpu");
        vfs::vops::push_dec_u64(&mut lines, c as u64);
        lines.push(' ');
        vfs::vops::push_dec_u64(&mut lines, usr / 10_000_000);
        lines.push_str(" 0 ");
        vfs::vops::push_dec_u64(&mut lines, sys / 10_000_000);
        lines.push(' ');
        vfs::vops::push_dec_u64(&mut lines, idl / 10_000_000);
        lines.push_str(" 0 0 0 0 0 0\n");
        c += 1;
    }
    let forks = crate::process::TOTAL_FORKS.load_relaxed();
    let intrs = crate::gic::total_irq_count();
    let procs_running = if running == 0 { 1 } else { running };
    let mut s = String::from("cpu  ");
    vfs::vops::push_dec_u64(&mut s, tu / 10_000_000);
    s.push_str(" 0 ");
    vfs::vops::push_dec_u64(&mut s, ts / 10_000_000);
    s.push(' ');
    vfs::vops::push_dec_u64(&mut s, ti / 10_000_000);
    s.push_str(" 0 0 0 0 0 0\n");
    s.push_str(lines.as_str());
    s.push_str("intr ");
    vfs::vops::push_dec_u64(&mut s, intrs);
    s.push_str("\nctxt ");
    vfs::vops::push_dec_u64(&mut s, total_ctxt);
    s.push_str("\nbtime ");
    vfs::vops::push_dec_u64(&mut s, (crate::time::realtime_ns() / 1_000_000_000).saturating_sub(up / 1_000_000_000));
    s.push_str("\nprocesses ");
    vfs::vops::push_dec_u64(&mut s, forks);
    s.push_str("\nprocs_running ");
    vfs::vops::push_dec_u64(&mut s, procs_running);
    s.push_str("\nprocs_blocked 0\nsoftirq 0\n");
    s
}

fn log_sysrq_mem(total: usize, free: usize, slab: usize, sf: u64, st: u64) {
    log_line("sysrq: Show Memory");
    log_line("Mem-Info:");
    let mut kl1 = KLine::new();
    kl1.push_str("MemTotal: ");
    kl1.push_dec_u64(total as u64);
    kl1.push_str(" kB, MemFree: ");
    kl1.push_dec_u64(free as u64);
    kl1.push_str(" kB, Slab: ");
    kl1.push_dec_u64(slab as u64);
    kl1.push_str(" kB");
    kl1.print_line();
    log_prefix_u64("Free swap  = ", sf, "kB");
    log_prefix_u64("Total swap = ", st, "kB");
}

/// A procfs instance (`mount -t proc`): the files init.sh and busybox read.
pub fn new_proc(v: Arc<Vfs>) -> Arc<crate::procfs::ProcFs> {
    let ns_for_pids = v.clone();
    let pid_ns = crate::nsproxy::current().pid;
    let pns_self = pid_ns.clone();
    let pns_tself = pid_ns.clone();
    let proc_ = Arc::new(SynthFs::new("proc", 0x9fa0));
    proc_.text("uptime", fmt_proc_uptime);
    proc_.text("version", || fmt_concat3("Linux version ", crate::UTS_RELEASE, " (rust_kernel) #1 SMP PREEMPT avos\n"));
    proc_.text("meminfo", fmt_proc_meminfo);
    proc_.text("cpuinfo", fmt_proc_cpuinfo);
    proc_.link("mounts", || String::from("self/mounts"));
    proc_.link("self", move || {
        let v = match crate::process::current_process() {
            Some(p) => pns_self.vpid_of(p.pid),
            None => 0,
        };
        fmt_u64(v as u64)
    });
    proc_.link("thread-self", move || {
        match crate::process::current_thread() {
            Some(t) => {
                let mut s = fmt_u64(pns_tself.vpid_of(t.process.pid) as u64);
                s.push_str("/task/");
                vfs::vops::push_dec_u64(&mut s, pns_tself.vpid_of(t.tid) as u64);
                s
            }
            None => String::from("0"),
        }
    });
    proc_.text("filesystems", || String::from("nodev\tsysfs\nnodev\ttmpfs\nnodev\tproc\nnodev\tdevtmpfs\nnodev\tdevpts\nnodev\tcgroup\nnodev\tcgroup2\nnodev\tsecurityfs\nnodev\tselinuxfs\nnodev\ttracefs\nnodev\tdebugfs\nnodev\tbpf\nnodev\tbinder\nnodev\tmqueue\nnodev\toverlay\nnodev\tfuse\nnodev\tfusectl\nnodev\tconfigfs\nnodev\tvirtiofs\nnodev\tpstore\nnodev\tramfs\nnodev\thugetlbfs\n\text4\n\terofs\n"));
    proc_.text("swaps", crate::zram::proc_swaps);
    proc_.text("keys", crate::keys::proc_keys);
    proc_.text("key-users", crate::keys::proc_key_users);
    proc_.text("modules", crate::module::proc_modules);
    proc_.text("kallsyms", crate::trace::proc_kallsyms);
    proc_.text("cgroups", crate::cgroup::proc_cgroups);
    proc_.text("loadavg", fmt_proc_loadavg);
    proc_.text("interrupts", || crate::gic::proc_interrupts());
    proc_.rw_mode(
        "pressure/cpu",
        0o666,
        || crate::psi::format_proc(crate::psi::PsiResource::Cpu),
        |b: &[u8]| crate::psi::write_proc_trigger(crate::psi::PsiResource::Cpu, b),
    );
    proc_.rw_mode(
        "pressure/memory",
        0o666,
        || crate::psi::format_proc(crate::psi::PsiResource::Memory),
        |b: &[u8]| crate::psi::write_proc_trigger(crate::psi::PsiResource::Memory, b),
    );
    proc_.rw_mode(
        "pressure/io",
        0o666,
        || crate::psi::format_proc(crate::psi::PsiResource::Io),
        |b: &[u8]| crate::psi::write_proc_trigger(crate::psi::PsiResource::Io, b),
    );
    if let Ok(pd) = proc_.lookup(1, "pressure") {
        let ci = match proc_.lookup(pd, "cpu") { Ok(x) => x, Err(_) => 0 };
        let mi = match proc_.lookup(pd, "memory") { Ok(x) => x, Err(_) => 0 };
        let ii = match proc_.lookup(pd, "io") { Ok(x) => x, Err(_) => 0 };
        crate::psi::register_proc_inos(ci, mi, ii);
    }
    proc_.text("buddyinfo", fmt_proc_buddyinfo);
    proc_.text("consoles", || {
        let mut s = String::from("ttyAMA0              -W- (EC p a)  204:64\n");
        if crate::virtio_console::get().is_some() {
            s.push_str("hvc0                 -W- (EC p a)  229:0\n");
        }
        s
    });
    proc_.text("crypto", || {
        let hook = *CRYPTO_PROC_HOOK.lock_irqsave();
        if let Some(f) = hook {
            return f.call();
        }
        String::from(
            "name         : crc32c\ndriver       : crc32c-generic\nmodule       : kernel\nselftest     : passed\ntype         : shash\n\n\
             name         : sha256\ndriver       : sha256-generic\nmodule       : kernel\nselftest     : passed\ntype         : shash\n\n\
             name         : chacha20\ndriver       : chacha20-generic\nmodule       : kernel\nselftest     : passed\ntype         : skcipher\n\n\
             name         : lz4\ndriver       : lz4-generic\nmodule       : kernel\nselftest     : passed\ntype         : scomp\n\n\
             name         : lzo-rle\ndriver       : lzo-rle-generic\nmodule       : kernel\nselftest     : passed\ntype         : scomp\n\n\
             name         : deflate\ndriver       : deflate-generic\nmodule       : kernel\nselftest     : passed\ntype         : scomp\n",
        )
    });
    proc_.text("devices", || {
        String::from(
            "Character devices:\n  1 mem\n  4 /dev/vc/0\n  4 tty\n  5 /dev/tty\n  5 /dev/console\n  5 /dev/ptmx\n 10 misc\n 13 input\n 29 fb\n 89 i2c\n116 alsa\n128 ptm\n136 pts\n204 ttyAMA\n226 drm\n229 hvc\n248 binder\n249 dma_heap\n253 rtc\n254 gpiochip\n\n\
             Block devices:\n  7 loop\n252 zram\n253 device-mapper\n254 virtblk\n",
        )
    });
    if crate::virtio_snd::present() {
        proc_.text("asound/version", || {
            String::from("Advanced Linux Sound Architecture Driver Version k7.2.3.\n")
        });
        proc_.text("asound/cards", crate::virtio_snd::proc_asound_cards);
        proc_.text("asound/pcm", crate::virtio_snd::proc_asound_pcm);
        proc_.text("asound/devices", crate::virtio_snd::proc_asound_devices);
        proc_.text("asound/timers", || {
            String::from("G0: system timer : 4000.000us (10000000 ticks)\n")
        });
        proc_.text("asound/card0/id", || String::from("VirtIOSound\n"));
    }
    proc_.text("diskstats", fmt_proc_diskstats);
    proc_.text("execdomains", || String::from("0-0\tLinux           \t[kernel]\n"));
    proc_.text("iomem", fmt_proc_iomem);
    proc_.text("ioports", fmt_proc_ioports);
    let kmsg_ino = proc_.text("kmsg", crate::procfs::kmsg_proc_read);
    crate::procfs::set_proc_kmsg_ino(kmsg_ino);
    proc_.file("kpagecgroup", 0o400, || fmt_proc_kpage(0));
    proc_.file("kpagecount", 0o400, || fmt_proc_kpage(1));
    proc_.file("kpageflags", 0o400, || fmt_proc_kpage(2));
    proc_.file("vmcore", 0o400, || {
        let _ = crate::kexec_pm::vmcore_size();
        let mut b = vfs::vops::vec_zeroed(200);
        let _ = crate::kexec_pm::read_vmcore(0, b.as_mut_slice());
        b
    });
    proc_.text("lockdep", || {
        let mut s = String::from("classes: ");
        vfs::vops::push_dec_u64(&mut s, sync::lockdep::classes() as u64);
        s.push_str("\ndependencies: ");
        vfs::vops::push_dec_u64(&mut s, sync::lockdep::edges() as u64);
        s.push_str("\nreports: ");
        vfs::vops::push_dec_u64(&mut s, sync::lockdep::reports() as u64);
        s.push('\n');
        s
    });
    proc_.text("lockdep_stats", || {
        let mut s = String::from(" lock-classes:                  ");
        push_u64_space(&mut s, sync::lockdep::classes() as u64, 8);
        s.push_str("\n direct dependencies:           ");
        push_u64_space(&mut s, sync::lockdep::edges() as u64, 8);
        s.push_str("\n reports:                       ");
        push_u64_space(&mut s, sync::lockdep::reports() as u64, 8);
        s.push('\n');
        s
    });
    proc_.text("locks", crate::locks::proc_locks);
    proc_.rw("levia/pmu", crate::pmu::proc_pmu_summary, crate::pmu::proc_pmu_write);
    proc_.rw("levia/lockstat", crate::obs::proc_lockstat_read, crate::obs::proc_lockstat_write);
    proc_.rw("levia/syscalls", crate::obs::proc_syscalls_read, crate::obs::proc_syscalls_write);
    proc_.rw("levia/wakeups", crate::obs::proc_wakeups_read, crate::obs::proc_wakeups_write);
    proc_.text("levia/eas", crate::obs::proc_eas_read);
    proc_.rw("levia/adpf", crate::sched::proc_adpf_read, crate::sched::proc_adpf_write);
    proc_.text("misc", || {
        String::from("236 device-mapper\n237 loop-control\n229 fuse\n200 net/tun\n183 hw_random\n126 userfaultfd\n125 vsock\n")
    });
    proc_.text("pagetypeinfo", || {
        let (free_kb, _) = crate::memory::meminfo();
        let mut s = String::from("Page block order: 9\nPages per block: 512\nFree pages count per migrate type at order 0: ");
        vfs::vops::push_dec_u64(&mut s, (free_kb / 4) as u64);
        s.push('\n');
        s
    });
    proc_.text("partitions", fmt_proc_partitions);
    proc_.text("slabinfo", fmt_proc_slabinfo);
    proc_.text("softirqs", crate::softirq::proc_softirqs);
    proc_.text("timer_list", || {
        let mut s = String::from("Timer List Version: v0.9\nnow at ");
        vfs::vops::push_dec_u64(&mut s, crate::time::now_ns());
        s.push_str(" nsecs\nclocksource: ");
        s.push_str(crate::time::CLOCKSOURCE);
        s.push_str("\nHZ: ");
        vfs::vops::push_dec_u64(&mut s, crate::time::HZ as u64);
        s.push('\n');
        s
    });
    proc_.text("vmallocinfo", fmt_proc_vmallocinfo);
    proc_.text("vmstat", fmt_proc_vmstat);
    proc_.text("zoneinfo", fmt_proc_zoneinfo);
    proc_.rw(
        "sys/kernel/hostname",
        || fmt_str_nl(crate::nsproxy::current().uts.hostname.lock_irqsave().clone().as_str()),
        |b: &[u8]| write_uts_sysctl(true, b),
    );
    if let Ok(d1) = proc_.lookup(1, "sys") {
        if let Ok(d2) = proc_.lookup(d1, "kernel") {
            if let Ok(h_ino) = proc_.lookup(d2, "hostname") {
                crate::procfs::set_hostname_ino(h_ino);
            }
        }
    }
    proc_.rw(
        "sys/kernel/domainname",
        || fmt_str_nl(crate::nsproxy::current().uts.domainname.lock_irqsave().clone().as_str()),
        |b: &[u8]| write_uts_sysctl(false, b),
    );
    proc_.text("sys/kernel/osrelease", || fmt_str_nl(crate::UTS_RELEASE));
    proc_.rw(
        "sys/kernel/pid_max",
        || fmt_u64_nl(crate::process::PID_MAX.load() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if !validate_pid_max(x) { return Err(vfs::errno::EINVAL); }
            crate::process::PID_MAX.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/threads-max",
        || fmt_u64_nl(crate::process::threads_max() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if !crate::process::threads_max_in_range(x) { return Err(vfs::errno::EINVAL); }
            crate::process::THREADS_MAX.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/ns_last_pid",
        || fmt_u64_nl(crate::process::get_last_pid() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            let pns = crate::nsproxy::current().pid;
            if !crate::nsproxy::ns_capable(&pns.owner, crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_i32(b)?;
            let val = match validate_nonneg_i32(x) {
                Some(v) => v,
                None => return Err(vfs::errno::EINVAL),
            };
            crate::process::set_last_pid(val)?;
            Ok(b.len())
        },
    );
    proc_.text("sys/kernel/ostype", || String::from("Linux\n"));
    proc_.text("sys/kernel/version", || String::from("#1 SMP PREEMPT avos\n"));
    proc_.text("sys/kernel/tainted", || String::from("0\n"));
    let net_files: [&str; 23] = [
        "dev", "route", "tcp", "udp", "udplite", "raw", "arp", "protocols", "unix",
        "tcp6", "udp6", "udplite6", "raw6", "if_inet6", "ipv6_route", "igmp", "igmp6",
        "dev_mcast", "snmp", "netstat", "snmp6", "sockstat", "sockstat6",
    ];
    let mut nfi: usize = 0;
    while nfi < 23
        invariant 0 <= nfi <= 23usize,
        decreases 23usize - nfi,
    {
        let f = net_files[nfi];
        let p = fmt_concat2("net/", f);
        proc_.text(p.as_str(), move || {
            let hook = *NET_PROC_HOOK.lock_irqsave();
            if let Some(cb) = hook {
                cb.call(f)
            } else {
                crate::net::proc_net(f)
            }
        });
        nfi += 1;
    }
    let ipc_files: [&str; 3] = ["sem", "msg", "shm"];
    let mut ipi: usize = 0;
    while ipi < 3
        invariant 0 <= ipi <= 3usize,
        decreases 3usize - ipi,
    {
        let f = ipc_files[ipi];
        let p = fmt_concat2("sysvipc/", f);
        proc_.text(p.as_str(), move || {
            match vfs::vops::bytes_to_utf8_string(crate::ipc::proc_sysvipc(f)) {
                Ok(s) => s,
                Err(_) => String::new(),
            }
        });
        ipi += 1;
    }
    proc_.text("sys/kernel/sem", || match crate::ipc::proc_limit("sem") { Some(s) => s, None => String::new() });
    let ipc_sysctls: [&str; 9] = [
        "msgmax", "msgmnb", "msgmni", "shmmax", "shmall", "shmmni", "sem_next_id", "msg_next_id", "shm_next_id",
    ];
    let mut isi: usize = 0;
    while isi < 9
        invariant 0 <= isi <= 9usize,
        decreases 9usize - isi,
    {
        let f = ipc_sysctls[isi];
        let p = fmt_concat2("sys/kernel/", f);
        proc_.rw(
            p.as_str(),
            move || match crate::ipc::proc_limit(f) { Some(s) => s, None => String::new() },
            move |b: &[u8]| crate::ipc::set_limit(f, b),
        );
        isi += 1;
    }
    // the sysctls a test may save and restore: an int, root only (proc_dointvec_minmax)
    proc_.rw("sys/user/max_user_namespaces", || fmt_u64_nl(crate::nsproxy::MAX_USER_NAMESPACES.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::nsproxy::MAX_USER_NAMESPACES, i32::MAX as u32, b));
    // init_per_zone_wmark_min(): int_sqrt(lowmem_kbytes * 16), within [128, 262144]
    proc_.text("sys/vm/min_free_kbytes", || {
        fmt_u64_nl(calc_min_free_kbytes(crate::memory::total_kb()))
    });
    proc_.text("sys/kernel/overflowuid", || fmt_u64_nl(crate::nsproxy::OVERFLOW_ID as u64));
    proc_.text("sys/kernel/overflowgid", || fmt_u64_nl(crate::nsproxy::OVERFLOW_ID as u64));
    proc_.text("sys/kernel/cap_last_cap", || String::from(crate::nsproxy::CAP_LAST_CAP_PROC));
    proc_.rw(
        "sys/kernel/panic",
        || {
            let v = crate::memory::PANIC_TIMEOUT_SECS.load();
            let mut s = String::new();
            if v < 0 {
                s.push('-');
                vfs::vops::push_dec_u64(&mut s, (-(v as i64)) as u64);
            } else {
                vfs::vops::push_dec_u64(&mut s, v as u64);
            }
            s.push('\n');
            s
        },
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(vfs::errno::EPERM);
            }
            let s = vfs::vops::bytes_as_utf8_str(b)?;
            let tr = vfs::vops::str_trim(s).as_bytes();
            if tr.is_empty() {
                return Err(vfs::errno::EINVAL);
            }
            let mut neg = false;
            let mut i: usize = 0;
            if tr[0] == b'-' {
                neg = true;
                i = 1;
            } else if tr[0] == b'+' {
                i = 1;
            }
            if i >= tr.len() {
                return Err(vfs::errno::EINVAL);
            }
            let mut acc: i64 = 0;
            while i < tr.len()
                invariant
                    0 <= i <= tr@.len(),
                    0 <= acc <= 20_000_000_000i64,
                decreases tr@.len() - i,
            {
                let c = tr[i];
                if c < b'0' || c > b'9' {
                    return Err(vfs::errno::EINVAL);
                }
                let d = (c - b'0') as i64;
                if acc > 1_000_000_000i64 {
                    acc = 10_000_000_000i64;
                } else {
                    acc = acc * 10 + d;
                }
                i += 1;
            }
            let v = if neg { -acc } else { acc };
            if v < (i32::MIN as i64) || v > (i32::MAX as i64) {
                return Err(vfs::errno::EINVAL);
            }
            crate::memory::PANIC_TIMEOUT_SECS.store(v as i32);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/sched_autogroup_enabled",
        crate::sched::sysctl_sched_autogroup_read,
        crate::sched::sysctl_sched_autogroup_write,
    );
    proc_.rw(
        "sys/kernel/sched_rt_period_us",
        crate::sched::sysctl_sched_rt_period_read,
        crate::sched::sysctl_sched_rt_period_write,
    );
    proc_.rw(
        "sys/kernel/sched_rt_runtime_us",
        crate::sched::sysctl_sched_rt_runtime_read,
        crate::sched::sysctl_sched_rt_runtime_write,
    );
    proc_.rw(
        "sys/kernel/sched_rr_timeslice_ms",
        || match crate::sched::sysctl_sched_rr_timeslice(None) { Ok(s) => s, Err(_) => String::from("100\n") },
        |b: &[u8]| { let _ = crate::sched::sysctl_sched_rr_timeslice(Some(b))?; Ok(b.len()) },
    );
    proc_.rw(
        "sys/kernel/sched_util_clamp_min",
        || fmt_u64_nl(crate::sched::SYS_UCLAMP_MIN.load() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if x > crate::sched::UCLAMP_MAX_VAL { return Err(vfs::errno::EINVAL); }
            crate::sched::SYS_UCLAMP_MIN.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/sched_util_clamp_max",
        || fmt_u64_nl(crate::sched::SYS_UCLAMP_MAX.load() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if x > crate::sched::UCLAMP_MAX_VAL { return Err(vfs::errno::EINVAL); }
            crate::sched::SYS_UCLAMP_MAX.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/sched_util_clamp_min_rt_default",
        || fmt_u64_nl(crate::sched::SYS_UCLAMP_MIN_RT_DEFAULT.load() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if x > crate::sched::UCLAMP_MAX_VAL { return Err(vfs::errno::EINVAL); }
            crate::sched::SYS_UCLAMP_MIN_RT_DEFAULT.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/watchdog_thresh",
        || match crate::time::sysctl_watchdog(0, None) { Ok(s) => s, Err(_) => String::from("10\n") },
        |b: &[u8]| { let _ = crate::time::sysctl_watchdog(0, Some(b))?; Ok(b.len()) },
    );
    proc_.rw(
        "sys/kernel/soft_watchdog",
        || match crate::time::sysctl_watchdog(1, None) { Ok(s) => s, Err(_) => String::from("1\n") },
        |b: &[u8]| { let _ = crate::time::sysctl_watchdog(1, Some(b))?; Ok(b.len()) },
    );
    proc_.rw(
        "sys/kernel/hung_task_timeout_secs",
        || match crate::time::sysctl_watchdog(2, None) { Ok(s) => s, Err(_) => String::from("120\n") },
        |b: &[u8]| { let _ = crate::time::sysctl_watchdog(2, Some(b))?; Ok(b.len()) },
    );
    proc_.rw(
        "sys/kernel/panic_on_oops",
        || if crate::exceptions::oops_ctl(None).1 { String::from("1\n") } else { String::from("0\n") },
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let v = parse_trimmed_u32(b)?;
            crate::exceptions::oops_ctl(Some(v != 0));
            Ok(b.len())
        },
    );
    proc_.dir("sys/net");
    proc_.file("config.gz", 0o444, || gzip_deflate(KCONFIG.as_bytes()));
    proc_.rw(
        "sys/vm/overcommit_memory",
        || match crate::usermm::sysctl_overcommit(0, None) { Ok(s) => s, Err(_) => String::from("0\n") },
        |b: &[u8]| { let _ = crate::usermm::sysctl_overcommit(0, Some(b))?; Ok(b.len()) },
    );
    proc_.rw(
        "sys/vm/mmap_min_addr",
        || fmt_u64_nl(MMAP_MIN_ADDR.load() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            MMAP_MIN_ADDR.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/vm/mmap_rnd_bits",
        || fmt_u64_nl(MMAP_RND_BITS.load() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if x < 18 || x > 33 { return Err(vfs::errno::EINVAL); }
            MMAP_RND_BITS.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/vm/mmap_rnd_compat_bits",
        || fmt_u64_nl(MMAP_RND_COMPAT_BITS.load() as u64),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if x < 8 || x > 16 { return Err(vfs::errno::EINVAL); }
            MMAP_RND_COMPAT_BITS.store(x);
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/vm/overcommit_ratio",
        || match crate::usermm::sysctl_overcommit(1, None) { Ok(s) => s, Err(_) => String::from("50\n") },
        |b: &[u8]| { let _ = crate::usermm::sysctl_overcommit(1, Some(b))?; Ok(b.len()) },
    );
    proc_.rw(
        "sys/vm/overcommit_kbytes",
        || match crate::usermm::sysctl_overcommit(2, None) { Ok(s) => s, Err(_) => String::from("0\n") },
        |b: &[u8]| { let _ = crate::usermm::sysctl_overcommit(2, Some(b))?; Ok(b.len()) },
    );
    proc_.rw(
        "sys/vm/nr_hugepages",
        || read_hugetlb_field(false, 0),
        |b: &[u8]| write_hugetlb_pool(false, false, b),
    );
    proc_.rw(
        "sys/vm/nr_overcommit_hugepages",
        || read_hugetlb_field(false, 4),
        |b: &[u8]| write_hugetlb_pool(false, true, b),
    );
    proc_.rw(
        "sys/vm/drop_caches",
        || String::from("0\n"),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_u32(b)?;
            if !validate_drop_caches(x) { return Err(vfs::errno::EINVAL); }
            if (x & 1) != 0 {
                let _ = crate::usermm::page_cache_reclaim(usize::MAX);
                let _ = crate::dm::shrink_caches(usize::MAX);
            }
            if (x & 2) != 0 {
                let _ = shrink_mounted_fs_caches(usize::MAX);
                let v = NS.lock_irqsave().clone();
                if let Some(v) = v {
                    let _ = v.ctl(vfs::VfsCtl::DropDcache);
                }
            }
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/vm/compact_memory",
        || String::from("0\n"),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_i32(b)?;
            if x != 0 {
                let _ = crate::usermm::compact_zone();
            }
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/perf_event_paranoid",
        || fmt_i32_nl(PERF_EVENT_PARANOID.load()),
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let x = parse_trimmed_i32(b)?;
            if !validate_perf_event_paranoid(x) { return Err(vfs::errno::EINVAL); }
            PERF_EVENT_PARANOID.store(x);
            Ok(b.len())
        },
    );
    proc_.rw("sys/vm/max_map_count",
             || fmt_u64_nl(crate::usermm::MAX_MAP_COUNT.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::usermm::MAX_MAP_COUNT, i32::MAX as u32, b));
    proc_.text("sys/fs/file-max", || String::from("9223372036854775807\n"));
    proc_.rw("sys/fs/nr_open", || fmt_u64_nl(NR_OPEN.load() as u64),
             |b: &[u8]| -> vfs::Result<usize> {
                 if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                 let x = parse_trimmed_u32(b)?;
                 if !validate_nr_open(x) { return Err(vfs::errno::EINVAL); }
                 NR_OPEN.store(x);
                 Ok(b.len())
             });
    proc_.rw("sys/fs/aio-max-nr", || fmt_u64_nl(crate::aio::AIO_MAX_NR.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::aio::AIO_MAX_NR, i32::MAX as u32, b));
    proc_.text("sys/fs/aio-nr", || fmt_u64_nl(crate::aio::AIO_NR.load() as u64));
    proc_.rw("sys/fs/pipe-max-size", || fmt_u64_nl(crate::process::PIPE_MAX_SIZE.load() as u64),
             |b: &[u8]| -> vfs::Result<usize> {
                 if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                 let x = parse_trimmed_u32(b)?;
                 if !validate_pipe_max_size(x) { return Err(vfs::errno::EINVAL); }
                 crate::process::PIPE_MAX_SIZE.store(x);
                 Ok(b.len())
             });
    proc_.rw("sys/fs/lease-break-time", || fmt_u64_nl(crate::locks::LEASE_BREAK_TIME.load() as u64),
             |b: &[u8]| -> vfs::Result<usize> {
                 if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                 let x = parse_trimmed_u32(b)?;
                 if !validate_lease_break_time(x) { return Err(vfs::errno::EINVAL); }
                 crate::locks::LEASE_BREAK_TIME.store(x);
                 Ok(b.len())
             });
    proc_.rw("sys/fs/leases-enable", || fmt_u64_nl(crate::locks::LEASES_ENABLE.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::locks::LEASES_ENABLE, 1, b));
    proc_.rw("sys/fs/protected_hardlinks", || fmt_u64_nl(crate::syscall_fs::PROTECTED_HARDLINKS.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::syscall_fs::PROTECTED_HARDLINKS, 1, b));
    proc_.rw("sys/fs/inotify/max_user_instances", || fmt_u64_nl(INOTIFY_INST.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&INOTIFY_INST, i32::MAX as u32, b));
    proc_.rw("sys/fs/inotify/max_user_watches", || fmt_u64_nl(INOTIFY_WATCH.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&INOTIFY_WATCH, i32::MAX as u32, b));
    proc_.rw("sys/fs/inotify/max_queued_events", || fmt_u64_nl(crate::anon::INOTIFY_MAX_QUEUED_EVENTS.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::anon::INOTIFY_MAX_QUEUED_EVENTS, i32::MAX as u32, b));
    proc_.rw("sys/fs/mqueue/queues_max", || fmt_u64_nl(crate::mqueue::QUEUES_MAX.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::mqueue::QUEUES_MAX, i32::MAX as u32, b));
    proc_.rw("sys/fs/mqueue/msg_max", || fmt_u64_nl(crate::mqueue::MSG_MAX.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::mqueue::MSG_MAX, i32::MAX as u32, b));
    proc_.rw("sys/fs/mqueue/msgsize_max", || fmt_u64_nl(crate::mqueue::MSGSIZE_MAX.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::mqueue::MSGSIZE_MAX, i32::MAX as u32, b));
    proc_.rw("sys/fs/mqueue/msg_default", || fmt_u64_nl(crate::mqueue::MSG_DEFAULT.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::mqueue::MSG_DEFAULT, i32::MAX as u32, b));
    proc_.rw("sys/fs/mqueue/msgsize_default", || fmt_u64_nl(crate::mqueue::MSGSIZE_DEFAULT.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::mqueue::MSGSIZE_DEFAULT, i32::MAX as u32, b));
    proc_.rw(
        "sys/kernel/printk",
        || match PRINTK_VAL.lock_irqsave().clone() {
            Some(s) => s,
            None => {
                let mut out = String::new();
                vfs::vops::push_dec_u64(&mut out, crate::procfs::CONSOLE_LOGLEVEL.load() as u64);
                out.push_str("\t4\t1\t7\n");
                out
            }
        },
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let s = trim_crlf_bytes(b)?;
            let sb = s.as_str().as_bytes();
            let mut val: u32 = 0;
            let mut has_digit = false;
            let mut valid = true;
            let mut pi: usize = 0;
            while pi < sb.len() && (sb[pi] == b' ' || sb[pi] == b'\t')
                invariant 0 <= pi <= sb@.len(),
                decreases sb@.len() - pi,
            {
                pi += 1;
            }
            while pi < sb.len()
                invariant 0 <= pi <= sb@.len(),
                decreases sb@.len() - pi,
            {
                let c = sb[pi];
                if c >= b'0' && c <= b'9' {
                    has_digit = true;
                    val = val.saturating_mul(10).saturating_add((c - b'0') as u32);
                } else if c == b' ' || c == b'\t' {
                    break;
                } else {
                    valid = false;
                    break;
                }
                pi += 1;
            }
            if has_digit && valid && val <= 8 {
                crate::procfs::CONSOLE_LOGLEVEL.store(val);
            }
            *PRINTK_VAL.lock_irqsave() = Some(fmt_str_nl(s.as_str()));
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/core_pattern",
        || match CORE_PATTERN_VAL.lock_irqsave().clone() { Some(s) => s, None => String::from("core\n") },
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let s = trim_crlf_bytes(b)?;
            if !validate_core_pattern_len(s.as_str().len()) { return Err(vfs::errno::EINVAL); }
            *CORE_PATTERN_VAL.lock_irqsave() = Some(fmt_str_nl(s.as_str()));
            Ok(b.len())
        },
    );
    proc_.rw(
        "sys/kernel/modprobe",
        || match MODPROBE_VAL.lock_irqsave().clone() { Some(s) => s, None => String::from("/sbin/modprobe\n") },
        |b: &[u8]| -> vfs::Result<usize> {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
            let s = trim_crlf_bytes(b)?;
            if s.as_str().len() > 256 { return Err(vfs::errno::EINVAL); }
            *MODPROBE_VAL.lock_irqsave() = Some(fmt_str_nl(s.as_str()));
            Ok(b.len())
        },
    );
    proc_.rw("sys/kernel/keys/maxkeys", || fmt_u64_nl(crate::keys::KEY_MAXKEYS.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::keys::KEY_MAXKEYS, i32::MAX as u32, b));
    proc_.rw("sys/kernel/keys/maxbytes", || fmt_u64_nl(crate::keys::KEY_MAXBYTES.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::keys::KEY_MAXBYTES, i32::MAX as u32, b));
    proc_.rw("sys/kernel/keys/root_maxkeys", || fmt_u64_nl(crate::keys::KEY_ROOT_MAXKEYS.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::keys::KEY_ROOT_MAXKEYS, i32::MAX as u32, b));
    proc_.rw("sys/kernel/keys/root_maxbytes", || fmt_u64_nl(crate::keys::KEY_ROOT_MAXBYTES.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&crate::keys::KEY_ROOT_MAXBYTES, i32::MAX as u32, b));
    proc_.rw("sys/fs/pipe-user-pages-soft", || fmt_u64_nl(PIPE_USER_SOFT.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&PIPE_USER_SOFT, i32::MAX as u32, b));
    proc_.rw("sys/fs/pipe-user-pages-hard", || fmt_u64_nl(PIPE_USER_HARD.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&PIPE_USER_HARD, i32::MAX as u32, b));
    proc_.text("cmdline", || fmt_str_nl(match *BOOTARGS.lock_irqsave() { Some(s) => s, None => "" }));
    proc_.text("stat", fmt_proc_stat);
    // random.c: report 256 bits once hardware entropy from virtio-rng has been mixed in
    proc_.text("sys/kernel/random/entropy_avail", || {
        fmt_u64_nl(crate::random::entropy_bits() as u64)
    });
    proc_.text("sys/kernel/random/poolsize", || String::from("256\n"));
    proc_.text("sys/kernel/random/uuid", || {
        let mut b = [0u8; 16];
        crate::random::fill(&mut b);
        b[6] = (b[6] & 0x0f) | 0x40;
        b[8] = (b[8] & 0x3f) | 0x80;
        fmt_uuid_nl(b)
    });
    proc_.rw("sys/kernel/sysrq", || fmt_u64_nl(SYSRQ_ENABLE.load() as u64),
             move |b: &[u8]| write_u32_sysctl(&SYSRQ_ENABLE, 0x1ff, b));
    proc_.rw("sysrq-trigger", || String::new(), |b: &[u8]| -> vfs::Result<usize> {
        if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
        if b.is_empty() { return Ok(0); }
        if SYSRQ_ENABLE.load() != 0 {
            match b[0] {
                b'm' => {
                    let (free, slab) = crate::memory::meminfo();
                    let (st, sf) = crate::zram::swap_totals_kb();
                    log_sysrq_mem(crate::memory::total_kb(), free, slab, sf, st);
                }
                b's' => {
                    log_line("sysrq: Emergency Sync");
                    let _ = crate::storage::ns().sync_all();
                }
                b't' => {
                    let procs = crate::process::all_processes();
                    log_prefix_u64("sysrq: Show State (", procs.len() as u64, " tasks)");
                }
                b'o' => crate::psci::system_off(true),
                b'b' => crate::psci::system_reset(),
                _ => {}
            }
        }
        Ok(b.len())
    });
    proc_.rw(
        "sys/vm/unprivileged_userfaultfd",
        || fmt_u64_nl(crate::uffd::UNPRIVILEGED_UFFD.load() as u64),
        move |b: &[u8]| write_u32_sysctl(&crate::uffd::UNPRIVILEGED_UFFD, 1, b),
    );
    proc_.rw(
        "sys/kernel/stack_tracer_enabled",
        || fmt_u64_nl(crate::trace::TRACE_HOT.stack_tracer.load() as u64),
        move |b: &[u8]| write_u32_sysctl(&crate::trace::TRACE_HOT.stack_tracer, 1, b),
    );
    proc_.rw(
        "sys/kernel/kptr_restrict",
        || fmt_u64_nl(crate::trace::KPTR_RESTRICT.load() as u64),
        move |b: &[u8]| write_u32_sysctl(&crate::trace::KPTR_RESTRICT, 2, b),
    );
    proc_.rw(
        "sys/kernel/ftrace_enabled",
        || fmt_u64_nl(crate::trace::FTRACE_ENABLED.load() as u64),
        move |b: &[u8]| write_u32_sysctl(&crate::trace::FTRACE_ENABLED, 1, b),
    );
    proc_.rw(
        "sys/kernel/unprivileged_bpf_disabled",
        || fmt_u64_nl(crate::bpf::UNPRIVILEGED_BPF_DISABLED.load() as u64),
        move |b: &[u8]| write_u32_sysctl(&crate::bpf::UNPRIVILEGED_BPF_DISABLED, 2, b),
    );
    proc_.text("sys/kernel/random/boot_id", || {
        let cur = *BOOT_ID.lock_irqsave();
        let b = match cur {
            Some(b) => b,
            None => {
                let mut gen = [0u8; 16];
                crate::random::fill(&mut gen);
                gen[6] = (gen[6] & 0x0f) | 0x40;
                gen[8] = (gen[8] & 0x3f) | 0x80;
                let mut g = BOOT_ID.lock_irqsave();
                match *g {
                    Some(existing) => existing,
                    None => {
                        *g = Some(gen);
                        gen
                    }
                }
            }
        };
        fmt_uuid_nl(b)
    });
    Arc::new(crate::procfs::ProcFs::new(proc_, ns_for_pids, pid_ns))
}

const SYS_NET_BIT: u64 = 1 << 61;
exec static SYS_NET_CLASS: LockClass = LockClass::new("sysfs_net");
const SYS_NET_ATTRS: [&str; 31] = [
    "addr_assign_type", "addr_len", "address", "broadcast", "carrier",
    "carrier_changes", "carrier_down_count", "carrier_up_count", "dev_id",
    "dev_port", "dormant", "duplex", "flags", "ifalias", "ifindex", "iflink",
    "link_mode", "mtu", "name_assign_type", "netdev_group", "operstate",
    "phys_port_name", "queues", "speed", "statistics", "subsystem", "testing", "threaded",
    "tx_queue_len", "type", "uevent",
];
const SYS_EXT4_ATTRS: [&str; 21] = [
    "delayed_allocation_blocks", "err_ratelimit_burst", "err_ratelimit_interval_ms",
    "err_report_sec", "errors_count", "extent_max_zeroout_kb", "first_error_block",
    "first_error_errcode", "first_error_func", "inode_goal", "inode_readahead_blks",
    "journal_task", "lifetime_write_kbytes", "max_writeback_mb_bump", "mb_group_prealloc",
    "mb_max_to_scan", "mb_min_to_scan", "mb_order2_req", "mb_stats", "mb_stream_req",
    "session_write_kbytes",
];
const SYS_NET_STATS: [&str; 24] = [
    "collisions", "multicast", "rx_bytes", "rx_compressed", "rx_crc_errors",
    "rx_dropped", "rx_errors", "rx_fifo_errors", "rx_frame_errors",
    "rx_length_errors", "rx_missed_errors", "rx_nohandler", "rx_over_errors",
    "rx_packets", "tx_aborted_errors", "tx_bytes", "tx_carrier_errors",
    "tx_compressed", "tx_dropped", "tx_errors", "tx_fifo_errors",
    "tx_heartbeat_errors", "tx_packets", "tx_window_errors",
];
const SYS_STATIC_BUSES: [&str; 5] = ["clocksource", "clockevents", "cpu", "kunit", "soc"];
const SYS_STATIC_CLASSES: [&str; 13] = [
    "bdi", "block", "devlink", "drm", "input", "mem", "misc", "rtc", "sound", "tty", "virtio-ports", "vtconsole", "wakeup",
];
const SYS_BLK_QUEUE_ATTRS: [&str; 45] = [
    "add_random", "chunk_sectors", "dax", "discard_granularity",
    "discard_max_bytes", "discard_max_hw_bytes", "discard_zeroes_data",
    "dma_alignment", "fua", "hw_sector_size", "io_poll", "io_poll_delay",
    "io_timeout", "iostats", "iostats_passthrough", "logical_block_size",
    "max_discard_segments", "max_hw_sectors_kb", "max_integrity_segments",
    "max_sectors_kb", "max_segment_size", "max_segments", "max_write_streams",
    "minimum_io_size", "nomerges", "nr_requests", "async_depth", "nr_zones",
    "optimal_io_size", "physical_block_size", "read_ahead_kb", "rotational",
    "rq_affinity", "scheduler", "stable_writes", "virt_boundary_mask",
    "write_cache", "write_same_max_bytes", "write_stream_granularity",
    "write_zeroes_max_bytes", "write_zeroes_unmap_max_bytes",
    "write_zeroes_unmap_max_hw_bytes", "zone_append_max_bytes",
    "zone_write_granularity", "zoned",
];
const SYS_ZRAM_ATTRS: [&str; 26] = [
    "algorithm_params", "alignment_offset", "comp_algorithm", "compact",
    "debug_stat", "dev", "discard_alignment", "diskseq", "disksize", "hidden",
    "idle", "inflight", "initstate", "io_stat", "mem_limit", "mem_used_max",
    "mm_stat", "partscan", "queue", "removable", "reset", "ro", "size",
    "stat", "subsystem", "uevent",
];
const SYS_LOOP_ATTRS: [&str; 15] = [
    "alignment_offset", "dev", "discard_alignment", "diskseq", "hidden",
    "inflight", "loop", "partscan", "queue", "removable", "ro", "size",
    "stat", "subsystem", "uevent",
];
const SYS_LOOP_SUB_ATTRS: [&str; 6] = ["autoclear", "backing_file", "dio", "offset", "partscan", "sizelimit"];
const SYS_DM_ATTRS: [&str; 16] = [
    "alignment_offset", "dev", "discard_alignment", "diskseq", "dm", "hidden",
    "inflight", "partscan", "queue", "removable", "ro", "size",
    "slaves", "stat", "subsystem", "uevent",
];
const SYS_DM_SUB_ATTRS: [&str; 3] = ["name", "suspended_state", "uuid"];
const SYS_BQL_ATTRS: [&str; 8] = [
    "hold_time", "inflight", "limit", "limit_max", "limit_min",
    "stall_cnt", "stall_max", "stall_thrs",
];

const SYS_LIST_NET_ATTRS: u8 = 0;
const SYS_LIST_EXT4_ATTRS: u8 = 1;
const SYS_LIST_NET_STATS: u8 = 2;
const SYS_LIST_STATIC_BUSES: u8 = 3;
const SYS_LIST_STATIC_CLASSES: u8 = 4;
const SYS_LIST_BLK_QUEUE_ATTRS: u8 = 5;
const SYS_LIST_ZRAM_ATTRS: u8 = 6;
const SYS_LIST_LOOP_ATTRS: u8 = 7;
const SYS_LIST_LOOP_SUB_ATTRS: u8 = 8;
const SYS_LIST_BQL_ATTRS: u8 = 9;
const SYS_LIST_DM_ATTRS: u8 = 10;
const SYS_LIST_DM_SUB_ATTRS: u8 = 11;

fn sys_list_len(id: u8) -> usize {
    match id {
        SYS_LIST_NET_ATTRS => SYS_NET_ATTRS.len(),
        SYS_LIST_EXT4_ATTRS => SYS_EXT4_ATTRS.len(),
        SYS_LIST_NET_STATS => SYS_NET_STATS.len(),
        SYS_LIST_STATIC_BUSES => SYS_STATIC_BUSES.len(),
        SYS_LIST_STATIC_CLASSES => SYS_STATIC_CLASSES.len(),
        SYS_LIST_BLK_QUEUE_ATTRS => SYS_BLK_QUEUE_ATTRS.len(),
        SYS_LIST_ZRAM_ATTRS => SYS_ZRAM_ATTRS.len(),
        SYS_LIST_LOOP_ATTRS => SYS_LOOP_ATTRS.len(),
        SYS_LIST_LOOP_SUB_ATTRS => SYS_LOOP_SUB_ATTRS.len(),
        SYS_LIST_BQL_ATTRS => SYS_BQL_ATTRS.len(),
        SYS_LIST_DM_ATTRS => SYS_DM_ATTRS.len(),
        SYS_LIST_DM_SUB_ATTRS => SYS_DM_SUB_ATTRS.len(),
        _ => 0,
    }
}

fn sys_list_get(id: u8, idx: usize) -> Option<&'static str> {
    match id {
        SYS_LIST_NET_ATTRS => if idx < SYS_NET_ATTRS.len() { Some(SYS_NET_ATTRS[idx]) } else { None },
        SYS_LIST_EXT4_ATTRS => if idx < SYS_EXT4_ATTRS.len() { Some(SYS_EXT4_ATTRS[idx]) } else { None },
        SYS_LIST_NET_STATS => if idx < SYS_NET_STATS.len() { Some(SYS_NET_STATS[idx]) } else { None },
        SYS_LIST_STATIC_BUSES => if idx < SYS_STATIC_BUSES.len() { Some(SYS_STATIC_BUSES[idx]) } else { None },
        SYS_LIST_STATIC_CLASSES => if idx < SYS_STATIC_CLASSES.len() { Some(SYS_STATIC_CLASSES[idx]) } else { None },
        SYS_LIST_BLK_QUEUE_ATTRS => if idx < SYS_BLK_QUEUE_ATTRS.len() { Some(SYS_BLK_QUEUE_ATTRS[idx]) } else { None },
        SYS_LIST_ZRAM_ATTRS => if idx < SYS_ZRAM_ATTRS.len() { Some(SYS_ZRAM_ATTRS[idx]) } else { None },
        SYS_LIST_LOOP_ATTRS => if idx < SYS_LOOP_ATTRS.len() { Some(SYS_LOOP_ATTRS[idx]) } else { None },
        SYS_LIST_LOOP_SUB_ATTRS => if idx < SYS_LOOP_SUB_ATTRS.len() { Some(SYS_LOOP_SUB_ATTRS[idx]) } else { None },
        SYS_LIST_BQL_ATTRS => if idx < SYS_BQL_ATTRS.len() { Some(SYS_BQL_ATTRS[idx]) } else { None },
        SYS_LIST_DM_ATTRS => if idx < SYS_DM_ATTRS.len() { Some(SYS_DM_ATTRS[idx]) } else { None },
        SYS_LIST_DM_SUB_ATTRS => if idx < SYS_DM_SUB_ATTRS.len() { Some(SYS_DM_SUB_ATTRS[idx]) } else { None },
        _ => None,
    }
}

fn sys_list_contains(id: u8, target: &str) -> bool {
    let n = sys_list_len(id);
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i <= n,
        decreases n - i,
    {
        if let Some(s) = sys_list_get(id, i) {
            if vfs::vops::str_eq(s, target) {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn vec_contains_str(v: &[String], target: &str) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if vfs::vops::str_eq(v[i].as_str(), target) {
            return true;
        }
        i += 1;
    }
    false
}

fn u32_vec_contains(v: &[u32], val: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == val {
            return true;
        }
        i += 1;
    }
    false
}

fn devmodel_dev_name(d: &crate::devmodel::Device) -> String {
    str_last_slash_seg(d.devpath.as_str())
}

fn devmodel_find_by_path(devs: &[crate::devmodel::Device], dp: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < devs@.len(),
{
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        if vfs::vops::str_eq(devs[i].devpath.as_str(), dp) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn devmodel_has_bus(buses: &[crate::devmodel::Bus], name: &str) -> bool {
    let mut i: usize = 0;
    while i < buses.len()
        invariant 0 <= i <= buses@.len(),
        decreases buses@.len() - i,
    {
        if vfs::vops::str_eq(buses[i].name, name) {
            return true;
        }
        i += 1;
    }
    false
}

fn devmodel_has_driver(drivers: &[crate::devmodel::Driver], bus: &str, name: &str) -> bool {
    let mut i: usize = 0;
    while i < drivers.len()
        invariant 0 <= i <= drivers@.len(),
        decreases drivers@.len() - i,
    {
        if vfs::vops::str_eq(drivers[i].bus, bus) && vfs::vops::str_eq(drivers[i].name, name) {
            return true;
        }
        i += 1;
    }
    false
}

fn devmodel_has_class_dev(devs: &[crate::devmodel::Device], subsys: &str) -> bool {
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        if vfs::vops::str_eq(devs[i].subsystem, subsys) {
            return true;
        }
        i += 1;
    }
    false
}

fn devmodel_find_block_named(devs: &[crate::devmodel::Device], name: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < devs@.len(),
{
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        if devs[i].is_block && vfs::vops::str_eq(devmodel_dev_name(&devs[i]).as_str(), name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn devmodel_find_class_leaf(devs: &[crate::devmodel::Device], cls: &str, leaf: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < devs@.len(),
{
    let is_blk_cls = vfs::vops::str_eq(cls, "block");
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        if (vfs::vops::str_eq(devs[i].subsystem, cls) || (is_blk_cls && devs[i].is_block))
            && vfs::vops::str_eq(devmodel_dev_name(&devs[i]).as_str(), leaf)
        {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn devmodel_find_bus_dev(devs: &[crate::devmodel::Device], bus: &str, drv: Option<&str>, leaf: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < devs@.len(),
{
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        let d = &devs[i];
        let drv_ok = match drv {
            Some(want_drv) => match d.driver {
                Some(got) => vfs::vops::str_eq(got, want_drv),
                None => false,
            },
            None => true,
        };
        if d.is_bus
            && vfs::vops::str_eq(d.subsystem, bus)
            && drv_ok
            && vfs::vops::str_eq(str_last_slash_seg(d.devpath.as_str()).as_str(), leaf)
        {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn devmodel_find_devnum(devs: &[crate::devmodel::Device], want_blk: bool, maj: u32, min: u32) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < devs@.len(),
{
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        if devs[i].is_block == want_blk {
            if let Some((mj, mn)) = devs[i].devnum {
                if mj == maj && mn == min {
                    return Some(i);
                }
            }
        }
        i += 1;
    }
    None
}

fn module_has_prefix(pfx: &str) -> bool {
    let entries = crate::module::sysfs_module_entries();
    let mut i: usize = 0;
    while i < entries.len()
        invariant 0 <= i <= entries@.len(),
        decreases entries@.len() - i,
    {
        if vfs::vops::str_starts_with(entries[i].0.as_str(), pfx) {
            return true;
        }
        i += 1;
    }
    false
}

fn mounted_ext4_devnames() -> Vec<String> {
    let keys = {
        let devs = MOUNTED_DEVS.lock_irqsave();
        vfs::vops::btree_keys(&*devs)
    };
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    while i < keys.len()
        invariant 0 <= i <= keys@.len(),
        decreases keys@.len() - i,
    {
        let (maj, min) = keys[i];
        if maj == 254 {
            out.push(fmt_vd_part_name((min / 16) as usize, min % 16));
        } else if maj == 7 {
            out.push(fmt_prefix_u64("loop", min as u64));
        }
        i += 1;
    }
    out
}

fn parse_colon_u32_pair(s: &str) -> Option<(u32, u32)> {
    match str_split_once_byte(s, b':') {
        Some((mj, mn)) => match (parse_str_u32(mj.as_str()), parse_str_u32(mn.as_str())) {
            (Some(maj), Some(min)) => Some((maj, min)),
            _ => None,
        },
        None => None,
    }
}

fn match_virt_disk_name(disk: &str) -> (u8, u32) {
    if let Some(id_s) = str_strip_prefix(disk, "zram") {
        if let Some(id) = parse_str_u32(id_s.as_str()) {
            let ids = crate::zram::ids();
            if u32_vec_contains(ids.as_slice(), id) {
                return (1u8, id);
            }
        }
    }
    if let Some(idx_s) = str_strip_prefix(disk, "loop") {
        if let Some(idx) = parse_str_u32(idx_s.as_str()) {
            if crate::loopdev::get(idx).is_some() {
                return (2u8, idx);
            }
        }
    }
    if let Some(min_s) = str_strip_prefix(disk, "dm-") {
        if let Some(minor) = parse_str_u32(min_s.as_str()) {
            if crate::dm::get(minor).is_some() {
                return (3u8, minor);
            }
        }
    }
    (0u8, 0)
}

fn is_net_sub_dir(sub: &str) -> bool {
    vfs::vops::str_eq(sub, "statistics")
        || vfs::vops::str_eq(sub, "queues")
        || vfs::vops::str_eq(sub, "queues/rx-0")
        || vfs::vops::str_eq(sub, "queues/tx-0")
        || vfs::vops::str_eq(sub, "queues/tx-0/byte_queue_limits")
}

fn is_net_rw_attr(sub: &str) -> bool {
    vfs::vops::str_eq(sub, "mtu")
        || vfs::vops::str_eq(sub, "tx_queue_len")
        || vfs::vops::str_eq(sub, "ifalias")
        || vfs::vops::str_eq(sub, "uevent")
}

fn is_bus_root_child(bus: &str, name: &str) -> bool {
    vfs::vops::str_eq(name, "devices")
        || vfs::vops::str_eq(name, "drivers")
        || vfs::vops::str_eq(name, "drivers_autoprobe")
        || vfs::vops::str_eq(name, "drivers_probe")
        || vfs::vops::str_eq(name, "uevent")
        || (vfs::vops::str_eq(bus, "pci") && vfs::vops::str_eq(name, "rescan"))
}

fn is_bus_drv_file(name: &str) -> bool {
    vfs::vops::str_eq(name, "bind")
        || vfs::vops::str_eq(name, "unbind")
        || vfs::vops::str_eq(name, "new_id")
        || vfs::vops::str_eq(name, "remove_id")
        || vfs::vops::str_eq(name, "uevent")
}

fn drm_has_connector(cname: &str, with_card0: bool) -> Option<crate::drm::DrmConnectorSysfs> {
    let mut snap = crate::drm::drm_sysfs_snapshot();
    while !snap.is_empty()
        decreases snap@.len(),
    {
        if let Some(c) = snap.pop() {
            if with_card0 {
                let full = fmt_concat2("card0-", c.name.as_str());
                if vfs::vops::str_eq(full.as_str(), cname) {
                    return Some(c);
                }
            } else if vfs::vops::str_eq(c.name.as_str(), cname) {
                return Some(c);
            }
        }
    }
    None
}

pub struct SysFs {
    sb_id: usize,
    base: Arc<SynthFs>,
    net: Shared<crate::net::ns::NetNs>,
    class_net_ino: Ino,
    dev_virt_net_ino: Ino,
    bus_ino: Ino,
    class_ino: Ino,
    module_ino: Ino,
    block_ino: Ino,
    dev_block_ino: Ino,
    dev_char_ino: Ino,
    dev_virt_blk_ino: Ino,
    fs_ext4_ino: Ino,
    dev_dirs: BTreeMap<Ino, String>,
    paths: SpinLock<(BTreeMap<String, Ino>, BTreeMap<Ino, String>, u64)>,
}

impl SysFs {
    fn intern(&self, key: &str) -> Ino {
        let mut gg = self.paths.lock_irqsave();
        let g = gg.borrow_mut();
        let key_s = String::from(key);
        if let Some(&ino) = g.0.get(&key_s) { return ino; }
        let id = g.2;
        g.2 = id.saturating_add(1);
        let ino = SYS_NET_BIT | id;
        g.0.insert(key_s.clone(), ino);
        g.1.insert(ino, key_s);
        ino
    }

    fn decode(&self, ino: Ino) -> Option<String> {
        if ino & SYS_NET_BIT == 0 { return None; }
        self.paths.lock_irqsave().1.get(&ino).cloned()
    }

    fn iface_of(&self, dev: &str) -> Option<Shared<crate::net::iface::Iface>> {
        self.net.by_exact_name(dev)
    }

    /// For hardware (non-virtual) net devices in `init_ns`, delegate `/sys/class/net/<dev>`
    /// to `self.base` so `readlink` resolves to `/sys/devices/pci.../net/<dev>` (matching udev).
    fn base_hw_class_ino(&self, name: &str) -> Option<Ino> {
        if self.net.id != 0 { return None; }
        let base_ino = match self.base.lookup(self.class_net_ino, name) {
            Ok(x) => x,
            Err(_) => return None,
        };
        let target = match self.base.readlink(base_ino) {
            Ok(t) => t,
            Err(_) => return None,
        };
        if str_contains(target.as_str(), "devices/virtual/net/") { return None; }
        Some(base_ino)
    }

    fn attr_text(i: &crate::net::iface::Iface, dev: &str, attr: &str) -> Option<String> {
        Some(if vfs::vops::str_eq(attr, "address") {
            fmt_mac_nl(i.mac())
        } else if vfs::vops::str_eq(attr, "addr_assign_type") {
            String::from("0\n")
        } else if vfs::vops::str_eq(attr, "addr_len") {
            String::from("6\n")
        } else if vfs::vops::str_eq(attr, "broadcast") {
            String::from(if i.is_loopback() { "00:00:00:00:00:00\n" } else { "ff:ff:ff:ff:ff:ff\n" })
        } else if vfs::vops::str_eq(attr, "carrier") {
            String::from(if i.has_carrier() { "1\n" } else { "0\n" })
        } else if vfs::vops::str_eq(attr, "carrier_changes")
            || vfs::vops::str_eq(attr, "carrier_down_count")
            || vfs::vops::str_eq(attr, "carrier_up_count")
            || vfs::vops::str_eq(attr, "threaded")
        {
            String::from("0\n")
        } else if vfs::vops::str_eq(attr, "dev_id") {
            String::from("0x0\n")
        } else if vfs::vops::str_eq(attr, "dev_port") || vfs::vops::str_eq(attr, "dormant") {
            String::from("0\n")
        } else if vfs::vops::str_eq(attr, "duplex") {
            String::from(if i.is_loopback() { "\n" } else { "full\n" })
        } else if vfs::vops::str_eq(attr, "flags") {
            fmt_0x_hex_nl(i.flags() as u64)
        } else if vfs::vops::str_eq(attr, "ifalias") {
            let a = i.ifalias.lock_irqsave().clone();
            if a.is_empty() { String::from("\n") } else { fmt_str_nl(a.as_str()) }
        } else if vfs::vops::str_eq(attr, "ifindex") {
            fmt_u64_nl(i.index as u64)
        } else if vfs::vops::str_eq(attr, "iflink") {
            let peer_idx = {
                let pg = i.peer.lock_irqsave();
                match *pg {
                    Some(ref w) => match w.upgrade() {
                        Some(p) => Some(p.index),
                        None => None,
                    },
                    None => None,
                }
            };
            let link = match peer_idx {
                Some(idx) => idx,
                None => {
                    let prg = i.parent.lock_irqsave();
                    match *prg {
                        Some(ref w) => match w.upgrade() {
                            Some(p) => p.index,
                            None => i.index,
                        },
                        None => i.index,
                    }
                }
            };
            fmt_u64_nl(link as u64)
        } else if vfs::vops::str_eq(attr, "link_mode") {
            String::from("0\n")
        } else if vfs::vops::str_eq(attr, "mtu") {
            fmt_u64_nl(i.mtu.load() as u64)
        } else if vfs::vops::str_eq(attr, "name_assign_type") {
            String::from("3\n")
        } else if vfs::vops::str_eq(attr, "netdev_group") {
            String::from("0\n")
        } else if vfs::vops::str_eq(attr, "operstate") {
            fmt_str_nl(i.operstate())
        } else if vfs::vops::str_eq(attr, "phys_port_name") {
            String::from("\n")
        } else if vfs::vops::str_eq(attr, "speed") {
            String::from(if i.is_loopback() { "0\n" } else { "10000\n" })
        } else if vfs::vops::str_eq(attr, "testing") {
            String::from("0\n")
        } else if vfs::vops::str_eq(attr, "tx_queue_len") {
            fmt_u64_nl(i.tx_queue_len.load() as u64)
        } else if vfs::vops::str_eq(attr, "tun_flags") {
            return crate::net::sysfs_tun_flags(i);
        } else if vfs::vops::str_eq(attr, "type") {
            fmt_u64_nl(if i.is_loopback() { 772 } else { 1 })
        } else if vfs::vops::str_eq(attr, "uevent") {
            let mut s = String::new();
            push_kv_str_nl(&mut s, "INTERFACE", dev);
            push_kv_u64_nl(&mut s, "IFINDEX", i.index as u64);
            s
        } else {
            return None;
        })
    }

    fn stat_text(i: &crate::net::iface::Iface, stat: &str) -> Option<String> {
        let s = &i.stats;
        let v = if vfs::vops::str_eq(stat, "rx_packets") {
            s.rx_packets.load()
        } else if vfs::vops::str_eq(stat, "tx_packets") {
            s.tx_packets.load()
        } else if vfs::vops::str_eq(stat, "rx_bytes") {
            s.rx_bytes.load()
        } else if vfs::vops::str_eq(stat, "tx_bytes") {
            s.tx_bytes.load()
        } else if vfs::vops::str_eq(stat, "rx_dropped") {
            s.rx_dropped.load()
        } else if vfs::vops::str_eq(stat, "tx_dropped") {
            s.tx_dropped.load()
        } else if sys_list_contains(SYS_LIST_NET_STATS, stat) {
            0
        } else {
            return None;
        };
        Some(fmt_u64_nl(v))
    }

    fn queue_attr_text(is_zram: bool, lbs: u32, pbs: u32, disc_gran: u64, disc_max: u64, discard_zeroes: u8, attr: &str) -> Option<String> {
        Some(if vfs::vops::str_eq(attr, "logical_block_size") || vfs::vops::str_eq(attr, "hw_sector_size") {
            fmt_u64_nl(lbs as u64)
        } else if vfs::vops::str_eq(attr, "physical_block_size")
            || vfs::vops::str_eq(attr, "minimum_io_size")
            || vfs::vops::str_eq(attr, "optimal_io_size")
        {
            fmt_u64_nl(pbs as u64)
        } else if vfs::vops::str_eq(attr, "discard_granularity") {
            fmt_u64_nl(disc_gran)
        } else if vfs::vops::str_eq(attr, "discard_max_bytes")
            || vfs::vops::str_eq(attr, "discard_max_hw_bytes")
            || vfs::vops::str_eq(attr, "write_zeroes_max_bytes")
            || vfs::vops::str_eq(attr, "write_zeroes_unmap_max_bytes")
            || vfs::vops::str_eq(attr, "write_zeroes_unmap_max_hw_bytes")
        {
            fmt_u64_nl(disc_max)
        } else if vfs::vops::str_eq(attr, "discard_zeroes_data") {
            fmt_u64_nl(discard_zeroes as u64)
        } else if vfs::vops::str_eq(attr, "rotational")
            || vfs::vops::str_eq(attr, "add_random")
            || vfs::vops::str_eq(attr, "dax")
            || vfs::vops::str_eq(attr, "io_poll")
            || vfs::vops::str_eq(attr, "iostats_passthrough")
            || vfs::vops::str_eq(attr, "nomerges")
            || vfs::vops::str_eq(attr, "nr_zones")
            || vfs::vops::str_eq(attr, "stable_writes")
            || vfs::vops::str_eq(attr, "write_same_max_bytes")
            || vfs::vops::str_eq(attr, "zone_append_max_bytes")
            || vfs::vops::str_eq(attr, "zone_write_granularity")
            || vfs::vops::str_eq(attr, "fua")
            || vfs::vops::str_eq(attr, "chunk_sectors")
            || vfs::vops::str_eq(attr, "max_integrity_segments")
            || vfs::vops::str_eq(attr, "max_write_streams")
            || vfs::vops::str_eq(attr, "write_stream_granularity")
            || vfs::vops::str_eq(attr, "virt_boundary_mask")
        {
            String::from("0\n")
        } else if vfs::vops::str_eq(attr, "iostats")
            || vfs::vops::str_eq(attr, "rq_affinity")
            || vfs::vops::str_eq(attr, "max_discard_segments")
        {
            String::from("1\n")
        } else if vfs::vops::str_eq(attr, "dma_alignment") {
            String::from("511\n")
        } else if vfs::vops::str_eq(attr, "io_poll_delay") {
            String::from("-1\n")
        } else if vfs::vops::str_eq(attr, "io_timeout") {
            String::from("30000\n")
        } else if vfs::vops::str_eq(attr, "max_hw_sectors_kb") || vfs::vops::str_eq(attr, "max_sectors_kb") {
            String::from("1280\n")
        } else if vfs::vops::str_eq(attr, "max_segment_size") {
            String::from("65536\n")
        } else if vfs::vops::str_eq(attr, "max_segments") || vfs::vops::str_eq(attr, "read_ahead_kb") {
            String::from("128\n")
        } else if vfs::vops::str_eq(attr, "nr_requests") || vfs::vops::str_eq(attr, "async_depth") {
            String::from("64\n")
        } else if vfs::vops::str_eq(attr, "scheduler") {
            String::from(if is_zram { "none\n" } else { "[none] mq-deadline\n" })
        } else if vfs::vops::str_eq(attr, "write_cache") {
            String::from("write back\n")
        } else if vfs::vops::str_eq(attr, "zoned") {
            String::from("none\n")
        } else {
            return None;
        })
    }
}

impl FileSystem for SysFs {
    fn name(&self) -> &'static str { "sysfs" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { self.base.root() }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        use vfs::errno::*;
        if dir == self.class_net_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return Ok(self.class_ino); }
            if self.iface_of(name).is_some() {
                if let Some(base_ino) = self.base_hw_class_ino(name) {
                    return Ok(base_ino);
                }
                return Ok(self.intern(fmt_concat2("c:", name).as_str()));
            }
            return Err(ENOENT);
        }
        if dir == self.dev_virt_net_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return self.base.lookup(dir, ".."); }
            if self.iface_of(name).is_some() { return Ok(self.intern(fmt_concat2("d:", name).as_str())); }
            return Err(ENOENT);
        }
        if dir == self.bus_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return Ok(self.base.root()); }
            let (_, buses, _, _) = crate::devmodel::snapshot_state();
            if devmodel_has_bus(buses.as_slice(), name) || sys_list_contains(SYS_LIST_STATIC_BUSES, name) {
                return Ok(self.intern(fmt_concat2("b:", name).as_str()));
            }
            if let Ok(base_ino) = self.base.lookup(dir, name) {
                return Ok(base_ino);
            }
            return Err(ENOENT);
        }
        if dir == self.class_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return Ok(self.base.root()); }
            if vfs::vops::str_eq(name, "net") { return Ok(self.class_net_ino); }
            if vfs::vops::str_eq(name, "zram-control") { return Ok(self.intern("k:zram-control")); }
            let (devs, _, _, _) = crate::devmodel::snapshot_state();
            if devmodel_has_class_dev(devs.as_slice(), name)
                || sys_list_contains(SYS_LIST_STATIC_CLASSES, name)
                || self.base.lookup(dir, name).is_ok()
            {
                return Ok(self.intern(fmt_concat2("k:", name).as_str()));
            }
            return Err(ENOENT);
        }
        if dir == self.module_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return Ok(self.base.root()); }
            if let Ok(base_ino) = self.base.lookup(dir, name) { return Ok(base_ino); }
            let prefix = fmt_concat3("module/", name, "/");
            if module_has_prefix(prefix.as_str()) {
                return Ok(self.intern(fmt_concat2("m:", name).as_str()));
            }
            return Err(ENOENT);
        }
        if dir == self.block_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return Ok(self.base.root()); }
            if match_virt_disk_name(name).0 == 3 {
                return Ok(self.intern(fmt_concat2("w:", name).as_str()));
            }
            let (devs, _, _, _) = crate::devmodel::snapshot_state();
            if devmodel_find_block_named(devs.as_slice(), name).is_some() {
                return Ok(self.intern(fmt_concat2("w:", name).as_str()));
            }
            return Err(ENOENT);
        }
        if dir == self.dev_block_ino || dir == self.dev_char_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return self.base.lookup(dir, ".."); }
            let want_blk = dir == self.dev_block_ino;
            if let Some((maj, min)) = parse_colon_u32_pair(name) {
                if want_blk && maj == 253 && crate::dm::sysfs_info(min).is_some() {
                    return Ok(self.intern(fmt_concat2("y:b/", name).as_str()));
                }
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                if devmodel_find_devnum(devs.as_slice(), want_blk, maj, min).is_some() {
                    let prefix = if want_blk { "y:b/" } else { "y:c/" };
                    return Ok(self.intern(fmt_concat2(prefix, name).as_str()));
                }
            }
            return Err(ENOENT);
        }
        if dir == self.dev_virt_blk_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return self.base.lookup(dir, ".."); }
            let (kind, _) = match_virt_disk_name(name);
            if kind != 0 {
                return Ok(self.intern(fmt_concat2("v:", name).as_str()));
            }
            if str_strip_prefix(name, "zram").and_then(|s| parse_str_u32(s.as_str())).is_some()
                || str_strip_prefix(name, "loop").and_then(|s| parse_str_u32(s.as_str())).is_some()
                || str_strip_prefix(name, "dm-").and_then(|s| parse_str_u32(s.as_str())).is_some()
            {
                return Err(ENOENT);
            }
            return self.base.lookup(dir, name);
        }
        if dir == self.fs_ext4_ino {
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return self.base.lookup(dir, ".."); }
            if let Ok(bi) = self.base.lookup(dir, name) { return Ok(bi); }
            let dnames = mounted_ext4_devnames();
            if vec_contains_str(dnames.as_slice(), name) {
                return Ok(self.intern(fmt_concat2("g:", name).as_str()));
            }
            return Err(ENOENT);
        }
        if let Some(dp) = self.dev_dirs.get(&dir) {
            if vfs::vops::str_eq(name, "driver") {
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                if let Some(idx) = devmodel_find_by_path(devs.as_slice(), dp.as_str()) {
                    if devs[idx].driver.is_some() {
                        return Ok(self.intern(fmt_concat3("x:", dp.as_str(), "|driver").as_str()));
                    }
                }
                return Err(ENOENT);
            }
            if vfs::vops::str_eq(name, "driver_override") {
                return Ok(self.intern(fmt_concat3("x:", dp.as_str(), "|driver_override").as_str()));
            }
            if vfs::vops::str_eq(name, "uevent") {
                return Ok(self.intern(fmt_concat3("x:", dp.as_str(), "|uevent").as_str()));
            }
            if vfs::vops::str_eq(name, "subsystem") {
                return Ok(self.intern(fmt_concat3("x:", dp.as_str(), "|subsystem").as_str()));
            }
            if vfs::vops::str_eq(name, "modalias") {
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                if let Some(idx) = devmodel_find_by_path(devs.as_slice(), dp.as_str()) {
                    if devs[idx].modalias.is_some() {
                        return Ok(self.intern(fmt_concat3("x:", dp.as_str(), "|modalias").as_str()));
                    }
                }
            }
        }
        if let Some(key) = self.decode(dir) {
            let ks = key.as_str();
            if vfs::vops::str_starts_with(ks, "c:")
                || vfs::vops::str_starts_with(ks, "w:")
                || vfs::vops::str_starts_with(ks, "y:")
                || vfs::vops::str_starts_with(ks, "x:")
            {
                return Err(ENOTDIR);
            }
            if let Some(rest) = str_strip_prefix(ks, "d:") {
                if let Some((dev, sub)) = str_split_once_byte(rest.as_str(), b'/') {
                    let dev_s = dev.as_str();
                    let sub_s = sub.as_str();
                    if self.iface_of(dev_s).is_none() { return Err(ENOENT); }
                    if vfs::vops::str_eq(sub_s, "statistics") {
                        if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                        if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("d:", dev_s).as_str())); }
                        if sys_list_contains(SYS_LIST_NET_STATS, name) {
                            return Ok(self.intern(fmt_concat4("d:", dev_s, "/statistics/", name).as_str()));
                        }
                        return Err(ENOENT);
                    }
                    if vfs::vops::str_eq(sub_s, "queues") {
                        if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                        if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("d:", dev_s).as_str())); }
                        if vfs::vops::str_eq(name, "rx-0") || vfs::vops::str_eq(name, "tx-0") {
                            return Ok(self.intern(fmt_concat4("d:", dev_s, "/queues/", name).as_str()));
                        }
                        return Err(ENOENT);
                    }
                    if vfs::vops::str_eq(sub_s, "queues/rx-0") {
                        if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                        if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat3("d:", dev_s, "/queues").as_str())); }
                        if vfs::vops::str_eq(name, "rps_cpus") || vfs::vops::str_eq(name, "rps_flow_cnt") {
                            return Ok(self.intern(fmt_concat4("d:", dev_s, "/queues/rx-0/", name).as_str()));
                        }
                        return Err(ENOENT);
                    }
                    if vfs::vops::str_eq(sub_s, "queues/tx-0") {
                        if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                        if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat3("d:", dev_s, "/queues").as_str())); }
                        if vfs::vops::str_eq(name, "tx_timeout")
                            || vfs::vops::str_eq(name, "tx_maxrate")
                            || vfs::vops::str_eq(name, "xps_cpus")
                            || vfs::vops::str_eq(name, "xps_rxqs")
                            || vfs::vops::str_eq(name, "byte_queue_limits")
                        {
                            return Ok(self.intern(fmt_concat4("d:", dev_s, "/queues/tx-0/", name).as_str()));
                        }
                        return Err(ENOENT);
                    }
                    if vfs::vops::str_eq(sub_s, "queues/tx-0/byte_queue_limits") {
                        if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                        if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0").as_str())); }
                        if sys_list_contains(SYS_LIST_BQL_ATTRS, name) {
                            return Ok(self.intern(fmt_concat4("d:", dev_s, "/queues/tx-0/byte_queue_limits/", name).as_str()));
                        }
                        return Err(ENOENT);
                    }
                    return Err(ENOTDIR);
                }
                let rest_s = rest.as_str();
                let iface_opt = self.iface_of(rest_s);
                let iface = match iface_opt {
                    Some(i) => i,
                    None => return Err(ENOENT),
                };
                if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                if vfs::vops::str_eq(name, "..") { return Ok(self.dev_virt_net_ino); }
                if vfs::vops::str_eq(name, "tun_flags") && crate::net::sysfs_tun_flags(&*iface).is_some() {
                    return Ok(self.intern(fmt_concat3("d:", rest_s, "/tun_flags").as_str()));
                }
                if sys_list_contains(SYS_LIST_NET_ATTRS, name) {
                    return Ok(self.intern(fmt_concat4("d:", rest_s, "/", name).as_str()));
                }
                return Err(ENOENT);
            }
            if let Some(rest) = str_strip_prefix(ks, "b:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                let bus = parts[0].as_str();
                let (devs, _, drivers, _) = crate::devmodel::snapshot_state();
                if parts.len() == 1 {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.bus_ino); }
                    if is_bus_root_child(bus, name) {
                        return Ok(self.intern(fmt_concat4("b:", bus, "/", name).as_str()));
                    }
                    return Err(ENOENT);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "devices") {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("b:", bus).as_str())); }
                    if devmodel_find_bus_dev(devs.as_slice(), bus, None, name).is_some() {
                        return Ok(self.intern(fmt_concat4("b:", bus, "/devices/", name).as_str()));
                    }
                    return Err(ENOENT);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "drivers") {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("b:", bus).as_str())); }
                    if devmodel_has_driver(drivers.as_slice(), bus, name) {
                        return Ok(self.intern(fmt_concat4("b:", bus, "/drivers/", name).as_str()));
                    }
                    return Err(ENOENT);
                } else if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "drivers") {
                    let drv = parts[2].as_str();
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat3("b:", bus, "/drivers").as_str())); }
                    if is_bus_drv_file(name) {
                        let p1 = fmt_concat4("b:", bus, "/drivers/", drv);
                        return Ok(self.intern(fmt_path2(p1.as_str(), name).as_str()));
                    }
                    if devmodel_find_bus_dev(devs.as_slice(), bus, Some(drv), name).is_some() {
                        let p1 = fmt_concat4("b:", bus, "/drivers/", drv);
                        return Ok(self.intern(fmt_concat3(p1.as_str(), "/@", name).as_str()));
                    }
                    return Err(ENOENT);
                } else {
                    return Err(ENOTDIR);
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "k:") {
                let rs = rest.as_str();
                if str_contains(rs, "/") { return Err(ENOTDIR); }
                if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                if vfs::vops::str_eq(name, "..") { return Ok(self.class_ino); }
                if vfs::vops::str_eq(rs, "zram-control") {
                    if vfs::vops::str_eq(name, "hot_add") || vfs::vops::str_eq(name, "hot_remove") {
                        return Ok(self.intern(fmt_concat2("k:zram-control/", name).as_str()));
                    }
                    return Err(ENOENT);
                }
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                if devmodel_find_class_leaf(devs.as_slice(), rs, name).is_some() {
                    return Ok(self.intern(fmt_concat4("k:", rs, "/@", name).as_str()));
                }
                if vfs::vops::str_eq(rs, "drm") {
                    if let Some(c) = drm_has_connector(name, true) {
                        return Ok(self.intern(fmt_concat2("r:", c.name.as_str()).as_str()));
                    }
                }
                if let Ok(base_cls) = self.base.lookup(self.class_ino, rs) {
                    if let Ok(base_child) = self.base.lookup(base_cls, name) {
                        return Ok(base_child);
                    }
                }
                return Err(ENOENT);
            }
            if let Some(rest) = str_strip_prefix(ks, "m:") {
                let rs = rest.as_str();
                if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                if let Some(mname) = str_strip_suffix(rs, "/parameters") {
                    let mn = mname.as_str();
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("m:", mn).as_str())); }
                    let rel = fmt_concat4("module/", mn, "/parameters/", name);
                    if crate::module::sysfs_module_read(rel.as_str()).is_some() {
                        return Ok(self.intern(fmt_concat4("m:", mn, "/parameters/", name).as_str()));
                    }
                    return Err(ENOENT);
                }
                if !str_contains(rs, "/") {
                    if vfs::vops::str_eq(name, "..") { return Ok(self.module_ino); }
                    if vfs::vops::str_eq(name, "parameters") {
                        let pfx = fmt_concat3("module/", rs, "/parameters/");
                        if module_has_prefix(pfx.as_str()) {
                            return Ok(self.intern(fmt_concat3("m:", rs, "/parameters").as_str()));
                        }
                    } else if crate::module::sysfs_module_read(fmt_concat4("module/", rs, "/", name).as_str()).is_some() {
                        return Ok(self.intern(fmt_concat4("m:", rs, "/", name).as_str()));
                    }
                    return Err(ENOENT);
                }
                return Err(ENOTDIR);
            }
            if let Some(rest) = str_strip_prefix(ks, "r:") {
                let rs = rest.as_str();
                if str_contains(rs, "/") { return Err(ENOTDIR); }
                if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                if vfs::vops::str_eq(name, "..") { return Ok(self.intern("k:drm")); }
                if vfs::vops::str_eq(name, "status")
                    || vfs::vops::str_eq(name, "enabled")
                    || vfs::vops::str_eq(name, "dpms")
                    || vfs::vops::str_eq(name, "modes")
                    || vfs::vops::str_eq(name, "edid")
                {
                    return Ok(self.intern(fmt_concat4("r:", rs, "/", name).as_str()));
                }
                return Err(ENOENT);
            }
            if let Some(rest) = str_strip_prefix(ks, "g:") {
                let rs = rest.as_str();
                if str_contains(rs, "/") { return Err(ENOTDIR); }
                if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                if vfs::vops::str_eq(name, "..") { return Ok(self.fs_ext4_ino); }
                if sys_list_contains(SYS_LIST_EXT4_ATTRS, name) {
                    return Ok(self.intern(fmt_concat4("g:", rs, "/", name).as_str()));
                }
                return Err(ENOENT);
            }
            if let Some(rest) = str_strip_prefix(ks, "v:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                let disk = parts[0].as_str();
                let (kind, d_id) = match_virt_disk_name(disk);
                if kind == 0 { return Err(ENOENT); }
                if parts.len() == 1 {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.dev_virt_blk_ino); }
                    let lid = if kind == 1 {
                        SYS_LIST_ZRAM_ATTRS
                    } else if kind == 2 {
                        SYS_LIST_LOOP_ATTRS
                    } else {
                        SYS_LIST_DM_ATTRS
                    };
                    if sys_list_contains(lid, name) {
                        return Ok(self.intern(fmt_concat4("v:", disk, "/", name).as_str()));
                    }
                    return Err(ENOENT);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "queue") {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("v:", disk).as_str())); }
                    if sys_list_contains(SYS_LIST_BLK_QUEUE_ATTRS, name) {
                        return Ok(self.intern(fmt_concat4("v:", disk, "/queue/", name).as_str()));
                    }
                    return Err(ENOENT);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "loop") && kind == 2 {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("v:", disk).as_str())); }
                    if sys_list_contains(SYS_LIST_LOOP_SUB_ATTRS, name) {
                        return Ok(self.intern(fmt_concat4("v:", disk, "/loop/", name).as_str()));
                    }
                    return Err(ENOENT);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "dm") && kind == 3 {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("v:", disk).as_str())); }
                    if sys_list_contains(SYS_LIST_DM_SUB_ATTRS, name) {
                        return Ok(self.intern(fmt_concat4("v:", disk, "/dm/", name).as_str()));
                    }
                    return Err(ENOENT);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "slaves") && kind == 3 {
                    if vfs::vops::str_eq(name, ".") { return Ok(dir); }
                    if vfs::vops::str_eq(name, "..") { return Ok(self.intern(fmt_concat2("v:", disk).as_str())); }
                    if let Some((_, _, _, slaves)) = crate::dm::sysfs_info(d_id) {
                        if vec_contains_str(slaves.as_slice(), name) {
                            return Ok(self.intern(fmt_concat4("v:", disk, "/slaves/", name).as_str()));
                        }
                    }
                    return Err(ENOENT);
                } else {
                    return Err(ENOTDIR);
                }
            }
        }
        self.base.lookup(dir, name)
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        use vfs::errno::*;
        if let Some(key) = self.decode(ino) {
            let ks = key.as_str();
            if let Some(dev) = str_strip_prefix(ks, "c:") {
                if self.iface_of(dev.as_str()).is_none() { return Err(ENOENT); }
                let target_len = 26usize.saturating_add(dev.as_str().len());
                return Ok(sysfs_attr(ino, S_IFLNK | 0o777, 1, target_len as u64));
            }
            if let Some(rest) = str_strip_prefix(ks, "d:") {
                let (dev, sub_opt) = match str_split_once_byte(rest.as_str(), b'/') {
                    Some((d, s)) => (d, Some(s)),
                    None => (rest, None),
                };
                if self.iface_of(dev.as_str()).is_none() { return Err(ENOENT); }
                return match sub_opt {
                    None => Ok(sysfs_attr(ino, S_IFDIR | 0o555, 2, 0)),
                    Some(ref s) if is_net_sub_dir(s.as_str()) => Ok(sysfs_attr(ino, S_IFDIR | 0o555, 2, 0)),
                    Some(ref s) if is_net_rw_attr(s.as_str()) => Ok(sysfs_attr(ino, S_IFREG | 0o644, 1, 0)),
                    Some(ref s) if vfs::vops::str_eq(s.as_str(), "subsystem") => Ok(sysfs_attr(ino, S_IFLNK | 0o777, 1, 21)),
                    Some(_) => Ok(sysfs_attr(ino, S_IFREG | 0o444, 1, 0)),
                };
            }
            if let Some(rest) = str_strip_prefix(ks, "b:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                if parts.len() == 1
                    || (parts.len() == 2 && (vfs::vops::str_eq(parts[1].as_str(), "devices") || vfs::vops::str_eq(parts[1].as_str(), "drivers")))
                    || (parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "drivers"))
                {
                    return Ok(sysfs_attr(ino, S_IFDIR | 0o755, 2, 0));
                }
                if (parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "devices"))
                    || (parts.len() == 4 && vfs::vops::str_starts_with(parts[3].as_str(), "@"))
                {
                    return Ok(sysfs_attr(ino, S_IFLNK | 0o777, 1, 32));
                }
                let attr = if parts.len() > 0 { parts[parts.len() - 1].as_str() } else { "" };
                let mode = if vfs::vops::str_eq(attr, "bind")
                    || vfs::vops::str_eq(attr, "unbind")
                    || vfs::vops::str_eq(attr, "new_id")
                    || vfs::vops::str_eq(attr, "remove_id")
                    || vfs::vops::str_eq(attr, "rescan")
                    || vfs::vops::str_eq(attr, "drivers_probe")
                {
                    S_IFREG | 0o200
                } else if vfs::vops::str_eq(attr, "drivers_autoprobe") || vfs::vops::str_eq(attr, "uevent") {
                    S_IFREG | 0o644
                } else {
                    S_IFREG | 0o444
                };
                return Ok(sysfs_attr(ino, mode, 1, 0));
            }
            if let Some(rest) = str_strip_prefix(ks, "k:") {
                let rs = rest.as_str();
                if !str_contains(rs, "/") {
                    return Ok(sysfs_attr(ino, S_IFDIR | 0o755, 2, 0));
                }
                if vfs::vops::str_eq(rs, "zram-control/hot_add") {
                    return Ok(sysfs_attr(ino, S_IFREG | 0o400, 1, 0));
                }
                if vfs::vops::str_eq(rs, "zram-control/hot_remove") {
                    return Ok(sysfs_attr(ino, S_IFREG | 0o200, 1, 0));
                }
                return Ok(sysfs_attr(ino, S_IFLNK | 0o777, 1, 32));
            }
            if vfs::vops::str_starts_with(ks, "w:") || vfs::vops::str_starts_with(ks, "y:") {
                return Ok(sysfs_attr(ino, S_IFLNK | 0o777, 1, 32));
            }
            if let Some(rest) = str_strip_prefix(ks, "v:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                if parts.len() == 1
                    || (parts.len() == 2
                        && (vfs::vops::str_eq(parts[1].as_str(), "queue")
                            || vfs::vops::str_eq(parts[1].as_str(), "loop")
                            || vfs::vops::str_eq(parts[1].as_str(), "dm")
                            || vfs::vops::str_eq(parts[1].as_str(), "slaves")))
                {
                    return Ok(sysfs_attr(ino, S_IFDIR | 0o755, 2, 0));
                }
                if (parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "subsystem"))
                    || (parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "slaves"))
                {
                    return Ok(sysfs_attr(ino, S_IFLNK | 0o777, 1, 22));
                }
                let attr = if parts.len() > 0 { parts[parts.len() - 1].as_str() } else { "" };
                let mode = if vfs::vops::str_eq(attr, "reset") || vfs::vops::str_eq(attr, "compact") || vfs::vops::str_eq(attr, "idle") {
                    S_IFREG | 0o200
                } else if vfs::vops::str_eq(attr, "disksize")
                    || vfs::vops::str_eq(attr, "comp_algorithm")
                    || vfs::vops::str_eq(attr, "mem_limit")
                    || vfs::vops::str_eq(attr, "mem_used_max")
                    || vfs::vops::str_eq(attr, "uevent")
                    || vfs::vops::str_eq(attr, "scheduler")
                    || vfs::vops::str_eq(attr, "nr_requests")
                    || vfs::vops::str_eq(attr, "read_ahead_kb")
                {
                    S_IFREG | 0o644
                } else {
                    S_IFREG | 0o444
                };
                return Ok(sysfs_attr(ino, mode, 1, 0));
            }
            if let Some(rest) = str_strip_prefix(ks, "x:") {
                let attr = match str_split_once_byte(rest.as_str(), b'|') {
                    Some((_, a)) => a,
                    None => String::new(),
                };
                let as_ = attr.as_str();
                if vfs::vops::str_eq(as_, "driver") || vfs::vops::str_eq(as_, "subsystem") {
                    return Ok(sysfs_attr(ino, S_IFLNK | 0o777, 1, 32));
                } else if vfs::vops::str_eq(as_, "driver_override") || vfs::vops::str_eq(as_, "uevent") {
                    return Ok(sysfs_attr(ino, S_IFREG | 0o644, 1, 0));
                } else {
                    return Ok(sysfs_attr(ino, S_IFREG | 0o444, 1, 0));
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "m:") {
                let rs = rest.as_str();
                if !str_contains(rs, "/") || vfs::vops::str_ends_with(rs, "/parameters") {
                    return Ok(sysfs_attr(ino, S_IFDIR | 0o755, 2, 0));
                }
                let (_, writable) = match crate::module::sysfs_module_read(fmt_concat2("module/", rs).as_str()) {
                    Some(pair) => pair,
                    None => return Err(ENOENT),
                };
                let mode = if writable { S_IFREG | 0o644 } else { S_IFREG | 0o444 };
                return Ok(sysfs_attr(ino, mode, 1, 0));
            }
            if let Some(rest) = str_strip_prefix(ks, "r:") {
                if !str_contains(rest.as_str(), "/") {
                    return Ok(sysfs_attr(ino, S_IFDIR | 0o755, 2, 0));
                }
                return Ok(sysfs_attr(ino, S_IFREG | 0o444, 1, 0));
            }
            if let Some(rest) = str_strip_prefix(ks, "g:") {
                if !str_contains(rest.as_str(), "/") {
                    return Ok(sysfs_attr(ino, S_IFDIR | 0o755, 2, 0));
                }
                return Ok(sysfs_attr(ino, S_IFREG | 0o444, 1, 0));
            }
        }
        self.base.getattr(ino)
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        use vfs::errno::*;
        if let Some(key) = self.decode(ino) {
            let ks = key.as_str();
            if vfs::vops::str_eq(ks, "k:zram-control/hot_add") {
                if off > 0 { return Ok(0); }
                let id = crate::zram::hot_add()?;
                let text = fmt_u64_nl(id as u64);
                let data = text.as_str().as_bytes();
                let k = if buf.len() < data.len() { buf.len() } else { data.len() };
                vfs::vops::slice_copy(&mut buf[..k], &data[..k]);
                return Ok(k);
            }
            if vfs::vops::str_eq(ks, "k:zram-control/hot_remove") { return Err(EACCES); }
            if vfs::vops::str_starts_with(ks, "c:") || vfs::vops::str_starts_with(ks, "w:") || vfs::vops::str_starts_with(ks, "y:") {
                return Err(EINVAL);
            }
            let text: String = if let Some(rest) = str_strip_prefix(ks, "d:") {
                let (dev, sub) = match str_split_once_byte(rest.as_str(), b'/') {
                    Some(p) => p,
                    None => return Err(EISDIR),
                };
                let i = match self.iface_of(dev.as_str()) {
                    Some(i) => i,
                    None => return Err(ENOENT),
                };
                let sub_s = sub.as_str();
                if is_net_sub_dir(sub_s) { return Err(EISDIR); }
                if vfs::vops::str_eq(sub_s, "subsystem") { return Err(EINVAL); }
                if let Some(stat) = str_strip_prefix(sub_s, "statistics/") {
                    match Self::stat_text(&*i, stat.as_str()) {
                        Some(s) => s,
                        None => return Err(ENOENT),
                    }
                } else if vfs::vops::str_starts_with(sub_s, "queues/") {
                    String::from("0\n")
                } else {
                    match Self::attr_text(&*i, dev.as_str(), sub_s) {
                        Some(s) => s,
                        None => return Err(ENOENT),
                    }
                }
            } else if let Some(rest) = str_strip_prefix(ks, "b:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                if parts.len() == 1
                    || (parts.len() == 2 && (vfs::vops::str_eq(parts[1].as_str(), "devices") || vfs::vops::str_eq(parts[1].as_str(), "drivers")))
                    || (parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "drivers"))
                {
                    return Err(EISDIR);
                }
                if (parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "devices"))
                    || (parts.len() == 4 && vfs::vops::str_starts_with(parts[3].as_str(), "@"))
                {
                    return Err(EINVAL);
                }
                let attr = if parts.len() > 0 { parts[parts.len() - 1].as_str() } else { "" };
                if vfs::vops::str_eq(attr, "drivers_autoprobe") {
                    let (_, buses, _, _) = crate::devmodel::snapshot_state();
                    let mut on = true;
                    let mut bi: usize = 0;
                    while bi < buses.len()
                        invariant
                            0 <= bi <= buses@.len(),
                            parts@.len() >= 1usize,
                        decreases buses@.len() - bi,
                    {
                        if vfs::vops::str_eq(buses[bi].name, parts[0].as_str()) {
                            on = buses[bi].autoprobe;
                            break;
                        }
                        bi += 1;
                    }
                    String::from(if on { "1\n" } else { "0\n" })
                } else if vfs::vops::str_eq(attr, "uevent") {
                    String::new()
                } else {
                    return Err(EACCES);
                }
            } else if let Some(rest) = str_strip_prefix(ks, "v:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                if parts.len() == 1
                    || (parts.len() == 2 && (vfs::vops::str_eq(parts[1].as_str(), "queue") || vfs::vops::str_eq(parts[1].as_str(), "loop")))
                {
                    return Err(EISDIR);
                }
                if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "subsystem") {
                    return Err(EINVAL);
                }
                let disk = parts[0].as_str();
                let (kind, d_id) = match_virt_disk_name(disk);
                if kind == 1 {
                    if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "queue") {
                        let dg = crate::zram::PAGE_SZ_U64;
                        match Self::queue_attr_text(true, 4096, 4096, dg, 2u64 << 30, 1, parts[2].as_str()) {
                            Some(s) => s,
                            None => return Err(ENOENT),
                        }
                    } else {
                        if parts.len() < 2 { return Err(ENOENT); }
                        let a1 = parts[1].as_str();
                        if vfs::vops::str_eq(a1, "disksize") {
                            fmt_u64_nl(crate::zram::get_disksize_id(d_id))
                        } else if vfs::vops::str_eq(a1, "size") {
                            fmt_u64_nl(crate::zram::get_disksize_id(d_id) / 512)
                        } else if vfs::vops::str_eq(a1, "initstate") {
                            crate::zram::sysfs_attr_read(d_id, 5)
                        } else if vfs::vops::str_eq(a1, "comp_algorithm") {
                            crate::zram::sysfs_attr_read(d_id, 0)
                        } else if vfs::vops::str_eq(a1, "mem_limit") {
                            crate::zram::sysfs_attr_read(d_id, 1)
                        } else if vfs::vops::str_eq(a1, "mem_used_max") {
                            crate::zram::sysfs_attr_read(d_id, 2)
                        } else if vfs::vops::str_eq(a1, "mm_stat") {
                            crate::zram::sysfs_attr_read(d_id, 6)
                        } else if vfs::vops::str_eq(a1, "io_stat") {
                            crate::zram::sysfs_attr_read(d_id, 3)
                        } else if vfs::vops::str_eq(a1, "debug_stat") {
                            crate::zram::sysfs_attr_read(d_id, 4)
                        } else if vfs::vops::str_eq(a1, "algorithm_params") {
                            String::from("\n")
                        } else if vfs::vops::str_eq(a1, "dev") {
                            fmt_dev_colon_nl(252, d_id)
                        } else if vfs::vops::str_eq(a1, "diskseq") {
                            fmt_u64_nl(16u32.saturating_add(d_id) as u64)
                        } else if vfs::vops::str_eq(a1, "inflight") {
                            String::from("0 0\n")
                        } else if vfs::vops::str_eq(a1, "stat") {
                            String::from("0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n")
                        } else if vfs::vops::str_eq(a1, "uevent") {
                            let mut s = String::new();
                            push_kv_u64_nl(&mut s, "MAJOR", 252);
                            push_kv_u64_nl(&mut s, "MINOR", d_id as u64);
                            push_kv_str_nl(&mut s, "DEVNAME", fmt_prefix_u64("zram", d_id as u64).as_str());
                            push_kv_str_nl(&mut s, "DEVTYPE", "disk");
                            s
                        } else if vfs::vops::str_eq(a1, "ro")
                            || vfs::vops::str_eq(a1, "hidden")
                            || vfs::vops::str_eq(a1, "removable")
                            || vfs::vops::str_eq(a1, "partscan")
                            || vfs::vops::str_eq(a1, "alignment_offset")
                            || vfs::vops::str_eq(a1, "discard_alignment")
                        {
                            String::from("0\n")
                        } else if vfs::vops::str_eq(a1, "reset")
                            || vfs::vops::str_eq(a1, "compact")
                            || vfs::vops::str_eq(a1, "idle")
                        {
                            return Err(EACCES);
                        } else {
                            return Err(ENOENT);
                        }
                    }
                } else if kind == 2 {
                    if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "queue") {
                        let bs = match crate::loopdev::sysfs_attr(d_id, "block_size") {
                            Some(s) => match parse_str_u32(s.as_str()) {
                                Some(v) => v,
                                None => 512u32,
                            },
                            None => 512u32,
                        };
                        match Self::queue_attr_text(false, bs, bs, bs as u64, 0, 0, parts[2].as_str()) {
                            Some(s) => s,
                            None => return Err(ENOENT),
                        }
                    } else if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "loop") {
                        match crate::loopdev::sysfs_attr(d_id, parts[2].as_str()) {
                            Some(s) => s,
                            None => return Err(ENOENT),
                        }
                    } else {
                        let a1 = parts[1].as_str();
                        if vfs::vops::str_eq(a1, "size") {
                            fmt_u64_nl(crate::loopdev::size_sectors(d_id))
                        } else if vfs::vops::str_eq(a1, "ro") || vfs::vops::str_eq(a1, "partscan") {
                            match crate::loopdev::sysfs_attr(d_id, a1) {
                                Some(s) => s,
                                None => return Err(ENOENT),
                            }
                        } else if vfs::vops::str_eq(a1, "dev") {
                            fmt_dev_colon_nl(7, d_id)
                        } else if vfs::vops::str_eq(a1, "diskseq") {
                            fmt_u64_nl(80u32.saturating_add(d_id) as u64)
                        } else if vfs::vops::str_eq(a1, "inflight") {
                            String::from("0 0\n")
                        } else if vfs::vops::str_eq(a1, "stat") {
                            String::from("0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n")
                        } else if vfs::vops::str_eq(a1, "uevent") {
                            let mut s = String::new();
                            push_kv_u64_nl(&mut s, "MAJOR", 7);
                            push_kv_u64_nl(&mut s, "MINOR", d_id as u64);
                            push_kv_str_nl(&mut s, "DEVNAME", fmt_prefix_u64("loop", d_id as u64).as_str());
                            push_kv_str_nl(&mut s, "DEVTYPE", "disk");
                            s
                        } else if vfs::vops::str_eq(a1, "hidden")
                            || vfs::vops::str_eq(a1, "removable")
                            || vfs::vops::str_eq(a1, "alignment_offset")
                            || vfs::vops::str_eq(a1, "discard_alignment")
                        {
                            String::from("0\n")
                        } else {
                            return Err(ENOENT);
                        }
                    }
                } else if kind == 3 {
                    let Some((dm_name, dm_uuid, sectors, _)) = crate::dm::sysfs_info(d_id) else {
                        return Err(ENOENT);
                    };
                    if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "queue") {
                        match Self::queue_attr_text(false, 4096, 4096, 4096, 0, 0, parts[2].as_str()) {
                            Some(s) => s,
                            None => return Err(ENOENT),
                        }
                    } else if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "dm") {
                        let a2 = parts[2].as_str();
                        if vfs::vops::str_eq(a2, "name") {
                            fmt_str_nl(dm_name.as_str())
                        } else if vfs::vops::str_eq(a2, "uuid") {
                            fmt_str_nl(dm_uuid.as_str())
                        } else if vfs::vops::str_eq(a2, "suspended_state") {
                            String::from("0\n")
                        } else {
                            return Err(ENOENT);
                        }
                    } else if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "slaves") {
                        return Err(EINVAL);
                    } else {
                        let a1 = parts[1].as_str();
                        if vfs::vops::str_eq(a1, "size") {
                            fmt_u64_nl(sectors)
                        } else if vfs::vops::str_eq(a1, "ro") {
                            String::from("1\n")
                        } else if vfs::vops::str_eq(a1, "dev") {
                            fmt_dev_colon_nl(253, d_id)
                        } else if vfs::vops::str_eq(a1, "diskseq") {
                            fmt_u64_nl(160u32.saturating_add(d_id) as u64)
                        } else if vfs::vops::str_eq(a1, "inflight") {
                            String::from("0 0\n")
                        } else if vfs::vops::str_eq(a1, "stat") {
                            String::from("0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n")
                        } else if vfs::vops::str_eq(a1, "uevent") {
                            let mut s = String::new();
                            push_kv_u64_nl(&mut s, "MAJOR", 253);
                            push_kv_u64_nl(&mut s, "MINOR", d_id as u64);
                            push_kv_str_nl(&mut s, "DEVNAME", fmt_prefix_u64("dm-", d_id as u64).as_str());
                            push_kv_str_nl(&mut s, "DEVTYPE", "disk");
                            s
                        } else if vfs::vops::str_eq(a1, "hidden")
                            || vfs::vops::str_eq(a1, "removable")
                            || vfs::vops::str_eq(a1, "partscan")
                            || vfs::vops::str_eq(a1, "alignment_offset")
                            || vfs::vops::str_eq(a1, "discard_alignment")
                        {
                            String::from("0\n")
                        } else {
                            return Err(ENOENT);
                        }
                    }
                } else {
                    return Err(ENOENT);
                }
            } else if let Some(rest) = str_strip_prefix(ks, "x:") {
                let (dp, attr) = match str_split_once_byte(rest.as_str(), b'|') {
                    Some(p) => p,
                    None => return Err(ENOENT),
                };
                let (devs, _, _, overrides) = crate::devmodel::snapshot_state();
                let di = match devmodel_find_by_path(devs.as_slice(), dp.as_str()) {
                    Some(idx) => idx,
                    None => return Err(ENOENT),
                };
                let d = &devs[di];
                let xattr = attr.as_str();
                if vfs::vops::str_eq(xattr, "driver") || vfs::vops::str_eq(xattr, "subsystem") {
                    return Err(EINVAL);
                } else if vfs::vops::str_eq(xattr, "driver_override") {
                    match overrides.get(&dp) {
                        Some(s) => fmt_str_nl(s.as_str()),
                        None => String::from("(null)\n"),
                    }
                } else if vfs::vops::str_eq(xattr, "modalias") {
                    match d.modalias {
                        Some(ref m) => fmt_str_nl(m.as_str()),
                        None => return Err(ENOENT),
                    }
                } else if vfs::vops::str_eq(xattr, "uevent") {
                    let mut s = String::new();
                    if let Some((maj, min)) = d.devnum {
                        push_kv_u64_nl(&mut s, "MAJOR", maj as u64);
                        push_kv_u64_nl(&mut s, "MINOR", min as u64);
                    }
                    if let Some(ref dn) = d.devname {
                        push_kv_str_nl(&mut s, "DEVNAME", dn.as_str());
                    }
                    if let Some(dr) = d.driver {
                        push_kv_str_nl(&mut s, "DRIVER", dr);
                    }
                    if let Some(ref ma) = d.modalias {
                        push_kv_str_nl(&mut s, "MODALIAS", ma.as_str());
                    }
                    let mut ei: usize = 0;
                    while ei < d.extra_uevent.len()
                        invariant 0 <= ei <= d.extra_uevent@.len(),
                        decreases d.extra_uevent@.len() - ei,
                    {
                        push_kv_str_nl(&mut s, d.extra_uevent[ei].0.as_str(), d.extra_uevent[ei].1.as_str());
                        ei += 1;
                    }
                    s
                } else {
                    return Err(ENOENT);
                }
            } else if let Some(rest) = str_strip_prefix(ks, "m:") {
                let rs = rest.as_str();
                if !str_contains(rs, "/") || vfs::vops::str_ends_with(rs, "/parameters") { return Err(EISDIR); }
                match crate::module::sysfs_module_read(fmt_concat2("module/", rs).as_str()) {
                    Some((txt, _)) => txt,
                    None => return Err(ENOENT),
                }
            } else if let Some(rest) = str_strip_prefix(ks, "r:") {
                let (cname, attr) = match str_split_once_byte(rest.as_str(), b'/') {
                    Some(p) => p,
                    None => return Err(EISDIR),
                };
                let c = match drm_has_connector(cname.as_str(), false) {
                    Some(c) => c,
                    None => return Err(ENOENT),
                };
                let rattr = attr.as_str();
                if vfs::vops::str_eq(rattr, "status") {
                    String::from(if c.connected { "connected\n" } else { "disconnected\n" })
                } else if vfs::vops::str_eq(rattr, "enabled") {
                    String::from(if c.enabled { "enabled\n" } else { "disabled\n" })
                } else if vfs::vops::str_eq(rattr, "dpms") {
                    fmt_str_nl(c.dpms)
                } else if vfs::vops::str_eq(rattr, "modes") {
                    let mut s = String::new();
                    let mut mi: usize = 0;
                    while mi < c.modes.len()
                        invariant 0 <= mi <= c.modes@.len(),
                        decreases c.modes@.len() - mi,
                    {
                        let (w, h) = c.modes[mi];
                        vfs::vops::push_dec_u64(&mut s, w as u64);
                        s.push('x');
                        vfs::vops::push_dec_u64(&mut s, h as u64);
                        s.push('\n');
                        mi += 1;
                    }
                    s
                } else if vfs::vops::str_eq(rattr, "edid") {
                    let data = c.edid.as_slice();
                    if off >= data.len() as u64 { return Ok(0); }
                    let off_u = off as usize;
                    let rem = data.len() - off_u;
                    let k = if buf.len() < rem { buf.len() } else { rem };
                    vfs::vops::slice_copy(&mut buf[..k], &data[off_u..off_u + k]);
                    return Ok(k);
                } else {
                    return Err(ENOENT);
                }
            } else if let Some(rest) = str_strip_prefix(ks, "g:") {
                let (_dn, attr) = match str_split_once_byte(rest.as_str(), b'/') {
                    Some(p) => p,
                    None => return Err(EISDIR),
                };
                let attr_s = attr.as_str();
                if vfs::vops::str_eq(attr_s, "first_error_func") {
                    String::new()
                } else if vfs::vops::str_eq(attr_s, "journal_task") {
                    String::from("kjournald2\n")
                } else if vfs::vops::str_eq(attr_s, "mb_stats") {
                    String::from("0\n")
                } else if vfs::vops::str_eq(attr_s, "mb_group_prealloc") {
                    String::from("512\n")
                } else if vfs::vops::str_eq(attr_s, "mb_max_to_scan") {
                    String::from("200\n")
                } else if vfs::vops::str_eq(attr_s, "mb_min_to_scan") {
                    String::from("10\n")
                } else if vfs::vops::str_eq(attr_s, "mb_order2_req") {
                    String::from("2\n")
                } else if vfs::vops::str_eq(attr_s, "mb_stream_req") {
                    String::from("16\n")
                } else if vfs::vops::str_eq(attr_s, "inode_readahead_blks") {
                    String::from("32\n")
                } else if vfs::vops::str_eq(attr_s, "max_writeback_mb_bump") {
                    String::from("128\n")
                } else if vfs::vops::str_eq(attr_s, "extent_max_zeroout_kb") {
                    String::from("32\n")
                } else if sys_list_contains(SYS_LIST_EXT4_ATTRS, attr_s) {
                    String::from("0\n")
                } else {
                    return Err(ENOENT);
                }
            } else {
                return Err(ENOENT);
            };
            let data = text.as_str().as_bytes();
            if off >= data.len() as u64 { return Ok(0); }
            let off_u = off as usize;
            let rem = data.len() - off_u;
            let k = if buf.len() < rem { buf.len() } else { rem };
            vfs::vops::slice_copy(&mut buf[..k], &data[off_u..off_u + k]);
            return Ok(k);
        }
        self.base.read(ino, off, buf)
    }

    fn write(&self, ino: Ino, off: u64, b: &[u8]) -> vfs::Result<usize> {
        use vfs::errno::*;
        if let Some(key) = self.decode(ino) {
            let ks = key.as_str();
            if vfs::vops::str_eq(ks, "k:zram-control/hot_remove") {
                return crate::zram::hot_remove_str(b);
            }
            if let Some(rest) = str_strip_prefix(ks, "d:") {
                let (dev, sub) = match str_split_once_byte(rest.as_str(), b'/') {
                    Some(p) => p,
                    None => return Err(EISDIR),
                };
                let sub_s = sub.as_str();
                if is_net_sub_dir(sub_s) { return Err(EISDIR); }
                let i = match self.iface_of(dev.as_str()) {
                    Some(i) => i,
                    None => return Err(ENOENT),
                };
                if !crate::nsproxy::ns_capable(&self.net.owner, crate::perm::CAP_NET_ADMIN) { return Err(EPERM); }
                if vfs::vops::str_eq(sub_s, "mtu") {
                    let m = parse_trimmed_u32(b)?;
                    if !validate_mtu(m) { return Err(EINVAL); }
                    i.mtu.store(m);
                    return Ok(b.len());
                } else if vfs::vops::str_eq(sub_s, "tx_queue_len") {
                    let q = parse_trimmed_u32(b)?;
                    i.tx_queue_len.store(q);
                    return Ok(b.len());
                } else if vfs::vops::str_eq(sub_s, "ifalias") {
                    let s = trim_crlf_bytes(b)?;
                    *i.ifalias.lock_irqsave() = s;
                    return Ok(b.len());
                } else if vfs::vops::str_eq(sub_s, "uevent") {
                    let (devs, _, _, _) = crate::devmodel::snapshot_state();
                    if let Some(idx) = devmodel_find_class_leaf(devs.as_slice(), "net", dev.as_str()) {
                        return crate::devmodel::trigger_uevent_write(&devs[idx], b);
                    }
                    return crate::devmodel::trigger_net_uevent_write(dev.as_str(), i.index, b);
                } else {
                    return Err(EACCES);
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "b:") {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                let s = match vfs::vops::bytes_slice_to_utf8_string(b) {
                    Ok(s) => s,
                    Err(_) => return Err(EINVAL),
                };
                let parts = str_split_byte(rest.as_str(), b'/');
                let bus = parts[0].as_str();
                if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "drivers_autoprobe") {
                    crate::devmodel::sysfs_ctl(0, bus, "", s.as_str())?;
                    return Ok(b.len());
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "drivers_probe") {
                    crate::devmodel::process_deferred_probes();
                    return Ok(b.len());
                } else if parts.len() == 2 && vfs::vops::str_eq(bus, "pci") && vfs::vops::str_eq(parts[1].as_str(), "rescan") {
                    let ac = crate::acpi::info();
                    let fdt_blob = raw_fdt_bytes();
                    let fdt_opt = match fdt_blob {
                        Some(ref fb) => match dt::Fdt::new(fb.as_slice()) {
                            Ok(f) => Some(f),
                            Err(_) => None,
                        },
                        None => None,
                    };
                    let mcfg = match ac {
                        Some(ref a) => a.mcfg_ecam,
                        None => None,
                    };
                    let _ = crate::pci::probe_host(fdt_opt.as_ref(), mcfg);
                    return Ok(b.len());
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "uevent") {
                    return Ok(b.len());
                } else if parts.len() == 4 && vfs::vops::str_eq(parts[1].as_str(), "drivers") {
                    let drv = parts[2].as_str();
                    let op = parts[3].as_str();
                    if vfs::vops::str_eq(op, "bind") {
                        crate::devmodel::bind_driver(bus, drv, s.as_str())?;
                        return Ok(b.len());
                    } else if vfs::vops::str_eq(op, "unbind") {
                        crate::devmodel::unbind_driver(bus, drv, s.as_str())?;
                        return Ok(b.len());
                    } else if vfs::vops::str_eq(op, "new_id") {
                        crate::devmodel::sysfs_ctl(2, bus, drv, s.as_str())?;
                        return Ok(b.len());
                    } else if vfs::vops::str_eq(op, "remove_id") {
                        crate::devmodel::sysfs_ctl(3, bus, drv, s.as_str())?;
                        return Ok(b.len());
                    } else if vfs::vops::str_eq(op, "uevent") {
                        return Ok(b.len());
                    } else {
                        return Err(EACCES);
                    }
                }
                return Err(EACCES);
            }
            if let Some(rest) = str_strip_prefix(ks, "v:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                let (kind, d_id) = match_virt_disk_name(parts[0].as_str());
                if kind == 1 {
                    if parts.len() != 2 {
                        return Err(EACCES);
                    }
                    let a1 = parts[1].as_str();
                    if vfs::vops::str_eq(a1, "disksize") {
                        return crate::zram::sysfs_attr_write(d_id, 4, b);
                    } else if vfs::vops::str_eq(a1, "reset") {
                        return crate::zram::sysfs_attr_write(d_id, 5, b);
                    } else if vfs::vops::str_eq(a1, "comp_algorithm") {
                        return crate::zram::sysfs_attr_write(d_id, 0, b);
                    } else if vfs::vops::str_eq(a1, "mem_limit") {
                        return crate::zram::sysfs_attr_write(d_id, 1, b);
                    } else if vfs::vops::str_eq(a1, "mem_used_max") {
                        return crate::zram::sysfs_attr_write(d_id, 2, b);
                    } else if vfs::vops::str_eq(a1, "compact") {
                        return crate::zram::sysfs_attr_write(d_id, 3, b);
                    } else if vfs::vops::str_eq(a1, "idle") {
                        return Ok(b.len());
                    } else if vfs::vops::str_eq(a1, "uevent") {
                        let act = parse_uevent_action(b);
                        let dn = fmt_prefix_u64("zram", d_id as u64);
                        let dp = fmt_concat2("devices/virtual/block/", dn.as_str());
                        crate::devmodel::emit_uevent_event(act.as_str(), dp.as_str(), "block", Some(dn.as_str()), Some((252, d_id)), &[]);
                        return Ok(b.len());
                    } else {
                        return Err(EACCES);
                    }
                }
                if kind == 2 || kind == 3 {
                    let maj = if kind == 2 { 7u32 } else { 253u32 };
                    let pfx = if kind == 2 { "loop" } else { "dm-" };
                    if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "uevent") {
                        let act = parse_uevent_action(b);
                        let dn = fmt_prefix_u64(pfx, d_id as u64);
                        let dp = fmt_concat2("devices/virtual/block/", dn.as_str());
                        crate::devmodel::emit_uevent_event(act.as_str(), dp.as_str(), "block", Some(dn.as_str()), Some((maj, d_id)), &[]);
                        return Ok(b.len());
                    }
                    if parts.len() == 3
                        && vfs::vops::str_eq(parts[1].as_str(), "queue")
                        && (vfs::vops::str_eq(parts[2].as_str(), "scheduler")
                            || vfs::vops::str_eq(parts[2].as_str(), "nr_requests")
                            || vfs::vops::str_eq(parts[2].as_str(), "read_ahead_kb"))
                    {
                        return Ok(b.len());
                    }
                }
                return Err(EACCES);
            }
            if let Some(rest) = str_strip_prefix(ks, "x:") {
                let (dp, attr) = match str_split_once_byte(rest.as_str(), b'|') {
                    Some(p) => p,
                    None => return Err(ENOENT),
                };
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                let di = match devmodel_find_by_path(devs.as_slice(), dp.as_str()) {
                    Some(idx) => idx,
                    None => return Err(ENOENT),
                };
                let d = &devs[di];
                let xattr = attr.as_str();
                if vfs::vops::str_eq(xattr, "driver_override") {
                    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                    let s = match vfs::vops::bytes_slice_to_utf8_string(b) {
                        Ok(s) => s,
                        Err(_) => return Err(EINVAL),
                    };
                    crate::devmodel::sysfs_ctl(1, d.subsystem, dp.as_str(), s.as_str())?;
                    return Ok(b.len());
                } else if vfs::vops::str_eq(xattr, "uevent") {
                    return crate::devmodel::trigger_uevent_write(d, b);
                } else {
                    return Err(EACCES);
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "m:") {
                let rs = rest.as_str();
                if !str_contains(rs, "/") || vfs::vops::str_ends_with(rs, "/parameters") { return Err(EISDIR); }
                return crate::module::sysfs_module_write(fmt_concat2("module/", rs).as_str(), b);
            }
            return Err(EACCES);
        }
        self.base.write(ino, off, b)
    }

    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        use vfs::errno::*;
        if dir == self.class_net_ino {
            let mut v = sysfs_dir_dots(dir, self.class_ino);
            let ifaces = self.net.all();
            let mut i: usize = 0;
            while i < ifaces.len()
                invariant 0 <= i <= ifaces@.len(),
                decreases ifaces@.len() - i,
            {
                let name = ifaces[i].name();
                let ino = match self.base_hw_class_ino(name.as_str()) {
                    Some(x) => x,
                    None => self.intern(fmt_concat2("c:", name.as_str()).as_str()),
                };
                v.push(sysfs_ent(ino, name, 10));
                i += 1;
            }
            return Ok(v);
        }
        if dir == self.dev_virt_net_ino {
            let parent = match self.base.lookup(dir, "..") {
                Ok(p) => p,
                Err(_) => self.base.root(),
            };
            let mut v = sysfs_dir_dots(dir, parent);
            let ifaces = self.net.all();
            let mut i: usize = 0;
            while i < ifaces.len()
                invariant 0 <= i <= ifaces@.len(),
                decreases ifaces@.len() - i,
            {
                let name = ifaces[i].name();
                let ino = self.intern(fmt_concat2("d:", name.as_str()).as_str());
                v.push(sysfs_ent(ino, name, 4));
                i += 1;
            }
            return Ok(v);
        }
        if dir == self.bus_ino {
            let mut v = sysfs_dir_dots(dir, self.base.root());
            let (_, buses, _, _) = crate::devmodel::snapshot_state();
            let mut seen: Vec<String> = Vec::new();
            let mut bi: usize = 0;
            while bi < buses.len()
                invariant 0 <= bi <= buses@.len(),
                decreases buses@.len() - bi,
            {
                let bn = buses[bi].name;
                if !vec_contains_str(seen.as_slice(), bn) {
                    seen.push(String::from(bn));
                    v.push(sysfs_ent(self.intern(fmt_concat2("b:", bn).as_str()), String::from(bn), 4));
                }
                bi += 1;
            }
            let mut si: usize = 0;
            while si < SYS_STATIC_BUSES.len()
                invariant 0 <= si <= SYS_STATIC_BUSES@.len(),
                decreases SYS_STATIC_BUSES@.len() - si,
            {
                let bn = SYS_STATIC_BUSES[si];
                if !vec_contains_str(seen.as_slice(), bn) {
                    seen.push(String::from(bn));
                    v.push(sysfs_ent(self.intern(fmt_concat2("b:", bn).as_str()), String::from(bn), 4));
                }
                si += 1;
            }
            if let Ok(base_ents) = self.base.readdir(dir) {
                let mut bei: usize = 0;
                while bei < base_ents.len()
                    invariant 0 <= bei <= base_ents@.len(),
                    decreases base_ents@.len() - bei,
                {
                    let bn = base_ents[bei].name.as_str();
                    if !vfs::vops::str_eq(bn, ".") && !vfs::vops::str_eq(bn, "..") && !vec_contains_str(seen.as_slice(), bn) {
                        seen.push(String::from(bn));
                        v.push(base_ents[bei].clone());
                    }
                    bei += 1;
                }
            }
            return Ok(v);
        }
        if dir == self.class_ino {
            let mut v = sysfs_dir_dots(dir, self.base.root());
            v.push(sysfs_ent(self.class_net_ino, String::from("net"), 4));
            v.push(sysfs_ent(self.intern("k:zram-control"), String::from("zram-control"), 4));
            let mut seen: Vec<String> = Vec::new();
            seen.push(String::from("net"));
            seen.push(String::from("zram-control"));
            let (devs, _, _, _) = crate::devmodel::snapshot_state();
            let mut ci: usize = 0;
            while ci < SYS_STATIC_CLASSES.len()
                invariant 0 <= ci <= SYS_STATIC_CLASSES@.len(),
                decreases SYS_STATIC_CLASSES@.len() - ci,
            {
                let c = SYS_STATIC_CLASSES[ci];
                if !vec_contains_str(seen.as_slice(), c) {
                    seen.push(String::from(c));
                    v.push(sysfs_ent(self.intern(fmt_concat2("k:", c).as_str()), String::from(c), 4));
                }
                ci += 1;
            }
            let mut di: usize = 0;
            while di < devs.len()
                invariant 0 <= di <= devs@.len(),
                decreases devs@.len() - di,
            {
                let sub = devs[di].subsystem;
                if !vec_contains_str(seen.as_slice(), sub) {
                    seen.push(String::from(sub));
                    v.push(sysfs_ent(self.intern(fmt_concat2("k:", sub).as_str()), String::from(sub), 4));
                }
                di += 1;
            }
            return Ok(v);
        }
        if dir == self.module_ino {
            let mut v = self.base.readdir(dir)?;
            let mut seen: Vec<String> = Vec::new();
            let mut vi: usize = 0;
            while vi < v.len()
                invariant 0 <= vi <= v@.len(),
                decreases v@.len() - vi,
            {
                seen.push(v[vi].name.clone());
                vi += 1;
            }
            let entries = crate::module::sysfs_module_entries();
            let mut ei: usize = 0;
            while ei < entries.len()
                invariant 0 <= ei <= entries@.len(),
                decreases entries@.len() - ei,
            {
                if let Some(rest) = str_strip_prefix(entries[ei].0.as_str(), "module/") {
                    let mname = match str_split_once_byte(rest.as_str(), b'/') {
                        Some((m, _)) => m,
                        None => rest,
                    };
                    let mn = mname.as_str();
                    if !vec_contains_str(seen.as_slice(), mn) {
                        seen.push(mname.clone());
                        v.push(sysfs_ent(self.intern(fmt_concat2("m:", mn).as_str()), mname, 4));
                    }
                }
                ei += 1;
            }
            return Ok(v);
        }
        if dir == self.block_ino {
            let mut v = sysfs_dir_dots(dir, self.base.root());
            let (devs, _, _, _) = crate::devmodel::snapshot_state();
            let mut di: usize = 0;
            while di < devs.len()
                invariant 0 <= di <= devs@.len(),
                decreases devs@.len() - di,
            {
                if devs[di].is_block {
                    let nm = devmodel_dev_name(&devs[di]);
                    if !nm.is_empty() {
                        let ino = self.intern(fmt_concat2("w:", nm.as_str()).as_str());
                        v.push(sysfs_ent(ino, nm, 10));
                    }
                }
                di += 1;
            }
            let dms = crate::dm::minors();
            let mut dmi: usize = 0;
            while dmi < dms.len()
                invariant 0 <= dmi <= dms@.len(),
                decreases dms@.len() - dmi,
            {
                let nm = fmt_prefix_u64("dm-", dms[dmi] as u64);
                let ino = self.intern(fmt_concat2("w:", nm.as_str()).as_str());
                v.push(sysfs_ent(ino, nm, 10));
                dmi += 1;
            }
            return Ok(v);
        }
        if dir == self.dev_block_ino || dir == self.dev_char_ino {
            let parent = match self.base.lookup(dir, "..") {
                Ok(p) => p,
                Err(_) => self.base.root(),
            };
            let mut v = sysfs_dir_dots(dir, parent);
            let want_blk = dir == self.dev_block_ino;
            let (devs, _, _, _) = crate::devmodel::snapshot_state();
            let mut di: usize = 0;
            while di < devs.len()
                invariant 0 <= di <= devs@.len(),
                decreases devs@.len() - di,
            {
                if devs[di].is_block == want_blk {
                    if let Some((maj, min)) = devs[di].devnum {
                        let mm = fmt_dev_colon(maj, min);
                        let pfx = if want_blk { "y:b/" } else { "y:c/" };
                        let ino = self.intern(fmt_concat2(pfx, mm.as_str()).as_str());
                        v.push(sysfs_ent(ino, mm, 10));
                    }
                }
                di += 1;
            }
            if want_blk {
                let dms = crate::dm::minors();
                let mut dmi: usize = 0;
                while dmi < dms.len()
                    invariant 0 <= dmi <= dms@.len(),
                    decreases dms@.len() - dmi,
                {
                    let mm = fmt_dev_colon(253, dms[dmi]);
                    let ino = self.intern(fmt_concat2("y:b/", mm.as_str()).as_str());
                    v.push(sysfs_ent(ino, mm, 10));
                    dmi += 1;
                }
            }
            return Ok(v);
        }
        if dir == self.dev_virt_blk_ino {
            let parent = match self.base.lookup(dir, "..") {
                Ok(p) => p,
                Err(_) => self.base.root(),
            };
            let mut v = sysfs_dir_dots(dir, parent);
            let zids = crate::zram::ids();
            let mut zi: usize = 0;
            while zi < zids.len()
                invariant 0 <= zi <= zids@.len(),
                decreases zids@.len() - zi,
            {
                let nm = fmt_prefix_u64("zram", zids[zi] as u64);
                let ino = self.intern(fmt_concat2("v:", nm.as_str()).as_str());
                v.push(sysfs_ent(ino, nm, 4));
                zi += 1;
            }
            let lidxs = crate::loopdev::indices();
            let mut li: usize = 0;
            while li < lidxs.len()
                invariant 0 <= li <= lidxs@.len(),
                decreases lidxs@.len() - li,
            {
                let nm = fmt_prefix_u64("loop", lidxs[li] as u64);
                let ino = self.intern(fmt_concat2("v:", nm.as_str()).as_str());
                v.push(sysfs_ent(ino, nm, 4));
                li += 1;
            }
            let dms = crate::dm::minors();
            let mut dmi: usize = 0;
            while dmi < dms.len()
                invariant 0 <= dmi <= dms@.len(),
                decreases dms@.len() - dmi,
            {
                let nm = fmt_prefix_u64("dm-", dms[dmi] as u64);
                let ino = self.intern(fmt_concat2("v:", nm.as_str()).as_str());
                v.push(sysfs_ent(ino, nm, 4));
                dmi += 1;
            }
            if let Ok(base_e) = self.base.readdir(dir) {
                let mut bi: usize = 0;
                while bi < base_e.len()
                    invariant 0 <= bi <= base_e@.len(),
                    decreases base_e@.len() - bi,
                {
                    let e = &base_e[bi];
                    let es = e.name.as_str();
                    if !vfs::vops::str_eq(es, ".")
                        && !vfs::vops::str_eq(es, "..")
                        && !vfs::vops::str_starts_with(es, "zram")
                        && !vfs::vops::str_starts_with(es, "loop")
                        && !vfs::vops::str_starts_with(es, "dm-")
                    {
                        v.push(e.clone());
                    }
                    bi += 1;
                }
            }
            return Ok(v);
        }
        if dir == self.fs_ext4_ino {
            let mut v = self.base.readdir(dir)?;
            let dnames = mounted_ext4_devnames();
            let mut di: usize = 0;
            while di < dnames.len()
                invariant 0 <= di <= dnames@.len(),
                decreases dnames@.len() - di,
            {
                let dn = dnames[di].as_str();
                let mut exists = false;
                let mut vi: usize = 0;
                while vi < v.len()
                    invariant 0 <= vi <= v@.len(),
                    decreases v@.len() - vi,
                {
                    if vfs::vops::str_eq(v[vi].name.as_str(), dn) {
                        exists = true;
                        break;
                    }
                    vi += 1;
                }
                if !exists {
                    v.push(sysfs_ent(self.intern(fmt_concat2("g:", dn).as_str()), String::from(dn), 4));
                }
                di += 1;
            }
            return Ok(v);
        }
        if let Some(dp) = self.dev_dirs.get(&dir) {
            let base_raw = self.base.readdir(dir)?;
            let (devs, _, _, _) = crate::devmodel::snapshot_state();
            let d_idx = devmodel_find_by_path(devs.as_slice(), dp.as_str());
            let mut base_e: Vec<DirEntry> = Vec::new();
            let mut bi: usize = 0;
            while bi < base_raw.len()
                invariant 0 <= bi <= base_raw@.len(),
                decreases base_raw@.len() - bi,
            {
                let en = base_raw[bi].name.as_str();
                if !vfs::vops::str_eq(en, "driver")
                    && !vfs::vops::str_eq(en, "uevent")
                    && !vfs::vops::str_eq(en, "driver_override")
                    && !vfs::vops::str_eq(en, "subsystem")
                    && !vfs::vops::str_eq(en, "modalias")
                {
                    base_e.push(base_raw[bi].clone());
                }
                bi += 1;
            }
            if let Some(idx) = d_idx {
                let d = &devs[idx];
                if d.driver.is_some() {
                    base_e.push(sysfs_ent(self.intern(fmt_concat3("x:", dp.as_str(), "|driver").as_str()), String::from("driver"), 10));
                }
                if d.is_bus {
                    base_e.push(sysfs_ent(self.intern(fmt_concat3("x:", dp.as_str(), "|driver_override").as_str()), String::from("driver_override"), 8));
                }
                if d.modalias.is_some() {
                    base_e.push(sysfs_ent(self.intern(fmt_concat3("x:", dp.as_str(), "|modalias").as_str()), String::from("modalias"), 8));
                }
                base_e.push(sysfs_ent(self.intern(fmt_concat3("x:", dp.as_str(), "|subsystem").as_str()), String::from("subsystem"), 10));
                base_e.push(sysfs_ent(self.intern(fmt_concat3("x:", dp.as_str(), "|uevent").as_str()), String::from("uevent"), 8));
            }
            return Ok(base_e);
        }
        if let Some(key) = self.decode(dir) {
            let ks = key.as_str();
            if vfs::vops::str_starts_with(ks, "c:")
                || vfs::vops::str_starts_with(ks, "w:")
                || vfs::vops::str_starts_with(ks, "y:")
                || vfs::vops::str_starts_with(ks, "x:")
            {
                return Err(ENOTDIR);
            }
            if let Some(rest) = str_strip_prefix(ks, "d:") {
                if let Some((dev, sub)) = str_split_once_byte(rest.as_str(), b'/') {
                    let dev_s = dev.as_str();
                    let sub_s = sub.as_str();
                    if self.iface_of(dev_s).is_none() { return Err(ENOENT); }
                    if vfs::vops::str_eq(sub_s, "statistics") {
                        let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("d:", dev_s).as_str()));
                        let mut si: usize = 0;
                        while si < SYS_NET_STATS.len()
                            invariant 0 <= si <= SYS_NET_STATS@.len(),
                            decreases SYS_NET_STATS@.len() - si,
                        {
                            let s = SYS_NET_STATS[si];
                            v.push(sysfs_ent(self.intern(fmt_concat4("d:", dev_s, "/statistics/", s).as_str()), String::from(s), 8));
                            si += 1;
                        }
                        return Ok(v);
                    }
                    if vfs::vops::str_eq(sub_s, "queues") {
                        let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("d:", dev_s).as_str()));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/rx-0").as_str()), String::from("rx-0"), 4));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0").as_str()), String::from("tx-0"), 4));
                        return Ok(v);
                    }
                    if vfs::vops::str_eq(sub_s, "queues/rx-0") {
                        let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat3("d:", dev_s, "/queues").as_str()));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/rx-0/rps_cpus").as_str()), String::from("rps_cpus"), 8));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/rx-0/rps_flow_cnt").as_str()), String::from("rps_flow_cnt"), 8));
                        return Ok(v);
                    }
                    if vfs::vops::str_eq(sub_s, "queues/tx-0") {
                        let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat3("d:", dev_s, "/queues").as_str()));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0/byte_queue_limits").as_str()), String::from("byte_queue_limits"), 4));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0/tx_maxrate").as_str()), String::from("tx_maxrate"), 8));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0/tx_timeout").as_str()), String::from("tx_timeout"), 8));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0/xps_cpus").as_str()), String::from("xps_cpus"), 8));
                        v.push(sysfs_ent(self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0/xps_rxqs").as_str()), String::from("xps_rxqs"), 8));
                        return Ok(v);
                    }
                    if vfs::vops::str_eq(sub_s, "queues/tx-0/byte_queue_limits") {
                        let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat3("d:", dev_s, "/queues/tx-0").as_str()));
                        let mut bi: usize = 0;
                        while bi < SYS_BQL_ATTRS.len()
                            invariant 0 <= bi <= SYS_BQL_ATTRS@.len(),
                            decreases SYS_BQL_ATTRS@.len() - bi,
                        {
                            let b = SYS_BQL_ATTRS[bi];
                            v.push(sysfs_ent(self.intern(fmt_concat4("d:", dev_s, "/queues/tx-0/byte_queue_limits/", b).as_str()), String::from(b), 8));
                            bi += 1;
                        }
                        return Ok(v);
                    }
                    return Err(ENOTDIR);
                }
                let rest_s = rest.as_str();
                let iface = match self.iface_of(rest_s) {
                    Some(i) => i,
                    None => return Err(ENOENT),
                };
                let mut v = sysfs_dir_dots(dir, self.dev_virt_net_ino);
                let mut ai: usize = 0;
                while ai < SYS_NET_ATTRS.len()
                    invariant 0 <= ai <= SYS_NET_ATTRS@.len(),
                    decreases SYS_NET_ATTRS@.len() - ai,
                {
                    let a = SYS_NET_ATTRS[ai];
                    let dtype = if vfs::vops::str_eq(a, "statistics") || vfs::vops::str_eq(a, "queues") {
                        4u8
                    } else if vfs::vops::str_eq(a, "subsystem") {
                        10u8
                    } else {
                        8u8
                    };
                    v.push(sysfs_ent(self.intern(fmt_concat4("d:", rest_s, "/", a).as_str()), String::from(a), dtype));
                    ai += 1;
                }
                if crate::net::sysfs_tun_flags(&*iface).is_some() {
                    v.push(sysfs_ent(self.intern(fmt_concat3("d:", rest_s, "/tun_flags").as_str()), String::from("tun_flags"), 8));
                }
                return Ok(v);
            }
            if let Some(rest) = str_strip_prefix(ks, "b:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                let bus = parts[0].as_str();
                let (devs, _, drivers, _) = crate::devmodel::snapshot_state();
                if parts.len() == 1 {
                    let mut v = sysfs_dir_dots(dir, self.bus_ino);
                    v.push(sysfs_ent(self.intern(fmt_concat3("b:", bus, "/devices").as_str()), String::from("devices"), 4));
                    v.push(sysfs_ent(self.intern(fmt_concat3("b:", bus, "/drivers").as_str()), String::from("drivers"), 4));
                    v.push(sysfs_ent(self.intern(fmt_concat3("b:", bus, "/drivers_autoprobe").as_str()), String::from("drivers_autoprobe"), 8));
                    v.push(sysfs_ent(self.intern(fmt_concat3("b:", bus, "/drivers_probe").as_str()), String::from("drivers_probe"), 8));
                    v.push(sysfs_ent(self.intern(fmt_concat3("b:", bus, "/uevent").as_str()), String::from("uevent"), 8));
                    if vfs::vops::str_eq(bus, "pci") {
                        v.push(sysfs_ent(self.intern("b:pci/rescan"), String::from("rescan"), 8));
                    }
                    return Ok(v);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "devices") {
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("b:", bus).as_str()));
                    let mut di: usize = 0;
                    while di < devs.len()
                        invariant 0 <= di <= devs@.len(),
                        decreases devs@.len() - di,
                    {
                        if devs[di].is_bus && vfs::vops::str_eq(devs[di].subsystem, bus) {
                            let leaf = str_last_slash_seg(devs[di].devpath.as_str());
                            if !leaf.is_empty() {
                                let ino = self.intern(fmt_concat4("b:", bus, "/devices/", leaf.as_str()).as_str());
                                v.push(sysfs_ent(ino, leaf, 10));
                            }
                        }
                        di += 1;
                    }
                    return Ok(v);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "drivers") {
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("b:", bus).as_str()));
                    let mut dri: usize = 0;
                    while dri < drivers.len()
                        invariant 0 <= dri <= drivers@.len(),
                        decreases drivers@.len() - dri,
                    {
                        if vfs::vops::str_eq(drivers[dri].bus, bus) {
                            let dn = drivers[dri].name;
                            v.push(sysfs_ent(self.intern(fmt_concat4("b:", bus, "/drivers/", dn).as_str()), String::from(dn), 4));
                        }
                        dri += 1;
                    }
                    return Ok(v);
                } else if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "drivers") {
                    let drv = parts[2].as_str();
                    let pfx = fmt_concat4("b:", bus, "/drivers/", drv);
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat3("b:", bus, "/drivers").as_str()));
                    v.push(sysfs_ent(self.intern(fmt_concat2(pfx.as_str(), "/bind").as_str()), String::from("bind"), 8));
                    v.push(sysfs_ent(self.intern(fmt_concat2(pfx.as_str(), "/unbind").as_str()), String::from("unbind"), 8));
                    v.push(sysfs_ent(self.intern(fmt_concat2(pfx.as_str(), "/new_id").as_str()), String::from("new_id"), 8));
                    v.push(sysfs_ent(self.intern(fmt_concat2(pfx.as_str(), "/remove_id").as_str()), String::from("remove_id"), 8));
                    v.push(sysfs_ent(self.intern(fmt_concat2(pfx.as_str(), "/uevent").as_str()), String::from("uevent"), 8));
                    let mut di: usize = 0;
                    while di < devs.len()
                        invariant 0 <= di <= devs@.len(),
                        decreases devs@.len() - di,
                    {
                        let d = &devs[di];
                        let drv_match = match d.driver {
                            Some(got) => vfs::vops::str_eq(got, drv),
                            None => false,
                        };
                        if d.is_bus && vfs::vops::str_eq(d.subsystem, bus) && drv_match {
                            let leaf = str_last_slash_seg(d.devpath.as_str());
                            if !leaf.is_empty() {
                                let ino = self.intern(fmt_concat3(pfx.as_str(), "/@", leaf.as_str()).as_str());
                                v.push(sysfs_ent(ino, leaf, 10));
                            }
                        }
                        di += 1;
                    }
                    return Ok(v);
                } else {
                    return Err(ENOTDIR);
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "k:") {
                let rs = rest.as_str();
                if vfs::vops::str_eq(rs, "zram-control") {
                    let mut v = sysfs_dir_dots(dir, self.class_ino);
                    v.push(sysfs_ent(self.intern("k:zram-control/hot_add"), String::from("hot_add"), 8));
                    v.push(sysfs_ent(self.intern("k:zram-control/hot_remove"), String::from("hot_remove"), 8));
                    return Ok(v);
                }
                let mut v = sysfs_dir_dots(dir, self.class_ino);
                let mut seen: Vec<String> = Vec::new();
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                let is_blk_cls = vfs::vops::str_eq(rs, "block");
                let mut di: usize = 0;
                while di < devs.len()
                    invariant 0 <= di <= devs@.len(),
                    decreases devs@.len() - di,
                {
                    if vfs::vops::str_eq(devs[di].subsystem, rs) || (is_blk_cls && devs[di].is_block) {
                        let nm = devmodel_dev_name(&devs[di]);
                        if !nm.is_empty() && !vec_contains_str(seen.as_slice(), nm.as_str()) {
                            seen.push(nm.clone());
                            let ino = self.intern(fmt_concat4("k:", rs, "/@", nm.as_str()).as_str());
                            v.push(sysfs_ent(ino, nm, 10));
                        }
                    }
                    di += 1;
                }
                if vfs::vops::str_eq(rs, "drm") {
                    let snap = crate::drm::drm_sysfs_snapshot();
                    let mut ci: usize = 0;
                    while ci < snap.len()
                        invariant 0 <= ci <= snap@.len(),
                        decreases snap@.len() - ci,
                    {
                        let nm = fmt_concat2("card0-", snap[ci].name.as_str());
                        if !vec_contains_str(seen.as_slice(), nm.as_str()) {
                            seen.push(nm.clone());
                            let ino = self.intern(fmt_concat2("r:", snap[ci].name.as_str()).as_str());
                            v.push(sysfs_ent(ino, nm, 4));
                        }
                        ci += 1;
                    }
                }
                if let Ok(base_cls) = self.base.lookup(self.class_ino, rs) {
                    if let Ok(be) = self.base.readdir(base_cls) {
                        let mut bi: usize = 0;
                        while bi < be.len()
                            invariant 0 <= bi <= be@.len(),
                            decreases be@.len() - bi,
                        {
                            let e = &be[bi];
                            if !vfs::vops::str_eq(e.name.as_str(), ".")
                                && !vfs::vops::str_eq(e.name.as_str(), "..")
                                && e.dtype != 10
                                && !vec_contains_str(seen.as_slice(), e.name.as_str())
                            {
                                v.push(e.clone());
                            }
                            bi += 1;
                        }
                    }
                }
                return Ok(v);
            }
            if let Some(rest) = str_strip_prefix(ks, "m:") {
                let rs = rest.as_str();
                if let Some(mname) = str_strip_suffix(rs, "/parameters") {
                    let mn = mname.as_str();
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("m:", mn).as_str()));
                    let pfx = fmt_concat3("module/", mn, "/parameters/");
                    let entries = crate::module::sysfs_module_entries();
                    let mut ei: usize = 0;
                    while ei < entries.len()
                        invariant 0 <= ei <= entries@.len(),
                        decreases entries@.len() - ei,
                    {
                        if let Some(pn) = str_strip_prefix(entries[ei].0.as_str(), pfx.as_str()) {
                            if !str_contains(pn.as_str(), "/") {
                                let ino = self.intern(fmt_concat4("m:", mn, "/parameters/", pn.as_str()).as_str());
                                v.push(sysfs_ent(ino, pn, 8));
                            }
                        }
                        ei += 1;
                    }
                    return Ok(v);
                }
                if !str_contains(rs, "/") {
                    let mut v = sysfs_dir_dots(dir, self.module_ino);
                    let pfx = fmt_concat3("module/", rs, "/");
                    let mut has_params = false;
                    let entries = crate::module::sysfs_module_entries();
                    let mut ei: usize = 0;
                    while ei < entries.len()
                        invariant 0 <= ei <= entries@.len(),
                        decreases entries@.len() - ei,
                    {
                        if let Some(sub) = str_strip_prefix(entries[ei].0.as_str(), pfx.as_str()) {
                            if vfs::vops::str_starts_with(sub.as_str(), "parameters/") {
                                if !has_params {
                                    has_params = true;
                                    v.push(sysfs_ent(self.intern(fmt_concat3("m:", rs, "/parameters").as_str()), String::from("parameters"), 4));
                                }
                            } else if !str_contains(sub.as_str(), "/") {
                                let ino = self.intern(fmt_concat4("m:", rs, "/", sub.as_str()).as_str());
                                v.push(sysfs_ent(ino, sub, 8));
                            }
                        }
                        ei += 1;
                    }
                    return Ok(v);
                }
                return Err(ENOTDIR);
            }
            if let Some(rest) = str_strip_prefix(ks, "r:") {
                let rs = rest.as_str();
                if str_contains(rs, "/") { return Err(ENOTDIR); }
                let mut v = sysfs_dir_dots(dir, self.intern("k:drm"));
                let r_attrs: [&str; 5] = ["status", "enabled", "dpms", "modes", "edid"];
                let mut ri: usize = 0;
                while ri < 5
                    invariant 0 <= ri <= 5usize,
                    decreases 5usize - ri,
                {
                    let a = r_attrs[ri];
                    v.push(sysfs_ent(self.intern(fmt_concat4("r:", rs, "/", a).as_str()), String::from(a), 8));
                    ri += 1;
                }
                return Ok(v);
            }
            if let Some(rest) = str_strip_prefix(ks, "g:") {
                let rs = rest.as_str();
                if str_contains(rs, "/") { return Err(ENOTDIR); }
                let mut v = sysfs_dir_dots(dir, self.fs_ext4_ino);
                let mut ai: usize = 0;
                while ai < SYS_EXT4_ATTRS.len()
                    invariant 0 <= ai <= SYS_EXT4_ATTRS@.len(),
                    decreases SYS_EXT4_ATTRS@.len() - ai,
                {
                    let a = SYS_EXT4_ATTRS[ai];
                    v.push(sysfs_ent(self.intern(fmt_concat4("g:", rs, "/", a).as_str()), String::from(a), 8));
                    ai += 1;
                }
                return Ok(v);
            }
            if let Some(rest) = str_strip_prefix(ks, "v:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                let disk = parts[0].as_str();
                let (kind, d_id) = match_virt_disk_name(disk);
                if kind == 0 { return Err(ENOENT); }
                if parts.len() == 1 {
                    let mut v = sysfs_dir_dots(dir, self.dev_virt_blk_ino);
                    let lid = if kind == 1 {
                        SYS_LIST_ZRAM_ATTRS
                    } else if kind == 2 {
                        SYS_LIST_LOOP_ATTRS
                    } else {
                        SYS_LIST_DM_ATTRS
                    };
                    let n_attrs = sys_list_len(lid);
                    let mut ai: usize = 0;
                    while ai < n_attrs
                        invariant 0 <= ai <= n_attrs,
                        decreases n_attrs - ai,
                    {
                        if let Some(a) = sys_list_get(lid, ai) {
                            let dtype = if vfs::vops::str_eq(a, "queue")
                                || vfs::vops::str_eq(a, "loop")
                                || vfs::vops::str_eq(a, "dm")
                                || vfs::vops::str_eq(a, "slaves")
                            {
                                4u8
                            } else if vfs::vops::str_eq(a, "subsystem") {
                                10u8
                            } else {
                                8u8
                            };
                            v.push(sysfs_ent(self.intern(fmt_concat4("v:", disk, "/", a).as_str()), String::from(a), dtype));
                        }
                        ai += 1;
                    }
                    return Ok(v);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "queue") {
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("v:", disk).as_str()));
                    let mut qi: usize = 0;
                    while qi < SYS_BLK_QUEUE_ATTRS.len()
                        invariant 0 <= qi <= SYS_BLK_QUEUE_ATTRS@.len(),
                        decreases SYS_BLK_QUEUE_ATTRS@.len() - qi,
                    {
                        let q = SYS_BLK_QUEUE_ATTRS[qi];
                        v.push(sysfs_ent(self.intern(fmt_concat4("v:", disk, "/queue/", q).as_str()), String::from(q), 8));
                        qi += 1;
                    }
                    return Ok(v);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "loop") && kind == 2 {
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("v:", disk).as_str()));
                    let mut li: usize = 0;
                    while li < SYS_LOOP_SUB_ATTRS.len()
                        invariant 0 <= li <= SYS_LOOP_SUB_ATTRS@.len(),
                        decreases SYS_LOOP_SUB_ATTRS@.len() - li,
                    {
                        let l = SYS_LOOP_SUB_ATTRS[li];
                        v.push(sysfs_ent(self.intern(fmt_concat4("v:", disk, "/loop/", l).as_str()), String::from(l), 8));
                        li += 1;
                    }
                    return Ok(v);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "dm") && kind == 3 {
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("v:", disk).as_str()));
                    let mut di: usize = 0;
                    while di < SYS_DM_SUB_ATTRS.len()
                        invariant 0 <= di <= SYS_DM_SUB_ATTRS@.len(),
                        decreases SYS_DM_SUB_ATTRS@.len() - di,
                    {
                        let a = SYS_DM_SUB_ATTRS[di];
                        v.push(sysfs_ent(self.intern(fmt_concat4("v:", disk, "/dm/", a).as_str()), String::from(a), 8));
                        di += 1;
                    }
                    return Ok(v);
                } else if parts.len() == 2 && vfs::vops::str_eq(parts[1].as_str(), "slaves") && kind == 3 {
                    let mut v = sysfs_dir_dots(dir, self.intern(fmt_concat2("v:", disk).as_str()));
                    if let Some((_, _, _, slaves)) = crate::dm::sysfs_info(d_id) {
                        let mut si: usize = 0;
                        while si < slaves.len()
                            invariant 0 <= si <= slaves@.len(),
                            decreases slaves@.len() - si,
                        {
                            let s = slaves[si].as_str();
                            v.push(sysfs_ent(self.intern(fmt_concat4("v:", disk, "/slaves/", s).as_str()), String::from(s), 10));
                            si += 1;
                        }
                    }
                    return Ok(v);
                } else {
                    return Err(ENOTDIR);
                }
            }
        }
        self.base.readdir(dir)
    }

    fn readlink(&self, ino: Ino) -> vfs::Result<String> {
        use vfs::errno::*;
        if let Some(key) = self.decode(ino) {
            let ks = key.as_str();
            if let Some(dev) = str_strip_prefix(ks, "c:") {
                if self.iface_of(dev.as_str()).is_none() { return Err(ENOENT); }
                return Ok(fmt_concat2("../../devices/virtual/net/", dev.as_str()));
            }
            if let Some(after_d) = str_strip_prefix(ks, "d:") {
                if let Some(dev) = str_strip_suffix(after_d.as_str(), "/subsystem") {
                    if self.iface_of(dev.as_str()).is_none() { return Err(ENOENT); }
                    return Ok(String::from("../../../../class/net"));
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "b:") {
                let parts = str_split_byte(rest.as_str(), b'/');
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "devices") {
                    let idx = match devmodel_find_bus_dev(devs.as_slice(), parts[0].as_str(), None, parts[2].as_str()) {
                        Some(i) => i,
                        None => return Err(ENOENT),
                    };
                    return Ok(fmt_concat2("../../../", devs[idx].devpath.as_str()));
                }
                if parts.len() == 4 && vfs::vops::str_eq(parts[1].as_str(), "drivers") {
                    if let Some(leaf) = str_strip_prefix(parts[3].as_str(), "@") {
                        let idx = match devmodel_find_bus_dev(devs.as_slice(), parts[0].as_str(), Some(parts[2].as_str()), leaf.as_str()) {
                            Some(i) => i,
                            None => return Err(ENOENT),
                        };
                        return Ok(fmt_concat2("../../../../", devs[idx].devpath.as_str()));
                    }
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "k:") {
                if let Some((cls, leaf)) = str_split_once_byte(rest.as_str(), b'/') {
                    if let Some(leaf_clean) = str_strip_prefix(leaf.as_str(), "@") {
                        let (devs, _, _, _) = crate::devmodel::snapshot_state();
                        let idx = match devmodel_find_class_leaf(devs.as_slice(), cls.as_str(), leaf_clean.as_str()) {
                            Some(i) => i,
                            None => return Err(ENOENT),
                        };
                        return Ok(fmt_concat2("../../", devs[idx].devpath.as_str()));
                    }
                }
            }
            if let Some(disk) = str_strip_prefix(ks, "w:") {
                if match_virt_disk_name(disk.as_str()).0 == 3 {
                    return Ok(fmt_concat2("../devices/virtual/block/", disk.as_str()));
                }
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                let idx = match devmodel_find_block_named(devs.as_slice(), disk.as_str()) {
                    Some(i) => i,
                    None => return Err(ENOENT),
                };
                return Ok(fmt_concat2("../", devs[idx].devpath.as_str()));
            }
            if let Some(rest) = str_strip_prefix(ks, "y:") {
                if let Some((kind, mm)) = str_split_once_byte(rest.as_str(), b'/') {
                    let want_blk = vfs::vops::str_eq(kind.as_str(), "b");
                    if let Some((maj, min)) = parse_colon_u32_pair(mm.as_str()) {
                        if want_blk && maj == 253 && crate::dm::sysfs_info(min).is_some() {
                            return Ok(fmt_prefix_u64("../../devices/virtual/block/dm-", min as u64));
                        }
                        let (devs, _, _, _) = crate::devmodel::snapshot_state();
                        let idx = match devmodel_find_devnum(devs.as_slice(), want_blk, maj, min) {
                            Some(i) => i,
                            None => return Err(ENOENT),
                        };
                        return Ok(fmt_concat2("../../", devs[idx].devpath.as_str()));
                    }
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "v:") {
                if vfs::vops::str_ends_with(rest.as_str(), "/subsystem") {
                    return Ok(String::from("../../../../class/block"));
                }
                let parts = str_split_byte(rest.as_str(), b'/');
                if parts.len() == 3 && vfs::vops::str_eq(parts[1].as_str(), "slaves") {
                    let slave = parts[2].as_str();
                    let (devs, _, _, _) = crate::devmodel::snapshot_state();
                    if let Some(idx) = devmodel_find_block_named(devs.as_slice(), slave) {
                        return Ok(fmt_concat2("../../../../../", devs[idx].devpath.as_str()));
                    }
                    return Ok(fmt_concat2("../../", slave));
                }
            }
            if let Some(rest) = str_strip_prefix(ks, "x:") {
                let (dp, attr) = match str_split_once_byte(rest.as_str(), b'|') {
                    Some(p) => p,
                    None => return Err(ENOENT),
                };
                let (devs, _, _, _) = crate::devmodel::snapshot_state();
                let idx = match devmodel_find_by_path(devs.as_slice(), dp.as_str()) {
                    Some(i) => i,
                    None => return Err(ENOENT),
                };
                let d = &devs[idx];
                if vfs::vops::str_eq(attr.as_str(), "driver") {
                    let drv = match d.driver {
                        Some(dr) => dr,
                        None => return Err(ENOENT),
                    };
                    let tgt = fmt_concat4("bus/", d.subsystem, "/drivers/", drv);
                    let rel = crate::devmodel::rel_path_bytes(dp.as_str().as_bytes(), tgt.as_str().as_bytes());
                    return Ok(bytes_slice_to_string_lossy(rel.as_slice()));
                }
                if vfs::vops::str_eq(attr.as_str(), "subsystem") {
                    let tgt = fmt_concat2(if d.is_bus { "bus/" } else { "class/" }, d.subsystem);
                    let rel = crate::devmodel::rel_path_bytes(dp.as_str().as_bytes(), tgt.as_str().as_bytes());
                    return Ok(bytes_slice_to_string_lossy(rel.as_slice()));
                }
            }
            return Err(EINVAL);
        }
        self.base.readlink(ino)
    }

    fn create(&self, d: Ino, n: &str, m: u32, r: u32) -> vfs::Result<Ino> {
        if d & SYS_NET_BIT != 0 { return Err(vfs::errno::EACCES); }
        self.base.create(d, n, m, r)
    }
    fn mkdir(&self, d: Ino, n: &str, m: u32) -> vfs::Result<Ino> {
        if d & SYS_NET_BIT != 0 { return Err(vfs::errno::EACCES); }
        self.base.mkdir(d, n, m)
    }
    fn unlink(&self, d: Ino, n: &str) -> vfs::Result<()> {
        if d & SYS_NET_BIT != 0 { return Err(vfs::errno::EACCES); }
        self.base.unlink(d, n)
    }
    fn rmdir(&self, d: Ino, n: &str) -> vfs::Result<()> {
        if d & SYS_NET_BIT != 0 { return Err(vfs::errno::EACCES); }
        self.base.rmdir(d, n)
    }
    fn rename(&self, od: Ino, on: &str, nd: Ino, nn: &str) -> vfs::Result<()> {
        if (od | nd) & SYS_NET_BIT != 0 { return Err(vfs::errno::EACCES); }
        self.base.rename(od, on, nd, nn)
    }
    fn symlink(&self, d: Ino, n: &str, t: &str) -> vfs::Result<Ino> {
        if d & SYS_NET_BIT != 0 { return Err(vfs::errno::EACCES); }
        vfs::FileSystem::symlink(&*self.base, d, n, t)
    }
    fn link(&self, i: Ino, d: Ino, n: &str) -> vfs::Result<()> {
        if (i | d) & SYS_NET_BIT != 0 { return Err(vfs::errno::EACCES); }
        vfs::FileSystem::link(&*self.base, i, d, n)
    }
    fn setattr(&self, ino: Ino, a: &SetAttr) -> vfs::Result<()> {
        use vfs::errno::*;
        if let Some(key) = self.decode(ino) {
            let ks = key.as_str();
            if vfs::vops::str_starts_with(ks, "c:") { return Err(EINVAL); }
            if a.mode.is_none() && a.uid.is_none() && a.gid.is_none() {
                if vfs::vops::str_eq(ks, "k:zram-control/hot_remove")
                    || vfs::vops::str_starts_with(ks, "b:")
                    || vfs::vops::str_starts_with(ks, "v:")
                    || vfs::vops::str_starts_with(ks, "x:")
                {
                    return Ok(());
                }
                if let Some(rest) = str_strip_prefix(ks, "m:") {
                    let rs = rest.as_str();
                    if str_contains(rs, "/") && !vfs::vops::str_ends_with(rs, "/parameters") { return Ok(()); }
                }
                if ks.len() >= 2 {
                    let tail = str_sub_string(ks.as_bytes(), 2, ks.len());
                    if let Some((_, sub)) = str_split_once_byte(tail.as_str(), b'/') {
                        if is_net_rw_attr(sub.as_str()) { return Ok(()); }
                    }
                }
            }
            return Err(EACCES);
        }
        self.base.setattr(ino, a)
    }
    fn statfs(&self) -> StatFs { self.base.statfs() }
}

fn fmt_cpu_mask_list(m: u64) -> String {
    let mut s = String::new();
    let mut first = true;
    let mut c: u32 = 0;
    while c < 64
        invariant 0 <= c <= 64u32,
        decreases 64u32 - c,
    {
        if (m & (1u64 << c)) != 0 {
            if !first {
                s.push(',');
            }
            vfs::vops::push_dec_u64(&mut s, c as u64);
            first = false;
        }
        c += 1;
    }
    s.push('\n');
    s
}

fn fmt_cpu_range_nl(poss: usize) -> String {
    let mut s = String::from("0-");
    vfs::vops::push_dec_u64(&mut s, poss.saturating_sub(1) as u64);
    s.push('\n');
    s
}

fn fmt_irq_per_cpu(counts: [u64; 8]) -> String {
    let mut s = String::new();
    let mut ci: usize = 0;
    while ci < 8
        invariant 0 <= ci <= 8usize,
        decreases 8usize - ci,
    {
        if ci > 0 {
            s.push(',');
        }
        vfs::vops::push_dec_u64(&mut s, counts[ci]);
        ci += 1;
    }
    s.push('\n');
    s
}

fn fmt_rtc_date_nl() -> String {
    let (y, m, d, _, _, _) = rtc_format_ymdhms(crate::rtc::real_seconds());
    let mut s = String::new();
    vfs::vops::push_dec_u64_padded(&mut s, y, 4, '0');
    s.push('-');
    vfs::vops::push_dec_u64_padded(&mut s, m, 2, '0');
    s.push('-');
    vfs::vops::push_dec_u64_padded(&mut s, d, 2, '0');
    s.push('\n');
    s
}

fn fmt_rtc_time_nl() -> String {
    let (_, _, _, hh, mm, ss) = rtc_format_ymdhms(crate::rtc::real_seconds());
    let mut s = String::new();
    vfs::vops::push_dec_u64_padded(&mut s, hh, 2, '0');
    s.push(':');
    vfs::vops::push_dec_u64_padded(&mut s, mm, 2, '0');
    s.push(':');
    vfs::vops::push_dec_u64_padded(&mut s, ss, 2, '0');
    s.push('\n');
    s
}

fn fmt_virtio_blk_stat(d: &crate::virtio_blk::VirtioBlk) -> String {
    let st = &d.stats;
    let cols: [u64; 17] = [
        st.reads.load(),
        0,
        st.read_bytes.load() / 512,
        0,
        st.writes.load(),
        0,
        st.write_bytes.load() / 512,
        0,
        st.in_flight.load(),
        0,
        0,
        st.discards.load(),
        0,
        st.discard_bytes.load() / 512,
        0,
        st.flushes.load(),
        0,
    ];
    let mut s = String::new();
    let mut ci: usize = 0;
    while ci < 17
        invariant 0 <= ci <= 17usize,
        decreases 17usize - ci,
    {
        if ci > 0 {
            s.push(' ');
        }
        push_u64_space(&mut s, cols[ci], 8);
        ci += 1;
    }
    s.push('\n');
    s
}

fn fmt_pci_resource(bars: [u64; 6], bsz: [u64; 6], is_io: [bool; 6]) -> String {
    let mut s = String::new();
    let mut i: usize = 0;
    while i < 6
        invariant 0 <= i <= 6usize,
        decreases 6usize - i,
    {
        if bsz[i] != 0 {
            let flags = if is_io[i] {
                0x0004_0101u64
            } else if bars[i] >= (1u64 << 32) {
                0x0014_0204u64
            } else {
                0x0004_0200u64
            };
            s.push_str("0x");
            vfs::vops::push_hex_u64_padded(&mut s, bars[i], 16, false);
            s.push_str(" 0x");
            vfs::vops::push_hex_u64_padded(&mut s, bars[i].saturating_add(bsz[i]).saturating_sub(1), 16, false);
            s.push_str(" 0x");
            vfs::vops::push_hex_u64_padded(&mut s, flags, 16, false);
            s.push('\n');
        } else {
            s.push_str("0x0000000000000000 0x0000000000000000 0x0000000000000000\n");
        }
        i += 1;
    }
    s
}

fn fmt_drm_virtual1_modes(pw: u32, ph: u32) -> String {
    if let Some(c) = drm_has_connector("Virtual-1", false) {
        if !c.modes.is_empty() {
            let mut s = String::new();
            let mut mi: usize = 0;
            while mi < c.modes.len()
                invariant 0 <= mi <= c.modes@.len(),
                decreases c.modes@.len() - mi,
            {
                let (w, h) = c.modes[mi];
                vfs::vops::push_dec_u64(&mut s, w as u64);
                s.push('x');
                vfs::vops::push_dec_u64(&mut s, h as u64);
                s.push('\n');
                mi += 1;
            }
            return s;
        }
    }
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, pw as u64);
    s.push('x');
    vfs::vops::push_dec_u64(&mut s, ph as u64);
    s.push_str("\n1920x1200\n1920x1080\n1280x800\n1024x768\n800x600\n640x480\n");
    s
}

fn sys_lookup_or0(sys: &SynthFs, parent: Ino, name: &str) -> Ino {
    match sys.lookup(parent, name) {
        Ok(i) => i,
        Err(_) => 0,
    }
}

fn sys_lookup2_or0(sys: &SynthFs, a: &str, b: &str) -> Ino {
    match sys.lookup(sys.root(), a) {
        Ok(d) => sys_lookup_or0(sys, d, b),
        Err(_) => 0,
    }
}

/// A sysfs instance.
pub fn new_sys() -> vfs::FsHandle {
    let sys = Arc::new(SynthFs::new("sysfs", 0x62656572));
    // Register tty0/active first so its inode number is invariant across all
    // sysfs mounts (including PrivateNetwork=yes namespaces with net.id != 0).
    let vt_ino = sys.text("devices/virtual/tty/tty0/active", || fmt_concat2(fmt_prefix_u64("tty", crate::tty::active_vt() as u64).as_str(), "\n"));
    crate::procfs::set_vt_active_ino(vt_ino);
    let net = crate::nsproxy::current().net;
    // Populate unified device/bus/class/dev/uevent hierarchy first so symlinks
    // in bus/, class/, block/, dev/ exist before device-specific attributes.
    crate::devmodel::populate_sysfs(&sys);
    sys.dir("class/net");
    sys.dir("class/zram-control");
    sys.dir("class/devlink");
    sys.dir("bus/soc");
    sys.dir("devices/virtual/net");
    sys.dir("devices/virtual/block");
    sys.dir("devices/pci0000:00");

    sys.text("devices/system/cpu/online", move || fmt_cpu_mask_list(crate::smp::online_mask()));
    sys.text("devices/system/cpu/present", move || fmt_cpu_range_nl(crate::smp::possible()));
    sys.text("devices/system/cpu/possible", move || fmt_cpu_range_nl(crate::smp::possible()));
    sys.text("devices/system/cpu/offline", move || {
        let nc = crate::smp::possible();
        let poss = if nc >= 64 { u64::MAX } else { (1u64 << nc).saturating_sub(1) };
        let off = poss & !crate::smp::online_mask();
        if off == 0 { String::from("\n") } else { fmt_cpu_mask_list(off) }
    });
    sys.text("devices/system/cpu/kernel_max", || String::from("7\n"));
    sys.text("devices/system/cpu/isolated", || String::from("\n"));
    sys.text("devices/system/cpu/housekeeping", move || fmt_cpu_mask_list(crate::smp::online_mask()));
    sys.text("devices/system/cpu/enabled", move || fmt_cpu_mask_list(crate::smp::online_mask()));
    sys.text("devices/system/cpu/smt/active", || String::from("0\n"));
    sys.text("devices/system/cpu/smt/control", || String::from("notsupported\n"));
    let vuln_entries: [(&str, u32); 5] = [
        ("devices/system/cpu/vulnerabilities/meltdown", 0u32),
        ("devices/system/cpu/vulnerabilities/spectre_v1", 1u32),
        ("devices/system/cpu/vulnerabilities/spectre_v2", 2u32),
        ("devices/system/cpu/vulnerabilities/spectre_bhb", 3u32),
        ("devices/system/cpu/vulnerabilities/spec_store_bypass", 4u32),
    ];
    let mut vi: usize = 0;
    while vi < 5
        invariant 0 <= vi <= 5usize,
        decreases 5usize - vi,
    {
        let (name, kind) = vuln_entries[vi];
        sys.text(name, move || {
            let ids = crate::exceptions::arm64_id_regs();
            fmt_str_nl(crate::exceptions::arm64_vuln_status(kind, &ids, false))
        });
        vi += 1;
    }
    let na_vulns: [&str; 13] = [
        "gather_data_sampling", "indirect_target_selection", "itlb_multihit",
        "l1tf", "mds", "mmio_stale_data", "old_microcode", "reg_file_data_sampling",
        "retbleed", "srbds", "tsa", "tsx_async_abort", "vmscape",
    ];
    let mut nvi: usize = 0;
    while nvi < 13
        invariant 0 <= nvi <= 13usize,
        decreases 13usize - nvi,
    {
        let vname = na_vulns[nvi];
        sys.text(fmt_concat2("devices/system/cpu/vulnerabilities/", vname).as_str(), || String::from("Not affected\n"));
        nvi += 1;
    }
    let ac_aml = match crate::acpi::info() {
        Some(a) => Some(a.aml),
        None => None,
    };
    let poss_cpus = crate::smp::possible();
    let mut c: usize = 0;
    while c < poss_cpus
        invariant 0 <= c <= poss_cpus,
        decreases poss_cpus - c,
    {
        let cpu_id = c;
        let cp = fmt_prefix_u64("devices/system/cpu/cpu", cpu_id as u64);
        if cpu_id > 0 {
            sys.rw(
                fmt_concat2(cp.as_str(), "/online").as_str(),
                move || String::from(if crate::smp::is_online(cpu_id) { "1\n" } else { "0\n" }),
                move |b: &[u8]| -> vfs::Result<usize> {
                    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                    let t = bytes_to_trimmed_utf8(b)?;
                    if vfs::vops::str_eq(t.as_str(), "0") {
                        match crate::hotplug::cpu_down(cpu_id) { Ok(()) => {} Err(_) => return Err(vfs::errno::EBUSY) }
                    } else if vfs::vops::str_eq(t.as_str(), "1") {
                        match crate::hotplug::cpu_up(cpu_id) { Ok(()) => {} Err(_) => return Err(vfs::errno::EINVAL) }
                    } else {
                        return Err(vfs::errno::EINVAL);
                    }
                    Ok(b.len())
                },
            );
        } else {
            sys.dir(cp.as_str());
        }
        let mut core_id = cpu_id as u32;
        let mut cluster_id = 0u32;
        let mut pkg_id = 0u32;
        if let Some(ref aml) = ac_aml {
            let n_pptt = aml.pptt_cpu_len as usize;
            let mut idx: usize = 0;
            while idx < n_pptt && idx < aml.pptt_cpus.len()
                invariant 0 <= idx <= aml.pptt_cpus@.len(),
                decreases aml.pptt_cpus@.len() - idx,
            {
                if aml.pptt_cpus[idx].acpi_id == cpu_id as u32 {
                    core_id = aml.pptt_cpus[idx].core_id;
                    cluster_id = aml.pptt_cpus[idx].cluster_id;
                    pkg_id = aml.pptt_cpus[idx].package_id;
                    break;
                }
                idx += 1;
            }
        }
        let cl_id = if ac_aml.is_some() {
            cluster_id
        } else {
            crate::obs::cpu_cluster(cpu_id) as u32
        };
        let c_mask = if cpu_id < 64 { fmt_hex_width_nl(1u64 << cpu_id, 2, false) } else { String::from("00\n") };
        let all_val = if poss_cpus >= 64 { u64::MAX } else { (1u64 << poss_cpus).saturating_sub(1) };
        let all_mask = fmt_hex_width_nl(all_val, 2, false);
        let all_list = fmt_cpu_range_nl(poss_cpus);
        let cl_mask_val = if ac_aml.is_some() {
            all_val
        } else {
            crate::obs::cluster_cpu_mask(crate::obs::cpu_cluster(cpu_id)) & all_val
        };
        let cl_mask_s = fmt_hex_width_nl(cl_mask_val, 2, false);
        let cl_list_s = if ac_aml.is_some() {
            all_list.clone()
        } else {
            crate::obs::fmt_cluster_cpus_list(crate::obs::cpu_cluster(cpu_id), poss_cpus)
        };
        sys.text(fmt_concat2(cp.as_str(), "/topology/core_id").as_str(), move || fmt_u64_nl(core_id as u64));
        sys.text(fmt_concat2(cp.as_str(), "/topology/cluster_id").as_str(), move || fmt_u64_nl(cl_id as u64));
        sys.text(fmt_concat2(cp.as_str(), "/topology/physical_package_id").as_str(), move || fmt_u64_nl(pkg_id as u64));
        let (cm1, cl1) = (c_mask.clone(), fmt_u64_nl(cpu_id as u64));
        sys.text(fmt_concat2(cp.as_str(), "/topology/core_cpus").as_str(), move || cm1.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/core_cpus_list").as_str(), move || cl1.clone());
        let (cm2, cl2) = (c_mask.clone(), fmt_u64_nl(cpu_id as u64));
        sys.text(fmt_concat2(cp.as_str(), "/topology/thread_siblings").as_str(), move || cm2.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/thread_siblings_list").as_str(), move || cl2.clone());
        let (am1, al1, am3, al3) = (all_mask.clone(), all_list.clone(), all_mask.clone(), all_list.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/package_cpus").as_str(), move || am1.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/package_cpus_list").as_str(), move || al1.clone());
        let (cl_m1, cl_l1, cl_m2, cl_l2) = (cl_mask_s.clone(), cl_list_s.clone(), cl_mask_s.clone(), cl_list_s.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/cluster_cpus").as_str(), move || cl_m1.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/cluster_cpus_list").as_str(), move || cl_l1.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/core_siblings").as_str(), move || am3.clone());
        sys.text(fmt_concat2(cp.as_str(), "/topology/core_siblings_list").as_str(), move || al3.clone());
        sys.text(fmt_concat2(cp.as_str(), "/cpu_capacity").as_str(), move || fmt_u64_nl(crate::percpu::cpu_capacity(cpu_id) as u64));
        sys.text(fmt_concat2(cp.as_str(), "/crash_notes").as_str(), || String::from("0\n"));
        sys.text(fmt_concat2(cp.as_str(), "/crash_notes_size").as_str(), || String::from("0\n"));
        sys.text(fmt_concat2(cp.as_str(), "/regs/identification/midr_el1").as_str(), || fmt_0x_hex_width_nl(crate::exceptions::arm64_id_regs().midr, 16, false));
        sys.text(fmt_concat2(cp.as_str(), "/regs/identification/revidr_el1").as_str(), || String::from("0x0000000000000000\n"));
        sys.text(fmt_concat2(cp.as_str(), "/regs/identification/aidr_el1").as_str(), || String::from("0x0000000000000000\n"));
        let cache_specs: [(u32, &str, u32, u32, u32, u32); 3] = [
            (1u32, "Data", 64u32, 64u32, 256u32, 4u32),
            (1u32, "Instruction", 64u32, 64u32, 256u32, 4u32),
            (2u32, "Unified", 512u32, 64u32, 1024u32, 8u32),
        ];
        let mut idx: usize = 0;
        while idx < 3
            invariant 0 <= idx <= 3usize,
            decreases 3usize - idx,
        {
            let (alvl, cty, mut asz, mut aline, mut asets, mut aways) = cache_specs[idx];
            if let Some(ref aml) = ac_aml {
                if idx < (aml.pptt_cache_len as usize) && idx < aml.pptt_caches.len() {
                    let cc = aml.pptt_caches[idx];
                    if cc.size > 0 {
                        asz = cc.size / 1024;
                        aline = (cc.line_size as u32).max(64);
                        asets = cc.sets.max(64);
                        aways = (cc.ways as u32).max(4);
                    }
                }
            }
            let cdir = fmt_concat2(fmt_concat2(cp.as_str(), "/cache/index").as_str(), fmt_u64(idx as u64).as_str());
            let (cm_s, cl_s) = (c_mask.clone(), fmt_u64_nl(cpu_id as u64));
            sys.text(fmt_concat2(cdir.as_str(), "/level").as_str(), move || fmt_u64_nl(alvl as u64));
            sys.text(fmt_concat2(cdir.as_str(), "/type").as_str(), move || fmt_str_nl(cty));
            sys.text(fmt_concat2(cdir.as_str(), "/size").as_str(), move || fmt_concat2(fmt_u64(asz as u64).as_str(), "K\n"));
            sys.text(fmt_concat2(cdir.as_str(), "/coherency_line_size").as_str(), move || fmt_u64_nl(aline as u64));
            sys.text(fmt_concat2(cdir.as_str(), "/number_of_sets").as_str(), move || fmt_u64_nl(asets as u64));
            sys.text(fmt_concat2(cdir.as_str(), "/ways_of_associativity").as_str(), move || fmt_u64_nl(aways as u64));
            sys.text(fmt_concat2(cdir.as_str(), "/shared_cpu_map").as_str(), move || cm_s.clone());
            sys.text(fmt_concat2(cdir.as_str(), "/shared_cpu_list").as_str(), move || cl_s.clone());
            idx += 1;
        }
        let mut st_i: usize = 0;
        while st_i < crate::obs::NUM_CSTATES
            invariant 0 <= st_i <= crate::obs::NUM_CSTATES,
            decreases crate::obs::NUM_CSTATES - st_i,
        {
            let st_dir = fmt_concat2(fmt_concat2(cp.as_str(), "/cpuidle/state").as_str(), fmt_u64(st_i as u64).as_str());
            sys.text(fmt_concat2(st_dir.as_str(), "/name").as_str(), move || crate::obs::fmt_cpuidle_name(st_i));
            sys.text(fmt_concat2(st_dir.as_str(), "/latency").as_str(), move || crate::obs::fmt_cpuidle_u64(cpu_id, st_i, 0));
            sys.text(fmt_concat2(st_dir.as_str(), "/residency").as_str(), move || crate::obs::fmt_cpuidle_u64(cpu_id, st_i, 1));
            sys.text(fmt_concat2(st_dir.as_str(), "/usage").as_str(), move || crate::obs::fmt_cpuidle_u64(cpu_id, st_i, 2));
            sys.text(fmt_concat2(st_dir.as_str(), "/time").as_str(), move || crate::obs::fmt_cpuidle_u64(cpu_id, st_i, 3));
            st_i += 1;
        }
        let fdir = fmt_concat2(cp.as_str(), "/cpufreq");
        sys.text(fmt_concat2(fdir.as_str(), "/scaling_available_frequencies").as_str(), move || crate::obs::fmt_cpufreq_avail_cpu(cpu_id));
        sys.text(fmt_concat2(fdir.as_str(), "/scaling_cur_freq").as_str(), move || fmt_u64_nl(crate::obs::cpu_opp_khz(cpu_id)));
        sys.text(fmt_concat2(fdir.as_str(), "/scaling_min_freq").as_str(), move || fmt_u64_nl(crate::obs::cpu_min_opp_khz(cpu_id)));
        sys.text(fmt_concat2(fdir.as_str(), "/scaling_max_freq").as_str(), move || fmt_u64_nl(crate::obs::cpu_max_opp_khz(cpu_id)));
        sys.text(fmt_concat2(fdir.as_str(), "/scaling_available_governors").as_str(), || String::from("schedutil userspace performance powersave\n"));
        sys.text(fmt_concat2(fdir.as_str(), "/affected_cpus").as_str(), move || cl_m2.clone());
        sys.text(fmt_concat2(fdir.as_str(), "/related_cpus").as_str(), move || cl_l2.clone());
        sys.rw(
            fmt_concat2(fdir.as_str(), "/scaling_governor").as_str(),
            move || crate::obs::fmt_cpu_governor(cpu_id),
            move |b: &[u8]| -> vfs::Result<usize> {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                crate::obs::set_cpu_governor(cpu_id, b)?;
                Ok(b.len())
            },
        );
        sys.text(fmt_concat2(fdir.as_str(), "/opp_power_mw").as_str(), move || crate::obs::fmt_cpufreq_opp_power_cpu(cpu_id));
        sys.text(fmt_concat2(fdir.as_str(), "/stats/time_in_state").as_str(), move || crate::obs::fmt_cpufreq_time_in_state(cpu_id));
        sys.text(fmt_concat2(fdir.as_str(), "/stats/total_trans").as_str(), move || crate::obs::fmt_cpufreq_total_trans(cpu_id));
        sys.rw(
            fmt_concat2(fdir.as_str(), "/scaling_setspeed").as_str(),
            move || fmt_u64_nl(crate::obs::cpu_opp_khz(cpu_id)),
            move |b: &[u8]| -> vfs::Result<usize> {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                let khz = vfs::vops::parse_u64_dec(vfs::vops::bytes_trim(b)).ok_or(vfs::errno::EINVAL)?;
                if let Some(actual) = crate::obs::set_cpu_opp_khz(cpu_id, khz) {
                    crate::trace::on_cpu_frequency(actual, cpu_id);
                    Ok(b.len())
                } else {
                    Err(vfs::errno::EINVAL)
                }
            },
        );
        c += 1;
    }
    // NUMA node0 & system/memory ABI
    sys.text("devices/system/node/possible", || String::from("0\n"));
    sys.text("devices/system/node/online", || String::from("0\n"));
    sys.text("devices/system/node/has_normal_memory", || String::from("0\n"));
    sys.text("devices/system/node/has_cpu", || String::from("0\n"));
    sys.text("devices/system/node/node0/cpumap", || String::from("ff\n"));
    sys.text("devices/system/node/node0/cpulist", move || fmt_cpu_range_nl(crate::smp::possible()));
    sys.text("devices/system/node/node0/distance", crate::numa_mm::fmt_node_distance);
    sys.text("devices/system/node/node0/meminfo", crate::numa_mm::fmt_node_meminfo);
    sys.text("devices/system/node/node0/numastat", crate::numa_mm::fmt_node_numastat);
    sys.text("devices/system/node/node0/vmstat", crate::numa_mm::fmt_node_vmstat);
    sys.rw("devices/system/node/node0/compact", || String::from("0\n"), crate::numa_mm::trigger_node_compact);
    sys.rw("devices/system/node/node0/reclaim", || String::from("0\n"), crate::numa_mm::trigger_node_reclaim);
    sys.text("devices/system/node/node0/memory_failure/total", || crate::numa_mm::fmt_memfail_field("total"));
    sys.text("devices/system/node/node0/memory_failure/ignored", || crate::numa_mm::fmt_memfail_field("ignored"));
    sys.text("devices/system/node/node0/memory_failure/failed", || crate::numa_mm::fmt_memfail_field("failed"));
    sys.text("devices/system/node/node0/memory_failure/delayed", || crate::numa_mm::fmt_memfail_field("delayed"));
    sys.text("devices/system/node/node0/memory_failure/recovered", || crate::numa_mm::fmt_memfail_field("recovered"));
    sys.rw(
        "devices/system/node/node0/hugepages/hugepages-2048kB/nr_hugepages",
        || read_hugetlb_field(false, 0),
        |b: &[u8]| write_hugetlb_pool(false, false, b),
    );
    sys.text("devices/system/node/node0/hugepages/hugepages-2048kB/free_hugepages", || read_hugetlb_field(false, 1));
    sys.text("devices/system/node/node0/hugepages/hugepages-2048kB/surplus_hugepages", || read_hugetlb_field(false, 3));
    sys.text("devices/system/memory/memory0/removable", || crate::numa_mm::fmt_memory_block_field(0, "removable"));
    sys.text("devices/system/memory/memory0/phys_device", || crate::numa_mm::fmt_memory_block_field(0, "phys_device"));
    sys.text("devices/system/memory/memory0/phys_index", || crate::numa_mm::fmt_memory_block_field(0, "phys_index"));
    sys.rw(
        "devices/system/memory/memory0/state",
        || crate::numa_mm::fmt_memory_block_field(0, "state"),
        |b: &[u8]| crate::numa_mm::write_memory_block_state(0, b),
    );
    sys.text("devices/system/memory/memory0/valid_zones", || crate::numa_mm::fmt_memory_block_field(0, "valid_zones"));
    sys.rw("devices/system/memory/soft_offline_page", || String::new(), |b: &[u8]| crate::numa_mm::handle_offline_page_sysfs(true, b));
    sys.rw("devices/system/memory/hard_offline_page", || String::new(), |b: &[u8]| crate::numa_mm::handle_offline_page_sysfs(false, b));

    sys.text("devices/system/clocksource/clocksource0/current_clocksource", || fmt_str_nl(crate::time::CLOCKSOURCE));
    sys.text("devices/system/clocksource/clocksource0/available_clocksource", || fmt_str_nl(crate::time::CLOCKSOURCE));
    sys.text("class/drm/version", || String::from("drm 1.1.0 20060810\n"));
    sys.text("kernel/address_bits", || String::from("48\n"));
    sys.text("kernel/cpu_byteorder", || String::from("little\n"));
    sys.text("kernel/fscaps", || String::from("0\n"));
    sys.text("kernel/reboot/mode", || String::from("cold\n"));
    sys.text("kernel/reboot/cpu", || String::from("0\n"));
    sys.text("kernel/reboot/hw_protection", || String::from("none\n"));
    sys.text("kernel/kexec_loaded", crate::kexec_pm::fmt_kexec_loaded);
    sys.text("kernel/kexec/loaded", crate::kexec_pm::fmt_kexec_loaded);
    sys.text("kernel/kexec/crash_loaded", crate::kexec_pm::fmt_kexec_crash_loaded);
    sys.rw("kernel/kexec/crash_size", crate::kexec_pm::fmt_kexec_crash_size, crate::kexec_pm::write_kexec_crash_size);
    sys.text("kernel/kexec/crash_cma_ranges", || String::new());
    sys.bytes("kernel/notes", 0o444, Vec::new());
    sys.text("kernel/vmcoreinfo", crate::kexec_pm::fmt_vmcoreinfo);
    sys.text("kernel/oops_count", || String::from("0\n"));
    sys.text("kernel/warn_count", || String::from("0\n"));
    sys.text("kernel/rcu_stall_count", || String::from("0\n"));
    sys.text("kernel/softlockup_count", || String::from("0\n"));
    sys.text("kernel/profiling", || String::from("0\n"));
    let irqs = crate::gic::irq_sysfs_entries();
    let mut ii: usize = 0;
    while ii < irqs.len()
        invariant 0 <= ii <= irqs@.len(),
        decreases irqs@.len() - ii,
    {
        let (intid, nm, ch, msi, counts) = irqs[ii];
        let ipath = fmt_prefix_u64("kernel/irq/", intid as u64);
        sys.text(fmt_concat2(ipath.as_str(), "/actions").as_str(), move || if nm.is_empty() { String::new() } else { fmt_str_nl(nm) });
        sys.text(fmt_concat2(ipath.as_str(), "/name").as_str(), move || if nm.is_empty() { String::from("edge\n") } else { fmt_str_nl(nm) });
        sys.text(fmt_concat2(ipath.as_str(), "/chip_name").as_str(), move || fmt_str_nl(ch));
        sys.text(fmt_concat2(ipath.as_str(), "/hwirq").as_str(), move || fmt_u64_nl(intid as u64));
        sys.text(fmt_concat2(ipath.as_str(), "/type").as_str(), move || String::from(if msi { "edge\n" } else { "level\n" }));
        sys.text(fmt_concat2(ipath.as_str(), "/wakeup").as_str(), || String::from("disabled\n"));
        sys.text(fmt_concat2(ipath.as_str(), "/per_cpu_count").as_str(), move || fmt_irq_per_cpu(counts));
        ii += 1;
    }
    // /sys/power ABI
    sys.rw("power/state", crate::kexec_pm::read_power_state, crate::kexec_pm::write_power_state);
    sys.rw("power/mem_sleep", crate::kexec_pm::read_mem_sleep, crate::kexec_pm::write_mem_sleep);
    sys.rw("power/disk", crate::kexec_pm::read_disk, crate::kexec_pm::write_disk);
    sys.rw("power/image_size", crate::kexec_pm::read_image_size, crate::kexec_pm::write_image_size);
    sys.rw("power/pm_async", crate::kexec_pm::read_pm_async, crate::kexec_pm::write_pm_async);
    sys.rw("power/wakeup_count", crate::kexec_pm::read_wakeup_count, crate::kexec_pm::write_wakeup_count);
    sys.rw("power/reserved_size", crate::kexec_pm::read_reserved_size, crate::kexec_pm::write_reserved_size);
    sys.rw("power/resume_offset", crate::kexec_pm::read_resume_offset, crate::kexec_pm::write_resume_offset);
    sys.rw("power/sync_on_suspend", crate::kexec_pm::read_sync_on_suspend, crate::kexec_pm::write_sync_on_suspend);
    sys.rw("power/hibernate_compression_threads", crate::kexec_pm::read_compress_threads, crate::kexec_pm::write_compress_threads);
    let susp_stats: [&str; 11] = [
        "success", "fail", "failed_freeze", "failed_prepare", "failed_resume",
        "failed_resume_early", "failed_resume_noirq", "failed_suspend",
        "failed_suspend_late", "failed_suspend_noirq", "last_failed_errno",
    ];
    let mut ssi: usize = 0;
    while ssi < 11
        invariant 0 <= ssi <= 11usize,
        decreases 11usize - ssi,
    {
        let fname = susp_stats[ssi];
        sys.text(
            fmt_concat2("power/suspend_stats/", fname).as_str(),
            move || crate::kexec_pm::read_suspend_stat(fname),
        );
        ssi += 1;
    }
    sys.text("power/suspend_stats/last_failed_dev", || crate::kexec_pm::read_suspend_stat("last_failed_dev"));
    sys.text("power/suspend_stats/last_failed_step", || crate::kexec_pm::read_suspend_stat("last_failed_step"));
    sys.text("kernel/debug/wakeup_sources", crate::kexec_pm::fmt_wakeup_sources);

    // mount points and standard ABI directories that exist on a real sysfs
    let sys_dirs: [&str; 29] = [
        "kernel/security", "kernel/tracing", "kernel/debug", "kernel/slab", "kernel/config", "kernel/btf",
        "fs/cgroup", "fs/bpf", "fs/ext4", "fs/virtiofs", "fs/pstore", "fs/selinux",
        "firmware",
        "class/bdi", "class/mem", "class/misc", "class/virtio-ports", "class/wakeup",
        "bus/clocksource", "bus/clockevents", "bus/cpu", "bus/kunit", "bus/platform", "bus/pci", "bus/virtio",
        "module", "block", "dev/block", "dev/char",
    ];
    let mut sdi: usize = 0;
    while sdi < 29
        invariant 0 <= sdi <= 29usize,
        decreases 29usize - sdi,
    {
        sys.dir(sys_dirs[sdi]);
        sdi += 1;
    }
    let ext4_feats: [&str; 6] = [
        "batched_discard", "blocksize_gt_pagesize", "fast_commit",
        "lazy_itable_init", "meta_bg_resize", "metadata_csum_seed",
    ];
    let mut efi: usize = 0;
    while efi < 6
        invariant 0 <= efi <= 6usize,
        decreases 6usize - efi,
    {
        sys.text(fmt_concat2("fs/ext4/features/", ext4_feats[efi]).as_str(), || String::from("supported\n"));
        efi += 1;
    }
    let slab_caches: [&str; 5] = ["kmalloc-128", "dentry", "inode_cache", "vm_area_struct", "task_struct"];
    let slab_attrs: [&str; 28] = [
        "aliases", "align", "cache_dma", "cpu_slabs", "ctor", "destroy_by_rcu", "hwcache_align",
        "min_partial", "object_size", "objects", "objects_partial", "objs_per_slab", "order",
        "partial", "poison", "reclaim_account", "red_zone", "remote_node_defrag_ratio",
        "sanity_checks", "shrink", "slab_size", "slabs", "store_user", "total_objects",
        "trace", "validate", "slabs_cpu_partial", "cpu_partial",
    ];
    let mut sci: usize = 0;
    while sci < 5
        invariant 0 <= sci <= 5usize,
        decreases 5usize - sci,
    {
        let sp = fmt_concat2("kernel/slab/", slab_caches[sci]);
        let mut sai: usize = 0;
        while sai < 28
            invariant 0 <= sai <= 28usize,
            decreases 28usize - sai,
        {
            let attr = slab_attrs[sai];
            let val: &'static str = if vfs::vops::str_eq(attr, "object_size") || vfs::vops::str_eq(attr, "slab_size") {
                "128\n"
            } else if vfs::vops::str_eq(attr, "objs_per_slab") {
                "32\n"
            } else {
                "0\n"
            };
            sys.text(fmt_path2(sp.as_str(), attr).as_str(), move || String::from(val));
            sai += 1;
        }
        sci += 1;
    }
    let buses_sys: [&str; 7] = ["clocksource", "clockevents", "cpu", "kunit", "platform", "pci", "virtio"];
    let mut bsi: usize = 0;
    while bsi < 7
        invariant 0 <= bsi <= 7usize,
        decreases 7usize - bsi,
    {
        let bus = buses_sys[bsi];
        sys.text(fmt_concat3("bus/", bus, "/drivers_autoprobe").as_str(), || String::from("1\n"));
        sys.rw(fmt_concat3("bus/", bus, "/uevent").as_str(), || String::new(), |b: &[u8]| Ok(b.len()));
        bsi += 1;
    }
    // Only the 2 MiB hstate: mmap, memfd_create and shmget take no other
    // huge page size, so a 1 GiB pool here could be sized but never used.
    let hp_dirs: [(&str, bool); 1] = [("hugepages-2048kB", false)];
    let mut hpi: usize = 0;
    while hpi < 1
        invariant 0 <= hpi <= 1usize,
        decreases 1usize - hpi,
    {
        let (dir, is_1g) = hp_dirs[hpi];
        let pfx = fmt_concat3("kernel/mm/hugepages/", dir, "/");
        sys.rw(
            fmt_concat2(pfx.as_str(), "nr_hugepages").as_str(),
            move || read_hugetlb_field(is_1g, 0),
            move |b: &[u8]| write_hugetlb_pool(is_1g, false, b),
        );
        sys.text(fmt_concat2(pfx.as_str(), "free_hugepages").as_str(), move || read_hugetlb_field(is_1g, 1));
        sys.text(fmt_concat2(pfx.as_str(), "resv_hugepages").as_str(), move || read_hugetlb_field(is_1g, 2));
        sys.text(fmt_concat2(pfx.as_str(), "surplus_hugepages").as_str(), move || read_hugetlb_field(is_1g, 3));
        sys.rw(
            fmt_concat2(pfx.as_str(), "nr_overcommit_hugepages").as_str(),
            move || read_hugetlb_field(is_1g, 4),
            move |b: &[u8]| write_hugetlb_pool(is_1g, true, b),
        );
        hpi += 1;
    }
    sys.rw(
        "kernel/mm/transparent_hugepage/enabled",
        || match crate::usermm::thp_sysctl(0, None) { Ok(s) => s, Err(_) => String::from("always [madvise] never\n") },
        |b: &[u8]| { let _ = crate::usermm::thp_sysctl(0, Some(b))?; Ok(b.len()) },
    );
    sys.rw(
        "kernel/mm/transparent_hugepage/defrag",
        || match crate::usermm::thp_sysctl(1, None) { Ok(s) => s, Err(_) => String::from("always defer [defer+madvise] madvise never\n") },
        |b: &[u8]| { let _ = crate::usermm::thp_sysctl(1, Some(b))?; Ok(b.len()) },
    );
    sys.text("kernel/mm/transparent_hugepage/hpage_pmd_size", || {
        match crate::usermm::thp_sysctl(2, None) { Ok(s) => s, Err(_) => String::from("2097152\n") }
    });
    sys.text("kernel/mm/transparent_hugepage/stats", || {
        match crate::usermm::thp_sysctl(3, None) { Ok(s) => s, Err(_) => String::new() }
    });
    let ksm_rw: [(&str, u32); 6] = [
        ("run", 0u32), ("pages_to_scan", 1), ("sleep_millisecs", 2),
        ("smart_scan", 8), ("max_page_sharing", 9), ("merge_across_nodes", 10),
    ];
    let mut kri: usize = 0;
    while kri < 6
        invariant 0 <= kri <= 6usize,
        decreases 6usize - kri,
    {
        let (name, id) = ksm_rw[kri];
        sys.rw(
            fmt_concat2("kernel/mm/ksm/", name).as_str(),
            move || match crate::usermm::ksm_sysctl(id, None) { Ok(s) => s, Err(_) => String::from("0\n") },
            move |b: &[u8]| { let _ = crate::usermm::ksm_sysctl(id, Some(b))?; Ok(b.len()) },
        );
        kri += 1;
    }
    let ksm_ro: [(&str, u32); 6] = [
        ("pages_shared", 3u32), ("pages_sharing", 4), ("pages_unshared", 5),
        ("full_scans", 6), ("pages_volatile", 11), ("pages_skipped", 12),
    ];
    let mut kxi: usize = 0;
    while kxi < 6
        invariant 0 <= kxi <= 6usize,
        decreases 6usize - kxi,
    {
        let (name, id) = ksm_ro[kxi];
        sys.text(fmt_concat2("kernel/mm/ksm/", name).as_str(), move || {
            match crate::usermm::ksm_sysctl(id, None) { Ok(s) => s, Err(_) => String::from("0\n") }
        });
        kxi += 1;
    }
    sys.text("kernel/mm/ksm/general_profit", || String::from("0\n"));
    sys.text("kernel/mm/swap/vma_ra_enabled", || String::from("true\n"));
    sys.text("kernel/mm/numa/demotion_enabled", || String::from("false\n"));
    sys.text("kernel/mm/mempolicy/weighted_interleave/auto", crate::numa_mm::fmt_weighted_interleave_auto);
    sys.rw(
        "kernel/mm/mempolicy/weighted_interleave/node0",
        || crate::numa_mm::fmt_weighted_interleave_node(0),
        |b: &[u8]| crate::numa_mm::write_weighted_interleave_node(0, b),
    );
    sys.text("devices/virtual/memory_tiering/memory_tier4/nodelist", || String::from("0\n"));

    // RTC /sys/class/rtc/rtc0/* under devices/platform/9010000.pl031/rtc/rtc0
    if crate::rtc::present() {
        let rp = "devices/platform/9010000.pl031/rtc/rtc0";
        sys.link(fmt_concat2(rp, "/device").as_str(), || String::from("../.."));
        sys.text(fmt_concat2(rp, "/name").as_str(), || String::from("rtc-pl031\n"));
        sys.text(fmt_concat2(rp, "/hctosys").as_str(), || String::from("1\n"));
        sys.text(fmt_concat2(rp, "/max_user_freq").as_str(), || String::from("64\n"));
        sys.text(fmt_concat2(rp, "/range").as_str(), || String::from("[0,4294967295]\n"));
        sys.text(fmt_concat2(rp, "/since_epoch").as_str(), || fmt_u64_nl(crate::rtc::hw_seconds()));
        sys.text(fmt_concat2(rp, "/date").as_str(), fmt_rtc_date_nl);
        sys.text(fmt_concat2(rp, "/time").as_str(), fmt_rtc_time_nl);
        sys.rw(
            fmt_concat2(rp, "/wakealarm").as_str(),
            || {
                let (alm, en, _) = crate::rtc::alarm_ctl(0, 0);
                if en { fmt_u64_nl(alm) } else { String::new() }
            },
            |b: &[u8]| {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                let t = crate::kexec_pm::trim_ascii_and_nul(b);
                if t.is_empty() { return Err(vfs::errno::EINVAL); }
                let val = if t[0] == b'+' {
                    let delta = match vfs::vops::parse_u64_dec(&t[1..]) {
                        Some(v) => v,
                        None => return Err(vfs::errno::EINVAL),
                    };
                    if delta == 0 {
                        0u64
                    } else {
                        crate::rtc::hw_seconds().saturating_add(delta)
                    }
                } else {
                    match vfs::vops::parse_u64_dec(t) {
                        Some(v) => v,
                        None => return Err(vfs::errno::EINVAL),
                    }
                };
                if val == 0 {
                    crate::rtc::alarm_ctl(3, 0);
                } else {
                    crate::rtc::alarm_ctl(1, val);
                    crate::rtc::alarm_ctl(2, val);
                }
                Ok(b.len())
            },
        );
    }

    // block devices under canonical /sys/devices/.../block/vdX
    let blk_ps = BLK_PARENTS.lock_irqsave().clone();
    let disks = crate::virtio_blk::disks();
    let mut di: usize = 0;
    while di < disks.len()
        invariant 0 <= di <= disks@.len(),
        decreases disks@.len() - di,
    {
        let idx_val = di;
        let d = &disks[idx_val];
        let n = fmt_vd_name(idx_val);
        let dp = if idx_val < blk_ps.len() {
            fmt_concat3(blk_ps[idx_val].as_str(), "/block/", n.as_str())
        } else {
            fmt_concat2("devices/virtual/block/", n.as_str())
        };
        let cap = d.capacity;
        let d_stat = d.clone();
        let d_inf = d.clone();
        let lbs = d.blk_size;
        let pbe = if d.physical_block_exp < 4 { d.physical_block_exp } else { 4 };
        let pbs = d.blk_size.wrapping_shl(pbe as u32);
        let disc_g = if d.discard_ok { (if d.discard_granularity > lbs { d.discard_granularity } else { lbs }) as u64 } else { 0 };
        let disc_m = if d.discard_ok { (d.max_discard_sectors as u64) * 512 } else { 0 };
        let wz_m = if d.write_zeroes_ok { (d.max_write_zeroes_sectors as u64) * 512 } else { 0 };
        let min_io_u32 = if d.min_io_size > 1 { d.min_io_size as u32 } else { 1u32 };
        let min_io = min_io_u32.saturating_mul(lbs);
        let opt_io = d.opt_io_size.saturating_mul(lbs);
        let max_segs = d.seg_max;
        let qd = d.q_size;
        let align_off = (d.alignment_offset as u32).saturating_mul(lbs);
        let mq_deadline = Arc::new(AtomicBoolCell::new(true));
        let sched_rd = mq_deadline.clone();
        let sched_wr = mq_deadline.clone();
        let ro_val: u64 = if d.read_only { 1 } else { 0 };
        sys.text(fmt_concat2(dp.as_str(), "/size").as_str(), move || fmt_u64_nl(cap));
        sys.text(fmt_concat2(dp.as_str(), "/ro").as_str(), move || fmt_u64_nl(ro_val));
        sys.text(fmt_concat2(dp.as_str(), "/hidden").as_str(), || String::from("0\n"));
        sys.text(fmt_concat2(dp.as_str(), "/removable").as_str(), || String::from("0\n"));
        sys.text(fmt_concat2(dp.as_str(), "/partscan").as_str(), || String::from("1\n"));
        sys.text(fmt_concat2(dp.as_str(), "/alignment_offset").as_str(), move || fmt_u64_nl(align_off as u64));
        sys.text(fmt_concat2(dp.as_str(), "/discard_alignment").as_str(), || String::from("0\n"));
        sys.text(fmt_concat2(dp.as_str(), "/diskseq").as_str(), move || fmt_u64_nl((idx_val + 1) as u64));
        sys.text(fmt_concat2(dp.as_str(), "/inflight").as_str(), move || fmt_concat2(fmt_u64(d_inf.stats.in_flight.load()).as_str(), " 0\n"));
        sys.text(fmt_concat2(dp.as_str(), "/stat").as_str(), move || fmt_virtio_blk_stat(&d_stat));
        sys.rw(
            fmt_concat2(dp.as_str(), "/queue/scheduler").as_str(),
            move || {
                if sched_rd.load() { String::from("none [mq-deadline]\n") } else { String::from("[none] mq-deadline\n") }
            },
            move |b: &[u8]| {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                let s = bytes_to_trimmed_utf8(b)?;
                if vfs::vops::str_eq(s.as_str(), "mq-deadline") {
                    sched_wr.store(true);
                } else if vfs::vops::str_eq(s.as_str(), "none") {
                    sched_wr.store(false);
                } else {
                    return Err(vfs::errno::EINVAL);
                }
                Ok(b.len())
            },
        );
        let mut qi: usize = 0;
        while qi < SYS_BLK_QUEUE_ATTRS.len()
            invariant 0 <= qi <= SYS_BLK_QUEUE_ATTRS@.len(),
            decreases SYS_BLK_QUEUE_ATTRS@.len() - qi,
        {
            let qa = SYS_BLK_QUEUE_ATTRS[qi];
            if !vfs::vops::str_eq(qa, "scheduler") {
                let val = if vfs::vops::str_eq(qa, "logical_block_size") || vfs::vops::str_eq(qa, "hw_sector_size") {
                    fmt_u64_nl(lbs as u64)
                } else if vfs::vops::str_eq(qa, "physical_block_size") {
                    fmt_u64_nl(pbs as u64)
                } else if vfs::vops::str_eq(qa, "minimum_io_size") {
                    fmt_u64_nl(min_io as u64)
                } else if vfs::vops::str_eq(qa, "optimal_io_size") {
                    fmt_u64_nl(opt_io as u64)
                } else if vfs::vops::str_eq(qa, "discard_granularity") {
                    fmt_u64_nl(disc_g)
                } else if vfs::vops::str_eq(qa, "discard_max_bytes") || vfs::vops::str_eq(qa, "discard_max_hw_bytes") {
                    fmt_u64_nl(disc_m)
                } else if vfs::vops::str_eq(qa, "write_zeroes_max_bytes")
                    || vfs::vops::str_eq(qa, "write_zeroes_unmap_max_bytes")
                    || vfs::vops::str_eq(qa, "write_zeroes_unmap_max_hw_bytes")
                {
                    fmt_u64_nl(wz_m)
                } else if vfs::vops::str_eq(qa, "max_segments") {
                    fmt_u64_nl(max_segs as u64)
                } else if vfs::vops::str_eq(qa, "nr_requests") || vfs::vops::str_eq(qa, "async_depth") {
                    fmt_u64_nl(qd as u64)
                } else {
                    match SysFs::queue_attr_text(false, lbs, pbs, disc_g, disc_m, 0, qa) {
                        Some(s) => s,
                        None => String::from("0\n"),
                    }
                };
                sys.text(fmt_concat3(dp.as_str(), "/queue/", qa).as_str(), move || val.clone());
            }
            qi += 1;
        }
        sys.dir(fmt_concat2(dp.as_str(), "/mq/0").as_str());
        let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(d.clone()), cap);
        let mut pi: usize = 0;
        while pi < parts.len()
            invariant 0 <= pi <= parts@.len(),
            decreases parts@.len() - pi,
        {
            let p = &parts[pi];
            if p.index >= 1 && p.index < 16 {
                let pname = fmt_vd_part_name(idx_val, p.index);
                let pdp = fmt_path2(dp.as_str(), pname.as_str());
                let (pi_idx, pi_start, pi_secs) = (p.index, p.start_lba, p.sector_count);
                sys.text(fmt_concat2(pdp.as_str(), "/partition").as_str(), move || fmt_u64_nl(pi_idx as u64));
                sys.text(fmt_concat2(pdp.as_str(), "/start").as_str(), move || fmt_u64_nl(pi_start));
                sys.text(fmt_concat2(pdp.as_str(), "/size").as_str(), move || fmt_u64_nl(pi_secs));
            }
            pi += 1;
        }
        di += 1;
    }
    // zswap module parameters
    sys.rw("module/zswap/parameters/enabled", crate::zram::zswap_enabled_read, crate::zram::zswap_enabled_write);
    sys.text("module/zswap/parameters/compressor", || String::from("zstd\n"));
    sys.text("module/zswap/parameters/zpool", || String::from("zsmalloc\n"));
    sys.text("module/zswap/parameters/max_pool_percent", || String::from("20\n"));
    let mh = *MODULE_SYSFS_HOOK.lock_irqsave();
    if let Some(f) = mh { f.call(&sys); }
    let dh = *DRM_SYSFS_HOOK.lock_irqsave();
    if let Some(f) = dh { f.call(&sys); }
    // PCI / virtio net interface attributes under /sys/devices/pci.../net/<iface> for init_ns
    if net.id == 0 {
        let net_ps = NET_PARENTS.lock_irqsave().clone();
        let mut eth_i = 0usize;
        let ifaces = crate::net::iface::all();
        let mut ni: usize = 0;
        while ni < ifaces.len()
            invariant 0 <= ni <= ifaces@.len(),
            decreases ifaces@.len() - ni,
        {
            let i_ref = &ifaces[ni];
            if !i_ref.is_loopback() {
                let iname = i_ref.name();
                let p_opt = if eth_i < net_ps.len() { Some(net_ps[eth_i].clone()) } else { None };
                eth_i = eth_i.saturating_add(1);
                if let Some(p) = p_opt {
                    let base = fmt_concat3(p.as_str(), "/net/", iname.as_str());
                    let idx = i_ref.index;
                    let (a, b, c_if, d, e, f, g, h) = (
                        i_ref.clone(), i_ref.clone(), i_ref.clone(), i_ref.clone(),
                        i_ref.clone(), i_ref.clone(), i_ref.clone(), i_ref.clone(),
                    );
                    sys.text(fmt_concat2(base.as_str(), "/addr_assign_type").as_str(), || String::from("0\n"));
                    sys.text(fmt_concat2(base.as_str(), "/addr_len").as_str(), || String::from("6\n"));
                    sys.text(fmt_concat2(base.as_str(), "/address").as_str(), move || fmt_mac_nl(a.mac()));
                    sys.text(fmt_concat2(base.as_str(), "/broadcast").as_str(), || String::from("ff:ff:ff:ff:ff:ff\n"));
                    sys.text(fmt_concat2(base.as_str(), "/mtu").as_str(), move || fmt_u64_nl(b.mtu.load() as u64));
                    sys.text(fmt_concat2(base.as_str(), "/ifindex").as_str(), move || fmt_u64_nl(c_if.index as u64));
                    sys.text(fmt_concat2(base.as_str(), "/iflink").as_str(), move || fmt_u64_nl(idx as u64));
                    sys.text(fmt_concat2(base.as_str(), "/name_assign_type").as_str(), || String::from("3\n"));
                    sys.text(fmt_concat2(base.as_str(), "/flags").as_str(), move || fmt_0x_hex_nl(d.flags() as u64));
                    sys.text(fmt_concat2(base.as_str(), "/operstate").as_str(), move || fmt_str_nl(e.operstate()));
                    sys.text(fmt_concat2(base.as_str(), "/carrier").as_str(), move || String::from(if f.has_carrier() { "1\n" } else { "0\n" }));
                    sys.text(fmt_concat2(base.as_str(), "/type").as_str(), move || fmt_u64_nl(if g.is_loopback() { 772 } else { 1 }));
                    sys.text(fmt_concat2(base.as_str(), "/testing").as_str(), || String::from("0\n"));
                    sys.text(fmt_concat2(base.as_str(), "/tx_queue_len").as_str(), move || fmt_u64_nl(h.tx_queue_len.load() as u64));
                    let mut si: usize = 0;
                    while si < SYS_NET_STATS.len()
                        invariant 0 <= si <= SYS_NET_STATS@.len(),
                        decreases SYS_NET_STATS@.len() - si,
                    {
                        let sn = SYS_NET_STATS[si];
                        let x = i_ref.clone();
                        sys.text(fmt_concat3(base.as_str(), "/statistics/", sn).as_str(), move || {
                            match SysFs::stat_text(&*x, sn) {
                                Some(s) => s,
                                None => String::from("0\n"),
                            }
                        });
                        si += 1;
                    }
                }
            }
            ni += 1;
        }
    }
    if crate::virtio_rng::get().is_some() {
        sys.text("devices/virtual/misc/hw_random/rng_current", || String::from("virtio_rng.0\n"));
        sys.text("devices/virtual/misc/hw_random/rng_available", || String::from("virtio_rng.0 \n"));
    }
    sys.text("devices/virtual/tty/console/active", || String::from("ttyAMA0\n"));
    sys.text("devices/virtual/tty/ttyAMA0/active", || String::from("ttyAMA0\n"));
    if crate::virtio_console::get().is_some() {
        sys.text("devices/virtual/tty/hvc0/active", || String::from("hvc0\n"));
    }
    sys.text("devices/virtual/vtconsole/vtcon0/name", || String::from("(S) dummy device\n"));
    sys.rw(
        "devices/virtual/vtconsole/vtcon0/bind",
        || String::from(if crate::tty::vtcon_bound() { "1\n" } else { "0\n" }),
        |b: &[u8]| {
            let s = bytes_to_trimmed_utf8(b)?;
            crate::tty::set_vtcon_bound(!vfs::vops::str_eq(s.as_str(), "0"));
            Ok(b.len())
        },
    );
    let inp_ps = INPUT_PARENTS.lock_irqsave().clone();
    let inp_devs = crate::input::devices();
    let mut ini: usize = 0;
    while ini < inp_devs.len()
        invariant 0 <= ini <= inp_devs@.len(),
        decreases inp_devs@.len() - ini,
    {
        let d = &inp_devs[ini];
        let idx_s = fmt_u64(d.idx as u64);
        let base = if ini < inp_ps.len() {
            fmt_concat3(inp_ps[ini].as_str(), "/input/input", idx_s.as_str())
        } else {
            fmt_concat2("devices/virtual/input/input", idx_s.as_str())
        };
        let (nm, ph, un, ids) = (d.name.clone(), d.phys.clone(), d.uniq.clone(), d.ids);
        sys.text(fmt_concat2(base.as_str(), "/name").as_str(), move || fmt_str_nl(nm.as_str()));
        sys.text(fmt_concat2(base.as_str(), "/phys").as_str(), move || fmt_str_nl(ph.as_str()));
        sys.text(fmt_concat2(base.as_str(), "/uniq").as_str(), move || fmt_str_nl(un.as_str()));
        sys.text(fmt_concat2(base.as_str(), "/id/bustype").as_str(), move || fmt_hex_width_nl(ids[0] as u64, 4, false));
        sys.text(fmt_concat2(base.as_str(), "/id/vendor").as_str(), move || fmt_hex_width_nl(ids[1] as u64, 4, false));
        sys.text(fmt_concat2(base.as_str(), "/id/product").as_str(), move || fmt_hex_width_nl(ids[2] as u64, 4, false));
        sys.text(fmt_concat2(base.as_str(), "/id/version").as_str(), move || fmt_hex_width_nl(ids[3] as u64, 4, false));
        let pr = crate::input::format_bitmap(&d.prop_bits);
        sys.text(fmt_concat2(base.as_str(), "/properties").as_str(), move || fmt_str_nl(pr.as_str()));
        let cap_slices: [(&str, &[u8]); 7] = [
            ("ev", d.ev_bits.as_slice()),
            ("key", d.key_bits.as_slice()),
            ("rel", d.rel_bits.as_slice()),
            ("abs", d.abs_bits.as_slice()),
            ("msc", d.msc_bits.as_slice()),
            ("led", d.led_bits.as_slice()),
            ("sw", d.sw_bits.as_slice()),
        ];
        let mut csi: usize = 0;
        while csi < 7
            invariant 0 <= csi <= 7usize,
            decreases 7usize - csi,
        {
            let (cn, bits) = cap_slices[csi];
            let s = crate::input::format_bitmap(bits);
            sys.text(fmt_concat3(base.as_str(), "/capabilities/", cn).as_str(), move || fmt_str_nl(s.as_str()));
            csi += 1;
        }
        sys.text(fmt_concat2(base.as_str(), "/capabilities/snd").as_str(), || String::from("0\n"));
        sys.text(fmt_concat2(base.as_str(), "/capabilities/ff").as_str(), || String::from("0\n"));
        ini += 1;
    }
    if let Some(gpu) = crate::virtio_gpu::get() {
        let gpu_p = GPU_PCI_PARENT.lock_irqsave().clone();
        if let Some(p) = gpu_p {
            let conn = fmt_concat2(p.as_str(), "/drm/card0/card0-Virtual-1");
            sys.text(fmt_concat2(conn.as_str(), "/status").as_str(), || {
                match drm_has_connector("Virtual-1", false) {
                    Some(c) => String::from(if c.connected { "connected\n" } else { "disconnected\n" }),
                    None => String::from("connected\n"),
                }
            });
            sys.text(fmt_concat2(conn.as_str(), "/enabled").as_str(), || {
                match drm_has_connector("Virtual-1", false) {
                    Some(c) => String::from(if c.enabled { "enabled\n" } else { "disabled\n" }),
                    None => String::from("enabled\n"),
                }
            });
            sys.text(fmt_concat2(conn.as_str(), "/dpms").as_str(), || {
                match drm_has_connector("Virtual-1", false) {
                    Some(c) => fmt_str_nl(c.dpms),
                    None => String::from("On\n"),
                }
            });
            let (pw, ph) = gpu.display_size();
            sys.text(fmt_concat2(conn.as_str(), "/modes").as_str(), move || fmt_drm_virtual1_modes(pw, ph));
            let edid = gpu.edid();
            if !edid.is_empty() { sys.bytes(fmt_concat2(conn.as_str(), "/edid").as_str(), 0o444, edid); }
        }
    }
    if crate::virtio_snd::present() {
        let snd_p = SND_PCI_PARENT.lock_irqsave().clone();
        if let Some(p) = snd_p {
            let card_dir = fmt_concat2(p.as_str(), "/sound/card0");
            sys.text(fmt_concat2(card_dir.as_str(), "/id").as_str(), || String::from("VirtIOSound\n"));
            sys.text(fmt_concat2(card_dir.as_str(), "/number").as_str(), || String::from("0\n"));
        }
    }
    // PCI device attributes under canonical /sys/devices/pci0000:00/...
    let pci_devs = PCI.lock_irqsave().clone();
    let mut pi: usize = 0;
    while pi < pci_devs.len()
        invariant 0 <= pi <= pci_devs@.len(),
        decreases pci_devs@.len() - pi,
    {
        let d = pci_devs[pi];
        let pci_dp = fmt_pci_devpath(&d);
        let (v, dv, sv, sd, c, irq) = (d.vendor, d.device, d.subsys_vendor, d.subsys_device, d.class, d.irq);
        sys.text(fmt_concat2(pci_dp.as_str(), "/vendor").as_str(), move || fmt_0x_hex_width_nl(v as u64, 4, false));
        sys.text(fmt_concat2(pci_dp.as_str(), "/device").as_str(), move || fmt_0x_hex_width_nl(dv as u64, 4, false));
        sys.text(fmt_concat2(pci_dp.as_str(), "/subsystem_vendor").as_str(), move || fmt_0x_hex_width_nl(sv as u64, 4, false));
        sys.text(fmt_concat2(pci_dp.as_str(), "/subsystem_device").as_str(), move || fmt_0x_hex_width_nl(sd as u64, 4, false));
        sys.text(fmt_concat2(pci_dp.as_str(), "/class").as_str(), move || fmt_0x_hex_width_nl(c as u64, 6, false));
        sys.text(fmt_concat2(pci_dp.as_str(), "/irq").as_str(), move || fmt_u64_nl(irq as u64));
        sys.text(fmt_concat2(pci_dp.as_str(), "/power_state").as_str(), || String::from("D0\n"));
        sys.text(fmt_concat2(pci_dp.as_str(), "/modalias").as_str(), move || fmt_str_nl(fmt_pci_modalias(v, dv, sv, sd, c).as_str()));
        let (d_cfg, d_en, d_ew) = (d, d, d);
        sys.sized_file(fmt_concat2(pci_dp.as_str(), "/config").as_str(), 0o444, 256, move || crate::pci::read_config(&d_cfg));
        sys.rw(
            fmt_concat2(pci_dp.as_str(), "/enable").as_str(),
            move || String::from(if (crate::pci::read16(&d_en, 4) & 3) != 0 { "1\n" } else { "0\n" }),
            move |b: &[u8]| {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(vfs::errno::EPERM); }
                let s = bytes_to_trimmed_utf8(b)?;
                let en = !vfs::vops::str_eq(s.as_str(), "0");
                crate::pci::pci_dev_ctl(&d_ew, 0, if en { 1 } else { 0 }, false, &[]);
                Ok(b.len())
            },
        );
        if irq > 0 {
            let msi_p = fmt_concat3(pci_dp.as_str(), "/msi_irqs/", fmt_u64(irq as u64).as_str());
            sys.text(msi_p.as_str(), || String::from("edge\n"));
        }
        let bars = d.bars;
        let bsz = d.bar_sizes;
        let is_io = d.is_io;
        sys.text(fmt_concat2(pci_dp.as_str(), "/resource").as_str(), move || fmt_pci_resource(bars, bsz, is_io));
        let mut bi: usize = 0;
        while bi < 6
            invariant 0 <= bi <= 6usize,
            decreases 6usize - bi,
        {
            if bsz[bi] > 0 {
                let sz = bsz[bi];
                sys.sized_file(fmt_concat3(pci_dp.as_str(), "/resource", fmt_u64(bi as u64).as_str()).as_str(), 0o600, sz, move || Vec::new());
            }
            bi += 1;
        }
        pi += 1;
    }
    // Live VirtIO status & features across both PCI & virtio-mmio transports
    let mut blk_i = 0usize;
    let mut net_i = 0usize;
    let vdevs = VIRTIO_DEVS.lock_irqsave().clone();
    let mut vdi: usize = 0;
    while vdi < vdevs.len()
        invariant 0 <= vdi <= vdevs@.len(),
        decreases vdevs@.len() - vdi,
    {
        let (ref vdp_r, ref vdrv_r, vid, fbits) = vdevs[vdi];
        let vdp = vdp_r.clone();
        let vdrv = vdrv_r.clone();
        let cur_blk_i = if vfs::vops::str_eq(vdrv.as_str(), "virtio_blk") { let r = blk_i; blk_i = blk_i.saturating_add(1); r } else { 0 };
        let cur_net_i = if vfs::vops::str_eq(vdrv.as_str(), "virtio_net") { let r = net_i; net_i = net_i.saturating_add(1); r } else { 0 };
        let dr_st = vdrv.clone();
        let dr_ft = vdrv;
        sys.text(fmt_concat2(vdp.as_str(), "/device").as_str(), move || fmt_0x_hex_width_nl(vid as u64, 4, false));
        sys.text(fmt_concat2(vdp.as_str(), "/vendor").as_str(), || String::from("0x554d4551\n"));
        sys.text(fmt_concat2(vdp.as_str(), "/modalias").as_str(), move || fmt_str_nl(fmt_virtio_modalias(vid).as_str()));
        sys.text(fmt_concat2(vdp.as_str(), "/status").as_str(), move || {
            let ds = dr_st.as_str();
            let st: u8 = if vfs::vops::str_eq(ds, "virtio_blk") {
                let list = crate::virtio_blk::disks();
                if cur_blk_i < list.len() { list[cur_blk_i].t.status() } else { 0x0f }
            } else if vfs::vops::str_eq(ds, "virtio_net") {
                let list = crate::virtio_net::devices();
                if cur_net_i < list.len() { list[cur_net_i].t.status() } else { 0x0f }
            } else if vfs::vops::str_eq(ds, "virtio_console") {
                match crate::virtio_console::get() { Some(x) => x.t.status(), None => 0x0f }
            } else if vfs::vops::str_eq(ds, "virtio_rng") {
                match crate::virtio_rng::get() { Some(x) => x.t.status(), None => 0x0f }
            } else if vfs::vops::str_eq(ds, "virtio_balloon") {
                match crate::virtio_balloon::get() { Some(x) => x.t.status(), None => 0x0f }
            } else {
                0x0f
            };
            fmt_0x_hex_width_nl(st as u64, 8, false)
        });
        sys.file(fmt_concat2(vdp.as_str(), "/features").as_str(), 0o444, move || {
            let df = dr_ft.as_str();
            let f: u64 = if vfs::vops::str_eq(df, "virtio_blk") {
                let list = crate::virtio_blk::disks();
                if cur_blk_i < list.len() { list[cur_blk_i].t.features.load() } else { fbits }
            } else if vfs::vops::str_eq(df, "virtio_net") {
                let list = crate::virtio_net::devices();
                if cur_net_i < list.len() { list[cur_net_i].feats } else { fbits }
            } else if vfs::vops::str_eq(df, "virtio_console") {
                match crate::virtio_console::get() { Some(x) => x.feats, None => fbits }
            } else if vfs::vops::str_eq(df, "virtio_rng") {
                match crate::virtio_rng::get() { Some(x) => x.t.features.load(), None => fbits }
            } else if vfs::vops::str_eq(df, "virtio_balloon") {
                match crate::virtio_balloon::get() { Some(x) => x.t.features.load(), None => fbits }
            } else {
                fbits
            };
            format_virtio_features(f)
        });
        vdi += 1;
    }
    crate::fw_cfg::populate_sysfs(&sys);
    crate::platform_devs::populate_sysfs(&sys);
    let fdt_blob = raw_fdt_bytes();
    let mut dt_done = false;
    if let Some(ref raw) = fdt_blob {
        if let Ok(ref f) = dt::Fdt::new(raw.as_slice()) {
            crate::devmodel::populate_devicetree(&sys, f, raw.as_slice());
            dt_done = true;
        }
    }
    if !dt_done {
        crate::efi::populate_sysfs(&sys);
        crate::acpi::populate_sysfs(&sys);
    }
    // Platform device ABI & standard runtime PM / power + waiting_for_supplier attributes
    let pm_attrs: [&str; 11] = [
        "runtime_active_time", "runtime_suspended_time",
        "wakeup_count", "wakeup_active", "wakeup_active_count", "wakeup_abort_count",
        "wakeup_expire_count", "wakeup_total_time_ms", "wakeup_max_time_ms", "wakeup_last_time_ms",
        "pm_qos_resume_latency_us",
    ];
    let dm_devs = crate::devmodel::snapshot_state().0;
    let mut dmi: usize = 0;
    while dmi < dm_devs.len()
        invariant 0 <= dmi <= dm_devs@.len(),
        decreases dm_devs@.len() - dmi,
    {
        let dev = &dm_devs[dmi];
        let dpb = dev.devpath.as_str().as_bytes();
        let skip = crate::devmodel::trim_leading_slashes_idx(dpb);
        let dp = str_sub_string(dpb, skip, dpb.len());
        if !dp.is_empty() {
            let dps = dp.as_str();
            sys.text(fmt_concat2(dps, "/waiting_for_supplier").as_str(), || String::from("0\n"));
            if dev.is_bus {
                sys.text(fmt_concat2(dps, "/numa_node").as_str(), || String::from("0\n"));
            }
            sys.rw(fmt_concat2(dps, "/power/control").as_str(), || String::from("auto\n"), |b: &[u8]| Ok(b.len()));
            sys.text(fmt_concat2(dps, "/power/runtime_status").as_str(), || String::from("active\n"));
            sys.rw(fmt_concat2(dps, "/power/autosuspend_delay_ms").as_str(), || String::from("-1\n"), |b: &[u8]| Ok(b.len()));
            let mut pai: usize = 0;
            while pai < 11
                invariant 0 <= pai <= 11usize,
                decreases 11usize - pai,
            {
                sys.text(fmt_concat3(dps, "/power/", pm_attrs[pai]).as_str(), || String::from("0\n"));
                pai += 1;
            }
            if vfs::vops::str_eq(dps, "devices/platform/9010000.pl031") {
                sys.rw(
                    fmt_concat2(dps, "/power/wakeup").as_str(),
                    || String::from(if PL031_WAKEUP_EN.load_relaxed() { "enabled\n" } else { "disabled\n" }),
                    |b: &[u8]| {
                        let t = crate::kexec_pm::trim_ascii_and_nul(b);
                        if vfs::vops::bytes_eq(t, b"enabled") {
                            PL031_WAKEUP_EN.store(true);
                            Ok(b.len())
                        } else if vfs::vops::bytes_eq(t, b"disabled") {
                            PL031_WAKEUP_EN.store(false);
                            Ok(b.len())
                        } else {
                            Err(vfs::errno::EINVAL)
                        }
                    },
                );
                sys.text(fmt_concat2(dps, "/msi_irqs/34").as_str(), || String::from("level\n"));
            } else {
                sys.rw(fmt_concat2(dps, "/power/wakeup").as_str(), || String::from("disabled\n"), |b: &[u8]| Ok(b.len()));
                if vfs::vops::str_eq(dps, "devices/platform/9000000.pl011") {
                    sys.text(fmt_concat2(dps, "/msi_irqs/33").as_str(), || String::from("level\n"));
                }
            }
        }
        dmi += 1;
    }
    let class_ino = sys_lookup_or0(&sys, sys.root(), "class");
    let bus_ino = sys_lookup_or0(&sys, sys.root(), "bus");
    let module_ino = sys_lookup_or0(&sys, sys.root(), "module");
    let block_ino = sys_lookup_or0(&sys, sys.root(), "block");
    let fs_ext4_ino = sys_lookup2_or0(&sys, "fs", "ext4");
    let dev_ino = sys_lookup_or0(&sys, sys.root(), "dev");
    let dev_block_ino = sys_lookup_or0(&sys, dev_ino, "block");
    let dev_char_ino = sys_lookup_or0(&sys, dev_ino, "char");
    let class_net_ino = sys_lookup_or0(&sys, class_ino, "net");
    let dev_virt_ino = sys_lookup2_or0(&sys, "devices", "virtual");
    let dev_virt_net_ino = sys_lookup_or0(&sys, dev_virt_ino, "net");
    let dev_virt_blk_ino = sys_lookup_or0(&sys, dev_virt_ino, "block");
    let mut dev_dirs: BTreeMap<Ino, String> = BTreeMap::new();
    let dm_devs2 = crate::devmodel::snapshot_state().0;
    let mut dmi2: usize = 0;
    while dmi2 < dm_devs2.len()
        invariant 0 <= dmi2 <= dm_devs2@.len(),
        decreases dm_devs2@.len() - dmi2,
    {
        let dp_str = dm_devs2[dmi2].devpath.clone();
        let mut cur = sys.root();
        let mut ok = true;
        let segs = str_split_byte(dp_str.as_str(), b'/');
        let mut sgi: usize = 0;
        while sgi < segs.len()
            invariant 0 <= sgi <= segs@.len(),
            decreases segs@.len() - sgi,
        {
            if !segs[sgi].is_empty() {
                if let Ok(next) = sys.lookup(cur, segs[sgi].as_str()) {
                    cur = next;
                } else {
                    ok = false;
                    break;
                }
            }
            sgi += 1;
        }
        if ok && cur != sys.root() {
            dev_dirs.insert(cur, dp_str);
        }
        dmi2 += 1;
    }
    vfs::FsHandle::new(Arc::new(SysFs {
        sb_id: vfs::alloc_sb_id(),
        base: sys,
        net,
        class_net_ino,
        dev_virt_net_ino,
        bus_ino,
        class_ino,
        module_ino,
        block_ino,
        dev_block_ino,
        dev_char_ino,
        dev_virt_blk_ino,
        fs_ext4_ino,
        dev_dirs,
        paths: SpinLock::new(&SYS_NET_CLASS, (BTreeMap::new(), BTreeMap::new(), 1)),
    }))
}

} // verus!
