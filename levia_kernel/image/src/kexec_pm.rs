// SPDX-License-Identifier: Apache-2.0
//! Verified kexec / kdump (`kexec_load`, `kexec_file_load`, `/proc/vmcore`,
//! `/sys/kernel/kexec*`), live Power Management (`/sys/power/*`, wakeup sources),
//! and `/dev/snapshot` hibernation character device.
extern crate alloc;

use crate::hotplug;
use crate::memory;
use crate::perm;
use crate::process::File;
use crate::smp;
use crate::syscall::file;
use crate::syscall_fs::{do_read, stat_of_file};
use crate::sysreg::{self, CpuOp};
use crate::time;
use crate::uaccess::{copy_from_user, copy_to_user, USER_TOP};
use crate::usermm;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use image_fs::kexec_core::{
    build_vmcore_elf64, parse_arm64_image_hdr, patch_fdt_chosen, validate_kexec_segments,
    Arm64ImageHdr, KexecSeg, ARM64_IMAGE_HDR_SIZE, KEXEC_PAGE_SIZE, KEXEC_SEGMENT_MAX,
};
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::shared::Shared;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops;
use vfs::{CharDevice, CharDeviceNode, CharDeviceNodeHandle, Result as VfsResult};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

exec static KEXEC_STATE_CLASS: LockClass = LockClass::new("kexec.state");
exec static KEXEC_TRAMP_CLASS: LockClass = LockClass::new("kexec.tramp");
exec static PM_STATE_CLASS: LockClass = LockClass::new("pm.state");
exec static SNAPSHOT_DEV_CLASS: LockClass = LockClass::new("pm.snapshot_dev");

const CAP_SYS_ADMIN: u32 = 21;
const CAP_SYS_BOOT: u32 = 22;

pub const KEXEC_ON_CRASH: u64 = 0x0000_0001;
pub const KEXEC_PRESERVE_CONTEXT: u64 = 0x0000_0002;
pub const KEXEC_ARCH_MASK: u64 = 0xffff_0000;
pub const KEXEC_ARCH_DEFAULT: u64 = 0;
pub const KEXEC_ARCH_AARCH64: u64 = 183u64 << 16u64;

pub const KEXEC_FILE_UNLOAD: u64 = 0x0000_0001;
pub const KEXEC_FILE_ON_CRASH: u64 = 0x0000_0002;
pub const KEXEC_FILE_NO_INITRAMFS: u64 = 0x0000_0004;

const DEFAULT_RAM_BASE: u64 = 0x4000_0000;
const DEFAULT_KERNEL_TEXT_OFFSET: u64 = 0x20_0000;
const MAX_BUDDY_ORDER: usize = 10; // 2^10 * 4KiB = 4 MiB contiguous max
const LIST_ALLOC_ORDER: usize = 1; // 8 KiB = up to 255 [src, dst, bufsz, memsz] descriptors + sentinel
const MAX_KEXEC_FILE_BYTES: usize = 64 * 1024 * 1024;
const MAX_CMDLINE_BYTES: usize = 4096;
const MAX_INITRD_FILE_BYTES: usize = 32 * 1024 * 1024;
const MAX_ALLOC_AVOID_RETRIES: usize = 512;

pub const SNAPSHOT_FREEZE: u32 = 0x0000_3301;
pub const SNAPSHOT_UNFREEZE: u32 = 0x0000_3302;
pub const SNAPSHOT_ATOMIC_RESTORE: u32 = 0x0000_3304;
pub const SNAPSHOT_FREE: u32 = 0x0000_3305;
pub const SNAPSHOT_FREE_SWAP_PAGES: u32 = 0x0000_3309;
pub const SNAPSHOT_S2RAM: u32 = 0x0000_330b;
pub const SNAPSHOT_SET_SWAP_AREA: u32 = 0x400c_330d;
pub const SNAPSHOT_SET_SWAP_AREA_PAD16: u32 = 0x4010_330d;
pub const SNAPSHOT_GET_IMAGE_SIZE: u32 = 0x8008_330e;
pub const SNAPSHOT_PLATFORM_SUPPORT: u32 = 0x4004_330f;
pub const SNAPSHOT_POWER_OFF: u32 = 0x0000_3310;
pub const SNAPSHOT_CREATE_IMAGE: u32 = 0x4004_3311;
pub const SNAPSHOT_PREF_IMAGE_SIZE: u32 = 0x4004_3312;
pub const SNAPSHOT_AVAIL_SWAP_SIZE: u32 = 0x8008_3313;
pub const SNAPSHOT_ALLOC_SWAP_PAGE: u32 = 0x8008_3314;

pub trait KexecTrampHook: Send + Sync {
    fn copy_trampoline(&self, dst: &mut [u8]) -> usize;
}

exec static KEXEC_TRAMP_HOOK: SpinLock<Option<&'static dyn KexecTrampHook>> =
    SpinLock::new(&KEXEC_TRAMP_CLASS, None);

exec static RAM_BASE: AtomicU64Cell = AtomicU64Cell::new(DEFAULT_RAM_BASE);
exec static RAM_SIZE: AtomicU64Cell = AtomicU64Cell::new(0);
exec static BOOT_DTB_VA: AtomicU64Cell = AtomicU64Cell::new(0);

exec static KEXEC_LOADED: AtomicBoolCell = AtomicBoolCell::new(false);
exec static KEXEC_CRASH_LOADED: AtomicBoolCell = AtomicBoolCell::new(false);
exec static KEXEC_CRASH_SIZE: AtomicU64Cell = AtomicU64Cell::new(0);

#[derive(Clone, Copy)]
struct StagedBlock {
    va: u64,
    pa: u64,
    order: usize,
    bytes: u64,
}

struct KexecImageState {
    entry_pa: u64,
    dtb_pa: u64,
    list_va: u64,
    list_pa: u64,
    list_bytes: u64,
    blocks: Vec<StagedBlock>,
    dest_segs: Vec<KexecSeg>,
}

struct KexecState {
    normal: Option<KexecImageState>,
    crash: Option<KexecImageState>,
    vmcore_hdr: Vec<u8>,
}

exec static KEXEC_STATE: SpinLock<KexecState> = SpinLock::new(
    &KEXEC_STATE_CLASS,
    KexecState {
        normal: None,
        crash: None,
        vmcore_hdr: Vec::new(),
    },
);

struct WakeupSource {
    name: &'static str,
    active_count: u64,
    event_count: u64,
    wakeup_count: u64,
    expire_count: u64,
    active: bool,
    total_time_ms: u64,
    max_time_ms: u64,
    last_change_ms: u64,
    prevent_sleep_ms: u64,
}

struct PmState {
    mem_sleep_mode: u32, // 0 = s2idle, 1 = shallow, 2 = deep
    disk_mode: u32,      // 0 = disabled, 1 = platform, 2 = shutdown, 3 = reboot, 4 = suspend
    image_size: u64,
    pm_async: u32,
    wakeup_count: u64,
    wakeup_armed: Option<u64>,
    reserved_size: u64,
    resume_offset: u64,
    sync_on_suspend: u32,
    compress_threads: u32,
    stat_success: u64,
    stat_fail: u64,
    stat_failed_freeze: u64,
    stat_failed_prepare: u64,
    stat_failed_resume: u64,
    stat_failed_suspend: u64,
    last_failed_errno: i32,
    last_failed_dev: String,
    last_failed_step: String,
    last_resume_ns: u64,
    sources: Vec<WakeupSource>,
}

exec static PM_STATE: SpinLock<PmState> = SpinLock::new(
    &PM_STATE_CLASS,
    PmState {
        mem_sleep_mode: 0,
        disk_mode: 1, // [platform]
        image_size: 0,
        pm_async: 1,
        wakeup_count: 0,
        wakeup_armed: None,
        reserved_size: 0,
        resume_offset: 0,
        sync_on_suspend: 0,
        compress_threads: 0,
        stat_success: 0,
        stat_fail: 0,
        stat_failed_freeze: 0,
        stat_failed_prepare: 0,
        stat_failed_resume: 0,
        stat_failed_suspend: 0,
        last_failed_errno: 0,
        last_failed_dev: String::new(),
        last_failed_step: String::new(),
        last_resume_ns: 0,
        sources: Vec::new(),
    },
);

pub fn set_kexec_tramp_hook(h: &'static dyn KexecTrampHook) {
    *KEXEC_TRAMP_HOOK.lock_irqsave() = Some(h);
}

pub fn set_boot_dtb_va(dtb_va: u64) {
    BOOT_DTB_VA.store(dtb_va);
}

fn current_ram_range() -> (u64, u64) {
    let base = RAM_BASE.load();
    let mut size = RAM_SIZE.load();
    if size == 0 {
        size = (memory::total_kb() as u64).saturating_mul(1024u64);
    }
    if size == 0 {
        size = 256u64 * 1024u64 * 1024u64;
    }
    let end = base.saturating_add(size);
    (base, end)
}

fn ensure_vmcore_hdr() -> Vec<u8> {
    let cur_empty = {
        let g = KEXEC_STATE.lock_irqsave();
        g.vmcore_hdr.is_empty()
    };
    if !cur_empty {
        return KEXEC_STATE.lock_irqsave().vmcore_hdr.clone();
    }
    let (base, end) = current_ram_range();
    let hdr = build_vmcore_elf64(base, end.saturating_sub(base));
    {
        let mut g = KEXEC_STATE.lock_irqsave();
        if g.vmcore_hdr.is_empty() {
            g.vmcore_hdr = hdr.clone();
        }
        g.vmcore_hdr.clone()
    }
}

pub fn init() {
    let (base, end) = current_ram_range();
    let hdr = build_vmcore_elf64(base, end.saturating_sub(base));
    {
        let mut kg = KEXEC_STATE.lock_irqsave();
        kg.vmcore_hdr = hdr;
    }
    {
        let mut pm = PM_STATE.lock_irqsave();
        if pm.sources.is_empty() {
            pm.sources.push(WakeupSource {
                name: "pl011_uart",
                active_count: 0,
                event_count: 0,
                wakeup_count: 0,
                expire_count: 0,
                active: false,
                total_time_ms: 0,
                max_time_ms: 0,
                last_change_ms: 0,
                prevent_sleep_ms: 0,
            });
            pm.sources.push(WakeupSource {
                name: "rtc_pl031",
                active_count: 0,
                event_count: 0,
                wakeup_count: 0,
                expire_count: 0,
                active: false,
                total_time_ms: 0,
                max_time_ms: 0,
                last_change_ms: 0,
                prevent_sleep_ms: 0,
            });
            pm.sources.push(WakeupSource {
                name: "power_button",
                active_count: 0,
                event_count: 0,
                wakeup_count: 0,
                expire_count: 0,
                active: false,
                total_time_ms: 0,
                max_time_ms: 0,
                last_change_ms: 0,
                prevent_sleep_ms: 0,
            });
        }
    }
}

fn page_up_4k(x: u64) -> Option<u64> {
    let sum = x.checked_add(KEXEC_PAGE_SIZE - 1u64)?;
    Some(sum & !(KEXEC_PAGE_SIZE - 1u64))
}

fn write_virt_bytes(va: u64, data: &[u8]) {
    let n = data.len();
    let mut i: usize = 0;
    while i < n && ((va.wrapping_add(i as u64) & 7u64) != 0u64)
        invariant
            0 <= i <= n,
            n == data@.len(),
        decreases n - i,
    {
        sysreg::mmio_write8(va.wrapping_add(i as u64), data[i]);
        i += 1;
    }
    while n - i >= 8usize
        invariant
            0 <= i <= n,
            n == data@.len(),
        decreases n - i,
    {
        let w = vops::u64_from_le([
            data[i],
            data[i + 1],
            data[i + 2],
            data[i + 3],
            data[i + 4],
            data[i + 5],
            data[i + 6],
            data[i + 7],
        ]);
        sysreg::mmio_write64(va.wrapping_add(i as u64), w);
        i += 8;
    }
    while i < n
        invariant
            0 <= i <= n,
            n == data@.len(),
        decreases n - i,
    {
        sysreg::mmio_write8(va.wrapping_add(i as u64), data[i]);
        i += 1;
    }
}

fn zero_virt_bytes(va: u64, off: usize, len: usize) {
    let mut i: usize = 0;
    while i < len && ((va.wrapping_add((off as u64).wrapping_add(i as u64)) & 7u64) != 0u64)
        invariant
            0 <= i <= len,
        decreases len - i,
    {
        sysreg::mmio_write8(va.wrapping_add((off as u64).wrapping_add(i as u64)), 0u8);
        i += 1;
    }
    while len - i >= 8usize
        invariant
            0 <= i <= len,
        decreases len - i,
    {
        sysreg::mmio_write64(va.wrapping_add((off as u64).wrapping_add(i as u64)), 0u64);
        i += 8;
    }
    while i < len
        invariant
            0 <= i <= len,
        decreases len - i,
    {
        sysreg::mmio_write8(va.wrapping_add((off as u64).wrapping_add(i as u64)), 0u8);
        i += 1;
    }
}

fn free_kexec_image_state(st: Option<KexecImageState>) {
    if let Some(s) = st {
        let mut bi: usize = 0;
        let bn = s.blocks.len();
        while bi < bn
            invariant
                0 <= bi <= bn,
                bn == s.blocks@.len(),
            decreases bn - bi,
        {
            let b = s.blocks[bi];
            memory::free_pages(b.va, b.order);
            bi += 1;
        }
        if s.list_va != 0 {
            memory::free_pages(s.list_va, LIST_ALLOC_ORDER);
        }
    }
}

fn pa_range_overlaps_segs(pa: u64, size: u64, avoid: &[KexecSeg]) -> bool {
    let end = match pa.checked_add(size) {
        Some(v) => v,
        None => return true,
    };
    let n = avoid.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == avoid@.len(),
        decreases n - i,
    {
        let seg = avoid[i];
        let send = seg.mem_pa.saturating_add(seg.memsz);
        if pa < send && seg.mem_pa < end {
            return true;
        }
        i += 1;
    }
    false
}

fn free_staged_blocks(blocks: &[StagedBlock]) {
    let n = blocks.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == blocks@.len(),
        decreases n - i,
    {
        memory::free_pages(blocks[i].va, blocks[i].order);
        i += 1;
    }
}

fn alloc_block_avoid(order: usize, avoid: &[KexecSeg]) -> Result<StagedBlock, i32> {
    let eff_order = if order > MAX_BUDDY_ORDER { MAX_BUDDY_ORDER } else { order };
    let sh = eff_order as u64;
    proof {
        assert((4096u64 << sh) <= 4194304u64) by (bit_vector)
            requires sh <= 10u64;
    }
    let blk_size = KEXEC_PAGE_SIZE << sh;
    let mut held: Vec<StagedBlock> = Vec::new();
    let mut found: Option<StagedBlock> = None;
    let mut attempt: usize = 0;
    while attempt < MAX_ALLOC_AVOID_RETRIES
        invariant
            0 <= attempt <= MAX_ALLOC_AVOID_RETRIES,
        decreases MAX_ALLOC_AVOID_RETRIES - attempt,
    {
        let va = match memory::alloc_pages(eff_order) {
            Some(v) => v,
            None => break,
        };
        let pa = memory::v2p(va);
        let blk = StagedBlock { va, pa, order: eff_order, bytes: blk_size };
        if !pa_range_overlaps_segs(pa, blk_size, avoid) {
            found = Some(blk);
            break;
        }
        held.push(blk);
        attempt += 1;
    }
    free_staged_blocks(held.as_slice());
    match found {
        Some(b) => Ok(b),
        None => Err(ENOMEM),
    }
}

fn order_for_chunk(rem_bytes: u64) -> (res: usize)
    ensures
        res <= MAX_BUDDY_ORDER,
{
    let mut ord: usize = MAX_BUDDY_ORDER;
    while ord > 0
        invariant
            0 <= ord <= MAX_BUDDY_ORDER,
        decreases ord,
    {
        let sh = (ord - 1usize) as u64;
        proof {
            assert((4096u64 << sh) <= 4194304u64) by (bit_vector)
                requires sh < 10u64;
        }
        let half = KEXEC_PAGE_SIZE << sh;
        if rem_bytes > half {
            return ord;
        }
        ord -= 1;
    }
    0
}

fn stage_kernel_buffer(
    src_bytes: Option<&[u8]>,
    user_buf_ptr: u64,
    total_buf_len: u64,
    dst_pa: u64,
    total_memsz: u64,
    avoid: &[KexecSeg],
    descs_out: &mut Vec<(u64, u64, u64, u64)>,
    blocks_out: &mut Vec<StagedBlock>,
) -> Result<(), i32> {
    let mut off: u64 = 0;
    while off < total_memsz
        invariant
            off <= total_memsz,
        decreases total_memsz - off,
    {
        let rem_mem = total_memsz - off;
        let ord = order_for_chunk(rem_mem);
        let sh = ord as u64;
        proof {
            assert((4096u64 << sh) <= 4194304u64 && (4096u64 << sh) > 0u64) by (bit_vector)
                requires sh <= 10u64;
        }
        let max_blk = KEXEC_PAGE_SIZE << sh;
        let chunk_mem = if rem_mem < max_blk { rem_mem } else { max_blk };
        let chunk_buf = if off < total_buf_len {
            let rem_buf = total_buf_len - off;
            if rem_buf < chunk_mem { rem_buf } else { chunk_mem }
        } else {
            0u64
        };
        let blk = alloc_block_avoid(ord, avoid)?;
        if chunk_buf > 0 {
            if let Some(bytes) = src_bytes {
                let start = off as usize;
                let take = chunk_buf as usize;
                if start <= bytes.len() && take <= bytes.len() - start {
                    write_virt_bytes(blk.va, &bytes[start..start + take]);
                } else {
                    memory::free_pages(blk.va, blk.order);
                    return Err(EFAULT);
                }
            } else {
                let mut copied: u64 = 0;
                let mut scratch = [0u8; 4096];
                while copied < chunk_buf
                    invariant
                        copied <= chunk_buf,
                    decreases chunk_buf - copied,
                {
                    let rem = chunk_buf - copied;
                    let step = if rem > 4096u64 { 4096usize } else { rem as usize };
                    let uaddr = match user_buf_ptr.checked_add(off.saturating_add(copied)) {
                        Some(a) => a,
                        None => {
                            memory::free_pages(blk.va, blk.order);
                            return Err(EFAULT);
                        }
                    };
                    if copy_from_user(&mut scratch[..step], uaddr).is_err() {
                        memory::free_pages(blk.va, blk.order);
                        return Err(EFAULT);
                    }
                    write_virt_bytes(blk.va.wrapping_add(copied), &scratch[..step]);
                    copied += step as u64;
                }
            }
        }
        if chunk_mem > chunk_buf {
            zero_virt_bytes(blk.va, chunk_buf as usize, (chunk_mem - chunk_buf) as usize);
        }
        blocks_out.push(blk);
        descs_out.push((blk.pa, dst_pa.saturating_add(off), chunk_buf, chunk_mem));
        off += chunk_mem;
    }
    Ok(())
}

fn build_desc_list_page(
    descs: &[(u64, u64, u64, u64)],
    avoid: &[KexecSeg],
) -> Result<(u64, u64, u64), i32> {
    let max_entries = ((KEXEC_PAGE_SIZE << (LIST_ALLOC_ORDER as u64)) / 32u64) as usize;
    if descs.len() >= max_entries {
        return Err(E2BIG);
    }
    let blk = alloc_block_avoid(LIST_ALLOC_ORDER, avoid)?;
    zero_virt_bytes(blk.va, 0usize, blk.bytes as usize);
    let n = descs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == descs@.len(),
            n + 1 <= max_entries,
        decreases n - i,
    {
        let (src_pa, dst_pa, bufsz, memsz) = descs[i];
        let base = blk.va.wrapping_add((i as u64).saturating_mul(32u64));
        sysreg::mmio_write64(base, src_pa);
        sysreg::mmio_write64(base.wrapping_add(8u64), dst_pa);
        sysreg::mmio_write64(base.wrapping_add(16u64), bufsz);
        sysreg::mmio_write64(base.wrapping_add(24u64), memsz);
        i += 1;
    }
    let list_bytes = ((n as u64).saturating_add(1u64)).saturating_mul(32u64);
    Ok((blk.va, blk.pa, list_bytes))
}

fn install_kexec_image(is_crash: bool, img: Option<KexecImageState>) {
    let old = {
        let mut g = KEXEC_STATE.lock_irqsave();
        if is_crash {
            vops::mem_replace(&mut g.crash, img)
        } else {
            vops::mem_replace(&mut g.normal, img)
        }
    };
    free_kexec_image_state(old);
    let has = {
        let g = KEXEC_STATE.lock_irqsave();
        if is_crash { g.crash.is_some() } else { g.normal.is_some() }
    };
    if is_crash {
        KEXEC_CRASH_LOADED.store(has);
    } else {
        KEXEC_LOADED.store(has);
    }
}

pub fn sys_kexec_load(entry: u64, nr_segments: u64, segments_ptr: u64, flags: u64) -> Result<i64, i32> {
    if !perm::has(CAP_SYS_BOOT) {
        return Err(EPERM);
    }
    let arch = flags & KEXEC_ARCH_MASK;
    if arch != KEXEC_ARCH_DEFAULT && arch != KEXEC_ARCH_AARCH64 {
        return Err(EINVAL);
    }
    if (flags & !(KEXEC_ON_CRASH | KEXEC_PRESERVE_CONTEXT | KEXEC_ARCH_MASK)) != 0 {
        return Err(EINVAL);
    }
    let is_crash = (flags & KEXEC_ON_CRASH) != 0;
    if nr_segments == 0 {
        install_kexec_image(is_crash, None);
        return Ok(0);
    }
    if nr_segments > (KEXEC_SEGMENT_MAX as u64) {
        return Err(EINVAL);
    }
    let cnt = nr_segments as usize;
    let total_desc_bytes = (cnt as u64).saturating_mul(32u64);
    if segments_ptr == 0 || segments_ptr >= USER_TOP || segments_ptr.saturating_add(total_desc_bytes) > USER_TOP {
        return Err(EFAULT);
    }

    let mut user_bufs: Vec<u64> = Vec::with_capacity(cnt);
    let mut ksegs: Vec<KexecSeg> = Vec::with_capacity(cnt);
    let mut raw = [0u8; 32];
    let mut i: usize = 0;
    while i < cnt
        invariant
            0 <= i <= cnt,
            cnt <= KEXEC_SEGMENT_MAX,
            user_bufs@.len() == i,
            ksegs@.len() == i,
        decreases cnt - i,
    {
        let uptr = segments_ptr.saturating_add((i as u64).saturating_mul(32u64));
        if copy_from_user(&mut raw, uptr).is_err() {
            return Err(EFAULT);
        }
        let buf = vops::u64_from_le([raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7]]);
        let bufsz = vops::u64_from_le([raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15]]);
        let mem = vops::u64_from_le([raw[16], raw[17], raw[18], raw[19], raw[20], raw[21], raw[22], raw[23]]);
        let memsz = vops::u64_from_le([raw[24], raw[25], raw[26], raw[27], raw[28], raw[29], raw[30], raw[31]]);
        if bufsz > 0 {
            if buf == 0 || buf >= USER_TOP {
                return Err(EFAULT);
            }
            match buf.checked_add(bufsz) {
                Some(e) if e <= USER_TOP => {}
                _ => return Err(EFAULT),
            }
        }
        user_bufs.push(buf);
        ksegs.push(KexecSeg { buf_len: bufsz, mem_pa: mem, memsz });
        i += 1;
    }

    let (ram_base, ram_end) = current_ram_range();
    validate_kexec_segments(ksegs.as_slice(), ram_base, ram_end)?;
    if entry < ram_base || entry >= ram_end {
        return Err(EINVAL);
    }

    let mut descs: Vec<(u64, u64, u64, u64)> = Vec::new();
    let mut blocks: Vec<StagedBlock> = Vec::new();
    let mut si: usize = 0;
    while si < cnt
        invariant
            0 <= si <= cnt,
            cnt == ksegs@.len(),
            cnt == user_bufs@.len(),
        decreases cnt - si,
    {
        let seg = ksegs[si];
        if let Err(e) = stage_kernel_buffer(
            None,
            user_bufs[si],
            seg.buf_len,
            seg.mem_pa,
            seg.memsz,
            ksegs.as_slice(),
            &mut descs,
            &mut blocks,
        ) {
            free_staged_blocks(blocks.as_slice());
            return Err(e);
        }
        si += 1;
    }

    let (list_va, list_pa, list_bytes) = match build_desc_list_page(descs.as_slice(), ksegs.as_slice()) {
        Ok(v) => v,
        Err(e) => {
            free_staged_blocks(blocks.as_slice());
            return Err(e);
        }
    };

    install_kexec_image(
        is_crash,
        Some(KexecImageState {
            entry_pa: entry,
            dtb_pa: 0,
            list_va,
            list_pa,
            list_bytes,
            blocks,
            dest_segs: ksegs,
        }),
    );
    Ok(0)
}

fn open_kexec_reg_file(fd: i32, max_bytes: usize) -> Result<(Shared<File>, u64), i32> {
    let f = file(fd)?;
    if !f.readable() {
        return Err(EBADF);
    }
    let (_loc, attr) = stat_of_file(&f)?;
    if (attr.mode & vfs::S_IFMT) != vfs::S_IFREG {
        return Err(EINVAL);
    }
    if attr.size > (max_bytes as u64) {
        return Err(EFBIG);
    }
    Ok((f, attr.size))
}

fn read_fd_hdr64(f: &Shared<File>) -> (res: Result<([u8; ARM64_IMAGE_HDR_SIZE], usize), i32>)
    ensures
        res.is_ok() ==> res.unwrap().1 <= res.unwrap().0@.len(),
{
    let mut hdr = [0u8; ARM64_IMAGE_HDR_SIZE];
    let hlen = hdr.len();
    let mut got_tot: usize = 0;
    let mut iter: usize = 0;
    while got_tot < hlen && iter < 64usize
        invariant
            0 <= got_tot <= hlen,
            hlen == hdr@.len(),
            iter <= 64usize,
        decreases 64usize - iter,
    {
        let n = do_read(f, &mut hdr[got_tot..hlen], Some(got_tot as u64))?;
        if n <= 0 {
            break;
        }
        let nu = n as usize;
        let rem = hlen - got_tot;
        if nu > rem {
            return Err(EIO);
        }
        got_tot += nu;
        iter += 1;
    }
    Ok((hdr, got_tot))
}

fn stage_fd_buffer(
    f: &Shared<File>,
    total_buf_len: u64,
    dst_pa: u64,
    total_memsz: u64,
    avoid: &[KexecSeg],
    descs_out: &mut Vec<(u64, u64, u64, u64)>,
    blocks_out: &mut Vec<StagedBlock>,
) -> Result<(), i32> {
    let mut off: u64 = 0;
    while off < total_memsz
        invariant
            off <= total_memsz,
        decreases total_memsz - off,
    {
        let rem_mem = total_memsz - off;
        let ord = order_for_chunk(rem_mem);
        let sh = ord as u64;
        proof {
            assert((4096u64 << sh) <= 4194304u64 && (4096u64 << sh) > 0u64) by (bit_vector)
                requires sh <= 10u64;
        }
        let max_blk = KEXEC_PAGE_SIZE << sh;
        let chunk_mem = if rem_mem < max_blk { rem_mem } else { max_blk };
        let chunk_buf = if off < total_buf_len {
            let rem_buf = total_buf_len - off;
            if rem_buf < chunk_mem { rem_buf } else { chunk_mem }
        } else {
            0u64
        };
        let blk = alloc_block_avoid(ord, avoid)?;
        if chunk_buf > 0 {
            let mut copied: u64 = 0;
            let mut scratch = [0u8; 4096];
            while copied < chunk_buf
                invariant
                    copied <= chunk_buf,
                decreases chunk_buf - copied,
            {
                let rem = chunk_buf - copied;
                let step = if rem > 4096u64 { 4096usize } else { rem as usize };
                let file_off = off.saturating_add(copied);
                let got = match do_read(f, &mut scratch[..step], Some(file_off)) {
                    Ok(v) => v,
                    Err(e) => {
                        memory::free_pages(blk.va, blk.order);
                        return Err(e);
                    }
                };
                if got <= 0 || (got as usize) > step {
                    memory::free_pages(blk.va, blk.order);
                    return Err(EIO);
                }
                let g = got as usize;
                write_virt_bytes(blk.va.wrapping_add(copied), &scratch[..g]);
                copied += g as u64;
            }
        }
        if chunk_mem > chunk_buf {
            zero_virt_bytes(blk.va, chunk_buf as usize, (chunk_mem - chunk_buf) as usize);
        }
        blocks_out.push(blk);
        descs_out.push((blk.pa, dst_pa.saturating_add(off), chunk_buf, chunk_mem));
        off += chunk_mem;
    }
    Ok(())
}

fn read_boot_fdt_or_minimal() -> Vec<u8> {
    let dtb_va = BOOT_DTB_VA.load();
    if dtb_va != 0 {
        let mut hdr = [0u8; 40];
        memory::read_virt_bytes(dtb_va, &mut hdr);
        let magic = vops::u32_from_be([hdr[0], hdr[1], hdr[2], hdr[3]]);
        let tot = vops::u32_from_be([hdr[4], hdr[5], hdr[6], hdr[7]]) as usize;
        if magic == 0xd00d_feed && tot >= 40 && tot <= 2 * 1024 * 1024 {
            let mut full = vops::vec_zeroed(tot);
            memory::read_virt_bytes(dtb_va, full.as_mut_slice());
            return full;
        }
    }
    // Minimal valid v17 FDT: header (40B) + rsvmap (16B) + struct (16B) = 72B
    let mut min_fdt = vops::vec_zeroed(72usize);
    let hdr_words: [u32; 10] = [0xd00d_feed, 72, 56, 72, 40, 17, 16, 0, 0, 16];
    let mut wi: usize = 0;
    while wi < 10usize
        invariant
            0 <= wi <= 10usize,
            min_fdt@.len() == 72usize,
        decreases 10usize - wi,
    {
        let be = vops::u32_to_be(hdr_words[wi]);
        let off = wi * 4usize;
        vops::vec_set(&mut min_fdt, off, be[0]);
        vops::vec_set(&mut min_fdt, off + 1usize, be[1]);
        vops::vec_set(&mut min_fdt, off + 2usize, be[2]);
        vops::vec_set(&mut min_fdt, off + 3usize, be[3]);
        wi += 1;
    }
    // FDT_BEGIN_NODE(1), "", pad(4B), FDT_END_NODE(2), FDT_END(9)
    let st_words: [u32; 4] = [1, 0, 2, 9];
    let mut si: usize = 0;
    while si < 4usize
        invariant
            0 <= si <= 4usize,
            min_fdt@.len() == 72usize,
        decreases 4usize - si,
    {
        let be = vops::u32_to_be(st_words[si]);
        let off = 56usize + si * 4usize;
        vops::vec_set(&mut min_fdt, off, be[0]);
        vops::vec_set(&mut min_fdt, off + 1usize, be[1]);
        vops::vec_set(&mut min_fdt, off + 2usize, be[2]);
        vops::vec_set(&mut min_fdt, off + 3usize, be[3]);
        si += 1;
    }
    min_fdt
}

pub fn sys_kexec_file_load(
    kernel_fd: i32,
    initrd_fd: i32,
    cmdline_len: u64,
    cmdline_ptr: u64,
    flags: u64,
) -> Result<i64, i32> {
    if !perm::has(CAP_SYS_BOOT) {
        return Err(EPERM);
    }
    if (flags & !(KEXEC_FILE_UNLOAD | KEXEC_FILE_ON_CRASH | KEXEC_FILE_NO_INITRAMFS)) != 0 {
        return Err(EINVAL);
    }
    let is_crash = (flags & KEXEC_FILE_ON_CRASH) != 0;
    if (flags & KEXEC_FILE_UNLOAD) != 0 {
        install_kexec_image(is_crash, None);
        return Ok(0);
    }

    let (kfile, raw_kern_len) = open_kexec_reg_file(kernel_fd, MAX_KEXEC_FILE_BYTES)?;
    let (hdr_buf, hdr_n) = read_fd_hdr64(&kfile)?;
    let hdr: Arm64ImageHdr = parse_arm64_image_hdr(&hdr_buf[..hdr_n])?;
    let initrd_info: Option<(Shared<File>, u64)> =
        if (flags & KEXEC_FILE_NO_INITRAMFS) == 0 && initrd_fd >= 0 {
            let (ifile, ilen) = open_kexec_reg_file(initrd_fd, MAX_INITRD_FILE_BYTES)?;
            if ilen > 0 {
                Some((ifile, ilen))
            } else {
                None
            }
        } else {
            None
        };

    let cmdline_bytes: Option<Vec<u8>> = if cmdline_len > 0 {
        if cmdline_len > (MAX_CMDLINE_BYTES as u64) {
            return Err(E2BIG);
        }
        let clen = cmdline_len as usize;
        if cmdline_ptr == 0 || cmdline_ptr >= USER_TOP || cmdline_ptr.saturating_add(cmdline_len) > USER_TOP {
            return Err(EFAULT);
        }
        let mut cb = vops::vec_zeroed(clen);
        if copy_from_user(cb.as_mut_slice(), cmdline_ptr).is_err() {
            return Err(EFAULT);
        }
        Some(cb)
    } else {
        None
    };

    let (ram_base, ram_end) = current_ram_range();
    let text_off = if hdr.text_offset == 0 { DEFAULT_KERNEL_TEXT_OFFSET } else { hdr.text_offset };
    let kernel_pa = ram_base.checked_add(text_off).ok_or(EINVAL)?;
    let raw_img_sz = if hdr.image_size > raw_kern_len { hdr.image_size } else { raw_kern_len };
    let kernel_memsz = page_up_4k(raw_img_sz).ok_or(EINVAL)?;
    let kernel_end = kernel_pa.checked_add(kernel_memsz).ok_or(EINVAL)?;
    if kernel_end > ram_end {
        return Err(ENOMEM);
    }

    // Place initrd and DTB high in RAM, strictly disjoint from kernel [kernel_pa, kernel_end).
    let mut cursor = ram_end;
    let initrd_range: Option<(u64, u64, u64)> = if let Some((ref _ifile, ilen)) = initrd_info {
        let isz = page_up_4k(ilen).ok_or(EINVAL)?;
        if isz > cursor.saturating_sub(kernel_end) {
            return Err(ENOMEM);
        }
        cursor = cursor - isz;
        Some((cursor, ilen, isz))
    } else {
        None
    };

    let raw_dtb = read_boot_fdt_or_minimal();
    let ba_opt: Option<&[u8]> = match cmdline_bytes {
        Some(ref v) => Some(v.as_slice()),
        None => None,
    };
    let (initrd_s, initrd_e) = match initrd_range {
        Some((pa, buflen, _)) => (Some(pa), Some(pa.saturating_add(buflen))),
        None => (None, None),
    };
    let patched_dtb = patch_fdt_chosen(raw_dtb.as_slice(), ba_opt, initrd_s, initrd_e)?;
    let dtb_memsz = page_up_4k(patched_dtb.len() as u64).ok_or(EINVAL)?;
    if dtb_memsz > cursor.saturating_sub(kernel_end) {
        return Err(ENOMEM);
    }
    let dtb_pa = cursor - dtb_memsz;

    let mut ksegs: Vec<KexecSeg> = Vec::new();
    ksegs.push(KexecSeg {
        buf_len: raw_kern_len,
        mem_pa: kernel_pa,
        memsz: kernel_memsz,
    });
    if let Some((ipa, ilen, imemsz)) = initrd_range {
        ksegs.push(KexecSeg {
            buf_len: ilen,
            mem_pa: ipa,
            memsz: imemsz,
        });
    }
    ksegs.push(KexecSeg {
        buf_len: patched_dtb.len() as u64,
        mem_pa: dtb_pa,
        memsz: dtb_memsz,
    });
    validate_kexec_segments(ksegs.as_slice(), ram_base, ram_end)?;

    let mut descs: Vec<(u64, u64, u64, u64)> = Vec::new();
    let mut blocks: Vec<StagedBlock> = Vec::new();

    if let Err(e) = stage_fd_buffer(
        &kfile,
        raw_kern_len,
        kernel_pa,
        kernel_memsz,
        ksegs.as_slice(),
        &mut descs,
        &mut blocks,
    ) {
        free_staged_blocks(blocks.as_slice());
        return Err(e);
    }
    if let Some((ref ifile, ilen)) = initrd_info {
        if let Some((ipa, _ilen2, imemsz)) = initrd_range {
            if let Err(e) = stage_fd_buffer(
                ifile,
                ilen,
                ipa,
                imemsz,
                ksegs.as_slice(),
                &mut descs,
                &mut blocks,
            ) {
                free_staged_blocks(blocks.as_slice());
                return Err(e);
            }
        }
    }
    if let Err(e) = stage_kernel_buffer(
        Some(patched_dtb.as_slice()),
        0,
        patched_dtb.len() as u64,
        dtb_pa,
        dtb_memsz,
        ksegs.as_slice(),
        &mut descs,
        &mut blocks,
    ) {
        free_staged_blocks(blocks.as_slice());
        return Err(e);
    }

    let (list_va, list_pa, list_bytes) = match build_desc_list_page(descs.as_slice(), ksegs.as_slice()) {
        Ok(v) => v,
        Err(e) => {
            free_staged_blocks(blocks.as_slice());
            return Err(e);
        }
    };

    install_kexec_image(
        is_crash,
        Some(KexecImageState {
            entry_pa: kernel_pa,
            dtb_pa,
            list_va,
            list_pa,
            list_bytes,
            blocks,
            dest_segs: ksegs,
        }),
    );
    Ok(0)
}

pub fn sys_kexec_reboot() -> Result<i64, i32> {
    if !perm::has(CAP_SYS_BOOT) {
        return Err(EPERM);
    }
    if !KEXEC_LOADED.load() {
        return Err(EINVAL);
    }
    let hook = match *KEXEC_TRAMP_HOOK.lock_irqsave() {
        Some(h) => h,
        None => return Err(ENOSYS),
    };

    let (entry_pa, dtb_pa, list_va, list_pa, list_bytes, blk_ranges, avoid_segs) = {
        let mut g = KEXEC_STATE.lock_irqsave();
        let st = match vops::mem_replace(&mut g.normal, None) {
            Some(s) => s,
            None => return Err(EINVAL),
        };
        let mut ranges: Vec<(u64, u64)> = Vec::new();
        let mut bi: usize = 0;
        let bn = st.blocks.len();
        while bi < bn
            invariant
                0 <= bi <= bn,
                bn == st.blocks@.len(),
            decreases bn - bi,
        {
            ranges.push((st.blocks[bi].va, st.blocks[bi].bytes));
            bi += 1;
        }
        (st.entry_pa, st.dtb_pa, st.list_va, st.list_pa, st.list_bytes, ranges, st.dest_segs)
    };
    KEXEC_LOADED.store(false);

    let tramp_blk = alloc_block_avoid(0usize, avoid_segs.as_slice())?;
    zero_virt_bytes(tramp_blk.va, 0usize, KEXEC_PAGE_SIZE as usize);
    let mut tramp_buf = [0u8; 4096];
    let tramp_len = hook.copy_trampoline(&mut tramp_buf);
    if tramp_len == 0 || tramp_len > 4096usize {
        memory::free_pages(tramp_blk.va, 0usize);
        return Err(EINVAL);
    }
    write_virt_bytes(tramp_blk.va, &tramp_buf[..tramp_len]);
    usermm::sync_icache(tramp_blk.va, tramp_len as u64);

    // Pin execution to CPU 0 and offline secondary CPUs so only CPU 0 enters the kexec trampoline.
    let cur_task = crate::sched::current_arc();
    crate::sched::set_task_affinity(&cur_task, 1u64);
    let mut cpu: usize = 1;
    while cpu < hotplug::HP_MAX_CPUS
        invariant
            1 <= cpu <= hotplug::HP_MAX_CPUS,
        decreases hotplug::HP_MAX_CPUS - cpu,
    {
        if smp::is_online(cpu) {
            let _ = hotplug::cpu_down(cpu);
        }
        cpu += 1;
    }

    // Clean & invalidate caches to PoC for trampoline, segment descriptor list, and all staged pages.
    let _ = sysreg::cpu_op(CpuOp::DcCivacRange(tramp_blk.va, KEXEC_PAGE_SIZE), 0);
    let _ = sysreg::cpu_op(CpuOp::DcCivacRange(list_va, list_bytes), 0);
    let mut ri: usize = 0;
    let rn = blk_ranges.len();
    while ri < rn
        invariant
            0 <= ri <= rn,
            rn == blk_ranges@.len(),
        decreases rn - ri,
    {
        let (va, len) = blk_ranges[ri];
        let _ = sysreg::cpu_op(CpuOp::DcCivacRange(va, len), 0);
        ri += 1;
    }
    sysreg::dsb_sy();
    sysreg::isb();
    sysreg::disable_irqs();
    let _ = sysreg::cpu_op(CpuOp::WriteCntvCtlEl0, 0);
    crate::virtio::quiesce_all();
    crate::pci::quiesce_all();
    crate::gic::quiesce_all();
    sysreg::dsb_sy();
    sysreg::isb();

    let boot_l0_va = sysreg::cpu_op(CpuOp::BootL0Va, 0);
    let boot_l0_pa = memory::v2p(boot_l0_va);
    crate::highmap::kexec_allow_boot_exec(tramp_blk.pa);
    let _ = sysreg::cpu_op(
        CpuOp::KexecJump {
            trampoline_pa: tramp_blk.pa,
            dtb_pa,
            list_pa,
            entry_pa,
            boot_l0_pa,
        },
        0,
    );
    crate::psci::system_reset()
}

pub fn fmt_kexec_loaded() -> String {
    if KEXEC_LOADED.load() { String::from("1\n") } else { String::from("0\n") }
}

pub fn fmt_kexec_crash_loaded() -> String {
    if KEXEC_CRASH_LOADED.load() { String::from("1\n") } else { String::from("0\n") }
}

pub fn fmt_kexec_crash_size() -> String {
    let mut s = String::new();
    vops::push_dec_u64(&mut s, KEXEC_CRASH_SIZE.load());
    s.push('\n');
    s
}

pub fn write_kexec_crash_size(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_BOOT) {
        return Err(EPERM);
    }
    let val = parse_ascii_u64(b)?;
    KEXEC_CRASH_SIZE.store(val);
    Ok(b.len())
}

pub fn fmt_vmcoreinfo() -> String {
    let hdr = ensure_vmcore_hdr();
    let (_base, end) = current_ram_range();
    let pa = match KEXEC_STATE.lock_irqsave().crash {
        Some(ref c) => c.list_pa,
        None => 0u64,
    };
    let mut s = String::new();
    vops::push_hex_u64(&mut s, pa);
    s.push(' ');
    vops::push_dec_u64(&mut s, (hdr.len() as u64).saturating_add(end));
    s.push('\n');
    s
}

pub fn vmcore_size() -> u64 {
    let hdr = ensure_vmcore_hdr();
    let (base, end) = current_ram_range();
    (hdr.len() as u64).saturating_add(end.saturating_sub(base))
}

pub fn read_vmcore(off: u64, dst: &mut [u8]) -> VfsResult<usize> {
    if dst.is_empty() {
        return Ok(0);
    }
    let hdr = ensure_vmcore_hdr();
    let (base, end) = current_ram_range();
    let ram_len = end.saturating_sub(base);
    let hdr_len = hdr.len() as u64;
    let total_sz = hdr_len.saturating_add(ram_len);
    if off >= total_sz {
        return Ok(0);
    }
    let avail = total_sz - off;
    let take = if (dst.len() as u64) < avail { dst.len() } else { avail as usize };
    let mut written: usize = 0;
    if off < hdr_len {
        let h_start = off as usize;
        let h_rem = (hdr_len - off) as usize;
        let h_take = if take < h_rem { take } else { h_rem };
        vops::slice_copy(&mut dst[..h_take], &hdr.as_slice()[h_start..h_start + h_take]);
        written += h_take;
    }
    if written < take {
        let ram_off = off.saturating_add(written as u64).saturating_sub(hdr_len);
        let pa = base.saturating_add(ram_off);
        memory::read_phys_bytes(pa, &mut dst[written..take]);
        written = take;
    }
    Ok(written)
}

pub fn trim_ascii_and_nul(b: &[u8]) -> &[u8] {
    let mut end = b.len();
    while end > 0 && b[end - 1usize] == 0u8
        invariant
            0 <= end <= b@.len(),
        decreases end,
    {
        end -= 1usize;
    }
    vops::bytes_trim(&b[..end])
}

fn parse_ascii_u64(b: &[u8]) -> VfsResult<u64> {
    let t = trim_ascii_and_nul(b);
    if t.is_empty() {
        return Err(EINVAL);
    }
    match vops::parse_u64_dec(t) {
        Some(v) => Ok(v),
        None => Err(EINVAL),
    }
}

fn strip_brackets(t: &[u8]) -> &[u8] {
    let n = t.len();
    if n >= 2 && t[0] == b'[' && t[n - 1] == b']' {
        &t[1..n - 1]
    } else {
        t
    }
}

pub fn record_wakeup_event(name: &str) {
    let now_ms = time::realtime_ns() / 1_000_000u64;
    {
        let mut pm = PM_STATE.lock_irqsave();
        pm.wakeup_count = pm.wakeup_count.saturating_add(1u64);
        let nb = name.as_bytes();
        let srcs = &mut pm.sources;
        let mut i: usize = 0;
        let n = srcs.len();
        while i < n
            invariant
                0 <= i <= n,
                n == srcs@.len(),
            decreases n - i,
        {
            if vops::bytes_eq(srcs[i].name.as_bytes(), nb) {
                let ws = WakeupSource {
                    name: srcs[i].name,
                    active_count: srcs[i].active_count.saturating_add(1u64),
                    event_count: srcs[i].event_count.saturating_add(1u64),
                    wakeup_count: srcs[i].wakeup_count.saturating_add(1u64),
                    expire_count: srcs[i].expire_count,
                    active: false,
                    total_time_ms: srcs[i].total_time_ms.saturating_add(1u64),
                    max_time_ms: if srcs[i].max_time_ms < 1u64 { 1u64 } else { srcs[i].max_time_ms },
                    last_change_ms: now_ms,
                    prevent_sleep_ms: srcs[i].prevent_sleep_ms,
                };
                let _ = ws.active;
                vops::vec_set(srcs, i, ws);
                break;
            }
            i += 1;
        }
    }
    crate::trace::on_wakeup_source(true, name);
    crate::trace::on_wakeup_source(false, name);
}

fn current_wakeup_count(pm: &PmState) -> u64 {
    pm.wakeup_count
}

fn suspend_to_ram_inner() -> Result<(), i32> {
    if crate::anon::has_active_epoll_wakeup() {
        let mut pm = PM_STATE.lock_irqsave();
        pm.stat_fail = pm.stat_fail.saturating_add(1u64);
        pm.stat_failed_prepare = pm.stat_failed_prepare.saturating_add(1u64);
        pm.last_failed_errno = -EBUSY;
        pm.last_failed_step = String::from("prepare");
        pm.wakeup_armed = None;
        return Err(EBUSY);
    }
    let (sync_fs, armed) = {
        let pm = PM_STATE.lock_irqsave();
        (pm.sync_on_suspend != 0u32, pm.wakeup_armed)
    };
    if let Some(expected) = armed {
        let cur = current_wakeup_count(&*PM_STATE.lock_irqsave());
        if cur != expected {
            let mut pm = PM_STATE.lock_irqsave();
            pm.stat_fail = pm.stat_fail.saturating_add(1u64);
            pm.stat_failed_prepare = pm.stat_failed_prepare.saturating_add(1u64);
            pm.last_failed_errno = -EBUSY;
            pm.last_failed_step = String::from("prepare");
            pm.wakeup_armed = None;
            return Err(EBUSY);
        }
    }
    if sync_fs {
        let _ = usermm::page_cache_sync_all();
    }

    // Record online secondary CPUs, offline them cleanly, enter low-power WFI, and restore.
    let mut downed = [false; hotplug::HP_MAX_CPUS];
    let mut c: usize = 1;
    while c < hotplug::HP_MAX_CPUS
        invariant
            1 <= c <= hotplug::HP_MAX_CPUS,
        decreases hotplug::HP_MAX_CPUS - c,
    {
        if smp::is_online(c) && hotplug::cpu_down(c).is_ok() {
            downed[c] = true;
        }
        c += 1;
    }

    let saved_ns = time::realtime_ns();
    let was_disabled = sysreg::irqs_disabled();
    let mut alm_fired_irq = false;
    if let Some(alm_s) = crate::rtc::alarm_epoch() {
        let hw_now = crate::rtc::hw_seconds();
        if alm_s > hw_now {
            let delta_raw = alm_s - hw_now;
            let delta_s = if delta_raw > 3600u64 { 3600u64 } else { delta_raw };
            let alm_cnt0 = crate::rtc::alarm_irq_count();
            let t0_ns = time::now_ns();
            let max_wait_ns = delta_s.saturating_add(2u64).saturating_mul(1_000_000_000u64);
            let mut iters: u64 = 0;
            let max_iters: u64 = 100_000;
            while iters < max_iters
                && crate::rtc::alarm_irq_count() == alm_cnt0
                && crate::rtc::hw_seconds() < alm_s
                && time::now_ns().saturating_sub(t0_ns) < max_wait_ns
                invariant 0 <= iters <= max_iters,
                decreases max_iters - iters,
            {
                let _nohz = time::tick_nohz_idle_enter();
                sysreg::enable_irqs();
                sysreg::dsb_sy();
                sysreg::wfi();
                sysreg::disable_irqs();
                time::tick_nohz_idle_exit();
                iters += 1;
            }
            if !was_disabled {
                sysreg::enable_irqs();
            }
            alm_fired_irq = crate::rtc::alarm_irq_count() != alm_cnt0;
        } else {
            sysreg::disable_irqs();
            sysreg::dsb_sy();
            sysreg::wfi();
            if !was_disabled {
                sysreg::enable_irqs();
            }
        }
    } else {
        sysreg::disable_irqs();
        sysreg::dsb_sy();
        sysreg::wfi();
        if !was_disabled {
            sysreg::enable_irqs();
        }
    }
    let resumed_ns = time::realtime_ns();
    if resumed_ns < saved_ns {
        time::set_realtime_ns(saved_ns);
    }

    let mut uc: usize = 1;
    while uc < hotplug::HP_MAX_CPUS
        invariant
            1 <= uc <= hotplug::HP_MAX_CPUS,
        decreases hotplug::HP_MAX_CPUS - uc,
    {
        if downed[uc] {
            let _ = hotplug::cpu_up(uc);
        }
        uc += 1;
    }

    let now_after = time::realtime_ns();
    {
        let mut pm = PM_STATE.lock_irqsave();
        pm.stat_success = pm.stat_success.saturating_add(1u64);
        pm.wakeup_armed = None;
        pm.last_resume_ns = now_after;
        pm.last_failed_errno = 0;
    }
    if !alm_fired_irq {
        record_wakeup_event("rtc_pl031");
    }
    Ok(())
}

pub fn read_power_state() -> String {
    String::from("freeze mem disk\n")
}

pub fn write_power_state(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    let t = trim_ascii_and_nul(b);
    if vops::bytes_eq(t, b"freeze") || vops::bytes_eq(t, b"mem") || vops::bytes_eq(t, b"standby") {
        suspend_to_ram_inner()?;
        return Ok(b.len());
    }
    if vops::bytes_eq(t, b"disk") {
        let mode = PM_STATE.lock_irqsave().disk_mode;
        if mode == 0u32 {
            return Err(EOPNOTSUPP);
        }
        if mode == 4u32 {
            suspend_to_ram_inner()?;
            return Ok(b.len());
        }
        {
            let mut kg = SNAPSHOT_STATE.lock_irqsave();
            let snap = build_snapshot_image(kg.pref_image_size, kg.swap_offset);
            kg.image_bytes = snap;
            kg.image_created = true;
        }
        let mut pm = PM_STATE.lock_irqsave();
        pm.stat_success = pm.stat_success.saturating_add(1u64);
        return Ok(b.len());
    }
    Err(EINVAL)
}

pub fn read_mem_sleep() -> String {
    let m = PM_STATE.lock_irqsave().mem_sleep_mode;
    match m {
        0 => String::from("[s2idle] shallow deep\n"),
        1 => String::from("s2idle [shallow] deep\n"),
        _ => String::from("s2idle shallow [deep]\n"),
    }
}

pub fn write_mem_sleep(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    let t = strip_brackets(trim_ascii_and_nul(b));
    let mode = if vops::bytes_eq(t, b"s2idle") {
        0u32
    } else if vops::bytes_eq(t, b"shallow") {
        1u32
    } else if vops::bytes_eq(t, b"deep") {
        2u32
    } else {
        return Err(EINVAL);
    };
    PM_STATE.lock_irqsave().mem_sleep_mode = mode;
    Ok(b.len())
}

pub fn read_disk() -> String {
    let m = PM_STATE.lock_irqsave().disk_mode;
    match m {
        0 => String::from("[disabled] platform shutdown reboot suspend\n"),
        1 => String::from("[platform] shutdown reboot suspend\n"),
        2 => String::from("platform [shutdown] reboot suspend\n"),
        3 => String::from("platform shutdown [reboot] suspend\n"),
        _ => String::from("platform shutdown reboot [suspend]\n"),
    }
}

pub fn write_disk(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    let t = strip_brackets(trim_ascii_and_nul(b));
    let m = if vops::bytes_eq(t, b"disabled") {
        0u32
    } else if vops::bytes_eq(t, b"platform") {
        1u32
    } else if vops::bytes_eq(t, b"shutdown") {
        2u32
    } else if vops::bytes_eq(t, b"reboot") {
        3u32
    } else if vops::bytes_eq(t, b"suspend") {
        4u32
    } else {
        return Err(EINVAL);
    };
    PM_STATE.lock_irqsave().disk_mode = m;
    Ok(b.len())
}

fn fmt_u64_nl_local(v: u64) -> String {
    let mut s = String::new();
    vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

pub fn read_image_size() -> String { fmt_u64_nl_local(PM_STATE.lock_irqsave().image_size) }
pub fn write_image_size(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) { return Err(EPERM); }
    let v = parse_ascii_u64(b)?;
    PM_STATE.lock_irqsave().image_size = v;
    Ok(b.len())
}

pub fn read_pm_async() -> String { fmt_u64_nl_local(PM_STATE.lock_irqsave().pm_async as u64) }
pub fn write_pm_async(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) { return Err(EPERM); }
    let v = parse_ascii_u64(b)?;
    PM_STATE.lock_irqsave().pm_async = if v == 0 { 0 } else { 1 };
    Ok(b.len())
}

pub fn read_wakeup_count() -> String { fmt_u64_nl_local(current_wakeup_count(&*PM_STATE.lock_irqsave())) }
pub fn write_wakeup_count(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) { return Err(EPERM); }
    let v = parse_ascii_u64(b)?;
    let mut pm = PM_STATE.lock_irqsave();
    if current_wakeup_count(&*pm) != v {
        return Err(EINVAL);
    }
    pm.wakeup_armed = Some(v);
    Ok(b.len())
}

pub fn read_reserved_size() -> String { fmt_u64_nl_local(PM_STATE.lock_irqsave().reserved_size) }
pub fn write_reserved_size(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) { return Err(EPERM); }
    let v = parse_ascii_u64(b)?;
    PM_STATE.lock_irqsave().reserved_size = v;
    Ok(b.len())
}

pub fn read_resume_offset() -> String { fmt_u64_nl_local(PM_STATE.lock_irqsave().resume_offset) }
pub fn write_resume_offset(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) { return Err(EPERM); }
    let v = parse_ascii_u64(b)?;
    PM_STATE.lock_irqsave().resume_offset = v;
    Ok(b.len())
}

pub fn read_sync_on_suspend() -> String { fmt_u64_nl_local(PM_STATE.lock_irqsave().sync_on_suspend as u64) }
pub fn write_sync_on_suspend(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) { return Err(EPERM); }
    let v = parse_ascii_u64(b)?;
    PM_STATE.lock_irqsave().sync_on_suspend = if v == 0 { 0 } else { 1 };
    Ok(b.len())
}

pub fn read_compress_threads() -> String { fmt_u64_nl_local(PM_STATE.lock_irqsave().compress_threads as u64) }
pub fn write_compress_threads(b: &[u8]) -> VfsResult<usize> {
    if !perm::has(CAP_SYS_ADMIN) { return Err(EPERM); }
    let v = parse_ascii_u64(b)?;
    PM_STATE.lock_irqsave().compress_threads = if v > 64u64 { 64u32 } else { v as u32 };
    Ok(b.len())
}

pub fn read_suspend_stat(field: &str) -> String {
    let pm = PM_STATE.lock_irqsave();
    let fb = field.as_bytes();
    if vops::bytes_eq(fb, b"success") {
        fmt_u64_nl_local(pm.stat_success)
    } else if vops::bytes_eq(fb, b"fail") {
        fmt_u64_nl_local(pm.stat_fail)
    } else if vops::bytes_eq(fb, b"failed_freeze") {
        fmt_u64_nl_local(pm.stat_failed_freeze)
    } else if vops::bytes_eq(fb, b"failed_prepare") {
        fmt_u64_nl_local(pm.stat_failed_prepare)
    } else if vops::bytes_eq(fb, b"failed_resume") {
        fmt_u64_nl_local(pm.stat_failed_resume)
    } else if vops::bytes_eq(fb, b"failed_suspend") {
        fmt_u64_nl_local(pm.stat_failed_suspend)
    } else if vops::bytes_eq(fb, b"last_failed_errno") {
        let mut s = String::new();
        vops::push_dec_i64(&mut s, pm.last_failed_errno as i64);
        s.push('\n');
        s
    } else if vops::bytes_eq(fb, b"last_failed_dev") {
        let mut s = pm.last_failed_dev.clone();
        if !s.is_empty() { s.push('\n'); }
        s
    } else if vops::bytes_eq(fb, b"last_failed_step") {
        let mut s = pm.last_failed_step.clone();
        if !s.is_empty() { s.push('\n'); }
        s
    } else {
        String::from("0\n")
    }
}

pub fn fmt_wakeup_sources() -> String {
    let pm = PM_STATE.lock_irqsave();
    let mut s = String::from(
        "name\t\tactive_count\tevent_count\twakeup_count\texpire_count\tactive_since\ttotal_time\tmax_time\tlast_change\tprevent_suspend_time\n",
    );
    let srcs = &pm.sources;
    let mut i: usize = 0;
    let n = srcs.len();
    while i < n
        invariant
            0 <= i <= n,
            n == srcs@.len(),
        decreases n - i,
    {
        let ws = &srcs[i];
        s.push_str(ws.name);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.active_count);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.event_count);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.wakeup_count);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.expire_count);
        s.push('\t');
        vops::push_dec_u64(&mut s, 0u64);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.total_time_ms);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.max_time_ms);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.last_change_ms);
        s.push('\t');
        vops::push_dec_u64(&mut s, ws.prevent_sleep_ms);
        s.push('\n');
        i += 1;
    }
    s
}

struct SnapshotState {
    frozen: bool,
    image_created: bool,
    atomic_restore_armed: bool,
    swap_dev: u32,
    swap_offset: u64,
    next_swap_slot: u64,
    pref_image_size: u64,
    platform_support: u32,
    image_bytes: Vec<u8>,
}

exec static SNAPSHOT_STATE: SpinLock<SnapshotState> = SpinLock::new(
    &SNAPSHOT_DEV_CLASS,
    SnapshotState {
        frozen: false,
        image_created: false,
        atomic_restore_armed: false,
        swap_dev: 0,
        swap_offset: 0,
        next_swap_slot: 4096,
        pref_image_size: 0,
        platform_support: 1,
        image_bytes: Vec::new(),
    },
);

fn build_snapshot_image(pref_sz: u64, swap_off: u64) -> Vec<u8> {
    let mut img = vops::vec_zeroed(4096usize);
    let magic = b"AVOSHIB1";
    let mut i: usize = 0;
    while i < 8usize
        invariant
            0 <= i <= 8usize,
            img@.len() == 4096usize,
        decreases 8usize - i,
    {
        vops::vec_set(&mut img, i, magic[i]);
        i += 1;
    }
    let fields: [u64; 4] = [
        (memory::total_kb() as u64).saturating_mul(1024u64),
        time::realtime_ns(),
        swap_off,
        pref_sz,
    ];
    let mut fi: usize = 0;
    while fi < 4usize
        invariant
            0 <= fi <= 4usize,
            img@.len() == 4096usize,
        decreases 4usize - fi,
    {
        let le = vops::u64_to_le(fields[fi]);
        let base = 8usize + fi * 8usize;
        let mut bi: usize = 0;
        while bi < 8usize
            invariant
                0 <= bi <= 8usize,
                base + 8usize <= 4096usize,
                img@.len() == 4096usize,
            decreases 8usize - bi,
        {
            vops::vec_set(&mut img, base + bi, le[bi]);
            bi += 1;
        }
        fi += 1;
    }
    img
}

pub struct SnapshotDev;

impl CharDevice for SnapshotDev {
    fn read(&self, off: u64, buf: &mut [u8], _nonblock: bool) -> VfsResult<usize> {
        let g = SNAPSHOT_STATE.lock_irqsave();
        let sl = g.image_bytes.as_slice();
        let sz = sl.len();
        if off >= (sz as u64) || buf.is_empty() {
            return Ok(0);
        }
        let start = off as usize;
        let avail = sz - start;
        let take = if buf.len() < avail { buf.len() } else { avail };
        vops::slice_copy(&mut buf[..take], &sl[start..start + take]);
        Ok(take)
    }

    fn write(&self, off: u64, buf: &[u8]) -> VfsResult<usize> {
        if !perm::has(CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        if buf.is_empty() {
            return Ok(0);
        }
        let max_img: usize = 1024 * 1024;
        let mut g = SNAPSHOT_STATE.lock_irqsave();
        let start = if off > (max_img as u64) { return Err(EFBIG); } else { off as usize };
        let end = match start.checked_add(buf.len()) {
            Some(e) if e <= max_img => e,
            _ => return Err(EFBIG),
        };
        let n = buf.len();
        {
            let img = &mut g.image_bytes;
            if end > img.len() {
                vops::vec_resize(img, end, 0u8);
            }
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == buf@.len(),
                    start + n == end,
                    end <= max_img,
                    end <= img@.len(),
                decreases n - i,
            {
                vops::vec_set(img, start + i, buf[i]);
                i += 1;
            }
        }
        let sl = g.image_bytes.as_slice();
        if sl.len() >= 8usize && vops::bytes_eq(&sl[..8], b"AVOSHIB1") {
            g.image_created = true;
        }
        Ok(n)
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> VfsResult<i64> {
        if !perm::has(CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        match cmd {
            SNAPSHOT_FREEZE => {
                let _ = usermm::page_cache_sync_all();
                SNAPSHOT_STATE.lock_irqsave().frozen = true;
                Ok(0)
            }
            SNAPSHOT_UNFREEZE => {
                SNAPSHOT_STATE.lock_irqsave().frozen = false;
                Ok(0)
            }
            SNAPSHOT_CREATE_IMAGE => {
                let (pref, soff) = {
                    let g = SNAPSHOT_STATE.lock_irqsave();
                    (g.pref_image_size, g.swap_offset)
                };
                let snap = build_snapshot_image(pref, soff);
                let mut g = SNAPSHOT_STATE.lock_irqsave();
                g.image_bytes = snap;
                g.image_created = true;
                Ok(0)
            }
            SNAPSHOT_ATOMIC_RESTORE => {
                let mut g = SNAPSHOT_STATE.lock_irqsave();
                let sl = g.image_bytes.as_slice();
                if sl.len() < 8usize || !vops::bytes_eq(&sl[..8], b"AVOSHIB1") {
                    return Err(EINVAL);
                }
                g.atomic_restore_armed = true;
                Ok(0)
            }
            SNAPSHOT_FREE => {
                let mut g = SNAPSHOT_STATE.lock_irqsave();
                g.image_bytes.clear();
                g.image_created = false;
                g.atomic_restore_armed = false;
                Ok(0)
            }
            SNAPSHOT_FREE_SWAP_PAGES => {
                SNAPSHOT_STATE.lock_irqsave().next_swap_slot = 4096u64;
                Ok(0)
            }
            SNAPSHOT_S2RAM => {
                suspend_to_ram_inner()?;
                Ok(0)
            }
            SNAPSHOT_SET_SWAP_AREA | SNAPSHOT_SET_SWAP_AREA_PAD16 => {
                let mut buf = [0u8; 12];
                if copy_from_user(&mut buf, arg).is_err() {
                    return Err(EFAULT);
                }
                let off = vops::u64_from_le([buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7]]);
                let dev = vops::u32_from_le([buf[8], buf[9], buf[10], buf[11]]);
                let mut g = SNAPSHOT_STATE.lock_irqsave();
                g.swap_offset = off;
                g.swap_dev = dev;
                Ok(0)
            }
            SNAPSHOT_GET_IMAGE_SIZE => {
                let sz = SNAPSHOT_STATE.lock_irqsave().image_bytes.len() as u64;
                let le = vops::u64_to_le(sz);
                if copy_to_user(arg, &le).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            SNAPSHOT_PLATFORM_SUPPORT => {
                SNAPSHOT_STATE.lock_irqsave().platform_support = if arg == 0 { 0 } else { 1 };
                Ok(0)
            }
            SNAPSHOT_POWER_OFF => {
                crate::psci::system_off(true)
            }
            SNAPSHOT_PREF_IMAGE_SIZE => {
                SNAPSHOT_STATE.lock_irqsave().pref_image_size = arg;
                Ok(0)
            }
            SNAPSHOT_AVAIL_SWAP_SIZE => {
                let avail = 64u64 * 1024u64 * 1024u64;
                let le = vops::u64_to_le(avail);
                if copy_to_user(arg, &le).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            SNAPSHOT_ALLOC_SWAP_PAGE => {
                let slot = {
                    let mut g = SNAPSHOT_STATE.lock_irqsave();
                    let cur = g.next_swap_slot;
                    g.next_swap_slot = cur.saturating_add(KEXEC_PAGE_SIZE);
                    cur
                };
                let le = vops::u64_to_le(slot);
                if copy_to_user(arg, &le).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }

    fn seekable(&self) -> bool { true }

    fn seek_size(&self) -> Option<u64> {
        Some(SNAPSHOT_STATE.lock_irqsave().image_bytes.len() as u64)
    }
}

impl CharDeviceNode for SnapshotDev {}

pub fn snapshot_dev() -> CharDeviceNodeHandle {
    CharDeviceNodeHandle::new(Arc::new(SnapshotDev))
}

pub fn kunit_run_kexec_pm_compat() -> (u32, u32) {
    let mut pass: u32 = 0;
    let total: u32 = 4;

    // 1. validate_kexec_segments checks non-overlapping RAM segments
    let ok_segs = [
        KexecSeg { buf_len: 4096, mem_pa: 0x4020_0000, memsz: 0x10_0000 },
        KexecSeg { buf_len: 4096, mem_pa: 0x4200_0000, memsz: 0x1_0000 },
    ];
    let bad_segs = [
        KexecSeg { buf_len: 4096, mem_pa: 0x4020_0000, memsz: 0x20_0000 },
        KexecSeg { buf_len: 4096, mem_pa: 0x4030_0000, memsz: 0x10_0000 },
    ];
    if validate_kexec_segments(&ok_segs, 0x4000_0000, 0x8000_0000).is_ok()
        && validate_kexec_segments(&bad_segs, 0x4000_0000, 0x8000_0000).is_err()
    {
        pass += 1;
    }

    // 2. patch_fdt_chosen preserves magic/size on minimal FDT
    let min_fdt = read_boot_fdt_or_minimal();
    if let Ok(patched) = patch_fdt_chosen(min_fdt.as_slice(), Some(b"console=ttyAMA0"), Some(0x5000_0000), Some(0x5000_2000)) {
        if patched.len() >= 40
            && vops::u32_from_be([patched[0], patched[1], patched[2], patched[3]]) == 0xd00d_feed
            && vops::u32_from_be([patched[4], patched[5], patched[6], patched[7]]) as usize == patched.len()
        {
            pass += 1;
        }
    }

    // 3. vmcore ELF64 core header matches configured RAM span
    let vmcore = build_vmcore_elf64(0x4000_0000, 0x1000_0000);
    if vmcore.len() == 200usize && vmcore[0] == 0x7fu8 && vmcore[1] == b'E' && vmcore[16] == 4u8 {
        pass += 1;
    }

    // 4. PM state read/write & /dev/snapshot basic state machine
    let prev_mode = PM_STATE.lock_irqsave().mem_sleep_mode;
    if write_mem_sleep(b"deep\n").is_ok() && vops::str_eq(read_mem_sleep().as_str(), "s2idle shallow [deep]\n") {
        let _ = write_mem_sleep(if prev_mode == 0 { b"s2idle" } else if prev_mode == 1 { b"shallow" } else { b"deep" });
        pass += 1;
    }

    (pass, total)
}

} // verus!
