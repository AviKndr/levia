// SPDX-License-Identifier: Apache-2.0
//! Memory-management syscall handlers (`brk`, `mmap`, `munmap`, `mprotect`, `madvise`, `mremap`, `mlock*`, `mseal`).
extern crate alloc;
#[allow(unused_imports)]
use crate::process::{self, current_process, Kind};
use crate::syscall::{
    brk_addr_in_bounds, efault, file, page_up, read_iovecs, require_cap, valid_madvise_advice,
    validate_madvise_args, validate_mincore_args, validate_mlock_args, validate_mmap_fixed_bounds,
    validate_mmap_post_fd, validate_mmap_pre_fd, validate_mprotect_bounds, validate_mremap_args,
    validate_mseal_args, validate_munmap_bounds, validate_munmap_hugetlb, MAP_LOCKED_FLAG, R,
};
use crate::syscall_fs::{memfd_seals, F_SEAL_FUTURE_WRITE, F_SEAL_WRITE};
use crate::uaccess::copy_to_user;
use crate::usermm::{self, Vma, PAGE, PROT_READ, PROT_WRITE};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[verifier::exec_allows_no_decreases_clause]
fn vmas_total_bytes(vmas: &BTreeMap<u64, Vma>) -> u64 {
    let mut total: u64 = 0;
    let mut it = vmas.iter();
    while let Some((_k, v)) = it.next() {
        total = total.saturating_add(v.end.saturating_sub(v.start));
    }
    total
}

#[verifier::exec_allows_no_decreases_clause]
fn vmas_any_overlap(vmas: &BTreeMap<u64, Vma>, start: u64, end: u64) -> bool {
    let mut it = vmas.iter();
    while let Some((_k, v)) = it.next() {
        if v.start >= end {
            break;
        }
        if v.end > start {
            return true;
        }
    }
    false
}

#[verifier::exec_allows_no_decreases_clause]
fn vmas_overlap_bytes(vmas: &BTreeMap<u64, Vma>, start: u64, end: u64) -> u64 {
    let mut overlap: u64 = 0;
    let mut it = vmas.iter();
    while let Some((_k, v)) = it.next() {
        if v.start >= end {
            break;
        }
        if v.end > start {
            let hi = if v.end < end { v.end } else { end };
            let lo = if v.start > start { v.start } else { start };
            overlap = overlap.saturating_add(hi.saturating_sub(lo));
        }
    }
    overlap
}

#[verifier::exec_allows_no_decreases_clause]
fn vmas_mmap_delta(vmas: &BTreeMap<u64, Vma>, start: u64, end: u64) -> isize {
    let mut delta: isize = 1;
    let mut it = vmas.iter();
    while let Some((_k, v)) = it.next() {
        if v.start >= end {
            break;
        }
        if v.end <= start {
            continue;
        }
        if v.start < start && v.end > end {
            if delta < isize::MAX {
                delta += 1;
            }
        } else if v.start >= start && v.end <= end {
            if delta > isize::MIN {
                delta -= 1;
            }
        }
    }
    delta
}

#[verifier::exec_allows_no_decreases_clause]
fn vmas_overlap_priv_wr_bytes(vmas: &BTreeMap<u64, Vma>, start: u64, end: u64) -> u64 {
    let mut overlap: u64 = 0;
    let mut it = vmas.iter();
    while let Some((_k, v)) = it.next() {
        if v.start >= end {
            break;
        }
        if v.end > start
            && !v.shared
            && v.file.is_none()
            && v.special.is_none()
            && !v.hugetlb
            && (v.prot & PROT_WRITE != 0)
        {
            let hi = if v.end < end { v.end } else { end };
            let lo = if v.start > start { v.start } else { start };
            overlap = overlap.saturating_add(hi.saturating_sub(lo));
        }
    }
    overlap
}

#[verifier::exec_allows_no_decreases_clause]
fn vmas_any_hugetlb(vmas: &BTreeMap<u64, Vma>, start: u64, end: u64) -> bool {
    let mut it = vmas.iter();
    while let Some((_k, v)) = it.next() {
        if v.start >= end {
            break;
        }
        if v.end > start && v.hugetlb {
            return true;
        }
    }
    false
}

#[verifier::exec_allows_no_decreases_clause]
fn vmas_any_splits(vmas: &BTreeMap<u64, Vma>, start: u64, end: u64) -> bool {
    let mut it = vmas.iter();
    while let Some((_k, v)) = it.next() {
        if v.start >= end {
            break;
        }
        if v.end > start && v.start < start && v.end > end {
            return true;
        }
    }
    false
}

/// The mprotect(PROT_WRITE) check for one mapping (mprotect_fixup()'s
/// VM_MAYWRITE test, then a shared memfd's write seals): Ok with the bytes the
/// change newly commits, or EACCES.
fn vma_mprotect_write_bytes_one(v: &Vma, addr: u64, end: u64) -> (res: Result<u64, i32>)
    ensures
        !v.may_write ==> res == Err::<u64, i32>(EACCES),
        res.is_err() ==> res == Err::<u64, i32>(EACCES),
        (res.is_ok() && v.shared) ==> res.unwrap() == 0u64,
        (res.is_ok() && (v.file.is_some() || v.special.is_some() || v.hugetlb || (v.prot & PROT_WRITE) != 0u32)) ==> res.unwrap() == 0u64,
{
    if !v.may_write {
        return Err(EACCES);
    }
    if v.shared {
        if let Some((ref f, _)) = v.file {
            if memfd_seals(&f.fs, f.ino) & (F_SEAL_WRITE | F_SEAL_FUTURE_WRITE) != 0 {
                return Err(EACCES);
            }
        }
        return Ok(0);
    }
    if v.file.is_none() && v.special.is_none() && !v.hugetlb && (v.prot & PROT_WRITE == 0) {
        let hi = if v.end < end { v.end } else { end };
        let lo = if v.start > addr { v.start } else { addr };
        return Ok(hi.saturating_sub(lo));
    }
    Ok(0)
}

pub(crate) fn vmas_mprotect_check_write(vmas: &BTreeMap<u64, Vma>, addr: u64, end: u64) -> Result<u64, i32> {
    if addr >= end || vmas.is_empty() {
        return Ok(0);
    }
    if let Some(v) = vmas.get(&addr) {
        if v.end >= end {
            return vma_mprotect_write_bytes_one(v, addr, end);
        }
    }
    let prev_k = vfs::vops::btree_prev_key_u64(vmas, addr);
    if let Some(pk) = prev_k {
        if let Some(v) = vmas.get(&pk) {
            if v.end >= end {
                return vma_mprotect_write_bytes_one(v, addr, end);
            }
        }
    }
    let mut keys: Vec<u64> = Vec::new();
    if let Some(pk) = prev_k {
        if let Some(v) = vmas.get(&pk) {
            if v.end > addr {
                keys.push(pk);
            }
        }
    }
    vfs::vops::btree_keys_in_range_u64(vmas, addr, end, &mut keys);
    let mut add_bytes: u64 = 0;
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some(v) = vmas.get(&keys[ki]) {
            if v.start >= end {
                break;
            }
            if v.end > addr {
                let b = vma_mprotect_write_bytes_one(v, addr, end)?;
                add_bytes = add_bytes.saturating_add(b);
            }
        }
        ki += 1;
    }
    Ok(add_bytes)
}

#[verifier::exec_allows_no_decreases_clause]
fn vmas_has_conflict_after(vmas: &BTreeMap<u64, Vma>, old: u64, new_end: u64) -> bool {
    let mut it = vmas.iter();
    while let Some((_k, x)) = it.next() {
        if x.start >= new_end {
            break;
        }
        if x.start > old {
            return true;
        }
    }
    false
}

fn proc_rlim_stack_as() -> (u64, u64) {
    match current_process() {
        Some(p) => {
            let rl = p.rlimits.lock_irqsave();
            (rl[8][0], rl[usermm::LINUX_RLIMIT_AS][0])
        }
        None => (u64::MAX, u64::MAX),
    }
}

fn proc_rlim_as() -> u64 {
    if crate::sched::STARTED.load_relaxed() {
        return crate::sched::current_rlimit_as_fast();
    }
    match current_process() {
        Some(p) => p.rlimit_as.load_relaxed(),
        None => u64::MAX,
    }
}

// ---- memory ---------------------------------------------------------------------------

pub(crate) fn sys_brk(addr: u64) -> R {
    let (rlim, rlim_as) = proc_rlim_stack_as();
    let rlim_data = match current_process() {
        Some(p) => p.rlimits.lock_irqsave()[2][0],
        None => u64::MAX,
    };
    let cap_ipc_lock = crate::perm::has(14);
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    let deferred = {
        let mut g = mm.lock();
        let cur = g.brk;
        if !brk_addr_in_bounds(g.brk_start, addr) {
            return Ok(cur as i64);
        }
        if rlim_data != u64::MAX && addr.saturating_sub(g.brk_start) > rlim_data {
            return Ok(cur as i64);
        }
        let old_end = page_up(cur);
        let new_end = page_up(addr);
        let mut deferred: Option<usermm::UnmapDeferred> = None;
        if new_end > old_end {
            if rlim_as < u64::MAX {
                let cur_as = vmas_total_bytes(&g.vmas);
                if cur_as.saturating_add(new_end - old_end) > rlim_as {
                    return Ok(cur as i64);
                }
            }
            if vmas_any_overlap(&g.vmas, old_end, new_end) {
                return Ok(cur as i64);
            }
            if !usermm::check_overcommit((new_end - old_end) / 1024, false) {
                return Ok(cur as i64);
            }
            let lock_fut = g.mlockall_flags & 2 != 0;
            let onfault = g.mlockall_flags & 4 != 0;
            if lock_fut && !cap_ipc_lock && ((g.locked_pages() as u64).saturating_mul(PAGE)).saturating_add(new_end - old_end) > rlim {
                return Ok(cur as i64);
            }
            g.insert_disjoint(Vma {
                start: old_end,
                end: new_end,
                prot: PROT_READ | PROT_WRITE,
                shared: false,
                file: None,
                grows_down: false,
                is_brk: true,
                file_end: 0,
                sysv: None,
                special: None,
                locked: false,
                may_write: true,
                wipe_on_fork: false,
                dontdump: false,
                sealed: false,
                hugetlb: false,
                anon_name: None,
                wr_guard: None,
            });
            if lock_fut {
                let _ = g.mlock_range(old_end, new_end, true, onfault, rlim, cap_ipc_lock);
            }
        } else if new_end < old_end {
            deferred = Some(g.remove_range_deferred(new_end, old_end));
        }
        g.brk = addr;
        deferred
    };
    if let Some(def) = deferred {
        usermm::drop_unmap_deferred(def);
    }
    Ok(addr as i64)
}

pub(crate) fn sys_mmap(addr: u64, len: u64, prot: u32, flags: u32, fd: i32, off: u64) -> (res: R)
    ensures
        ((off & ((PAGE - 1u64) as u64)) != 0u64
            || ((flags & 0x0fu32) == 0u32 || (flags & 0x0fu32) > 3u32))
            ==> res == Err::<i64, i32>(EINVAL),
        len == 0u64 ==> res.is_err(),
{
    use usermm::{MAP_ANONYMOUS, MAP_FIXED, MAP_FIXED_NOREPLACE, MAP_GROWSDOWN};
    if (prot & image_mm_sched::mm_ext::PROT_MTE) != 0u32 && !crate::numa_mm::hw_mte_supported() {
        return Err(EINVAL);
    }
    let is_shared = validate_mmap_pre_fd(flags, off)?;
    // do_mmap(): an anonymous mapping is MAP_SHARED or MAP_PRIVATE, nothing else.
    if flags & MAP_ANONYMOUS != 0 && (flags & 0x0f) == crate::syscall::MAP_SHARED_VALIDATE {
        return Err(EINVAL);
    }
    let f_opt = if flags & MAP_ANONYMOUS == 0 {
        let f = file(fd)?;
        // fget() does not return O_PATH files.
        if f.is_path() {
            return Err(EBADF);
        }
        Some(f)
    } else {
        None
    };
    let file_is_hugetlb = match f_opt {
        Some(ref f) => match &f.kind {
            Kind::Inode { fs, .. } => vfs::vops::str_eq(fs.name(), "hugetlbfs"),
            _ => false,
        },
        None => false,
    };
    let (len, is_hugetlb) = validate_mmap_post_fd(len, flags, off, file_is_hugetlb)?;
    let mut may_write = true;
    let mut binder_chr_dev: Option<vfs::CharDeviceHandle> = None;
    let (file_ref, special) = if let Some(f) = f_opt {
        if !f.readable() {
            return Err(EACCES);
        }
        // do_mmap(): a directory has no f_op->mmap; file_mmap_ok() bounds a
        // regular file's last page by MAX_LFS_FILESIZE.
        if let Kind::Inode { ns: d_ns, loc: d_loc, .. } = &f.kind {
            if let Ok(a) = d_ns.stat(*d_loc) {
                if vfs::is_dir(a.mode) {
                    return Err(ENODEV);
                }
                if vfs::is_reg(a.mode) {
                    let max_lfs: u64 = 0x7fff_ffff_ffff_ffffu64;
                    if len > max_lfs || (off >> 12) > ((max_lfs - len) >> 12) {
                        return Err(vfs::errno::EOVERFLOW);
                    }
                }
            }
        }
        if is_shared && prot & PROT_WRITE != 0 {
            // written back when the last mapping goes or on msync; read() and
            // write() do not go through the mapping's pages (bug M6-3)
            if !f.writable() {
                return Err(EACCES);
            }
        }
        if is_shared && !f.writable() {
            may_write = false;
        }
        let (fref, sp) = match &f.kind {
            Kind::Inode { fs, loc, .. } => {
                if vfs::vops::str_eq(fs.name(), "selinuxfs") && crate::selinux::is_status_ino(loc.ino) {
                    if prot & PROT_WRITE != 0 {
                        return Err(EACCES);
                    }
                    if off != 0 {
                        return Err(EINVAL);
                    }
                    may_write = false;
                    let Some(frames) = crate::selinux::status_mmap_frames() else {
                        return Err(ENODEV);
                    };
                    (None, Some(("[selinux-status]", frames, 0)))
                } else {
                    if is_shared && memfd_seals(fs, loc.ino) & (F_SEAL_WRITE | F_SEAL_FUTURE_WRITE) != 0 {
                        if prot & PROT_WRITE != 0 {
                            return Err(EPERM);
                        }
                        may_write = false;
                    }
                    let path = match &f.path {
                        Some(p) => p.clone(),
                        None => String::new(),
                    };
                    (Some((usermm::FileRef::new(fs.clone(), loc.ino, loc.mnt, path, f.writable()), off)), None)
                }
            }
            Kind::Chr { ns: chr_ns, loc, dev } => {
                let rdev = match chr_ns.stat(*loc) {
                    Ok(a) => a.rdev,
                    Err(_) => 0,
                };
                if rdev == vfs::mkdev(1, 5) {
                    if is_shared {
                        let fr = match usermm::shm_mapping(len) {
                            Some(x) => x,
                            None => return Err(ENOMEM),
                        };
                        (Some((fr, 0)), None)
                    } else {
                        (None, None)
                    }
                } else if vfs::dev_major(rdev) == crate::zram::ZRAM_MAJOR {
                    let minor = vfs::dev_minor(rdev);
                    let path = match f.path {
                        Some(ref fp) => fp.clone(),
                        None => {
                            let mut s = String::from("/dev/zram");
                            vfs::vops::push_dec_u64(&mut s, minor as u64);
                            s
                        }
                    };
                    (Some((crate::zram::mmap_file_ref(minor, path)?, off)), None)
                } else {
                    let res = match crate::drm::mmap_chr(dev, off, len) {
                        Some(r) => r,
                        None => match crate::drm::mmap_ashmem_chr(dev, off, len, prot) {
                            Some(r) => match r {
                                Ok((tag, frames, idx, ashmem_wr)) => {
                                    if !ashmem_wr {
                                        may_write = false;
                                    }
                                    Ok((tag, frames, idx))
                                }
                                Err(e) => Err(e),
                            },
                            None => match crate::binder::mmap_chr(dev, off, len, prot) {
                                Some(r) => {
                                    may_write = false;
                                    binder_chr_dev = Some(dev.clone());
                                    r
                                }
                                None => match crate::virtio_snd::mmap_chr(dev, off, len) {
                                    Some(r) => r,
                                    None => return Err(ENODEV),
                                },
                            },
                        },
                    };
                    (None, Some(res?))
                }
            }
            Kind::Anon(a) => {
                if let Some(ring) = a.as_io_uring() {
                    (None, Some(crate::io_uring::mmap_ring(ring, off, len)?))
                } else if let Some(m) = a.as_bpf_map() {
                    (None, Some(crate::bpf::mmap_ringbuf(m, off, len)?))
                } else if let Some(p) = a.as_perf_event() {
                    (None, Some(crate::anon::mmap_perf(p, off, len)?))
                } else {
                    let db = match a.as_dmabuf() {
                        Some(d) => d,
                        None => return Err(ENODEV),
                    };
                    let end = match off.checked_add(len) {
                        Some(e) => e,
                        None => return Err(EINVAL),
                    };
                    if end > db.size_aligned() {
                        return Err(EINVAL);
                    }
                    (None, Some(("[dmabuf]", db.frames(), (off / PAGE) as usize)))
                }
            }
            Kind::Socket(sk) => {
                (None, Some(crate::net::mmap_socket(&sk.0, off, len)?))
            }
            _ => return Err(ENODEV),
        };
        if sp.is_some() && !f.writable() {
            if prot & PROT_WRITE != 0 {
                return Err(EACCES);
            }
            may_write = false;
        }
        (fref, sp)
    } else if is_shared {
        // shared anonymous memory: an unlinked shmem (or hugetlbfs) file, so fork shares it
        let fr = if is_hugetlb {
            match usermm::hugetlb_anon_mapping(len, 0) {
                Some(x) => x,
                None => return Err(ENOMEM),
            }
        } else {
            match usermm::shm_mapping(len) {
                Some(x) => x,
                None => return Err(ENOMEM),
            }
        };
        (Some((fr, 0)), None)
    } else {
        (None, None)
    };
    let wr_guard = if is_shared && !is_hugetlb && special.is_none() && (prot & PROT_WRITE) != 0 {
        if let Some((ref f, _)) = file_ref {
            if usermm::is_memfs_rorun_fs(f.fs.name()) {
                let sb = f.fs.sb_id();
                let ino = f.ino;
                let wg = usermm::WrMapGuard::new(sb, ino);
                usermm::invalidate_ro_runs(sb, ino);
                Some(wg)
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    };
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    let mut def_huge: Option<usermm::UnmapDeferred> = None;
    let mut def_fixed: Option<usermm::UnmapDeferred> = None;
    let start = {
        let mut g = mm.lock();
        let fixed = flags & (MAP_FIXED | MAP_FIXED_NOREPLACE) != 0;
    let start = if fixed {
        let end = validate_mmap_fixed_bounds(addr, len, is_hugetlb)?;
        if flags & MAP_FIXED_NOREPLACE != 0 && vmas_any_overlap(&g.vmas, addr, end) {
            return Err(EEXIST);
        }
        if flags & MAP_FIXED != 0 && g.range_sealed(addr, end) {
            return Err(EPERM);
        }
        let rlim_as = crate::sched::current_rlimit_as_fast();
        if rlim_as < u64::MAX {
            let cur_as = vmas_total_bytes(&g.vmas);
            let overlap = if flags & MAP_FIXED != 0 {
                vmas_overlap_bytes(&g.vmas, addr, end)
            } else {
                0
            };
            if cur_as.saturating_sub(overlap).saturating_add(len) > rlim_as {
                return Err(ENOMEM);
            }
        }
        addr
    } else {
        let mut hinted: Option<u64> = None;
        if addr != 0 {
            let align = if is_hugetlb { usermm::HUGE_PAGE_SIZE } else { PAGE };
            let h = addr.saturating_add(align - 1) & !(align - 1);
            if h >= usermm::MMAP_MIN_ADDR {
                if let Some(hend) = h.checked_add(len) {
                    if hend <= usermm::TASK_SIZE && !vmas_any_overlap(&g.vmas, h, hend) {
                        let rlim_as = crate::sched::current_rlimit_as_fast();
                        let ok_as = if rlim_as < u64::MAX {
                            vmas_total_bytes(&g.vmas).saturating_add(len) <= rlim_as
                        } else {
                            true
                        };
                        if ok_as {
                            hinted = Some(h);
                        }
                    }
                }
            }
        }
        match hinted {
            Some(a) => a,
            None if is_hugetlb => match g.find_free_aligned(len, usermm::HUGE_PAGE_SIZE) {
                Some(a) => a,
                None => return Err(ENOMEM),
            },
            None => match g.find_free(len) {
                Some(a) => a,
                None => return Err(ENOMEM),
            },
        }
    };
    let end = match start.checked_add(len) {
        Some(e) => e,
        None => return Err(ENOMEM),
    };
    let max_maps = usermm::MAX_MAP_COUNT.load_relaxed() as usize;
    let cur_maps = g.vmas.len();
    let projected = if flags & MAP_FIXED != 0 {
        let delta = vmas_mmap_delta(&g.vmas, start, end);
        let sum = (cur_maps as i128) + (delta as i128);
        if sum > (usize::MAX as i128) { usize::MAX } else if sum > 0 { sum as usize } else { 0usize }
    } else {
        cur_maps.saturating_add(1)
    };
    if projected > max_maps.saturating_add(1) {
        return Err(ENOMEM);
    }
    let lock_fut = g.mlockall_flags & 2 != 0;
    let onfault = g.mlockall_flags & 4 != 0;
    let want_lock = lock_fut || (flags & MAP_LOCKED_FLAG != 0);
    let (cap_ipc_lock, rlim) = if want_lock {
        let (ml, _) = proc_rlim_stack_as();
        (crate::perm::has(14), ml)
    } else {
        (false, u64::MAX)
    };
    if want_lock {
        if flags & MAP_LOCKED_FLAG != 0 && rlim == 0 && !cap_ipc_lock {
            return Err(EPERM);
        }
        if !cap_ipc_lock && ((g.locked_pages() as u64).saturating_mul(PAGE)).saturating_add(len) > rlim {
            return Err(EAGAIN);
        }
    }
    if !is_shared && file_ref.is_none() && special.is_none() && !is_hugetlb && (prot & PROT_WRITE != 0) {
        let overlap_priv_wr = if flags & MAP_FIXED != 0 {
            vmas_overlap_priv_wr_bytes(&g.vmas, start, end)
        } else {
            0
        };
        let net_kb = len.saturating_sub(overlap_priv_wr) / 1024;
        if !usermm::check_overcommit(net_kb, flags & 0x4000 != 0) {
            return Err(ENOMEM);
        }
    }
    if is_hugetlb {
        let noreserve = flags & 0x4000 != 0;
        if !noreserve {
            if is_shared {
                if let Some((ref f, off)) = file_ref {
                    let s_idx = off / usermm::HUGE_PAGE_SIZE;
                    let e_idx = off.saturating_add(len) / usermm::HUGE_PAGE_SIZE;
                    let fs_key = f.fs.sb_id();
                    usermm::hugetlb_op(usermm::HugetlbOp::ReserveInode(fs_key, f.ino, s_idx, e_idx))?;
                }
            } else {
                let n_huge = len / usermm::HUGE_PAGE_SIZE;
                let mut credit = 0u64;
                let hp_step = usermm::HUGE_PAGE_SIZE;
                if hp_step == 0 { return Err(EINVAL); }
                if flags & MAP_FIXED != 0 {
                    if start < end {
                        let hp_n: u64 = (end - start - 1) / hp_step + 1;
                        let mut hp_i: u64 = 0;
                        let mut va_hp = start;
                        while hp_i < hp_n && va_hp < end
                            invariant
                                0 <= hp_i <= hp_n,
                            decreases hp_n - hp_i,
                        {
                            if g.hugetlb_priv_resv.contains(&va_hp) || g.hugetlb_priv_alloc.contains(&va_hp) {
                                credit = credit.saturating_add(1);
                            }
                            hp_i += 1;
                            if end - va_hp <= hp_step {
                                break;
                            }
                            va_hp = va_hp + hp_step;
                        }
                    }
                }
                usermm::hugetlb_op(usermm::HugetlbOp::CheckPrivCredit { need: n_huge, credit })?;
                if flags & MAP_FIXED != 0 {
                    def_huge = Some(g.remove_range_deferred(start, end));
                }
                usermm::hugetlb_op(usermm::HugetlbOp::ReservePriv(n_huge))?;
                if start < end {
                    let hp_n: u64 = (end - start - 1) / hp_step + 1;
                    let mut hp_i: u64 = 0;
                    let mut va_hp = start;
                    while hp_i < hp_n && va_hp < end
                        invariant
                            0 <= hp_i <= hp_n,
                        decreases hp_n - hp_i,
                    {
                        g.hugetlb_priv_resv.insert(va_hp);
                        hp_i += 1;
                        if end - va_hp <= hp_step {
                            break;
                        }
                        va_hp = va_hp + hp_step;
                    }
                }
            }
        }
        if let Some((ref f, off)) = file_ref {
            if vfs::vops::str_eq(f.fs.name(), "hugetlbfs") && (prot & PROT_WRITE) != 0 {
                let target_sz = off.saturating_add(len);
                if let Ok(a) = f.fs.getattr(f.ino) {
                    if a.size < target_sz {
                        let _ = f.fs.setattr(f.ino, &vfs::SetAttr { size: Some(target_sz), ..Default::default() });
                    }
                }
            }
        }
    }
    let can_premap = !want_lock
        && !is_hugetlb
        && special.is_none()
        && file_ref.is_some()
        && (flags & 0x8000u32) != 0
        && (prot & (PROT_WRITE | usermm::PROT_EXEC)) == 0
        && (prot & PROT_READ) != 0
        && len >= PAGE
        && len <= 16u64 * PAGE;
    let shared = is_shared || special.is_some();
    let new_vma = Vma {
        start,
        end: start + len,
        prot,
        shared,
        file: file_ref,
        grows_down: flags & MAP_GROWSDOWN != 0,
        is_brk: false,
        file_end: u64::MAX,
        sysv: None,
        special,
        locked: false,
        may_write,
        wipe_on_fork: false,
        dontdump: false,
        sealed: false,
        hugetlb: is_hugetlb,
        anon_name: None,
        wr_guard,
    };
        if fixed {
            def_fixed = Some(g.remove_range_deferred(start, start + len));
            g.insert_disjoint(new_vma);
        } else {
            g.insert_disjoint(new_vma);
        }
        if want_lock {
            g.mlock_range(start, start + len, true, lock_fut && onfault, rlim, cap_ipc_lock)?;
        } else if can_premap {
            g.try_premap_rorun(start);
        }
        start
    };
    if let Some(d) = def_huge {
        usermm::drop_unmap_deferred(d);
    }
    if let Some(d) = def_fixed {
        usermm::drop_unmap_deferred(d);
    }
    if let Some(ref bdev) = binder_chr_dev {
        crate::binder::set_mmap_va(bdev, start);
    }
    Ok(start as i64)
}

pub(crate) fn sys_mlock(addr: u64, len: u64, flags: u32) -> R {
    let (start, end) = validate_mlock_args(addr, len, flags)?;
    let p = match current_process() {
        Some(x) => x,
        None => return Err(ENOMEM),
    };
    let rlim = p.rlimits.lock_irqsave()[8][0];
    let cap = crate::perm::has(14);
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    let mut g = mm.lock();
    g.mlock_range(start, end, true, flags & 1 != 0, rlim, cap)?;
    if flags & 1 == 0 {
        let vkeys = vfs::vops::btree_keys(&g.vmas);
        let mut vi: usize = 0;
        while vi < vkeys.len()
            invariant
                0 <= vi <= vkeys@.len(),
            decreases vkeys@.len() - vi,
        {
            if let Some(v) = g.vmas.get(&vkeys[vi]) {
                if v.start < end && v.end > start && v.prot & (PROT_READ | PROT_WRITE | 4u32) == 0 {
                    return Err(ENOMEM);
                }
            }
            vi += 1;
        }
    }
    Ok(0)
}

pub(crate) fn sys_munlock(addr: u64, len: u64) -> R {
    let (start, end) = validate_mlock_args(addr, len, 0)?;
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    mm.lock().mlock_range(start, end, false, false, u64::MAX, true)?;
    Ok(0)
}

pub(crate) fn sys_mlockall(flags: u32) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(ENOMEM),
    };
    let rlim = p.rlimits.lock_irqsave()[8][0];
    let cap = crate::perm::has(14);
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    mm.lock().mlockall(flags, rlim, cap)?;
    Ok(0)
}

pub(crate) fn sys_mincore(addr: u64, len: u64, vec_ptr: u64) -> R {
    let (pages, end) = validate_mincore_args(addr, len)?;
    if pages == 0 {
        return Ok(0);
    }
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    let total = pages as usize;
    let mut chunk = [0u8; 4096];
    let mut done: usize = 0;
    while done < total
        invariant
            0 <= done <= total,
            chunk@.len() == 4096usize,
        decreases total - done,
    {
        let rem = total - done;
        let take = if rem < 4096usize { rem } else { 4096usize };
        {
            let g = mm.lock();
            if !g.is_mapped(addr, end) {
                return Err(ENOMEM);
            }
            let mut i: usize = 0;
            while i < take
                invariant
                    0 <= i <= take <= 4096usize,
                    done + take <= total,
                    chunk@.len() == 4096usize,
                decreases take - i,
            {
                let idx = done + i;
                let va = match addr.checked_add((idx as u64).saturating_mul(PAGE)) {
                    Some(v) => v,
                    None => return Err(ENOMEM),
                };
                let resident = if g.has_page(va) {
                    true
                } else {
                    match g.find(va) {
                        Some(v) => match v.file {
                            Some((ref f, off)) => usermm::file_page_resident(f, off.saturating_add(va.saturating_sub(v.start))),
                            None => false,
                        },
                        None => false,
                    }
                };
                chunk[i] = if resident { 1u8 } else { 0u8 };
                i += 1;
            }
        }
        let dst = match vec_ptr.checked_add(done as u64) {
            Some(p) => p,
            None => return Err(efault(())),
        };
        if copy_to_user(dst, &chunk[..take]).is_err() {
            return Err(efault(()));
        }
        done += take;
    }
    Ok(0)
}

pub(crate) fn sys_fadvise64(fd: i32, off: i64, len: i64, advice: u32) -> R {
    let f = file(fd)?;
    if f.is_path() {
        return Err(EBADF);
    }
    if matches!(f.kind, Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_)) {
        return Err(ESPIPE);
    }
    if len < 0 || advice > 5 {
        return Err(EINVAL);
    }
    if advice == 4 {
        if let Kind::Inode { fs, loc, .. } = &f.kind {
            if f.writable() {
                let _ = usermm::page_cache_fsync(fs, loc.ino);
            }
            let pos = if off > 0 { off as u64 } else { 0u64 };
            let start = pos & !(PAGE - 1);
            let end = if len == 0 {
                u64::MAX
            } else {
                pos.saturating_add(len as u64)
            };
            usermm::evict_file_cache(fs, loc.ino, start, end);
        }
    }
    Ok(0)
}

pub(crate) fn sys_personality(pers: u32) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    if pers == 0xffff_ffff {
        return Ok(p.personality.load() as i64);
    }
    Ok(p.personality.swap(pers) as i64)
}

/// remap_file_pages(): deprecated, and since 4.0 an mmap of the same file
/// over the range at the new offset (mm/mmap.c).
pub(crate) fn sys_remap_file_pages(start: u64, size: u64, prot: u64, pgoff: u64) -> R {
    if prot != 0 {
        return Err(EINVAL);
    }
    let start = start & !(PAGE - 1);
    let size = size & !(PAGE - 1);
    let end = match start.checked_add(size) {
        Some(e) if e > start => e,
        _ => return Err(EINVAL),
    };
    if pgoff.checked_add(size / PAGE).is_none() {
        return Err(EINVAL);
    }
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    let mut g = mm.lock();
    let (f, v_prot, sysv_id, may_write, wipe_on_fork, dontdump) = {
        let v = match g.find(start) {
            Some(found) => found,
            None => return Err(EINVAL),
        };
        // one VMA only: the C also walks on through contiguous ones of the same file
        if !v.shared || end > v.end {
            return Err(EINVAL);
        }
        let f = match v.file {
            Some((ref ff, _)) => ff.clone(),
            None => return Err(EINVAL),
        };
        let sysv_id = match v.sysv {
            Some(ref a) => Some(a.id()),
            None => None,
        };
        (f, v.prot, sysv_id, v.may_write, v.wipe_on_fork, v.dontdump)
    };
    // the old mapping goes first: its shm_close() may destroy a segment
    // marked for removal, and then the new one cannot open it
    g.remove_range(start, end);
    let sysv = match sysv_id {
        Some(id) => match crate::ipc::shm_reattach(id) {
            Some(a) => Some(a),
            None => return Err(EINVAL),
        },
        None => None,
    };
    let file_off = match pgoff.checked_mul(PAGE) {
        Some(o) => o,
        None => return Err(EINVAL),
    };
    g.insert(Vma {
        start,
        end,
        prot: v_prot,
        shared: true,
        file: Some((f, file_off)),
        grows_down: false,
        is_brk: false,
        file_end: u64::MAX,
        sysv,
        special: None,
        locked: false,
        may_write,
        wipe_on_fork,
        dontdump,
        sealed: false,
        hugetlb: false,
        anon_name: None,
        wr_guard: None,
    });
    Ok(0)
}

pub(crate) fn sys_munmap(addr: u64, len: u64) -> (res: R)
    ensures
        ((addr % PAGE) != 0u64 || len == 0u64) ==> res == Err::<i64, i32>(EINVAL),
        res.is_ok() ==> res.unwrap() == 0i64,
{
    let (len, end) = validate_munmap_bounds(addr, len)?;
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    let deferred = {
        let mut g = mm.lock();
        let exact_clean = match g.vmas.get(&addr) {
            Some(v) => v.end >= end && !v.sealed && !v.hugetlb,
            None => false,
        };
        if !exact_clean {
            if g.range_sealed(addr, end) {
                return Err(EPERM);
            }
            let touches_hugetlb = vmas_any_hugetlb(&g.vmas, addr, end);
            validate_munmap_hugetlb(addr, len, touches_hugetlb)?;
            let splits = vmas_any_splits(&g.vmas, addr, end);
            if splits && g.vmas.len().saturating_add(1) > usermm::MAX_MAP_COUNT.load_relaxed() as usize {
                return Err(ENOMEM);
            }
        }
        g.remove_range_deferred(addr, end)
    };
    usermm::drop_unmap_deferred(deferred);
    Ok(0)
}

pub(crate) fn sys_mprotect(addr: u64, len: u64, prot: u32) -> (res: R)
    ensures
        (addr % PAGE) != 0u64 ==> res == Err::<i64, i32>(EINVAL),
        res.is_ok() ==> res.unwrap() == 0i64,
{
    let end = match validate_mprotect_bounds(addr, len)? {
        Some(e) => e,
        None => return Ok(0),
    };
    if (prot & image_mm_sched::mm_ext::PROT_MTE) != 0u32 && !crate::numa_mm::hw_mte_supported() {
        return Err(EINVAL);
    }
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    let mut inv_targets: [(usize, vfs::Ino); 4] = [(0, 0); 4];
    let mut inv_cnt: usize = 0;
    let mut inv_extra: Vec<(usize, vfs::Ino)> = Vec::new();
    let prot_ok = {
        let mut g = mm.lock();
        if g.range_sealed(addr, end) {
            return Err(EPERM);
        }
        if prot & PROT_WRITE != 0 {
            let add_bytes = vmas_mprotect_check_write(&g.vmas, addr, end)?;
            if add_bytes > 0 && !usermm::check_overcommit(add_bytes / 1024, false) {
                return Err(ENOMEM);
            }
        }
        let ok = g.protect(addr, end, prot);
        if ok && (prot & PROT_WRITE) != 0 && usermm::has_any_ro_runs() {
            let mut keys: Vec<u64> = Vec::new();
            g.collect_overlapping_vma_keys(addr, end, &mut keys);
            let mut ki: usize = 0;
            while ki < keys.len()
                invariant
                    0 <= ki <= keys@.len(),
                    inv_cnt <= 4usize,
                decreases keys@.len() - ki,
            {
                if let Some(v) = g.vmas.get(&keys[ki]) {
                    if v.shared && !v.hugetlb && v.special.is_none() {
                        if let Some((ref f, _)) = v.file {
                            if usermm::is_memfs_rorun_fs(f.fs.name()) {
                                let pair = (f.fs.sb_id(), f.ino);
                                if inv_cnt < 4usize {
                                    inv_targets[inv_cnt] = pair;
                                    inv_cnt += 1;
                                } else {
                                    inv_extra.push(pair);
                                }
                            }
                        }
                    }
                }
                ki += 1;
            }
        }
        ok
    };
    let mut ii: usize = 0;
    while ii < inv_cnt
        invariant 0 <= ii <= inv_cnt <= 4usize,
        decreases inv_cnt - ii,
    {
        usermm::invalidate_ro_runs(inv_targets[ii].0, inv_targets[ii].1);
        ii += 1;
    }
    let mut ei: usize = 0;
    while ei < inv_extra.len()
        invariant 0 <= ei <= inv_extra@.len(),
        decreases inv_extra@.len() - ei,
    {
        usermm::invalidate_ro_runs(inv_extra[ei].0, inv_extra[ei].1);
        ei += 1;
    }
    if prot_ok {
        Ok(0)
    } else {
        Err(ENOMEM)
    }
}

pub(crate) fn sys_madvise(addr: u64, len: u64, advice: u32) -> (res: R)
    ensures
        ((addr & ((PAGE - 1u64) as u64)) != 0u64
            || !crate::syscall::spec_valid_madvise_advice(advice)) ==> res == Err::<i64, i32>(EINVAL),
        (len > 0u64 && ((addr as int) + (len as int) > (crate::usermm::TASK_SIZE as int)))
            ==> res.is_err(),
{
    const MADV_HWPOISON: u32 = 100;
    const MADV_SOFT_OFFLINE: u32 = 101;
    const MADV_GUARD_INSTALL: u32 = 102;
    const MADV_GUARD_REMOVE: u32 = 103;
    let end = match validate_madvise_args(addr, len, advice)? {
        Some(e) => e,
        None => return Ok(0),
    };
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    if advice == 3 {
        let spans = {
            let mut g = mm.lock();
            g.collect_willneed_spans(addr, end)?
        };
        usermm::populate_willneed_spans(&spans);
        return Ok(0);
    }
    if advice == 9 {
        let (spans, def) = {
            let mut g = mm.lock();
            let sp = g.collect_remove_spans(addr, end)?;
            let (_, d) = g.discard_deferred(addr, end);
            (sp, d)
        };
        usermm::drop_unmap_deferred(def);
        let mut si: usize = 0;
        while si < spans.len()
            invariant 0 <= si <= spans@.len(),
            decreases spans@.len() - si,
        {
            let (ref f, foff, flen) = spans[si];
            let _ = f.fs.fs_ctl(f.ino, vfs::FsOp::Fallocate {
                mode: usermm::FALLOC_FL_PUNCH_HOLE | usermm::FALLOC_FL_KEEP_SIZE,
                off: foff,
                len: flen,
            });
            usermm::punch_file_cache_and_unmap(&f.fs, f.ino, foff, foff.saturating_add(flen));
            si += 1;
        }
        return Ok(0);
    }
    let deferred = {
        let mut g = mm.lock();
        match advice {
            MADV_HWPOISON => {
                if !g.is_mapped(addr, end) {
                    return Err(ENOMEM);
                }
                require_cap(crate::perm::has(crate::perm::CAP_SYS_ADMIN))?;
                g.poison_range(addr, end);
                crate::numa_mm::memory_failure_record(addr / PAGE, false, true);
                usermm::UnmapDeferred::empty()
            }
            MADV_SOFT_OFFLINE => {
                if !g.is_mapped(addr, end) {
                    return Err(ENOMEM);
                }
                require_cap(crate::perm::has(crate::perm::CAP_SYS_ADMIN))?;
                crate::numa_mm::memory_failure_record(addr / PAGE, true, true);
                usermm::UnmapDeferred::empty()
            }
            MADV_GUARD_INSTALL | MADV_GUARD_REMOVE => {
                if !g.is_mapped(addr, end) {
                    return Err(ENOMEM);
                }
                g.set_guard(addr, end, advice == MADV_GUARD_INSTALL);
                usermm::UnmapDeferred::empty()
            }
            22 | 23 => {
                if !g.is_mapped(addr, end) {
                    return Err(ENOMEM);
                }
                usermm::UnmapDeferred::empty()
            }
            _ => g.madvise_deferred(addr, end, advice)?,
        }
    };
    usermm::drop_unmap_deferred(deferred);
    Ok(0)
}

pub open spec fn spec_process_madvise_remote_valid(behavior: u32) -> bool {
    behavior == 3u32 || behavior == 20u32 || behavior == 21u32 || behavior == 25u32
}

pub const fn process_madvise_remote_valid(behavior: u32) -> (ok: bool)
    ensures
        ok <==> spec_process_madvise_remote_valid(behavior),
{
    behavior == 3 || behavior == 20 || behavior == 21 || behavior == 25
}

pub open spec fn spec_process_madvise_behavior_valid(behavior: u32) -> bool {
    crate::syscall::spec_valid_madvise_advice(behavior) || behavior == 25u32
}

pub const fn process_madvise_behavior_valid(behavior: u32) -> (ok: bool)
    ensures
        ok <==> spec_process_madvise_behavior_valid(behavior),
{
    valid_madvise_advice(behavior) || behavior == 25
}

/// Linux `process_madvise(2)` (syscall 440, `mm/madvise.c:2085-2152`):
/// apply `MADV_COLD` / `MADV_PAGEOUT` / `MADV_WILLNEED` / `MADV_COLLAPSE` (or any
/// valid `madvise` behavior on self) across an `iovec` vector in target `pidfd`'s `mm`.
pub(crate) fn sys_process_madvise(
    pidfd: i32,
    vec_ptr: u64,
    vlen: usize,
    behavior: u32,
    flags: u32,
) -> (res: R)
    ensures
        flags != 0u32 ==> res == Err::<i64, i32>(EINVAL),
{
    const MADV_HWPOISON: u32 = 100;
    const MADV_SOFT_OFFLINE: u32 = 101;
    const MADV_GUARD_INSTALL: u32 = 102;
    const MADV_GUARD_REMOVE: u32 = 103;
    const MADV_COLLAPSE: u32 = 25;

    if flags != 0 {
        return Err(EINVAL);
    }
    let (iovs, _total_bytes) = read_iovecs(vec_ptr, vlen)?;
    let f = file(pidfd)?;
    let (target_pid, target_pidfd_id) = match &f.kind {
        Kind::Anon(ah) => match ah.as_pidfd() {
            Some(pf) => (pf.pid, pf.pidfd_id),
            None => return Err(EINVAL),
        },
        _ => return Err(EINVAL),
    };
    let target = match process::find_process(target_pid) {
        Some(p) => {
            if p.pidfd_id != target_pidfd_id || p.zombie.load() || p.exiting.load() {
                return Err(ESRCH);
            }
            p
        }
        None => return Err(ESRCH),
    };
    let me = match current_process() {
        Some(p) => p,
        None => return Err(ESRCH),
    };
    crate::ptrace::ptrace_may_access(&me, &target)?;
    if !process_madvise_behavior_valid(behavior) {
        return Err(EINVAL);
    }
    let remote = target.pid != me.pid;
    if remote && !process_madvise_remote_valid(behavior) {
        return Err(EINVAL);
    }
    if remote && !crate::perm::has(crate::perm::CAP_SYS_NICE) {
        return Err(EPERM);
    }
    const MAX_ADVISED: usize = i64::MAX as usize;
    let target_mm = target.mm.lock_irqsave().clone();
    let mut advised: usize = 0;
    let mut i: usize = 0;
    while i < iovs.len()
        invariant
            flags == 0u32,
            0 <= i <= iovs@.len(),
            advised <= MAX_ADVISED,
        decreases iovs@.len() - i,
    {
        let base = crate::uaccess::untagged_user_va(iovs[i][0]);
        let len = iovs[i][1];
        i += 1;
        let step_res: core::result::Result<(), i32> = if len == 0 {
            if (base & (PAGE - 1)) != 0 {
                Err(EINVAL)
            } else {
                Ok(())
            }
        } else if (base & (PAGE - 1)) != 0 {
            Err(EINVAL)
        } else {
            let aligned_len = if len > usermm::TASK_SIZE {
                if advised > 0 {
                    return Ok(advised as i64);
                }
                return Err(EINVAL);
            } else {
                page_up(len)
            };
            let end = match base.checked_add(aligned_len) {
                Some(e) if e <= usermm::TASK_SIZE && e >= base => e,
                _ => {
                    if advised > 0 {
                        return Ok(advised as i64);
                    }
                    return Err(EINVAL);
                }
            };
            let psi_t0 = if behavior == 20 || behavior == 21 { crate::time::now_ns() } else { 0 };
            let mut willneed_spans: Vec<usermm::WillneedSpan> = Vec::new();
            let mut remove_spans: Vec<(alloc::sync::Arc<usermm::FileRef>, u64, u64)> = Vec::new();
            let deferred_res = {
                let mut g = target_mm.lock();
                if !g.is_mapped(base, end) {
                    Err(ENOMEM)
                } else {
                    match behavior {
                        3 => match g.collect_willneed_spans(base, end) {
                            Ok(sp) => {
                                willneed_spans = sp;
                                Ok(usermm::UnmapDeferred::empty())
                            }
                            Err(e) => Err(e),
                        },
                        9 => match g.collect_remove_spans(base, end) {
                            Ok(sp) => {
                                remove_spans = sp;
                                let (_, d) = g.discard_deferred(base, end);
                                Ok(d)
                            }
                            Err(e) => Err(e),
                        },
                        MADV_HWPOISON => {
                            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                                Err(EPERM)
                            } else {
                                g.poison_range(base, end);
                                crate::numa_mm::memory_failure_record(base / PAGE, false, true);
                                Ok(usermm::UnmapDeferred::empty())
                            }
                        }
                        MADV_SOFT_OFFLINE => {
                            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                                Err(EPERM)
                            } else {
                                crate::numa_mm::memory_failure_record(base / PAGE, true, true);
                                Ok(usermm::UnmapDeferred::empty())
                            }
                        }
                        MADV_GUARD_INSTALL | MADV_GUARD_REMOVE => {
                            g.set_guard(base, end, behavior == MADV_GUARD_INSTALL);
                            Ok(usermm::UnmapDeferred::empty())
                        }
                        22 | 23 | MADV_COLLAPSE => Ok(usermm::UnmapDeferred::empty()),
                        _ => g.madvise_deferred(base, end, behavior),
                    }
                }
            };
            match deferred_res {
                Ok(def) => {
                    usermm::drop_unmap_deferred(def);
                    if !willneed_spans.is_empty() {
                        usermm::populate_willneed_spans(&willneed_spans);
                    }
                    let mut si: usize = 0;
                    while si < remove_spans.len()
                        invariant 0 <= si <= remove_spans@.len(),
                        decreases remove_spans@.len() - si,
                    {
                        let (ref f, foff, flen) = remove_spans[si];
                        let _ = f.fs.fs_ctl(f.ino, vfs::FsOp::Fallocate {
                            mode: usermm::FALLOC_FL_PUNCH_HOLE | usermm::FALLOC_FL_KEEP_SIZE,
                            off: foff,
                            len: flen,
                        });
                        usermm::punch_file_cache_and_unmap(&f.fs, f.ino, foff, foff.saturating_add(flen));
                        si += 1;
                    }
                    if psi_t0 != 0 {
                        let dt = crate::time::now_ns().saturating_sub(psi_t0);
                        if dt > 0 {
                            crate::psi::record_stall_ns(
                                crate::psi::PsiResource::Memory,
                                crate::cgroup::current_v2_id(),
                                dt,
                                dt,
                            );
                        }
                    }
                    Ok(())
                }
                Err(e) => Err(e),
            }
        };
        match step_res {
            Ok(()) => {
                let add_len = if len > (MAX_ADVISED as u64) { MAX_ADVISED } else { len as usize };
                let next_adv = advised.saturating_add(add_len);
                advised = if next_adv <= MAX_ADVISED { next_adv } else { MAX_ADVISED };
            }
            Err(e) => {
                if advised > 0 {
                    return Ok(advised as i64);
                }
                return Err(e);
            }
        }
    }
    Ok(advised as i64)
}

pub(crate) fn sys_mremap(old: u64, old_len: u64, new_len: u64, flags: u32, new_addr: u64) -> R {
    const MREMAP_MAYMOVE: u32 = 1;
    const MREMAP_FIXED: u32 = 2;
    const MREMAP_DONTUNMAP: u32 = 4;
    let (ol, nl, old_end, _dst_end) = validate_mremap_args(old, old_len, new_len, flags, new_addr)?;
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    let mut g = mm.lock();
    let p_end = old.saturating_add(PAGE);
    let check_end = if old_end > p_end { old_end } else { p_end };
    if g.range_sealed(old, check_end) {
        return Err(EPERM);
    }
    if flags & MREMAP_FIXED != 0 && g.range_sealed(new_addr, new_addr + nl) {
        return Err(EPERM);
    }
    let v = match g.find(old) {
        Some(found) => found.clone_meta(),
        None => return Err(EFAULT),
    };
    // An in-place shrink (no MREMAP_FIXED or MREMAP_DONTUNMAP) only unmaps the
    // tail, across VMAs if need be (shrink_vma()); everything else must stay
    // within the VMA at `old`.
    let shrink_in_place = flags & (MREMAP_FIXED | MREMAP_DONTUNMAP) == 0 && nl <= ol;
    if old_end > v.end && !shrink_in_place {
        return Err(EFAULT);
    }
    if ol == 0 && (!v.shared || v.special.is_some()) {
        return Err(EINVAL);
    }
    if v.special.is_some() && nl > ol {
        return Err(EFAULT);
    }
    if v.locked && nl > ol && !crate::perm::has(14) {
        let ml = match current_process() {
            Some(p) => p.rlimits.lock_irqsave()[8][0],
            None => u64::MAX,
        };
        if ((g.locked_pages() as u64).saturating_mul(PAGE)).saturating_add(nl - ol) > ml {
            return Err(EAGAIN);
        }
    }
    if v.hugetlb {
        let m = usermm::HUGE_PAGE_SIZE - 1;
        if (old & m) != 0 || (ol & m) != 0 || (nl & m) != 0 || (flags & MREMAP_FIXED != 0 && (new_addr & m) != 0) {
            return Err(EINVAL);
        }
    }
    if flags & MREMAP_DONTUNMAP != 0 && v.special.is_some() {
        return Err(EINVAL);
    }
    if flags & (MREMAP_FIXED | MREMAP_DONTUNMAP) == 0 {
        let new_end = match old.checked_add(nl) {
            Some(e) => e,
            None => return Err(ENOMEM),
        };
        if new_end <= usermm::TASK_SIZE {
            if nl <= ol {
                let def = g.remove_range_deferred(new_end, old_end);
                vfs::vops::drop_val(g);
                usermm::drop_unmap_deferred(def);
                return Ok(old as i64);
            }
            if old_end == v.end && !vmas_has_conflict_after(&g.vmas, old, new_end) {
                let rlim_as = proc_rlim_as();
                if rlim_as < u64::MAX {
                    let cur_as = vmas_total_bytes(&g.vmas);
                    if cur_as.saturating_add(nl - ol) > rlim_as {
                        return Err(ENOMEM);
                    }
                }
                if v.hugetlb && nl > ol {
                    if v.shared {
                        if let Some((ref f, off)) = v.file {
                            let s_off = off.saturating_add(old.saturating_sub(v.start)).saturating_add(ol);
                            let e_off = off.saturating_add(old.saturating_sub(v.start)).saturating_add(nl);
                            let key = f.fs.sb_id();
                            usermm::hugetlb_op(usermm::HugetlbOp::ReserveInode(
                                key,
                                f.ino,
                                s_off / usermm::HUGE_PAGE_SIZE,
                                e_off / usermm::HUGE_PAGE_SIZE,
                            ))?;
                            if vfs::vops::str_eq(f.fs.name(), "hugetlbfs") && (v.prot & PROT_WRITE) != 0 {
                                if let Ok(a) = f.fs.getattr(f.ino) {
                                    if a.size < e_off {
                                        let _ = f.fs.setattr(
                                            f.ino,
                                            &vfs::SetAttr { size: Some(e_off), ..Default::default() },
                                        );
                                    }
                                }
                            }
                        }
                    } else {
                        let add = (nl - ol) / usermm::HUGE_PAGE_SIZE;
                        usermm::hugetlb_op(usermm::HugetlbOp::ReservePriv(add))?;
                        let hp_step = usermm::HUGE_PAGE_SIZE;
                        if hp_step == 0 { return Err(EINVAL); }
                        let mut va_hp = old.saturating_add(ol);
                        if va_hp < new_end {
                            let hp_n: u64 = (new_end - va_hp - 1) / hp_step + 1;
                            let mut hp_i: u64 = 0;
                            while hp_i < hp_n && va_hp < new_end
                                invariant
                                    0 <= hp_i <= hp_n,
                                decreases hp_n - hp_i,
                            {
                                g.hugetlb_priv_resv.insert(va_hp);
                                hp_i += 1;
                                if new_end - va_hp <= hp_step {
                                    break;
                                }
                                va_hp = va_hp + hp_step;
                            }
                        }
                    }
                }
                if !v.shared && v.file.is_none() && v.special.is_none() && !v.hugetlb && (v.prot & PROT_WRITE != 0)
                    && !usermm::check_overcommit((nl - ol) / 1024, false)
                {
                    return Err(ENOMEM);
                }
                if let Some(mut nv) = g.vmas.remove(&v.start) {
                    nv.end = new_end;
                    g.vmas.insert(nv.start, nv);
                }
                g.sync_committed();
                return Ok(old as i64);
            }
        }
        if flags & MREMAP_MAYMOVE == 0 {
            return Err(ENOMEM);
        }
    }
    if nl > ol && !v.shared && v.file.is_none() && v.special.is_none() && !v.hugetlb && (v.prot & PROT_WRITE != 0)
        && !usermm::check_overcommit((nl - ol) / 1024, false)
    {
        return Err(ENOMEM);
    }
    let new = if flags & MREMAP_FIXED != 0 {
        new_addr
    } else if v.hugetlb {
        match g.find_free_aligned(nl, usermm::HUGE_PAGE_SIZE) {
            Some(a) => a,
            None => return Err(ENOMEM),
        }
    } else {
        match g.find_free(nl) {
            Some(a) => a,
            None => return Err(ENOMEM),
        }
    };
    let new_end_m = match new.checked_add(nl) {
        Some(e) => e,
        None => return Err(ENOMEM),
    };
    if v.hugetlb && nl > ol {
        if v.shared {
            if let Some((ref f, off)) = v.file {
                let s_off = off.saturating_add(old.saturating_sub(v.start)).saturating_add(ol);
                let e_off = off.saturating_add(old.saturating_sub(v.start)).saturating_add(nl);
                let key = f.fs.sb_id();
                usermm::hugetlb_op(usermm::HugetlbOp::ReserveInode(
                    key,
                    f.ino,
                    s_off / usermm::HUGE_PAGE_SIZE,
                    e_off / usermm::HUGE_PAGE_SIZE,
                ))?;
                if vfs::vops::str_eq(f.fs.name(), "hugetlbfs") && (v.prot & PROT_WRITE) != 0 {
                    if let Ok(a) = f.fs.getattr(f.ino) {
                        if a.size < e_off {
                            let _ = f.fs.setattr(
                                f.ino,
                                &vfs::SetAttr { size: Some(e_off), ..Default::default() },
                            );
                        }
                    }
                }
            }
        } else {
            let add = (nl - ol) / usermm::HUGE_PAGE_SIZE;
            usermm::hugetlb_op(usermm::HugetlbOp::ReservePriv(add))?;
        }
    }
    // mremap_to(): MREMAP_FIXED unmaps the destination first and then looks
    // the source up again; an old_len 0 copy onto its own source loses it.
    if flags & MREMAP_FIXED != 0 && ol == 0 && new <= old && old < new_end_m {
        let def = g.remove_range_deferred(new, new_end_m);
        vfs::vops::drop_val(g);
        usermm::drop_unmap_deferred(def);
        return Err(EFAULT);
    }
    g.remap_move(old, ol, new, nl, flags & MREMAP_DONTUNMAP != 0)?;
    if v.hugetlb && !v.shared && nl > ol {
        let hp_step = usermm::HUGE_PAGE_SIZE;
        if hp_step == 0 { return Err(EINVAL); }
        let mut va_hp = new.saturating_add(ol);
        if va_hp < new_end_m {
            let hp_n: u64 = (new_end_m - va_hp - 1) / hp_step + 1;
            let mut hp_i: u64 = 0;
            while hp_i < hp_n && va_hp < new_end_m
                invariant
                    0 <= hp_i <= hp_n,
                decreases hp_n - hp_i,
            {
                g.hugetlb_priv_resv.insert(va_hp);
                hp_i += 1;
                if new_end_m - va_hp <= hp_step {
                    break;
                }
                va_hp = va_hp + hp_step;
            }
        }
    }
    Ok(new as i64)
}

pub(crate) fn sys_mseal(addr: u64, len: u64, flags: u64) -> (res: R)
    ensures
        (flags != 0u64 || (addr % PAGE) != 0u64) ==> res == Err::<i64, i32>(EINVAL),
        res.is_ok() ==> res.unwrap() == 0i64,
{
    let end = match validate_mseal_args(addr, len, flags)? {
        Some(e) => e,
        None => return Ok(0),
    };
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    let mut g = mm.lock();
    if !g.is_mapped(addr, end) {
        return Err(ENOMEM);
    }
    g.set_vma_flag(addr, end, |v| v.sealed = true);
    g.has_sealed = true;
    Ok(0)
}

} // verus!

