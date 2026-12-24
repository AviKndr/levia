// SPDX-License-Identifier: Apache-2.0
//! Credentials and permission checks: struct cred (include/linux/cred.h),
//! generic_permission() and the capability shortcuts (fs/namei.c,
//! kernel/capability.c), and the set*id family (kernel/sys.c).
//!
//! Capabilities are the four sets of struct cred (effective, permitted,
//! inheritable, bounding), changed on set*id as cap_emulate_setxuid() does
//! and recomputed on exec for root as cap_bprm_creds_from_file() does.
//! Ambient capabilities and file capabilities are not implemented (bug M6-14).
extern crate alloc;
use crate::process::current_process;
use alloc::string::String;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{push_dec_i64, push_dec_u64, push_hex_u64};
use vfs::{Attr, Ino, Loc, Vfs};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_sec::perm::*;

verus! {

/// A thread's credentials: its own (`Thread::own_cred`) when it has them,
/// else the thread group leader's, `base`.
pub fn pick_cred(own: Option<Cred>, base: Cred) -> (c: Cred)
    ensures
        own.is_none() ==> c == base,
        own.is_some() ==> c == own.unwrap(),
{
    match own {
        Some(o) => o,
        None => base,
    }
}

pub fn current() -> Cred {
    if let Some(oc) = crate::sched::current_override_cred() {
        return oc;
    }
    let mut tk: Option<&'static crate::sched::Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = th {
        if t.own_cred_active.load() {
            let own = *t.own_cred.lock_irqsave();
            if let Some(c) = own {
                return c;
            }
        }
    }
    match current_process() {
        Some(p) => p.cred(),
        None => Cred::root(),
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_uid() -> u32 {
    crate::sched::current_cred_uid_fast()
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_euid() -> u32 {
    crate::sched::current_cred_euid_fast()
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_egid() -> u32 {
    crate::sched::current_cred_egid_fast()
}

/// capable(): the caller's effective set has `cap` (in init userns) and Landlock ABI v12 allows it.
pub fn has(cap: u32) -> (r: bool)
    ensures
        r ==> cap < 64u32,
{
    if cap >= 64u32 {
        return false;
    }
    let userns = crate::sched::current_cred_userns_fast();
    if userns != 0u32 {
        return false;
    }
    let cap_eff = crate::sched::current_cred_cap_eff_fast();
    image_sec::perm::cred_grants_cap(userns, cap_eff, cap)
        && crate::landlock::landlock_may_capability(cap).is_ok()
}

fn cred_wrt_inode(p: &crate::process::Process, c: &Cred, a: &Attr) -> (eff: Cred)
    ensures
        eff.fsuid == c.fsuid,
        eff.fsgid == c.fsgid,
        eff.uid == c.uid,
        eff.gid == c.gid,
        eff.euid == c.euid,
        eff.egid == c.egid,
        eff.ngroups == c.ngroups,
        eff.groups == c.groups,
{
    let mut eff = *c;
    if eff.userns != 0 {
        let uns = match crate::sched::current_override_userns() {
            Some(u) => u,
            None => p.ns.lock_irqsave().user.clone(),
        };
        if uns.from_host(a.uid, false) != crate::nsproxy::OVERFLOW_ID
            && uns.from_host(a.gid, true) != crate::nsproxy::OVERFLOW_ID
        {
            eff.userns = 0;
            if crate::landlock::is_active() {
                if crate::landlock::landlock_may_capability(CAP_DAC_OVERRIDE).is_err() {
                    eff.cap_eff &= !(1u64 << (CAP_DAC_OVERRIDE as u64));
                }
                if crate::landlock::landlock_may_capability(CAP_DAC_READ_SEARCH).is_err() {
                    eff.cap_eff &= !(1u64 << (CAP_DAC_READ_SEARCH as u64));
                }
                if crate::landlock::landlock_may_capability(CAP_FOWNER).is_err() {
                    eff.cap_eff &= !(1u64 << (CAP_FOWNER as u64));
                }
                if crate::landlock::landlock_may_capability(CAP_CHOWN).is_err() {
                    eff.cap_eff &= !(1u64 << (CAP_CHOWN as u64));
                }
                if crate::landlock::landlock_may_capability(CAP_FSETID).is_err() {
                    eff.cap_eff &= !(1u64 << (CAP_FSETID as u64));
                }
            }
        }
    }
    eff
}

fn eff_cred_proc() -> Option<alloc::sync::Arc<crate::process::Process>> {
    match current_process() {
        Some(p) => Some(p),
        None => crate::sched::current_override_proc(),
    }
}

pub fn cred_for_inode(a: &Attr) -> Cred {
    match eff_cred_proc() {
        Some(p) => {
            let c = current();
            cred_wrt_inode(&*p, &c, a)
        }
        None => Cred::root(),
    }
}

/// capable_wrt_inode_uidgid(): `cap` in caller's effective set (and Landlock v12),
/// either in init userns or in a child userns where both `a.uid` and `a.gid` map.
pub fn capable_wrt_inode(a: &Attr, cap: u32) -> (r: bool)
    ensures
        r ==> cap < 64u32,
{
    if cap >= 64 || crate::landlock::landlock_may_capability(cap).is_err() {
        return false;
    }
    match eff_cred_proc() {
        Some(p) => {
            let c = current();
            if (c.cap_eff & (1u64 << (cap as u64))) == 0 {
                return false;
            }
            if c.userns == 0 {
                return true;
            }
            let uns = match crate::sched::current_override_userns() {
                Some(u) => u,
                None => p.ns.lock_irqsave().user.clone(),
            };
            uns.from_host(a.uid, false) != crate::nsproxy::OVERFLOW_ID
                && uns.from_host(a.gid, true) != crate::nsproxy::OVERFLOW_ID
        }
        None => Cred::root().has(cap),
    }
}

/// Lock-free `inode_permission()` fast path for the current process in init userns without Landlock.
pub fn check_fast_current(a: &Attr, mask: u32) -> (res: Result<(), i32>)
    ensures
        (mask <= 7u32 && ((((a.mode >> 6) & (a.mode >> 3) & a.mode) & mask) == mask)) ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if mask <= 7 && ((((a.mode >> 6) & (a.mode >> 3) & a.mode) & mask) == mask) {
        return Ok(());
    }
    if crate::sched::STARTED.load_relaxed()
        && crate::sched::current_cred_userns_fast() == 0
        && !crate::landlock::is_active()
    {
        let fsuid = crate::sched::current_cred_fsuid_fast();
        let mode = a.mode;
        if fsuid == a.uid && (((mode >> 6) & 7) & mask) == mask {
            return Ok(());
        }
        let cap_eff = crate::sched::current_cred_cap_eff_fast();
        let isdir = (mode & vfs::S_IFMT) == vfs::S_IFDIR;
        if ((cap_eff >> (CAP_DAC_OVERRIDE as u64)) & 1u64) != 0
            && ((mask & vfs::MAY_EXEC) == 0 || isdir || (mode & 0o111) != 0)
        {
            return Ok(());
        }
        if ((cap_eff >> (CAP_DAC_READ_SEARCH as u64)) & 1u64) != 0
            && (mask == vfs::MAY_READ || (isdir && (mask & vfs::MAY_WRITE) == 0))
        {
            return Ok(());
        }
    }
    check(a, mask)
}

/// inode_permission() with the caller's fs ids.
pub fn check(a: &Attr, mask: u32) -> (res: Result<(), i32>)
    ensures
        (mask <= 7u32 && ((((a.mode >> 6) & (a.mode >> 3) & a.mode) & mask) == mask)) ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if mask <= 7 && ((((a.mode >> 6) & (a.mode >> 3) & a.mode) & mask) == mask) {
        return Ok(());
    }
    match current_process() {
        Some(p) => check_for_proc(&*p, a, mask),
        None => {
            let c = Cred::root();
            inode_permission(&c, a, mask, c.fsuid, c.in_group(a.gid), false, 0, false)
        }
    }
}

/// inode_permission() using an already-fetched Process (avoids extra current_process() clone).
pub fn check_for_proc(p: &crate::process::Process, a: &Attr, mask: u32) -> (res: Result<(), i32>)
    ensures
        (mask <= 7u32 && ((((a.mode >> 6) & (a.mode >> 3) & a.mode) & mask) == mask)) ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if mask <= 7 && ((((a.mode >> 6) & (a.mode >> 3) & a.mode) & mask) == mask) {
        return Ok(());
    }
    let c = match crate::sched::current_override_cred() {
        Some(oc) => oc,
        None => {
            let mut tk: Option<&'static crate::sched::Task> = None;
            let mut th: Option<&'static crate::process::Thread> = None;
            let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
            let own_c = match th {
                Some(t) => if t.own_cred_active.load() { *t.own_cred.lock_irqsave() } else { None },
                None => None,
            };
            pick_cred(own_c, p.cred())
        }
    };
    let in_g = c.in_group(a.gid);
    let r = inode_permission(&c, a, mask, c.fsuid, in_g, false, 0, false);
    if r.is_err()
        && c.userns != 0
        && (c.cap_eff & ((1u64 << (CAP_DAC_OVERRIDE as u64)) | (1u64 << (CAP_DAC_READ_SEARCH as u64)))) != 0
    {
        let eff = cred_wrt_inode(p, &c, a);
        if eff.userns == 0 {
            return inode_permission(&eff, a, mask, eff.fsuid, in_g, false, 0, false);
        }
    }
    r
}

pub fn check_loc(fs: &vfs::FsHandle, ino: vfs::Ino, a: &Attr, mask: u32) -> Result<(), i32> {
    if let Ok(vfs::FsOpReply::Bytes(acl_bytes)) = fs.fs_ctl(ino, vfs::FsOp::GetXattr("system.posix_acl_access")) {
        if !acl_bytes.is_empty() {
            let c = cred_for_inode(a);
            let ng = if c.ngroups <= NGROUPS_MAX { c.ngroups } else { NGROUPS_MAX };
            return posix_acl_or_dac_permission(&c, &c.groups[..ng], a, acl_bytes.as_slice(), mask);
        }
    }
    check(a, mask)
}

pub fn apply_default_acl(fs: &vfs::FsHandle, dir_ino: vfs::Ino, child_ino: vfs::Ino, create_mode: u32) -> bool {
    let def_bytes = match fs.fs_ctl(dir_ino, vfs::FsOp::GetXattr("system.posix_acl_default")) {
        Ok(vfs::FsOpReply::Bytes(b)) => b,
        _ => return false,
    };
    if def_bytes.is_empty() {
        return false;
    }
    let (acc_bytes, new_mode) = match image_sec::perm::posix_acl_from_default(def_bytes.as_slice(), create_mode) {
        Ok(v) => v,
        Err(_) => return false,
    };
    let _ = fs.fs_ctl(child_ino, vfs::FsOp::SetXattr {
        name: "system.posix_acl_access",
        val: acc_bytes.as_slice(),
        flags: 0,
    });
    if (create_mode & vfs::S_IFMT) == vfs::S_IFDIR {
        let _ = fs.fs_ctl(child_ino, vfs::FsOp::SetXattr {
            name: "system.posix_acl_default",
            val: def_bytes.as_slice(),
            flags: 0,
        });
    }
    let _ = fs.setattr(
        child_ino,
        &vfs::SetAttr {
            mode: Some(new_mode & 0o7777),
            uid: None,
            gid: None,
            size: None,
            atime: None,
            mtime: None,
        },
    );
    true
}

/// access(2) checks with the real ids (unless AT_EACCESS).
pub fn check_real(a: &Attr, mask: u32, effective: bool) -> Result<(), i32> {
    let c = cred_for_inode(a);
    check_real_cred(&c, a, mask, effective)
}

/// Is the caller the owner (or CAP_FOWNER)? chmod, utimes with explicit times.
pub fn owner_or_capable(a: &Attr) -> Result<(), i32> {
    let c = cred_for_inode(a);
    owner_or_capable_cred(&c, a)
}

struct KernelPermHooks;

impl vfs::PermHooks for KernelPermHooks {
    fn may(&self, a: &Attr, mask: u32) -> Result<(), i32> {
        check(a, mask)
    }
    fn fsids(&self) -> (u32, u32) {
        let c = current();
        (c.fsuid, c.fsgid)
    }
    fn may_delete_sticky(&self, dir: &Attr, victim: &Attr) -> Result<(), i32> {
        let c = cred_for_inode(victim);
        sticky_cred(&c, dir, victim)
    }
    fn root(&self) -> Option<Loc> {
        if !crate::syscall_fs::CHROOT_ACTIVE.load_relaxed() || crate::sched::current_can_walk_same_fs() {
            return None;
        }
        match current_process() {
            Some(p) => Some(p.fs.lock_irqsave().root),
            None => None,
        }
    }
}

exec static HOOKS: KernelPermHooks = KernelPermHooks;

pub fn install() {
    vfs::set_perm(&HOOKS);
}

/// mknod with the caller's ownership (the VFS applies it through the hooks).
pub fn mknod_as(ns: &Vfs, cwd: Loc, path: &str, mode: u32, rdev: u32) -> Result<Loc, i32> {
    ns.mknod(cwd, path, mode, rdev)
}

// ---- setfsuid / setfsgid / capability transitions / filecaps / audit ----------

exec static AUDIT_CLASS: LockClass = LockClass::new("audit_ring");
exec static AUDIT_RING: SpinLock<AuditRing> = SpinLock::new(&AUDIT_CLASS, AuditRing::new());

fn normalize_audit_ring(ring: &mut AuditRing)
    ensures
        final(ring).spec_wf(),
{
    if ring.len > AUDIT_RING_CAPACITY
        || (ring.len < AUDIT_RING_CAPACITY && ring.head != 0)
        || (ring.len == AUDIT_RING_CAPACITY && ring.head >= AUDIT_RING_CAPACITY)
    {
        ring.len = 0;
        ring.head = 0;
    }
}

fn normalize_cred_caps(c: &mut Cred)
    ensures
        spec_cred_cap_wf(*final(c)),
        final(c).uid == old(c).uid,
        final(c).euid == old(c).euid,
        final(c).suid == old(c).suid,
        final(c).fsuid == old(c).fsuid,
        final(c).gid == old(c).gid,
        final(c).egid == old(c).egid,
        final(c).sgid == old(c).sgid,
        final(c).fsgid == old(c).fsgid,
{
    let raw_bnd = c.cap_bnd;
    let raw_inh = c.cap_inh;
    let raw_prm = c.cap_prm;
    let raw_eff = c.cap_eff;
    let bnd = raw_bnd & CAP_FULL;
    let inh = raw_inh & CAP_FULL;
    let prm = raw_prm & CAP_FULL;
    let eff = raw_eff & prm;
    c.cap_bnd = bnd;
    c.cap_inh = inh;
    c.cap_prm = prm;
    c.cap_eff = eff;
    proof {
        assert(
            (eff & !prm) == 0u64
                && (prm & !CAP_FULL) == 0u64
                && (inh & !CAP_FULL) == 0u64
                && (bnd & !CAP_FULL) == 0u64
        ) by (bit_vector)
            requires
                bnd == (raw_bnd & CAP_FULL),
                inh == (raw_inh & CAP_FULL),
                prm == (raw_prm & CAP_FULL),
                eff == (raw_eff & prm);
    }
}

pub fn audit_log(kind: u32, syscall: u32, result: i32, arg0: u64, arg1: u64) {
    let (pid, uid) = match current_process() {
        Some(p) => (p.pid, current().uid),
        None => (0, 0),
    };
    let mut g = AUDIT_RING.lock_irqsave();
    let ring = &mut *g;
    normalize_audit_ring(ring);
    let _ = ring.push(kind, pid, uid, syscall, result, arg0, arg1);
}

#[allow(dead_code)]
pub fn audit_read_text(max_out: usize, clear: bool) -> String {
    let recs = {
        let mut g = AUDIT_RING.lock_irqsave();
        let ring = &mut *g;
        normalize_audit_ring(ring);
        let recs = ring.read_recent(max_out);
        if clear {
            ring.clear();
        }
        recs
    };
    let mut s = String::new();
    let mut i: usize = 0;
    while i < recs.len()
        invariant
            0 <= i <= recs@.len(),
        decreases recs@.len() - i,
    {
        let r = &recs[i];
        s.push_str("audit(seq=");
        push_dec_u64(&mut s, r.seq);
        s.push_str(" type=");
        push_dec_u64(&mut s, r.kind as u64);
        s.push_str(" pid=");
        push_dec_u64(&mut s, r.pid as u64);
        s.push_str(" uid=");
        push_dec_u64(&mut s, r.uid as u64);
        s.push_str(" syscall=");
        push_dec_u64(&mut s, r.syscall as u64);
        s.push_str(" res=");
        push_dec_i64(&mut s, r.result as i64);
        s.push_str(" arg0=0x");
        push_hex_u64(&mut s, r.arg0);
        s.push_str(" arg1=0x");
        push_hex_u64(&mut s, r.arg1);
        s.push_str(")\n");
        i += 1;
    }
    s
}

pub fn check_security_xattr(name: &str, is_write: bool) -> Result<(), i32> {
    let c = current();
    if let Err(e) = check_security_xattr_perm(&c, name.as_bytes(), is_write) {
        audit_log(AUDIT_AVC, 0, e, if is_write { 1 } else { 0 }, 0);
        return Err(e);
    }
    Ok(())
}

/// PR_SET_SECUREBITS: securebits live in the calling task's credentials
/// (struct cred), so a thread changes only its own.
pub fn set_securebits_current(next: u32) -> Result<u32, i32> {
    let p = match current_process() {
        Some(p) => p,
        None => return Err(EPERM),
    };
    let has_sp = crate::nsproxy::ns_capable(&crate::nsproxy::current().user, CAP_SETPCAP);
    let me = crate::process::current_thread();
    let ths = p.threads.lock_irqsave().clone();
    let mut g = p.cred.lock_irqsave();
    let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
    let mut nc = pick_cred(own, *g);
    let nv = set_securebits(nc.securebits, next, has_sp)?;
    nc.securebits = nv;
    let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
    Ok(nv)
}

/// commit_creds(): a change of euid, egid, fsuid or fsgid, or a permitted
/// set that grows, makes the process non-dumpable (fs.suid_dumpable = 0) and
/// clears the parent death signal, as Linux kernel/cred.c does; ptrace and
/// /proc/<pid> access by the new uid then need CAP_SYS_PTRACE.
pub fn reset_dumpable_on_cred_change(p: &crate::process::Process, old: &Cred, new: &Cred) {
    let caps_grow = old.userns == new.userns && (new.cap_prm & !old.cap_prm) != 0;
    if old.euid != new.euid || old.egid != new.egid || old.fsuid != new.fsuid || old.fsgid != new.fsgid || caps_grow {
        let mut pr = p.prctl.lock_irqsave();
        // PR_GET_DUMPABLE is stored inverted (1 => SUID_DUMP_DISABLE).
        (&mut *pr).insert(3, 1u64);
        // PR_SET_PDEATHSIG (task->pdeath_signal = 0).
        (&mut *pr).insert(1, 0u64);
    }
}

/// setfsuid/setfsgid: return the old value; change only if permitted.
pub fn setfsuid(u: u32) -> u32 {
    let Some(p) = current_process() else { return 0 };
    let uns = crate::nsproxy::current().user;
    let has_cap = crate::nsproxy::ns_capable(&uns, CAP_SETUID);
    let me = crate::process::current_thread();
    let ths = p.threads.lock_irqsave().clone();
    let (old_ns, before, after) = {
        let mut g = p.cred.lock_irqsave();
        let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
        let before = pick_cred(own, *g);
        let secbits = before.securebits;
        let mut c = before;
        normalize_cred_caps(&mut c);
        let old = c.fsuid;
        let old_ns = if uns.id == 0 { old } else { uns.from_host(old, false) };
        if u != NOCHANGE {
            let host_u = if uns.id == 0 { Some(u) } else { uns.to_host(u, false) };
            if let Some(hu) = host_u {
                let ns_uid = uns.from_host(c.uid, false);
                let ns_euid = uns.from_host(c.euid, false);
                let ns_suid = uns.from_host(c.suid, false);
                c.apply_setfsuid(
                    hu,
                    u,
                    ns_uid,
                    ns_euid,
                    ns_suid,
                    old_ns,
                    secbits,
                    has_cap,
                    uns.id != 0,
                );
            }
        }
        let after = c;
        let _ = p.commit_cred_locked(&mut *g, &me, &ths, after, false);
        (old_ns, before, after)
    };
    reset_dumpable_on_cred_change(&p, &before, &after);
    old_ns
}

pub fn setfsgid(x: u32) -> u32 {
    let Some(p) = current_process() else { return 0 };
    let uns = crate::nsproxy::current().user;
    let has_cap = crate::nsproxy::ns_capable(&uns, CAP_SETGID);
    let me = crate::process::current_thread();
    let ths = p.threads.lock_irqsave().clone();
    let (old_ns, before, after) = {
        let mut g = p.cred.lock_irqsave();
        let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
        let before = pick_cred(own, *g);
        let mut tc = before;
        let old = tc.fsgid;
        let old_ns = if uns.id == 0 { old } else { uns.from_host(old, true) };
        if x != NOCHANGE {
            let host_x = if uns.id == 0 { Some(x) } else { uns.to_host(x, true) };
            if let Some(hx) = host_x {
                tc.apply_setfsgid(hx, has_cap);
            }
        }
        let _ = p.commit_cred_locked(&mut *g, &me, &ths, tc, false);
        (old_ns, before, tc)
    };
    reset_dumpable_on_cred_change(&p, &before, &after);
    old_ns
}

/// kill_ok_by_cred(): may the caller signal a process with these credentials?
pub fn may_signal(target: &Cred) -> bool {
    let c = current();
    may_signal_cred(&c, target)
}

/// Apply `security.capability` (v1/v2/v3), suid/sgid, `SECBIT_*`, and ambient rules on `execve`.
pub fn apply_filecaps_on_exec(
    fs_ino: Option<(&vfs::FsHandle, Ino)>,
    a: &Attr,
    nosuid: bool,
) -> Result<bool, i32> {
    let Some(p) = current_process() else { return Ok(false) };
    let fcaps = if nosuid {
        None
    } else if let Some((fs, ino)) = fs_ino {
        match fs.fs_ctl(ino, vfs::FsOp::GetXattr("security.capability")) {
            Ok(vfs::FsOpReply::Bytes(raw)) if !raw.is_empty() => {
                match parse_vfs_cap_data(raw.as_slice()) {
                    Ok(fc) => Some(fc),
                    Err(_) => None,
                }
            }
            _ => None,
        }
    } else {
        None
    };

    let (nnp, cap_amb) = {
        let pr = p.prctl.lock_irqsave();
        let nnp = match pr.get(&38) { Some(&v) => v != 0, None => false };
        let amb = match pr.get(&47) { Some(&v) => v, None => 0u64 };
        (nnp, amb)
    };
    let tpid = match crate::process::current_thread() {
        Some(th) => th.ptracer_pid.load(),
        None => 0,
    };
    let unsafe_ptrace = tpid != 0;
    let ptracer_capable = if unsafe_ptrace {
        match crate::process::find_process(tpid) {
            Some(tr) => tr.cred().has(CAP_SETUID),
            None => false,
        }
    } else {
        true
    };

    if let Some(me) = crate::process::current_thread() {
        let me_own = *me.own_cred.lock_irqsave();
        if let Some(c) = me_own {
            let mut g = p.cred.lock_irqsave();
            let _ = p.commit_cred_locked(&mut *g, &Some(me.clone()), &alloc::vec::Vec::new(), c, true);
        }
    }
    let uns = p.ns.lock_irqsave().user.clone();
    let in_child_ns = uns.id != 0;
    let suid_mapped = !in_child_ns || uns.from_host(a.uid, false) != crate::nsproxy::OVERFLOW_ID;
    let sgid_mapped = !in_child_ns || uns.from_host(a.gid, true) != crate::nsproxy::OVERFLOW_ID;

    let out = {
        let mut g = p.cred.lock_irqsave();
        let c = &mut *g;
        normalize_cred_caps(c);
        let prev = *c;
        let secbits = prev.securebits;
        let mut new = prev;
        new.exec_suid_sgid(a.uid, a.gid, a.mode, nnp, nosuid, suid_mapped, sgid_mapped);
        let outcome = if in_child_ns {
            let mut ns_prev = prev;
            ns_prev.userns = 0;
            ns_prev.uid = uns.from_host(prev.uid, false);
            ns_prev.euid = uns.from_host(prev.euid, false);
            ns_prev.suid = uns.from_host(prev.suid, false);
            ns_prev.fsuid = uns.from_host(prev.fsuid, false);
            ns_prev.gid = uns.from_host(prev.gid, true);
            ns_prev.egid = uns.from_host(prev.egid, true);
            ns_prev.sgid = uns.from_host(prev.sgid, true);
            ns_prev.fsgid = uns.from_host(prev.fsgid, true);
            let mut ns_new = ns_prev;
            let ns_uid = uns.from_host(a.uid, false);
            let ns_gid = uns.from_host(a.gid, true);
            ns_new.exec_suid_sgid(ns_uid, ns_gid, a.mode, nnp, nosuid, suid_mapped, sgid_mapped);
            let fc = match fcaps {
                Some(mut f) => {
                    if f.revision == 3 && uns.from_host(f.rootid, false) == 0 {
                        f.rootid = 0;
                    }
                    Some(f)
                }
                None => None,
            };
            let o = ns_prev.exec_caps(
                &mut ns_new,
                cap_amb,
                secbits,
                nnp,
                unsafe_ptrace,
                ptracer_capable,
                fc,
            )?;
            if ns_new.euid == ns_prev.uid { new.euid = prev.uid; }
            if ns_new.egid == ns_prev.gid { new.egid = prev.gid; }
            new.suid = new.euid;
            new.fsuid = new.euid;
            new.sgid = new.egid;
            new.fsgid = new.egid;
            new.cap_prm = ns_new.cap_prm;
            new.cap_eff = ns_new.cap_eff;
            o
        } else {
            prev.exec_caps(
                &mut new,
                cap_amb,
                secbits,
                nnp,
                unsafe_ptrace,
                ptracer_capable,
                fcaps,
            )?
        };
        if (secbits & SECBIT_KEEP_CAPS_LOCKED) == 0 {
            new.securebits = outcome.new_secbits;
        }
        *c = new;
        p.sync_cred_mirrors(c);
        outcome
    };

    {
        let mut pr = p.prctl.lock_irqsave();
        (&mut *pr).insert(47, out.new_ambient);
        // PR_GET_DUMPABLE is stored inverted (0 => SUID_DUMP_USER, 1 => SUID_DUMP_DISABLE).
        (&mut *pr).insert(3, if out.secure_exec { 1u64 } else { 0u64 });
    }
    if out.audit_fcaps {
        audit_log(AUDIT_BPRM_FCAPS, 221, 0, p.cred().cap_eff, p.cred().cap_prm);
    }
    Ok(out.secure_exec)
}

/// capset(2)'s rules (cap_capset()): permitted only shrinks, effective
/// within permitted, inheritable within old inheritable plus permitted
/// (and the bounding set).
pub fn capset(eff: u64, prm: u64, inh: u64) -> Result<(), i32> {
    let p = match current_process() {
        Some(p) => p,
        None => return Err(EPERM),
    };
    let old_amb = {
        let pr = p.prctl.lock_irqsave();
        match pr.get(&47) {
            Some(&v) => v,
            None => 0u64,
        }
    };
    let me = crate::process::current_thread();
    let ths = p.threads.lock_irqsave().clone();
    let new_amb = {
        let mut g = p.cred.lock_irqsave();
        let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
        let mut c = pick_cred(own, *g);
        normalize_cred_caps(&mut c);
        let g_prm = c.cap_prm;
        let g_inh = c.cap_inh;
        let cur_amb = old_amb & g_prm & g_inh;
        proof {
            assert((cur_amb & !(g_prm & g_inh)) == 0u64) by (bit_vector)
                requires cur_amb == (old_amb & g_prm & g_inh);
        }
        let res_amb = apply_capset_cred(&mut c, cur_amb, eff, prm, inh)?;
        let nc = c;
        let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
        res_amb
    };
    {
        let mut pr = p.prctl.lock_irqsave();
        if let Some(amb) = (&mut *pr).get_mut(&47) {
            *amb &= new_amb;
        }
    }
    audit_log(AUDIT_CAPSET, 91, 0, eff, prm);
    Ok(())
}

} // verus!
