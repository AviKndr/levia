// SPDX-License-Identifier: Apache-2.0
//! Verified POSIX UID/GID/capability and DAC permission checks (`kernel/cred.c`, `fs/namei.c`).
use alloc::vec::Vec;
use vfs::errno::*;
#[cfg(verus_keep_ghost)]
use vfs::spec_dac_bits;
use vfs::{Attr, MAY_EXEC, MAY_READ, MAY_WRITE, S_IFDIR, S_IFLNK, S_IFMT, S_IFREG, S_ISGID, S_ISUID};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const NGROUPS_MAX: usize = 64;

pub const CAP_CHOWN: u32 = 0;
pub const CAP_DAC_OVERRIDE: u32 = 1;
pub const CAP_DAC_READ_SEARCH: u32 = 2;
pub const CAP_FOWNER: u32 = 3;
pub const CAP_FSETID: u32 = 4;
pub const CAP_KILL: u32 = 5;
pub const CAP_SETGID: u32 = 6;
pub const CAP_SETUID: u32 = 7;
pub const CAP_SETPCAP: u32 = 8;
pub const CAP_NET_BIND_SERVICE: u32 = 10;
pub const CAP_NET_ADMIN: u32 = 12;
pub const CAP_NET_RAW: u32 = 13;
pub const CAP_SYS_MODULE: u32 = 16;
pub const CAP_SYS_CHROOT: u32 = 18;
pub const CAP_SYS_PTRACE: u32 = 19;
pub const CAP_SYS_ADMIN: u32 = 21;
pub const CAP_SYS_NICE: u32 = 23;
pub const CAP_SYS_RESOURCE: u32 = 24;
pub const CAP_SYS_TIME: u32 = 25;
pub const CAP_SYS_TTY_CONFIG: u32 = 26;
pub const CAP_MKNOD: u32 = 27;
pub const CAP_LEASE: u32 = 28;
pub const CAP_BPF: u32 = 39;
pub const CAP_AUDIT_WRITE: u32 = 29;
pub const CAP_AUDIT_CONTROL: u32 = 30;
pub const CAP_SETFCAP: u32 = 31;
pub const CAP_MAC_OVERRIDE: u32 = 32;
pub const CAP_MAC_ADMIN: u32 = 33;
pub const CAP_SYSLOG: u32 = 34;
pub const CAP_WAKE_ALARM: u32 = 35;
pub const CAP_BLOCK_SUSPEND: u32 = 36;
pub const CAP_AUDIT_READ: u32 = 37;
pub const CAP_PERFMON: u32 = 38;
pub const CAP_CHECKPOINT_RESTORE: u32 = 40;
pub const CAP_LAST_CAP: u32 = 40;
pub const CAP_FULL: u64 = 0x1ff_ffff_ffff;
/// The capabilities an fs uid of 0 carries: Linux's CAP_FS_SET, what
/// setfsuid() drops and raises (cap_drop_fs_set(), cap_raise_fs_set()).
pub const CAP_FS_MASK: u64 = (1u64 << CAP_CHOWN)
    | (1u64 << CAP_MKNOD)
    | (1u64 << CAP_DAC_OVERRIDE)
    | (1u64 << CAP_DAC_READ_SEARCH)
    | (1u64 << CAP_FOWNER)
    | (1u64 << CAP_FSETID)
    | (1u64 << 9)
    | (1u64 << CAP_MAC_OVERRIDE);

pub const FS_IMMUTABLE_FL: u32 = 0x10;
pub const FS_APPEND_FL: u32 = 0x20;
pub const NOCHANGE: u32 = u32::MAX;

pub const SECBIT_NOROOT: u32 = 1 << 0;
pub const SECBIT_NOROOT_LOCKED: u32 = 1 << 1;
pub const SECBIT_NO_SETUID_FIXUP: u32 = 1 << 2;
pub const SECBIT_NO_SETUID_FIXUP_LOCKED: u32 = 1 << 3;
pub const SECBIT_KEEP_CAPS: u32 = 1 << 4;
pub const SECBIT_KEEP_CAPS_LOCKED: u32 = 1 << 5;
pub const SECBIT_NO_CAP_AMBIENT_RAISE: u32 = 1 << 6;
pub const SECBIT_NO_CAP_AMBIENT_RAISE_LOCKED: u32 = 1 << 7;
pub const SECURE_ALL_BITS: u32 =
    SECBIT_NOROOT | SECBIT_NO_SETUID_FIXUP | SECBIT_KEEP_CAPS | SECBIT_NO_CAP_AMBIENT_RAISE;
pub const SECURE_ALL_LOCKS: u32 = SECURE_ALL_BITS << 1;
pub const SECURE_ALL_UNPRIVILEGED: u32 = SECURE_ALL_BITS | SECURE_ALL_LOCKS;

pub const PTRACE_MODE_READ: u32 = 0x01;
pub const PTRACE_MODE_ATTACH: u32 = 0x02;
pub const PTRACE_MODE_NOAUDIT: u32 = 0x04;
pub const PTRACE_MODE_FSCREDS: u32 = 0x08;
pub const PTRACE_MODE_REALCREDS: u32 = 0x10;

pub const SUID_DUMP_DISABLE: u32 = 0;
pub const SUID_DUMP_USER: u32 = 1;
pub const SUID_DUMP_ROOT: u32 = 2;

pub const VFS_CAP_REVISION_MASK: u32 = 0xff00_0000;
pub const VFS_CAP_FLAGS_MASK: u32 = 0x00ff_ffff;
pub const VFS_CAP_FLAGS_EFFECTIVE: u32 = 0x0000_0001;
pub const VFS_CAP_REVISION_1: u32 = 0x0100_0000;
pub const VFS_CAP_REVISION_2: u32 = 0x0200_0000;
pub const VFS_CAP_REVISION_3: u32 = 0x0300_0000;
pub const XATTR_CAPS_SZ_1: usize = 12;
pub const XATTR_CAPS_SZ_2: usize = 20;
pub const XATTR_CAPS_SZ_3: usize = 24;

pub const AUDIT_SYSCALL: u32 = 1300;
pub const AUDIT_BPRM_FCAPS: u32 = 1321;
pub const AUDIT_CAPSET: u32 = 1322;
pub const AUDIT_SECCOMP: u32 = 1326;
pub const AUDIT_AVC: u32 = 1400;
pub const AUDIT_LANDLOCK_ACCESS: u32 = 1423;
pub const AUDIT_LANDLOCK_DOMAIN: u32 = 1424;
pub const AUDIT_ANOM_ABEND: u32 = 1701;
pub const AUDIT_RING_CAPACITY: usize = 128;

pub open spec fn spec_valid_cap(cap: u32) -> bool {
    cap <= CAP_LAST_CAP
}

pub open spec fn spec_cap_bit(cap: u32) -> u64 {
    1u64 << (cap as u64)
}

pub open spec fn spec_cap_subset(a: u64, b: u64) -> bool {
    (a & !b) == 0u64
}

pub open spec fn spec_cap_in(set: u64, cap: u32) -> bool {
    spec_valid_cap(cap) && (set & spec_cap_bit(cap)) != 0u64
}

/// POSIX capability set with all five standard masks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CapSet {
    pub effective: u64,
    pub permitted: u64,
    pub inheritable: u64,
    pub bset: u64,
    pub ambient: u64,
}

impl CapSet {
    pub open spec fn spec_wf(self) -> bool {
        spec_cap_subset(self.effective, self.permitted)
            && spec_cap_subset(self.ambient, self.permitted & self.inheritable)
            && spec_cap_subset(self.permitted, CAP_FULL)
            && spec_cap_subset(self.inheritable, CAP_FULL)
            && spec_cap_subset(self.bset, CAP_FULL)
    }

    pub const fn root() -> (s: Self)
        ensures
            s.spec_wf(),
            s.effective == CAP_FULL,
            s.permitted == CAP_FULL,
            s.inheritable == 0u64,
            s.bset == CAP_FULL,
            s.ambient == 0u64,
    {
        let s = CapSet {
            effective: CAP_FULL,
            permitted: CAP_FULL,
            inheritable: 0,
            bset: CAP_FULL,
            ambient: 0,
        };
        proof {
            assert((CAP_FULL & !CAP_FULL) == 0u64) by (bit_vector);
            assert((0u64 & !(CAP_FULL & 0u64)) == 0u64) by (bit_vector);
            assert((0u64 & !CAP_FULL) == 0u64) by (bit_vector);
        }
        s
    }

    pub const fn empty() -> (s: Self)
        ensures
            s.spec_wf(),
            s.effective == 0u64,
            s.permitted == 0u64,
            s.inheritable == 0u64,
            s.bset == CAP_FULL,
            s.ambient == 0u64,
    {
        let s = CapSet {
            effective: 0,
            permitted: 0,
            inheritable: 0,
            bset: CAP_FULL,
            ambient: 0,
        };
        proof {
            assert((0u64 & !0u64) == 0u64) by (bit_vector);
            assert((0u64 & !(0u64 & 0u64)) == 0u64) by (bit_vector);
            assert((0u64 & !CAP_FULL) == 0u64) by (bit_vector);
            assert((CAP_FULL & !CAP_FULL) == 0u64) by (bit_vector);
        }
        s
    }

    pub const fn cap_bit(cap: u32) -> (res: Option<u64>)
        ensures
            res.is_some() == spec_valid_cap(cap),
            res.is_some() ==> res.unwrap() == spec_cap_bit(cap),
            res.is_some() ==> (res.unwrap() & !CAP_FULL) == 0u64,
    {
        if cap <= CAP_LAST_CAP {
            let b = 1u64 << cap;
            proof {
                assert(((1u64 << (cap as u64)) & !0x1ff_ffff_ffffu64) == 0u64) by (bit_vector)
                    requires cap <= 40u32;
            }
            Some(b)
        } else {
            None
        }
    }

    pub const fn has_cap(&self, cap: u32) -> (ok: bool)
        ensures
            ok == spec_cap_in(self.effective, cap),
            (self.spec_wf() && ok) ==> spec_cap_in(self.permitted, cap),
    {
        if let Some(bit) = Self::cap_bit(cap) {
            let ok = (self.effective & bit) != 0;
            proof {
                if self.spec_wf() && ok {
                    let eff = self.effective;
                    let prm = self.permitted;
                    assert(((eff & bit) != 0u64) && ((eff & !prm) == 0u64) ==> ((prm & bit) != 0u64))
                        by (bit_vector);
                }
            }
            ok
        } else {
            false
        }
    }

    pub fn apply_capset(&mut self, eff: u64, prm: u64, inh: u64, has_setpcap: bool) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> (
                final(self).effective == eff
                && final(self).permitted == prm
                && final(self).inheritable == inh
                && final(self).ambient == (old(self).ambient & prm & inh)
                && final(self).bset == old(self).bset
                && spec_cap_subset(final(self).permitted, old(self).permitted)
                && spec_cap_subset(final(self).effective, old(self).permitted)
                && spec_cap_subset(final(self).ambient, old(self).ambient)
            ),
            res.is_err() ==> (*final(self) == *old(self) && res.unwrap_err() == EPERM),
    {
        if (prm & !self.permitted) != 0 {
            return Err(EPERM);
        }
        if (eff & !prm) != 0 {
            return Err(EPERM);
        }
        let inh_limit = if has_setpcap { self.inheritable | self.bset } else { self.inheritable | self.permitted };
        if (inh & !inh_limit) != 0 || (inh & !(self.inheritable | self.bset)) != 0 {
            return Err(EPERM);
        }
        let _old_prm = self.permitted;
        let _old_inh = self.inheritable;
        let _bset = self.bset;
        let old_amb = self.ambient;
        self.effective = eff;
        self.permitted = prm;
        self.inheritable = inh;
        self.ambient = old_amb & prm & inh;
        proof {
            assert(
                ((eff & !prm) == 0u64)
                && ((eff & !_old_prm) == 0u64)
                && (((old_amb & prm & inh) & !(prm & inh)) == 0u64)
                && (((old_amb & prm & inh) & !old_amb) == 0u64)
                && ((prm & !CAP_FULL) == 0u64)
                && ((inh & !CAP_FULL) == 0u64)
            ) by (bit_vector)
                requires
                    (eff & !prm) == 0u64,
                    (prm & !_old_prm) == 0u64,
                    (_old_prm & !CAP_FULL) == 0u64,
                    (inh & !(_old_inh | _bset)) == 0u64,
                    (_old_inh & !CAP_FULL) == 0u64,
                    (_bset & !CAP_FULL) == 0u64;
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub struct Cred {
    pub uid: u32, pub euid: u32, pub suid: u32, pub fsuid: u32,
    pub gid: u32, pub egid: u32, pub sgid: u32, pub fsgid: u32,
    pub ngroups: usize,
    pub groups: [u32; NGROUPS_MAX],
    pub cap_eff: u64, pub cap_prm: u64, pub cap_inh: u64, pub cap_bnd: u64,
    /// The user namespace (nsproxy's id; 0 the initial one). Its
    /// capabilities hold within it (nsproxy::ns_capable()), not here.
    pub userns: u32,
    /// SECBIT_* (prctl PR_SET_SECUREBITS), per task as in Linux's struct cred.
    pub securebits: u32,
}

pub open spec fn spec_cred_has(c: Cred, cap: u32) -> bool {
    c.userns == 0u32 && cap < 64u32 && (c.cap_eff & (1u64 << (cap as u64))) != 0u64
}

/// capable() on the two credential fields the lock-free fast path reads
/// (image `perm::has()`): the rule of `Cred::has()`, field by field.
pub fn cred_grants_cap(userns: u32, cap_eff: u64, cap: u32) -> (ok: bool)
    ensures
        ok == (userns == 0u32 && cap < 64u32 && (cap_eff & (1u64 << (cap as u64))) != 0u64),
{
    userns == 0 && cap < 64 && (cap_eff & (1u64 << cap)) != 0
}

pub open spec fn spec_cred_cap_wf(c: Cred) -> bool {
    spec_cap_subset(c.cap_eff, c.cap_prm)
        && spec_cap_subset(c.cap_prm, CAP_FULL)
        && spec_cap_subset(c.cap_inh, CAP_FULL)
        && spec_cap_subset(c.cap_bnd, CAP_FULL)
}

impl Cred {
    pub const fn root() -> (c: Cred)
        ensures
            spec_cred_cap_wf(c),
            c.uid == 0u32 && c.euid == 0u32 && c.suid == 0u32 && c.fsuid == 0u32,
            c.cap_eff == CAP_FULL && c.cap_prm == CAP_FULL && c.cap_bnd == CAP_FULL,
            c.ngroups == 0,
    {
        let c = Cred {
            uid: 0, euid: 0, suid: 0, fsuid: 0,
            gid: 0, egid: 0, sgid: 0, fsgid: 0,
            ngroups: 0, groups: [0; NGROUPS_MAX],
            cap_eff: CAP_FULL, cap_prm: CAP_FULL, cap_inh: 0, cap_bnd: CAP_FULL, userns: 0,
            securebits: 0,
        };
        proof {
            assert((CAP_FULL & !CAP_FULL) == 0u64) by (bit_vector);
            assert((0u64 & !CAP_FULL) == 0u64) by (bit_vector);
        }
        c
    }

    pub fn to_cap_set(&self, ambient: u64) -> (s: CapSet)
        requires
            spec_cred_cap_wf(*self),
            spec_cap_subset(ambient, self.cap_prm & self.cap_inh),
        ensures
            s.spec_wf(),
            s.effective == self.cap_eff,
            s.permitted == self.cap_prm,
            s.inheritable == self.cap_inh,
            s.bset == self.cap_bnd,
            s.ambient == ambient,
    {
        CapSet {
            effective: self.cap_eff,
            permitted: self.cap_prm,
            inheritable: self.cap_inh,
            bset: self.cap_bnd,
            ambient,
        }
    }

    /// capable(): in the initial user namespace. A process of a child one
    /// holds its capabilities there only (ns_capable()).
    pub fn has(&self, cap: u32) -> (ok: bool)
        ensures
            ok == spec_cred_has(*self, cap),
    {
        self.userns == 0 && cap < 64 && (self.cap_eff & (1u64 << cap)) != 0
    }

    fn contains_group(&self, primary: u32, g: u32) -> bool {
        if primary == g {
            return true;
        }
        let n = if self.ngroups <= NGROUPS_MAX { self.ngroups } else { NGROUPS_MAX };
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n <= NGROUPS_MAX,
            decreases n - i,
        {
            if self.groups[i] == g {
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn in_group(&self, g: u32) -> bool {
        self.contains_group(self.fsgid, g)
    }


    fn in_group_real(&self, g: u32) -> bool {
        self.contains_group(self.gid, g)
    }

    pub fn exec_suid_sgid(
        &mut self,
        file_uid: u32,
        file_gid: u32,
        file_mode: u32,
        nnp: bool,
        nosuid: bool,
        suid_mapped: bool,
        sgid_mapped: bool,
    )
        ensures
            (nnp || nosuid) ==> (final(self).euid == old(self).euid && final(self).egid == old(self).egid),
            final(self).cap_inh == old(self).cap_inh,
            final(self).cap_bnd == old(self).cap_bnd,
            final(self).cap_prm == old(self).cap_prm,
            final(self).cap_eff == old(self).cap_eff,
            final(self).uid == old(self).uid,
            final(self).gid == old(self).gid,
    {
        if !nnp && !nosuid {
            if (file_mode & S_ISUID) != 0 && suid_mapped {
                self.euid = file_uid;
            }
            if (file_mode & S_ISGID) != 0 && (file_mode & 0o010) != 0 && sgid_mapped {
                self.egid = file_gid;
            }
        }
    }

    pub fn apply_setfsuid(
        &mut self,
        host_u: u32,
        ns_u: u32,
        ns_uid: u32,
        ns_euid: u32,
        ns_suid: u32,
        ns_fsuid: u32,
        secbits: u32,
        has_cap: bool,
        in_child_ns: bool,
    )
        requires
            spec_cred_cap_wf(*old(self)),
        ensures
            spec_cred_cap_wf(*final(self)),
            final(self).cap_inh == old(self).cap_inh,
            final(self).cap_bnd == old(self).cap_bnd,
    {
        if has_cap || host_u == self.uid || host_u == self.euid || host_u == self.suid || host_u == self.fsuid {
            if !in_child_ns {
                let before = *self;
                self.fsuid = host_u;
                let mut c = *self;
                let _ = fix_caps_with_secbits(&before, &mut c, secbits, true);
                *self = c;
            } else {
                let mut ns_before = *self;
                ns_before.userns = 0;
                ns_before.uid = ns_uid;
                ns_before.euid = ns_euid;
                ns_before.suid = ns_suid;
                ns_before.fsuid = ns_fsuid;
                let mut ns_after = ns_before;
                ns_after.fsuid = ns_u;
                let _ = fix_caps_with_secbits(&ns_before, &mut ns_after, secbits, true);
                self.fsuid = host_u;
                self.cap_eff = ns_after.cap_eff;
                self.cap_prm = ns_after.cap_prm;
                self.cap_inh = ns_after.cap_inh;
                self.cap_bnd = ns_after.cap_bnd;
            }
        }
    }

    pub fn apply_setfsgid(&mut self, host_x: u32, has_cap: bool)
        ensures
            (has_cap || host_x == old(self).gid || host_x == old(self).egid || host_x == old(self).sgid || host_x == old(self).fsgid)
                ==> final(self).fsgid == host_x,
            !(has_cap || host_x == old(self).gid || host_x == old(self).egid || host_x == old(self).sgid || host_x == old(self).fsgid)
                ==> final(self).fsgid == old(self).fsgid,
            final(self).cap_eff == old(self).cap_eff,
            final(self).cap_prm == old(self).cap_prm,
    {
        if has_cap || host_x == self.gid || host_x == self.egid || host_x == self.sgid || host_x == self.fsgid {
            self.fsgid = host_x;
        }
    }

    pub fn exec_caps(
        &self,
        new: &mut Cred,
        cap_amb: u64,
        secbits: u32,
        no_new_privs: bool,
        unsafe_ptrace: bool,
        ptracer_capable: bool,
        fcaps: Option<FileCaps>,
    ) -> (res: Result<ExecCapOutcome, i32>)
        requires
            spec_cred_cap_wf(*self),
            old(new).cap_inh == self.cap_inh,
            old(new).cap_bnd == self.cap_bnd,
            fcaps.is_some() ==> spec_filecaps_wf(fcaps.unwrap()),
        ensures
            res.is_ok() ==> (
                spec_cred_cap_wf(*final(new))
                && final(new).cap_bnd == self.cap_bnd
                && final(new).cap_inh == self.cap_inh
                && spec_cap_subset(final(new).cap_eff, final(new).cap_prm)
                && spec_cap_subset(final(new).cap_prm, self.cap_bnd | self.cap_inh)
                && spec_cap_subset(res.unwrap().new_ambient, final(new).cap_prm & final(new).cap_inh)
                && spec_cap_subset(res.unwrap().new_ambient, cap_amb)
                && (res.unwrap().new_secbits & SECBIT_KEEP_CAPS) == 0u32
                && ((no_new_privs || (unsafe_ptrace && !ptracer_capable)) ==> (
                    spec_cap_subset(final(new).cap_prm, self.cap_prm)
                    && spec_cap_subset(final(new).cap_eff, self.cap_prm)
                ))
                && ((fcaps.is_none() && (secbits & SECBIT_NOROOT) != 0u32) ==> (
                    final(new).cap_prm == res.unwrap().new_ambient
                    && final(new).cap_eff == res.unwrap().new_ambient
                ))
            ),
            res.is_err() ==> res.unwrap_err() == EPERM,
    {
        let safe_amb = cap_amb & self.cap_prm & self.cap_inh & CAP_FULL;
        proof {
            let p = self.cap_prm;
            let i = self.cap_inh;
            assert((safe_amb & !(p & i)) == 0u64 && (safe_amb & !cap_amb) == 0u64) by (bit_vector)
                requires safe_amb == (cap_amb & p & i & 0x1ff_ffff_ffffu64);
        }
        let out = apply_filecaps_exec_cred(
            self,
            new,
            safe_amb,
            secbits,
            no_new_privs,
            unsafe_ptrace,
            ptracer_capable,
            fcaps,
        )?;
        proof {
            let na = out.new_ambient;
            assert((na & !safe_amb) == 0u64 && (safe_amb & !cap_amb) == 0u64 ==> (na & !cap_amb) == 0u64) by (bit_vector);
        }
        Ok(out)
    }
}

pub open spec fn spec_dac_allowed(mode: u32, is_owner: bool, in_group: bool, mask: u32) -> bool {
    (spec_dac_bits(mode, is_owner, in_group) & mask) == mask
}

pub open spec fn spec_dac_override_allowed(c: Cred, mode: u32, mask: u32) -> bool {
    spec_cred_has(c, CAP_DAC_OVERRIDE)
        && ((mask & MAY_EXEC) == 0u32 || (mode & S_IFMT) == S_IFDIR || (mode & 0o111u32) != 0u32)
}

pub open spec fn spec_dac_read_search_allowed(c: Cred, mode: u32, mask: u32) -> bool {
    spec_cred_has(c, CAP_DAC_READ_SEARCH)
        && (mask == MAY_READ || ((mode & S_IFMT) == S_IFDIR && (mask & MAY_WRITE) == 0u32))
}

/// generic_permission() for `mask` (MAY_*) with the given ids.
pub fn permission(c: &Cred, a: &Attr, mask: u32, uid: u32, in_group: bool) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            spec_dac_allowed(a.mode, uid == a.uid, in_group, mask)
            || spec_dac_override_allowed(*c, a.mode, mask)
            || spec_dac_read_search_allowed(*c, a.mode, mask)
        ),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let mode = a.mode;
    let bits = if uid == a.uid { (mode >> 6) & 7 } else if in_group { (mode >> 3) & 7 } else { mode & 7 };
    if (bits & mask) == mask {
        return Ok(());
    }
    let isdir = (mode & S_IFMT) == S_IFDIR;
    // CAP_DAC_OVERRIDE: read and write anything; execute if some x bit is
    // set, and search any directory
    if c.has(CAP_DAC_OVERRIDE) && ((mask & MAY_EXEC) == 0 || isdir || (mode & 0o111) != 0) {
        return Ok(());
    }
    // CAP_DAC_READ_SEARCH: read anything, search any directory
    if c.has(CAP_DAC_READ_SEARCH) && (mask == MAY_READ || (isdir && (mask & MAY_WRITE) == 0)) {
        return Ok(());
    }
    Err(EACCES)
}

/// Full inode_permission() including read-only filesystem, immutable, and append-only checks.
pub fn inode_permission(
    c: &Cred,
    a: &Attr,
    mask: u32,
    uid: u32,
    in_group: bool,
    ro_fs: bool,
    inode_flags: u32,
    open_append: bool,
) -> (res: Result<(), i32>)
    ensures
        ((mask & MAY_WRITE) != 0u32 && ro_fs
            && ((a.mode & S_IFMT) == S_IFREG || (a.mode & S_IFMT) == S_IFDIR || (a.mode & S_IFMT) == S_IFLNK))
            ==> res == Err::<(), i32>(EROFS),
        ((mask & MAY_WRITE) != 0u32 && (inode_flags & FS_IMMUTABLE_FL) != 0u32)
            ==> (res.is_err() && (res == Err::<(), i32>(EROFS) || res == Err::<(), i32>(EPERM))),
        ((mask & MAY_WRITE) != 0u32 && (inode_flags & FS_APPEND_FL) != 0u32 && !open_append)
            ==> (res.is_err() && (res == Err::<(), i32>(EROFS) || res == Err::<(), i32>(EPERM))),
        res.is_ok() ==> (
            spec_dac_allowed(a.mode, uid == a.uid, in_group, mask)
            || spec_dac_override_allowed(*c, a.mode, mask)
            || spec_dac_read_search_allowed(*c, a.mode, mask)
        ),
        (!ro_fs && inode_flags == 0u32 && res.is_err()) ==> res.unwrap_err() == EACCES,
{
    let fmt = a.mode & S_IFMT;
    if (mask & MAY_WRITE) != 0 {
        proof {
            assert((0u32 & FS_IMMUTABLE_FL) == 0u32 && (0u32 & FS_APPEND_FL) == 0u32) by (bit_vector);
        }
        if ro_fs && (fmt == S_IFREG || fmt == S_IFDIR || fmt == S_IFLNK) {
            return Err(EROFS);
        }
        if (inode_flags & FS_IMMUTABLE_FL) != 0 {
            return Err(EPERM);
        }
        if (inode_flags & FS_APPEND_FL) != 0 && !open_append {
            return Err(EPERM);
        }
    }
    permission(c, a, mask, uid, in_group)
}

pub fn posix_acl_or_dac_permission(
    c: &Cred,
    supp_gids: &[u32],
    a: &Attr,
    acl_bytes: &[u8],
    mask: u32,
) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if !acl_bytes.is_empty() {
        if let Ok(allowed) = posix_acl_check(c.fsuid, c.fsgid, supp_gids, a.uid, a.gid, acl_bytes, mask) {
            if allowed {
                return Ok(());
            }
            let isdir = (a.mode & S_IFMT) == S_IFDIR;
            if c.has(CAP_DAC_OVERRIDE) && ((mask & MAY_EXEC) == 0 || isdir || (a.mode & 0o111) != 0) {
                return Ok(());
            }
            if c.has(CAP_DAC_READ_SEARCH) && (mask == MAY_READ || (isdir && (mask & MAY_WRITE) == 0)) {
                return Ok(());
            }
            return Err(EACCES);
        }
    }
    permission(c, a, mask, c.fsuid, c.in_group(a.gid))
}

pub fn check_real_cred(c: &Cred, a: &Attr, mask: u32, effective: bool) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    // faccessat(AT_EACCESS) keeps the caller's credentials, as an open
    // does: the filesystem IDs, not euid and egid (do_faccessat()).
    if effective {
        return permission(c, a, mask, c.fsuid, c.in_group(a.gid));
    }
    let mut r = *c;
    r.fsuid = c.uid;
    r.fsgid = c.gid;
    if c.uid != 0 {
        r.cap_eff = r.cap_eff & !CAP_FS_MASK;
    } else {
        r.cap_eff = r.cap_eff | (r.cap_prm & CAP_FS_MASK);
    }
    let in_g = c.in_group_real(a.gid);
    permission(&r, a, mask, c.uid, in_g)
}

pub fn owner_or_capable_cred(c: &Cred, a: &Attr) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (c.fsuid == a.uid || spec_cred_has(*c, CAP_FOWNER)),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if c.fsuid == a.uid || c.has(CAP_FOWNER) { Ok(()) } else { Err(EPERM) }
}

pub fn sticky_cred(c: &Cred, dir: &Attr, victim: &Attr) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (spec_cred_has(*c, CAP_FOWNER) || c.fsuid == victim.uid || c.fsuid == dir.uid),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if c.has(CAP_FOWNER) || c.fsuid == victim.uid || c.fsuid == dir.uid { Ok(()) } else { Err(EPERM) }
}

pub fn may_signal_cred(c: &Cred, target: &Cred) -> (ok: bool)
    ensures
        ok <==> (spec_cred_has(*c, CAP_KILL)
            || c.uid == target.uid
            || c.uid == target.suid
            || c.euid == target.uid
            || c.euid == target.suid),
{
    c.has(CAP_KILL) || c.uid == target.uid || c.uid == target.suid || c.euid == target.uid || c.euid == target.suid
}

/// cap_emulate_setxuid() and the fs-uid rule: leaving uid 0 drops what
/// root carried (unless PR_SET_KEEPCAPS / SECBIT_KEEP_CAPS is active),
/// returning to an effective uid of 0 restores it. Returns true if ambient
/// capabilities should be cleared (when permitted/inheritable were cleared).
pub fn fix_caps(prev: &Cred, new: &mut Cred, keepcaps: bool) -> (clear_amb: bool)
    requires
        spec_cred_cap_wf(*prev),
        old(new).cap_eff == prev.cap_eff,
        old(new).cap_prm == prev.cap_prm,
        old(new).cap_inh == prev.cap_inh,
        old(new).cap_bnd == prev.cap_bnd,
    ensures
        spec_cred_cap_wf(*final(new)),
        final(new).cap_inh == old(new).cap_inh,
        final(new).cap_bnd == old(new).cap_bnd,
        clear_amb ==> (final(new).cap_prm == 0u64 && final(new).cap_eff == 0u64),
{
    let was = prev.uid == 0 || prev.euid == 0 || prev.suid == 0;
    let is_root = new.uid == 0 || new.euid == 0 || new.suid == 0;
    let mut clear_amb = false;
    if was && !is_root && !keepcaps {
        new.cap_prm = 0;
        new.cap_eff = 0;
        clear_amb = true;
    }
    proof {
        let e = new.cap_eff;
        let p = new.cap_prm;
        let old_e = prev.cap_eff;
        let old_p = prev.cap_prm;
        assert((e & !p) == 0u64 && (p & !0x1ff_ffff_ffffu64) == 0u64) by (bit_vector)
            requires
                (old_e & !old_p) == 0u64,
                (old_p & !0x1ff_ffff_ffffu64) == 0u64,
                (e == 0u64 && p == 0u64) || (e == old_e && p == old_p);
    }
    if prev.euid == 0 && new.euid != 0 {
        new.cap_eff = 0;
        proof {
            let p = new.cap_prm;
            assert((0u64 & !p) == 0u64) by (bit_vector);
        }
    }
    if prev.euid != 0 && new.euid == 0 {
        let p = new.cap_prm;
        new.cap_eff = p;
        proof { assert((p & !p) == 0u64) by (bit_vector); }
    }
    if prev.fsuid == 0 && new.fsuid != 0 {
        let e = new.cap_eff;
        let _p = new.cap_prm;
        let m = CAP_FS_MASK;
        new.cap_eff = e & !m;
        proof {
            assert(((e & !m) & !_p) == 0u64) by (bit_vector)
                requires (e & !_p) == 0u64;
            assert((0u64 & !m) == 0u64) by (bit_vector);
        }
    }
    if prev.fsuid != 0 && new.fsuid == 0 {
        let e = new.cap_eff;
        let p = new.cap_prm;
        let m = CAP_FS_MASK;
        new.cap_eff = e | (p & m);
        proof {
            assert(((e | (p & m)) & !p) == 0u64) by (bit_vector)
                requires (e & !p) == 0u64;
            assert((0u64 | (0u64 & m)) == 0u64) by (bit_vector);
        }
    }
    clear_amb
}

pub fn apply_capset_cred(c: &mut Cred, ambient: u64, eff: u64, prm: u64, inh: u64) -> (res: Result<u64, i32>)
    requires
        spec_cred_cap_wf(*old(c)),
        spec_cap_subset(ambient, old(c).cap_prm & old(c).cap_inh),
    ensures
        spec_cred_cap_wf(*final(c)),
        res.is_ok() ==> (
            final(c).cap_eff == eff
            && final(c).cap_prm == prm
            && final(c).cap_inh == inh
            && final(c).cap_bnd == old(c).cap_bnd
            && spec_cap_subset(final(c).cap_prm, old(c).cap_prm)
            && spec_cap_subset(final(c).cap_eff, old(c).cap_prm)
            && res.unwrap() == (ambient & prm & inh)
            && spec_cap_subset(res.unwrap(), final(c).cap_prm & final(c).cap_inh)
            && spec_cap_subset(res.unwrap(), ambient)
        ),
        res.is_err() ==> (*final(c) == *old(c) && res.unwrap_err() == EPERM),
{
    let mut cs = c.to_cap_set(ambient);
    let has_sp = cs.has_cap(CAP_SETPCAP);
    cs.apply_capset(eff, prm, inh, has_sp)?;
    c.cap_eff = cs.effective;
    c.cap_prm = cs.permitted;
    c.cap_inh = cs.inheritable;
    Ok(cs.ambient)
}

// ---- verified POSIX.1e ACLs (system.posix_acl_access / default) ------------------

pub const POSIX_ACL_XATTR_VERSION: u32 = 2;
pub const POSIX_ACL_MAX_ENTRIES: usize = 1024;

pub const ACL_USER_OBJ: u16 = 0x01;
pub const ACL_USER: u16 = 0x02;
pub const ACL_GROUP_OBJ: u16 = 0x04;
pub const ACL_GROUP: u16 = 0x08;
pub const ACL_MASK: u16 = 0x10;
pub const ACL_OTHER: u16 = 0x20;
pub const ACL_UNDEFINED_ID: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AclEntry {
    pub tag: u16,
    pub perm: u16,
    pub id: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PosixAcl {
    pub user_obj: u16,
    pub group_obj: u16,
    pub mask: Option<u16>,
    pub other: u16,
    pub users: Vec<AclEntry>,
    pub groups: Vec<AclEntry>,
}

impl PosixAcl {
    pub open spec fn spec_wf(&self) -> bool {
        self.user_obj <= 7u16
            && self.group_obj <= 7u16
            && self.other <= 7u16
            && (self.mask.is_none() || self.mask.unwrap() <= 7u16)
            && ((self.users@.len() > 0 || self.groups@.len() > 0) ==> self.mask.is_some())
            && (forall|i: int| 0 <= i < self.users@.len() ==> (
                (#[trigger] self.users@[i]).tag == ACL_USER
                && self.users@[i].perm <= 7u16
                && self.users@[i].id != ACL_UNDEFINED_ID
            ))
            && (forall|i: int| 0 <= i < self.groups@.len() ==> (
                (#[trigger] self.groups@[i]).tag == ACL_GROUP
                && self.groups@[i].perm <= 7u16
                && self.groups@[i].id != ACL_UNDEFINED_ID
            ))
            && (forall|i: int, j: int| 0 <= i < j < self.users@.len() ==>
                (#[trigger] self.users@[i].id) != (#[trigger] self.users@[j].id))
            && (forall|i: int, j: int| 0 <= i < j < self.groups@.len() ==>
                (#[trigger] self.groups@[i].id) != (#[trigger] self.groups@[j].id))
    }
}

fn push_acl_entry_bytes(out: &mut Vec<u8>, tag: u16, perm: u16, id: u32) {
    out.push((tag & 0xffu16) as u8);
    out.push(((tag >> 8) & 0xffu16) as u8);
    out.push((perm & 0xffu16) as u8);
    out.push(((perm >> 8) & 0xffu16) as u8);
    out.push((id & 0xffu32) as u8);
    out.push(((id >> 8) & 0xffu32) as u8);
    out.push(((id >> 16) & 0xffu32) as u8);
    out.push(((id >> 24) & 0xffu32) as u8);
}

pub fn parse_posix_acl(acl_bytes: &[u8]) -> (res: Result<PosixAcl, i32>)
    ensures
        res.is_ok() ==> res.unwrap().spec_wf(),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if acl_bytes.len() < 4 || (acl_bytes.len() - 4) % 8 != 0 {
        return Err(EINVAL);
    }
    let count = (acl_bytes.len() - 4) / 8;
    if count < 3 || count > POSIX_ACL_MAX_ENTRIES {
        return Err(EINVAL);
    }
    let ver: u32 = (acl_bytes[0] as u32)
        | ((acl_bytes[1] as u32) << 8)
        | ((acl_bytes[2] as u32) << 16)
        | ((acl_bytes[3] as u32) << 24);
    if ver != POSIX_ACL_XATTR_VERSION {
        return Err(EINVAL);
    }

    let mut user_obj: Option<u16> = None;
    let mut group_obj: Option<u16> = None;
    let mut mask: Option<u16> = None;
    let mut other: Option<u16> = None;
    let mut users: Vec<AclEntry> = Vec::new();
    let mut groups: Vec<AclEntry> = Vec::new();

    let mut idx: usize = 0;
    while idx < count
        invariant
            0 <= idx <= count,
            acl_bytes@.len() == 4 + count * 8,
            user_obj.is_none() || user_obj.unwrap() <= 7u16,
            group_obj.is_none() || group_obj.unwrap() <= 7u16,
            other.is_none() || other.unwrap() <= 7u16,
            mask.is_none() || mask.unwrap() <= 7u16,
            forall|i: int| 0 <= i < users@.len() ==> (
                (#[trigger] users@[i]).tag == ACL_USER
                && users@[i].perm <= 7u16
                && users@[i].id != ACL_UNDEFINED_ID
            ),
            forall|i: int| 0 <= i < groups@.len() ==> (
                (#[trigger] groups@[i]).tag == ACL_GROUP
                && groups@[i].perm <= 7u16
                && groups@[i].id != ACL_UNDEFINED_ID
            ),
            forall|i: int, j: int| 0 <= i < j < users@.len() ==>
                (#[trigger] users@[i].id) != (#[trigger] users@[j].id),
            forall|i: int, j: int| 0 <= i < j < groups@.len() ==>
                (#[trigger] groups@[i].id) != (#[trigger] groups@[j].id),
        decreases count - idx,
    {
        let off = 4 + idx * 8;
        let tag: u16 = (acl_bytes[off] as u16) | ((acl_bytes[off + 1] as u16) << 8);
        let perm: u16 = (acl_bytes[off + 2] as u16) | ((acl_bytes[off + 3] as u16) << 8);
        let id: u32 = (acl_bytes[off + 4] as u32)
            | ((acl_bytes[off + 5] as u32) << 8)
            | ((acl_bytes[off + 6] as u32) << 16)
            | ((acl_bytes[off + 7] as u32) << 24);
        if perm > 7 {
            return Err(EINVAL);
        }
        if tag == ACL_USER_OBJ {
            if user_obj.is_some() { return Err(EINVAL); }
            user_obj = Some(perm);
        } else if tag == ACL_GROUP_OBJ {
            if group_obj.is_some() { return Err(EINVAL); }
            group_obj = Some(perm);
        } else if tag == ACL_MASK {
            if mask.is_some() { return Err(EINVAL); }
            mask = Some(perm);
        } else if tag == ACL_OTHER {
            if other.is_some() { return Err(EINVAL); }
            other = Some(perm);
        } else if tag == ACL_USER {
            if id == ACL_UNDEFINED_ID { return Err(EINVAL); }
            let mut k: usize = 0;
            while k < users.len()
                invariant
                    0 <= k <= users@.len(),
                    forall|a: int| 0 <= a < k ==> users@[a].id != id,
                decreases users@.len() - k,
            {
                if users[k].id == id {
                    return Err(EINVAL);
                }
                k += 1;
            }
            users.push(AclEntry { tag: ACL_USER, perm, id });
        } else if tag == ACL_GROUP {
            if id == ACL_UNDEFINED_ID { return Err(EINVAL); }
            let mut k: usize = 0;
            while k < groups.len()
                invariant
                    0 <= k <= groups@.len(),
                    forall|a: int| 0 <= a < k ==> groups@[a].id != id,
                decreases groups@.len() - k,
            {
                if groups[k].id == id {
                    return Err(EINVAL);
                }
                k += 1;
            }
            groups.push(AclEntry { tag: ACL_GROUP, perm, id });
        } else {
            return Err(EINVAL);
        }
        idx += 1;
    }

    let Some(uo) = user_obj else { return Err(EINVAL); };
    let Some(go) = group_obj else { return Err(EINVAL); };
    let Some(ot) = other else { return Err(EINVAL); };
    if (!users.is_empty() || !groups.is_empty()) && mask.is_none() {
        return Err(EINVAL);
    }
    Ok(PosixAcl {
        user_obj: uo,
        group_obj: go,
        mask,
        other: ot,
        users,
        groups,
    })
}

pub open spec fn spec_gid_matches(egid: u32, supp: Seq<u32>, gid: u32) -> bool {
    egid == gid || exists|i: int| 0 <= i < supp.len() && supp[i] == gid
}

fn caller_in_gid(egid: u32, supp_gids: &[u32], gid: u32) -> (matched: bool)
    ensures
        matched <==> spec_gid_matches(egid, supp_gids@, gid),
{
    if egid == gid {
        return true;
    }
    let mut i: usize = 0;
    while i < supp_gids.len()
        invariant
            0 <= i <= supp_gids@.len(),
            forall|k: int| 0 <= k < i ==> supp_gids@[k] != gid,
        decreases supp_gids@.len() - i,
    {
        if supp_gids[i] == gid {
            return true;
        }
        i += 1;
    }
    false
}

pub fn posix_acl_check(
    euid: u32,
    egid: u32,
    supp_gids: &[u32],
    owner_uid: u32,
    owner_gid: u32,
    acl_bytes: &[u8],
    want_mask: u32,
) -> (res: Result<bool, i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let acl = parse_posix_acl(acl_bytes)?;
    let want: u16 = (want_mask & 7u32) as u16;
    if euid == owner_uid {
        return Ok((acl.user_obj & want) == want);
    }
    let eff_mask: u16 = match acl.mask {
        Some(m) => m,
        None => 7u16,
    };
    let mut i: usize = 0;
    while i < acl.users.len()
        invariant 0 <= i <= acl.users@.len(),
        decreases acl.users@.len() - i,
    {
        if acl.users[i].id == euid {
            return Ok(((acl.users[i].perm & eff_mask) & want) == want);
        }
        i += 1;
    }
    let mut found_group = false;
    if caller_in_gid(egid, supp_gids, owner_gid) {
        found_group = true;
        if ((acl.group_obj & eff_mask) & want) == want {
            return Ok(true);
        }
    }
    let mut j: usize = 0;
    while j < acl.groups.len()
        invariant 0 <= j <= acl.groups@.len(),
        decreases acl.groups@.len() - j,
    {
        if caller_in_gid(egid, supp_gids, acl.groups[j].id) {
            found_group = true;
            if ((acl.groups[j].perm & eff_mask) & want) == want {
                return Ok(true);
            }
        }
        j += 1;
    }
    if found_group {
        return Ok(false);
    }
    Ok((acl.other & want) == want)
}

pub fn posix_acl_from_default(default_acl: &[u8], create_mode: u32) -> (res: Result<(Vec<u8>, u32), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let mut acl = parse_posix_acl(default_acl)?;
    let u_bits: u16 = ((create_mode >> 6) & 7u32) as u16;
    let g_bits: u16 = ((create_mode >> 3) & 7u32) as u16;
    let o_bits: u16 = (create_mode & 7u32) as u16;

    acl.user_obj = acl.user_obj & u_bits;
    let group_class_perm: u16 = match acl.mask {
        Some(m) => {
            let nm = m & g_bits;
            acl.mask = Some(nm);
            nm
        }
        None => {
            acl.group_obj = acl.group_obj & g_bits;
            acl.group_obj
        }
    };
    acl.other = acl.other & o_bits;

    let rwx: u32 = ((acl.user_obj as u32) << 6)
        | ((group_class_perm as u32) << 3)
        | (acl.other as u32);
    let new_mode: u32 = (create_mode & !0o777u32) | rwx;

    let mut out: Vec<u8> = Vec::new();
    out.push((POSIX_ACL_XATTR_VERSION & 0xffu32) as u8);
    out.push(((POSIX_ACL_XATTR_VERSION >> 8) & 0xffu32) as u8);
    out.push(((POSIX_ACL_XATTR_VERSION >> 16) & 0xffu32) as u8);
    out.push(((POSIX_ACL_XATTR_VERSION >> 24) & 0xffu32) as u8);

    push_acl_entry_bytes(&mut out, ACL_USER_OBJ, acl.user_obj, ACL_UNDEFINED_ID);
    let mut ui: usize = 0;
    while ui < acl.users.len()
        invariant 0 <= ui <= acl.users@.len(),
        decreases acl.users@.len() - ui,
    {
        push_acl_entry_bytes(&mut out, ACL_USER, acl.users[ui].perm, acl.users[ui].id);
        ui += 1;
    }
    push_acl_entry_bytes(&mut out, ACL_GROUP_OBJ, acl.group_obj, ACL_UNDEFINED_ID);
    let mut gi: usize = 0;
    while gi < acl.groups.len()
        invariant 0 <= gi <= acl.groups@.len(),
        decreases acl.groups@.len() - gi,
    {
        push_acl_entry_bytes(&mut out, ACL_GROUP, acl.groups[gi].perm, acl.groups[gi].id);
        gi += 1;
    }
    if let Some(m) = acl.mask {
        push_acl_entry_bytes(&mut out, ACL_MASK, m, ACL_UNDEFINED_ID);
    }
    push_acl_entry_bytes(&mut out, ACL_OTHER, acl.other, ACL_UNDEFINED_ID);
    Ok((out, new_mode))
}

// ---- verified securebits, ptrace access, filecaps, xattr & audit ring --------

pub open spec fn spec_valid_securebits(bits: u32) -> bool {
    (bits & !SECURE_ALL_UNPRIVILEGED) == 0u32
}

pub fn set_securebits(cur: u32, next: u32, has_setpcap: bool) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> (
            res.unwrap() == next
            && spec_valid_securebits(next)
            && ((cur & SECURE_ALL_LOCKS) & !next) == 0u32
        ),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if !has_setpcap {
        return Err(EPERM);
    }
    if (next & !SECURE_ALL_UNPRIVILEGED) != 0 {
        return Err(EPERM);
    }
    if (cur & SECURE_ALL_LOCKS & !next) != 0 {
        return Err(EPERM);
    }
    let locked_settings = (cur & SECURE_ALL_LOCKS) >> 1;
    if (locked_settings & (cur ^ next)) != 0 {
        return Err(EPERM);
    }
    Ok(next)
}

pub fn fix_caps_with_secbits(prev: &Cred, new: &mut Cred, secbits: u32, keepcaps: bool) -> (clear_amb: bool)
    requires
        spec_cred_cap_wf(*prev),
        old(new).cap_eff == prev.cap_eff,
        old(new).cap_prm == prev.cap_prm,
        old(new).cap_inh == prev.cap_inh,
        old(new).cap_bnd == prev.cap_bnd,
    ensures
        spec_cred_cap_wf(*final(new)),
        final(new).cap_inh == old(new).cap_inh,
        final(new).cap_bnd == old(new).cap_bnd,
{
    if (secbits & SECBIT_NO_SETUID_FIXUP) != 0 {
        return false;
    }
    let keep = keepcaps || (secbits & SECBIT_KEEP_CAPS) != 0;
    fix_caps(prev, new, keep)
}

fn read_u32_le(b: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn bytes_eq_slice(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq ==> a@.len() == b@.len(),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn bytes_starts_with(a: &[u8], prefix: &[u8]) -> (ok: bool) {
    if a.len() < prefix.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < prefix.len()
        invariant
            0 <= i <= prefix@.len() <= a@.len(),
        decreases prefix@.len() - i,
    {
        if a[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// commoncap `cap_inode_setxattr` / `cap_inode_removexattr` for `security.*`.
pub fn check_security_xattr_perm(c: &Cred, name: &[u8], is_write: bool) -> (res: Result<(), i32>)
    ensures
        !is_write ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if !is_write {
        return Ok(());
    }
    if !bytes_starts_with(name, b"security.") {
        return Ok(());
    }
    if bytes_eq_slice(name, b"security.capability") {
        if c.has(CAP_SETFCAP) {
            return Ok(());
        }
        return Err(EPERM);
    }
    if bytes_eq_slice(name, b"security.selinux") {
        if c.has(CAP_SYS_ADMIN) || c.has(CAP_MAC_ADMIN) {
            return Ok(());
        }
        return Err(EPERM);
    }
    if c.has(CAP_SYS_ADMIN) {
        Ok(())
    } else {
        Err(EPERM)
    }
}

pub open spec fn spec_ptrace_ids_match(cuid: u32, cgid: u32, caller_ns: u32, target: Cred) -> bool {
    caller_ns == target.userns
        && cuid == target.uid && cuid == target.euid && cuid == target.suid
        && cgid == target.gid && cgid == target.egid && cgid == target.sgid
}

/// Linux `__ptrace_may_access` + `cap_ptrace_access_check`:
/// verifies caller UID/GID match + dumpable + target permitted caps subset of caller caps
/// (or `CAP_SYS_PTRACE` override in the same user namespace).
pub fn ptrace_may_access_cred(caller: &Cred, target: &Cred, mode: u32, dumpable: u32, ns_has_ptrace: bool) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    let (cuid, cgid) = if (mode & PTRACE_MODE_FSCREDS) != 0 {
        (caller.fsuid, caller.fsgid)
    } else if (mode & PTRACE_MODE_REALCREDS) != 0 {
        (caller.uid, caller.gid)
    } else {
        (caller.euid, caller.egid)
    };
    let same_ns = caller.userns == target.userns;
    let ids_ok = same_ns
        && cuid == target.uid && cuid == target.euid && cuid == target.suid
        && cgid == target.gid && cgid == target.egid && cgid == target.sgid;
    let has_ptrace = caller.has(CAP_SYS_PTRACE) || ns_has_ptrace;
    if !ids_ok && !has_ptrace {
        return Err(EPERM);
    }
    if dumpable != SUID_DUMP_USER && !has_ptrace {
        return Err(EPERM);
    }
    let caller_caps = if (mode & PTRACE_MODE_FSCREDS) != 0 {
        caller.cap_eff
    } else {
        caller.cap_prm
    };
    if same_ns && (target.cap_prm & !caller_caps) == 0 {
        return Ok(());
    }
    if has_ptrace {
        Ok(())
    } else {
        Err(EPERM)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileCaps {
    pub revision: u8,
    pub effective: bool,
    pub permitted: u64,
    pub inheritable: u64,
    pub rootid: u32,
}

pub open spec fn spec_filecaps_wf(fc: FileCaps) -> bool {
    (fc.revision == 1u8 || fc.revision == 2u8 || fc.revision == 3u8)
        && spec_cap_subset(fc.permitted, CAP_FULL)
        && spec_cap_subset(fc.inheritable, CAP_FULL)
}

/// Parse `security.capability` v1 (`12B`), v2 (`20B`), and v3 (`24B` `vfs_ns_cap_data`).
pub fn parse_vfs_cap_data(raw: &[u8]) -> (res: Result<FileCaps, i32>)
    ensures
        res.is_ok() ==> spec_filecaps_wf(res.unwrap()),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if raw.len() < 4 {
        return Err(EINVAL);
    }
    let magic_etc = read_u32_le(raw, 0);
    let flags = magic_etc & VFS_CAP_FLAGS_MASK;
    if (flags & !VFS_CAP_FLAGS_EFFECTIVE) != 0 {
        return Err(EINVAL);
    }
    let effective = (flags & VFS_CAP_FLAGS_EFFECTIVE) != 0;
    let rev = magic_etc & VFS_CAP_REVISION_MASK;
    if rev == VFS_CAP_REVISION_1 {
        if raw.len() != XATTR_CAPS_SZ_1 {
            return Err(EINVAL);
        }
        let p_lo = read_u32_le(raw, 4) as u64;
        let i_lo = read_u32_le(raw, 8) as u64;
        let perm = p_lo & CAP_FULL;
        let inh = i_lo & CAP_FULL;
        let fc = FileCaps { revision: 1, effective, permitted: perm, inheritable: inh, rootid: 0 };
        proof {
            assert((perm & !CAP_FULL) == 0u64 && (inh & !CAP_FULL) == 0u64) by (bit_vector)
                requires perm == (p_lo & 0x1ff_ffff_ffffu64),
                         inh == (i_lo & 0x1ff_ffff_ffffu64);
        }
        return Ok(fc);
    }
    if rev != VFS_CAP_REVISION_2 && rev != VFS_CAP_REVISION_3 {
        return Err(EINVAL);
    }
    let need_len = if rev == VFS_CAP_REVISION_3 { XATTR_CAPS_SZ_3 } else { XATTR_CAPS_SZ_2 };
    if raw.len() != need_len {
        return Err(EINVAL);
    }
    let p_lo = read_u32_le(raw, 4) as u64;
    let i_lo = read_u32_le(raw, 8) as u64;
    let p_hi = read_u32_le(raw, 12) as u64;
    let i_hi = read_u32_le(raw, 16) as u64;
    let perm = (p_lo | (p_hi << 32)) & CAP_FULL;
    let inh = (i_lo | (i_hi << 32)) & CAP_FULL;
    let (revision, rootid) = if rev == VFS_CAP_REVISION_3 {
        (3u8, read_u32_le(raw, 20))
    } else {
        (2u8, 0u32)
    };
    let fc = FileCaps { revision, effective, permitted: perm, inheritable: inh, rootid };
    proof {
        assert((perm & !CAP_FULL) == 0u64 && (inh & !CAP_FULL) == 0u64) by (bit_vector)
            requires perm == ((p_lo | (p_hi << 32u64)) & 0x1ff_ffff_ffffu64),
                     inh == ((i_lo | (i_hi << 32u64)) & 0x1ff_ffff_ffffu64);
    }
    Ok(fc)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExecCapOutcome {
    pub new_ambient: u64,
    pub new_secbits: u32,
    pub secure_exec: bool,
    pub audit_fcaps: bool,
}

/// Verified `cap_bprm_creds_from_file`: applies `security.capability` + suid/sgid + `SECBIT_*` + `no_new_privs`.
/// Precondition on `new`: `new.{uid,gid,cap_inh,cap_bnd,userns}` match `prev` and `new.{euid,egid}`
/// carry the prospective setuid/setgid values from the executable inode (or `prev.{euid,egid}`).
pub fn apply_filecaps_exec_cred(
    prev: &Cred,
    new: &mut Cred,
    cap_amb: u64,
    secbits: u32,
    no_new_privs: bool,
    unsafe_ptrace: bool,
    ptracer_capable: bool,
    fcaps: Option<FileCaps>,
) -> (res: Result<ExecCapOutcome, i32>)
    requires
        spec_cred_cap_wf(*prev),
        spec_cap_subset(cap_amb, prev.cap_prm & prev.cap_inh),
        old(new).cap_inh == prev.cap_inh,
        old(new).cap_bnd == prev.cap_bnd,
        fcaps.is_some() ==> spec_filecaps_wf(fcaps.unwrap()),
    ensures
        res.is_ok() ==> (
            spec_cred_cap_wf(*final(new))
            && final(new).cap_bnd == prev.cap_bnd
            && final(new).cap_inh == prev.cap_inh
            && spec_cap_subset(final(new).cap_eff, final(new).cap_prm)
            && spec_cap_subset(final(new).cap_prm, prev.cap_bnd | prev.cap_inh)
            && spec_cap_subset(res.unwrap().new_ambient, final(new).cap_prm & final(new).cap_inh)
            && spec_cap_subset(res.unwrap().new_ambient, cap_amb)
            && (res.unwrap().new_secbits & SECBIT_KEEP_CAPS) == 0u32
            && ((no_new_privs || (unsafe_ptrace && !ptracer_capable)) ==> (
                spec_cap_subset(final(new).cap_prm, prev.cap_prm)
                && spec_cap_subset(final(new).cap_eff, prev.cap_prm)
            ))
            && ((fcaps.is_none() && (secbits & SECBIT_NOROOT) != 0u32) ==> (
                final(new).cap_prm == res.unwrap().new_ambient
                && final(new).cap_eff == res.unwrap().new_ambient
            ))
        ),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    let mut has_fcap = false;
    let mut effective = false;
    new.cap_prm = 0;

    if let Some(fc) = fcaps {
        let rootid_ok = fc.revision != 3 || fc.rootid == 0 || prev.userns != 0;
        if rootid_ok {
            has_fcap = true;
            effective = fc.effective;
            let bnd = prev.cap_bnd;
            let inh = prev.cap_inh;
            let p = ((bnd & fc.permitted) | (inh & fc.inheritable)) & CAP_FULL;
            if (fc.permitted & !p) != 0 {
                new.cap_prm = 0;
                new.cap_eff = 0;
                return Err(EPERM);
            }
            proof {
                let fcp = fc.permitted;
                let fci = fc.inheritable;
                assert((p & !(bnd | inh)) == 0u64) by (bit_vector)
                    requires p == (((bnd & fcp) | (inh & fci)) & 0x1ff_ffff_ffffu64);
            }
            new.cap_prm = p;
        }
    }

    let root_priv = (secbits & SECBIT_NOROOT) == 0;
    let is_suid_root = new.uid != 0 && new.euid == 0;
    if root_priv && !(has_fcap && is_suid_root) {
        if new.euid == 0 || new.uid == 0 {
            let rp = (prev.cap_bnd | prev.cap_inh) & CAP_FULL;
            proof {
                let bnd = prev.cap_bnd;
                let inh = prev.cap_inh;
                assert((rp & !(bnd | inh)) == 0u64) by (bit_vector)
                    requires rp == ((bnd | inh) & 0x1ff_ffff_ffffu64);
            }
            new.cap_prm = rp;
        }
        if new.euid == 0 {
            effective = true;
        }
    }

    let _cur_p = new.cap_prm;
    proof {
        let bnd = prev.cap_bnd;
        let inh = prev.cap_inh;
        if _cur_p == 0u64 {
            assert((0u64 & !(bnd | inh)) == 0u64) by (bit_vector);
        }
        assert((_cur_p & !(bnd | inh)) == 0u64);
    }

    let id_changed = new.euid != prev.euid || new.egid != prev.egid;
    let cap_gained = (new.cap_prm & !prev.cap_prm) != 0;
    if (id_changed || cap_gained) && (no_new_privs || (unsafe_ptrace && !ptracer_capable)) {
        if no_new_privs || !prev.has(CAP_SETUID) {
            new.euid = new.uid;
            new.egid = new.gid;
        }
        new.cap_prm = new.cap_prm & prev.cap_prm;
    }

    proof {
        let p_mid = new.cap_prm;
        let bnd = prev.cap_bnd;
        let inh = prev.cap_inh;
        let old_p = prev.cap_prm;
        assert((p_mid & !(bnd | inh)) == 0u64) by (bit_vector)
            requires
                (_cur_p & !(bnd | inh)) == 0u64,
                p_mid == _cur_p || p_mid == (_cur_p & old_p);
        if no_new_privs || (unsafe_ptrace && !ptracer_capable) {
            assert((p_mid & !old_p) == 0u64) by (bit_vector)
                requires
                    !cap_gained ==> (_cur_p & !old_p) == 0u64,
                    cap_gained ==> p_mid == (_cur_p & old_p),
                    p_mid == _cur_p || p_mid == (_cur_p & old_p);
        }
        if fcaps.is_none() && (secbits & SECBIT_NOROOT) != 0u32 {
            assert((0u64 & old_p) == 0u64 && (0u64 & !old_p) == 0u64) by (bit_vector);
            assert(p_mid == 0u64);
        }
    }

    new.suid = new.euid;
    new.fsuid = new.euid;
    new.sgid = new.egid;
    new.fsgid = new.egid;

    let new_amb = if has_fcap || id_changed {
        0u64
    } else {
        cap_amb & prev.cap_prm & prev.cap_inh & CAP_FULL
    };
    let prm0 = new.cap_prm;
    let combined_prm = (prm0 | new_amb) & CAP_FULL;
    new.cap_prm = combined_prm;
    new.cap_eff = if effective { combined_prm } else { new_amb };
    let new_secbits = secbits & !SECBIT_KEEP_CAPS;

    let eff_grew_amb = (new.cap_eff & !new_amb) != 0;
    let is_root_after = new.euid == 0 || new.uid == 0;
    let eff_full = new.cap_eff == CAP_FULL;
    let prm_gained = (combined_prm & !prev.cap_prm) != 0;
    let amb_gained = (new_amb & !cap_amb) != 0;
    let audit_fcaps = (eff_grew_amb && !(eff_full && is_root_after && root_priv))
        || (root_priv && is_suid_root && !eff_full)
        || (new.euid == prev.euid && ((has_fcap && prm_gained) || amb_gained));
    let secure_exec = id_changed
        || new.euid != prev.uid
        || new.egid != prev.gid
        || (new.uid != 0 && (effective || (combined_prm & !new_amb) != 0));

    proof {
        let e = new.cap_eff;
        let p = new.cap_prm;
        let inh = new.cap_inh;
        let bnd = new.cap_bnd;
        let old_p = prev.cap_prm;
        let old_i = prev.cap_inh;
        let old_b = prev.cap_bnd;
        assert((p & !CAP_FULL) == 0u64) by (bit_vector)
            requires p == ((prm0 | new_amb) & 0x1ff_ffff_ffffu64);
        assert((new_amb & !(p & inh)) == 0u64) by (bit_vector)
            requires
                inh == old_i,
                p == ((prm0 | new_amb) & 0x1ff_ffff_ffffu64),
                new_amb == 0u64 || new_amb == (cap_amb & old_p & old_i & 0x1ff_ffff_ffffu64);
        assert((new_amb & !cap_amb) == 0u64) by (bit_vector)
            requires new_amb == 0u64 || new_amb == (cap_amb & old_p & old_i & 0x1ff_ffff_ffffu64);
        assert((e & !p) == 0u64) by (bit_vector)
            requires
                p == ((prm0 | new_amb) & 0x1ff_ffff_ffffu64),
                new_amb == 0u64 || new_amb == (cap_amb & old_p & old_i & 0x1ff_ffff_ffffu64),
                e == p || e == new_amb;
        assert((p & !(old_b | old_i)) == 0u64) by (bit_vector)
            requires
                inh == old_i,
                bnd == old_b,
                (prm0 & !(old_b | old_i)) == 0u64,
                p == ((prm0 | new_amb) & 0x1ff_ffff_ffffu64),
                new_amb == 0u64 || new_amb == (cap_amb & old_p & old_i & 0x1ff_ffff_ffffu64);
        if no_new_privs || (unsafe_ptrace && !ptracer_capable) {
            assert((prm0 & !old_p) == 0u64);
            assert(((p & !old_p) == 0u64) && ((e & !old_p) == 0u64)) by (bit_vector)
                requires
                    (prm0 & !old_p) == 0u64,
                    p == ((prm0 | new_amb) & 0x1ff_ffff_ffffu64),
                    new_amb == 0u64 || new_amb == (cap_amb & old_p & old_i & 0x1ff_ffff_ffffu64),
                    e == p || e == new_amb;
        }
        if fcaps.is_none() && (secbits & SECBIT_NOROOT) != 0u32 {
            assert(!has_fcap && !root_priv);
            assert(prm0 == 0u64);
            assert(p == new_amb && e == new_amb) by (bit_vector)
                requires
                    prm0 == 0u64,
                    p == ((prm0 | new_amb) & 0x1ff_ffff_ffffu64),
                    new_amb == 0u64 || new_amb == (cap_amb & old_p & old_i & 0x1ff_ffff_ffffu64),
                    e == p || e == new_amb;
        }
        assert((inh & !CAP_FULL) == 0u64 && (bnd & !CAP_FULL) == 0u64);
        assert((new_secbits & SECBIT_KEEP_CAPS) == 0u32) by (bit_vector)
            requires new_secbits == (secbits & !SECBIT_KEEP_CAPS);
    }
    Ok(ExecCapOutcome { new_ambient: new_amb, new_secbits, secure_exec, audit_fcaps })
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AuditRecord {
    pub seq: u64,
    pub kind: u32,
    pub pid: u32,
    pub uid: u32,
    pub syscall: u32,
    pub result: i32,
    pub arg0: u64,
    pub arg1: u64,
}

pub const EMPTY_AUDIT_RECORD: AuditRecord = AuditRecord {
    seq: 0,
    kind: 0,
    pid: 0,
    uid: 0,
    syscall: 0,
    result: 0,
    arg0: 0,
    arg1: 0,
};

pub struct AuditRing {
    pub buf: [AuditRecord; AUDIT_RING_CAPACITY],
    pub len: usize,
    pub head: usize,
    pub next_seq: u64,
    pub dropped: u64,
    pub enabled: bool,
}

impl AuditRing {
    pub open spec fn spec_wf(&self) -> bool {
        self.len <= AUDIT_RING_CAPACITY
            && (self.len < AUDIT_RING_CAPACITY ==> self.head == 0usize)
            && (self.len == AUDIT_RING_CAPACITY ==> self.head < AUDIT_RING_CAPACITY)
    }

    pub const fn new() -> (r: Self)
        ensures
            r.spec_wf(),
            r.len == 0,
            r.next_seq == 1u64,
            r.dropped == 0u64,
            r.enabled,
    {
        AuditRing {
            buf: [EMPTY_AUDIT_RECORD; AUDIT_RING_CAPACITY],
            len: 0,
            head: 0,
            next_seq: 1,
            dropped: 0,
            enabled: true,
        }
    }

    pub fn push(
        &mut self,
        kind: u32,
        pid: u32,
        uid: u32,
        syscall: u32,
        result: i32,
        arg0: u64,
        arg1: u64,
    ) -> (seq: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        if !self.enabled {
            self.dropped = self.dropped.wrapping_add(1);
            return 0;
        }
        let seq = self.next_seq;
        self.next_seq = self.next_seq.wrapping_add(1);
        let rec = AuditRecord { seq, kind, pid, uid, syscall, result, arg0, arg1 };
        if self.len < AUDIT_RING_CAPACITY {
            let idx = self.len;
            self.buf[idx] = rec;
            self.len = idx + 1;
        } else {
            let idx = self.head;
            self.buf[idx] = rec;
            self.head = if idx + 1 >= AUDIT_RING_CAPACITY { 0 } else { idx + 1 };
            self.dropped = self.dropped.wrapping_add(1);
        }
        seq
    }

    pub fn read_recent(&self, max_out: usize) -> (out: Vec<AuditRecord>)
        requires
            self.spec_wf(),
        ensures
            out@.len() <= max_out,
            out@.len() <= self.len,
    {
        let n = self.len;
        let take = if max_out < n { max_out } else { n };
        let mut out: Vec<AuditRecord> = Vec::new();
        if take == 0 {
            return out;
        }
        let start = if n < AUDIT_RING_CAPACITY {
            n - take
        } else {
            (self.head + (n - take)) % AUDIT_RING_CAPACITY
        };
        let mut i: usize = 0;
        while i < take
            invariant
                0 <= i <= take <= n <= AUDIT_RING_CAPACITY,
                start < n,
                out@.len() == i,
            decreases take - i,
        {
            let idx = (start + i) % n;
            out.push(self.buf[idx]);
            i += 1;
        }
        out
    }

    pub fn clear(&mut self)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).len == 0,
    {
        self.len = 0;
        self.head = 0;
    }
}

} // verus!
