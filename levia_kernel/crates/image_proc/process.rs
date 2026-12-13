// SPDX-License-Identifier: Apache-2.0
//! Verified FD table base, exec/elf layout validators, rlimits, credentials checks, and wait status codecs.
extern crate alloc;
use alloc::vec::Vec;
use image_mm_sched::usermm::STACK_MAX;
use image_sec::perm::{Cred, CAP_SYS_RESOURCE};
#[cfg(verus_keep_ghost)]
use image_sec::perm::spec_cred_has;
use vfs::errno::*;
#[cfg(verus_keep_ghost)]
use vfs::vops;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ---- open files ------------------------------------------------------------------

pub const O_ACCMODE: u32 = 3;
pub const O_RDONLY: u32 = 0;
pub const O_WRONLY: u32 = 1;
pub const O_RDWR: u32 = 2;
pub const O_CREAT: u32 = 0o100;
pub const O_EXCL: u32 = 0o200;
#[allow(dead_code)]
pub const O_NOCTTY: u32 = 0o400;
pub const O_TRUNC: u32 = 0o1000;
pub const O_APPEND: u32 = 0o2000;
pub const O_NONBLOCK: u32 = 0o4000;
pub const O_ASYNC: u32 = 0o20000;
pub const O_DIRECTORY: u32 = 0o40000; // arm64 values
pub const O_NOFOLLOW: u32 = 0o100000;
pub const O_DIRECT: u32 = 0o200000;
pub const O_CLOEXEC: u32 = 0o2000000;
pub const O_PATH: u32 = 0o10000000;

pub const NOFILE: usize = 1024;
/// sysctl_nr_open_max: the most fs.nr_open can be raised to, INT_MAX rounded
/// down to a multiple of BITS_PER_LONG. fs.nr_open itself defaults to
/// 1,048,576 (storage::NR_OPEN).
pub const NR_OPEN_MAX: usize = 2_147_483_584;
/// fs.nr_open's default (sysctl_nr_open = 1024 * 1024), and the RLIMIT_NOFILE
/// hard limit a process starts with: within fs.nr_open, so a process can set
/// the limits it has.
pub const NR_OPEN_DEFAULT: usize = 1_048_576;
#[allow(dead_code)]
pub const CLOSE_RANGE_UNSHARE: u32 = 2;
#[allow(dead_code)]
pub const CLOSE_RANGE_CLOEXEC: u32 = 4;
/// Linux 7.4: invert range (act on all FDs outside `[first, last]`).
#[allow(dead_code)]
pub const CLOSE_RANGE_EXCEPT: u32 = 8;
/// Linux 7.4: only close FDs that already have `FD_CLOEXEC` set.
#[allow(dead_code)]
pub const CLOSE_RANGE_CLOEXEC_ONLY: u32 = 16;
pub const CLOSE_RANGE_FLAGS_MASK: u32 =
    CLOSE_RANGE_UNSHARE | CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_EXCEPT | CLOSE_RANGE_CLOEXEC_ONLY;
#[allow(dead_code)]
pub const F_DUPFD: u32 = 0;
#[allow(dead_code)]
pub const F_DUPFD_CLOEXEC: u32 = 1030;

#[allow(dead_code)]
pub const PID_MAX_DEFAULT: u32 = 32768;
pub const PID_MAX_MIN: u32 = 301;
pub const PID_MAX_LIMIT: u32 = 4_194_304;

#[allow(dead_code)]
pub const RLIM_NLIMITS: usize = 16;
#[allow(dead_code)]
pub const RLIMIT_STACK: u32 = 3;
#[allow(dead_code)]
pub const RLIMIT_CORE: u32 = 4;
#[allow(dead_code)]
pub const RLIMIT_NOFILE: u32 = 7;
#[allow(dead_code)]
pub const RLIMIT_AS: u32 = 8;

#[allow(dead_code)]
pub const OOM_SCORE_ADJ_MIN: i32 = -1000;
#[allow(dead_code)]
pub const OOM_SCORE_ADJ_MAX: i32 = 1000;

#[allow(dead_code)]
pub const WAIT_WNOHANG: u32 = 1;
#[allow(dead_code)]
pub const WAIT_WSTOPPED: u32 = 2;
#[allow(dead_code)]
pub const WAIT_WEXITED: u32 = 4;
#[allow(dead_code)]
pub const WAIT_WCONTINUED: u32 = 8;
pub const WAIT_CONTINUED_STATUS: i32 = 0xffff;

// ---- verified FD table bounds, dup_min, close_range ------------------------------

pub open spec fn spec_effective_fd_limit(nr_open: u32, rlim_nofile: u64) -> int {
    let nr_cap: int = if (nr_open as int) <= (NR_OPEN_MAX as int) {
        nr_open as int
    } else {
        NR_OPEN_MAX as int
    };
    if (rlim_nofile as int) <= nr_cap {
        rlim_nofile as int
    } else {
        nr_cap
    }
}

pub fn effective_fd_limit(nr_open: u32, rlim_nofile: u64) -> (lim: usize)
    ensures
        (lim as int) == spec_effective_fd_limit(nr_open, rlim_nofile),
        lim <= NR_OPEN_MAX,
        lim <= (nr_open as usize),
        (lim as u64) <= rlim_nofile,
{
    let nr_cap: u64 = if (nr_open as u64) <= (NR_OPEN_MAX as u64) {
        nr_open as u64
    } else {
        NR_OPEN_MAX as u64
    };
    let bounded: u64 = if rlim_nofile <= nr_cap {
        rlim_nofile
    } else {
        nr_cap
    };
    bounded as usize
}

pub struct FdEntry<F> {
    pub file: F,
    pub cloexec: bool,
}

impl<F: Clone> Clone for FdEntry<F> {
    fn clone(&self) -> Self {
        FdEntry {
            file: self.file.clone(),
            cloexec: self.cloexec,
        }
    }
}

fn clone_fd_opt<F: Clone>(o: &Option<FdEntry<F>>) -> (r: Option<FdEntry<F>>)
    ensures
        r.is_some() == o.is_some(),
        o.is_some() ==> r.unwrap().cloexec == o.unwrap().cloexec,
{
    match o {
        Some(e) => Some(FdEntry { file: e.file.clone(), cloexec: e.cloexec }),
        None => None,
    }
}

pub struct FdTableBase<F> {
    pub fds: Vec<Option<FdEntry<F>>>,
}

#[allow(dead_code)]
impl<F: Clone> FdTableBase<F> {
    pub open spec fn spec_wf(&self) -> bool {
        self.fds@.len() <= NR_OPEN_MAX
    }

    pub open spec fn spec_bounded(&self, nr_open: u32, rlim_nofile: u64) -> bool {
        forall|k: int| 0 <= k < self.fds@.len() && (#[trigger] self.fds@[k]).is_some()
            ==> (k < spec_effective_fd_limit(nr_open, rlim_nofile)
                && k < (NR_OPEN_MAX as int)
                && (k as u64) < rlim_nofile)
    }

    pub open spec fn spec_no_cloexec(&self) -> bool {
        forall|k: int| 0 <= k < self.fds@.len() && (#[trigger] self.fds@[k]).is_some()
            ==> !self.fds@[k].unwrap().cloexec
    }

    pub open spec fn spec_other_slots_preserved(
        old_fds: Seq<Option<FdEntry<F>>>,
        new_fds: Seq<Option<FdEntry<F>>>,
        changed_fd: int,
    ) -> bool {
        forall|k: int| 0 <= k < new_fds.len() && k != changed_fd
            ==> (#[trigger] new_fds[k]) == (if k < old_fds.len() { old_fds[k] } else { None::<FdEntry<F>> })
    }

    pub const fn new() -> (t: Self)
        ensures
            t.spec_wf(),
            t.fds@.len() == 0,
            t.spec_no_cloexec(),
    {
        FdTableBase { fds: Vec::new() }
    }

    pub fn wf(&self) -> (ok: bool)
        ensures
            ok <==> self.spec_wf(),
    {
        self.fds.len() <= NR_OPEN_MAX
    }

    pub fn clone_table(&self) -> (copy: Self)
        requires
            self.spec_wf(),
        ensures
            copy.spec_wf(),
            copy.fds@.len() == self.fds@.len(),
            forall|k: int| 0 <= k < self.fds@.len() ==> (
                (#[trigger] copy.fds@[k]).is_some() == self.fds@[k].is_some()
                    && (self.fds@[k].is_some() ==> copy.fds@[k].unwrap().cloexec == self.fds@[k].unwrap().cloexec)
            ),
    {
        let mut out: Vec<Option<FdEntry<F>>> = Vec::new();
        let n = self.fds.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.fds@.len(),
                out@.len() == i,
                forall|k: int| 0 <= k < i ==> (
                    (#[trigger] out@[k]).is_some() == self.fds@[k].is_some()
                        && (self.fds@[k].is_some() ==> out@[k].unwrap().cloexec == self.fds@[k].unwrap().cloexec)
                ),
            decreases n - i,
        {
            out.push(clone_fd_opt(&self.fds[i]));
            i += 1;
        }
        FdTableBase { fds: out }
    }

    pub fn unshare_ok(&self, nr_open: usize) -> (ok: bool)
        ensures
            ok <==> (forall|k: int| (nr_open as int) <= k < self.fds@.len() ==> (#[trigger] self.fds@[k]).is_none()),
    {
        let n = self.fds.len();
        if nr_open >= n {
            return true;
        }
        let mut i: usize = nr_open;
        while i < n
            invariant
                nr_open <= i <= n,
                n == self.fds@.len(),
                forall|k: int| (nr_open as int) <= k < i ==> (#[trigger] self.fds@[k]).is_none(),
            decreases n - i,
        {
            if self.fds[i].is_some() {
                return false;
            }
            i += 1;
        }
        true
    }

    pub fn get(&self, fd: i32) -> (res: Result<F, i32>)
        ensures
            (0i32 <= fd && (fd as usize) < self.fds@.len() && self.fds@[fd as int].is_some()) <==> res.is_ok(),
            res.is_err() ==> match res { Err(e) => e == EBADF, Ok(_) => false },
    {
        if fd < 0 {
            return Err(EBADF);
        }
        let idx = fd as usize;
        if idx >= self.fds.len() {
            return Err(EBADF);
        }
        match &self.fds[idx] {
            Some(e) => Ok(e.file.clone()),
            None => Err(EBADF),
        }
    }

    pub fn alloc_with_limit(
        &mut self,
        from: usize,
        fd: FdEntry<F>,
        nr_open: u32,
        rlim_nofile: u64,
    ) -> (res: Result<i32, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> ({
                let idx = res.unwrap();
                0i32 <= idx
                    && from <= (idx as usize)
                    && (idx as usize) < spec_effective_fd_limit(nr_open, rlim_nofile)
                    && (idx as u64) < rlim_nofile
                    && (idx as usize) < NR_OPEN_MAX
                    && (idx as usize) < final(self).fds@.len()
                    && old(self).fds@.len() <= final(self).fds@.len()
                    && ((idx as usize) < old(self).fds@.len() ==> old(self).fds@[idx as int].is_none())
                    && final(self).fds@[idx as int] == Some(fd)
                    && (forall|k: int| (from as int) <= k < (idx as int) && k < old(self).fds@.len()
                        ==> (#[trigger] old(self).fds@[k]).is_some())
                    && Self::spec_other_slots_preserved(old(self).fds@, final(self).fds@, idx as int)
                    && (old(self).spec_bounded(nr_open, rlim_nofile) ==> final(self).spec_bounded(nr_open, rlim_nofile))
            }),
            res.is_err() ==> (
                (match res { Err(e) => e == EMFILE || e == ENOMEM, Ok(_) => false })
                    && final(self).fds@ =~= old(self).fds@
            ),
    {
        let lim = effective_fd_limit(nr_open, rlim_nofile);
        if from >= lim {
            return Err(EMFILE);
        }
        let old_len = self.fds.len();
        let scan_end = if lim < old_len { lim } else { old_len };
        if from < scan_end {
            let mut i: usize = from;
            while i < scan_end
                invariant
                    from <= i <= scan_end,
                    scan_end == (if lim < old_len { lim } else { old_len }),
                    old_len == self.fds@.len(),
                    old_len <= NR_OPEN_MAX,
                    self.fds@ =~= old(self).fds@,
                    lim <= NR_OPEN_MAX,
                    (lim as int) == spec_effective_fd_limit(nr_open, rlim_nofile),
                    (lim as u64) <= rlim_nofile,
                    forall|k: int| (from as int) <= k < i ==> (#[trigger] old(self).fds@[k]).is_some(),
                decreases scan_end - i,
            {
                if self.fds[i].is_none() {
                    vfs::vops::vec_set(&mut self.fds, i, Some(fd));
                    return Ok(i as i32);
                }
                i += 1;
            }
        }
        if old_len >= lim {
            return Err(EMFILE);
        }
        let target = if from > old_len { from } else { old_len };
        // expand_fdtable(): growth that cannot be had is ENOMEM.
        if self.fds.try_reserve_exact(target - old_len + 1).is_err() {
            return Err(ENOMEM);
        }
        while self.fds.len() < target
            invariant
                old_len == old(self).fds@.len(),
                old_len <= self.fds@.len() <= target,
                target < lim,
                lim <= NR_OPEN_MAX,
                (lim as int) == spec_effective_fd_limit(nr_open, rlim_nofile),
                (lim as u64) <= rlim_nofile,
                forall|k: int| 0 <= k < (old_len as int) ==> (#[trigger] self.fds@[k]) == old(self).fds@[k],
                forall|k: int| (old_len as int) <= k < self.fds@.len() ==> (#[trigger] self.fds@[k]).is_none(),
            decreases target - self.fds@.len(),
        {
            self.fds.push(None);
        }
        self.fds.push(Some(fd));
        Ok(target as i32)
    }

    pub fn install(
        &mut self,
        idx: usize,
        fd: FdEntry<F>,
        nr_open: u32,
        rlim_nofile: u64,
    ) -> (res: Result<Option<FdEntry<F>>, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> ({
                idx < spec_effective_fd_limit(nr_open, rlim_nofile)
                    && (idx as u64) < rlim_nofile
                    && idx < NR_OPEN_MAX
                    && idx < final(self).fds@.len()
                    && final(self).fds@[idx as int] == Some(fd)
                    && res.unwrap().is_some() == (idx < old(self).fds@.len() && old(self).fds@[idx as int].is_some())
                    && Self::spec_other_slots_preserved(old(self).fds@, final(self).fds@, idx as int)
                    && (old(self).spec_bounded(nr_open, rlim_nofile) ==> final(self).spec_bounded(nr_open, rlim_nofile))
            }),
            res.is_err() ==> (
                (match res { Err(e) => e == EBADF, Ok(_) => false })
                    && final(self).fds@ =~= old(self).fds@
            ),
    {
        let lim = effective_fd_limit(nr_open, rlim_nofile);
        if idx >= lim {
            return Err(EBADF);
        }
        let old_len = self.fds.len();
        if idx < old_len {
            let prev = clone_fd_opt(&self.fds[idx]);
            vfs::vops::vec_set(&mut self.fds, idx, Some(fd));
            return Ok(prev);
        }
        while self.fds.len() < idx
            invariant
                old_len == old(self).fds@.len(),
                old_len <= self.fds@.len() <= idx,
                idx < lim,
                lim <= NR_OPEN_MAX,
                (lim as int) == spec_effective_fd_limit(nr_open, rlim_nofile),
                (lim as u64) <= rlim_nofile,
                forall|k: int| 0 <= k < (old_len as int) ==> (#[trigger] self.fds@[k]) == old(self).fds@[k],
                forall|k: int| (old_len as int) <= k < self.fds@.len() ==> (#[trigger] self.fds@[k]).is_none(),
            decreases idx - self.fds@.len(),
        {
            self.fds.push(None);
        }
        self.fds.push(Some(fd));
        Ok(None)
    }

    pub fn set(&mut self, i: usize, fd: FdEntry<F>) -> (prev: Option<FdEntry<F>>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            i < NR_OPEN_MAX ==> (
                i < final(self).fds@.len()
                    && final(self).fds@[i as int] == Some(fd)
                    && prev.is_some() == (i < old(self).fds@.len() && old(self).fds@[i as int].is_some())
                    && Self::spec_other_slots_preserved(old(self).fds@, final(self).fds@, i as int)
            ),
            i >= NR_OPEN_MAX ==> (prev.is_none() && final(self).fds@ =~= old(self).fds@),
    {
        if i >= NR_OPEN_MAX {
            return None;
        }
        let old_len = self.fds.len();
        if i < old_len {
            let prev = clone_fd_opt(&self.fds[i]);
            vfs::vops::vec_set(&mut self.fds, i, Some(fd));
            return prev;
        }
        while self.fds.len() < i
            invariant
                old_len == old(self).fds@.len(),
                old_len <= self.fds@.len() <= i,
                i < NR_OPEN_MAX,
                forall|k: int| 0 <= k < (old_len as int) ==> (#[trigger] self.fds@[k]) == old(self).fds@[k],
                forall|k: int| (old_len as int) <= k < self.fds@.len() ==> (#[trigger] self.fds@[k]).is_none(),
            decreases i - self.fds@.len(),
        {
            self.fds.push(None);
        }
        self.fds.push(Some(fd));
        None
    }

    pub fn dup2(
        &mut self,
        oldfd: i32,
        newfd: i32,
        cloexec: bool,
        nr_open: u32,
        rlim_nofile: u64,
    ) -> (res: Result<(i32, Option<FdEntry<F>>), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> ({
                let (out_fd, prev) = res.unwrap();
                0i32 <= oldfd
                    && (oldfd as usize) < old(self).fds@.len()
                    && old(self).fds@[oldfd as int].is_some()
                    && out_fd == newfd
                    && 0i32 <= newfd
                    && (newfd as usize) < spec_effective_fd_limit(nr_open, rlim_nofile)
                    && (newfd as u64) < rlim_nofile
                    && (newfd as usize) < NR_OPEN_MAX
                    && (newfd as usize) < final(self).fds@.len()
                    && final(self).fds@[newfd as int].is_some()
                    && (oldfd == newfd ==> (prev.is_none() && final(self).fds@ =~= old(self).fds@))
                    && (oldfd != newfd ==> (
                        final(self).fds@[newfd as int].unwrap().cloexec == cloexec
                            && prev.is_some() == ((newfd as usize) < old(self).fds@.len() && old(self).fds@[newfd as int].is_some())
                            && Self::spec_other_slots_preserved(old(self).fds@, final(self).fds@, newfd as int)
                            && (old(self).spec_bounded(nr_open, rlim_nofile) ==> final(self).spec_bounded(nr_open, rlim_nofile))
                    ))
            }),
            res.is_err() ==> (
                (match res { Err(e) => e == EBADF, Ok(_) => false })
                    && final(self).fds@ =~= old(self).fds@
            ),
    {
        if oldfd < 0 {
            return Err(EBADF);
        }
        let old_idx = oldfd as usize;
        if old_idx >= self.fds.len() {
            return Err(EBADF);
        }
        let src_file = match &self.fds[old_idx] {
            Some(e) => e.file.clone(),
            None => return Err(EBADF),
        };
        let lim = effective_fd_limit(nr_open, rlim_nofile);
        if newfd < 0 || (newfd as usize) >= lim {
            return Err(EBADF);
        }
        if oldfd == newfd {
            return Ok((newfd, None));
        }
        let new_idx = newfd as usize;
        let entry = FdEntry { file: src_file, cloexec };
        match self.install(new_idx, entry, nr_open, rlim_nofile) {
            Ok(prev) => Ok((newfd, prev)),
            Err(e) => Err(e),
        }
    }

    pub fn close(&mut self, i: i32) -> (res: Result<FdEntry<F>, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            (0i32 <= i && (i as usize) < old(self).fds@.len() && old(self).fds@[i as int].is_some()) ==> ({
                res.is_ok()
                    && res.unwrap().cloexec == old(self).fds@[i as int].unwrap().cloexec
                    && final(self).fds@.len() == old(self).fds@.len()
                    && final(self).fds@[i as int].is_none()
                    && Self::spec_other_slots_preserved(old(self).fds@, final(self).fds@, i as int)
            }),
            (i < 0i32 || (i as usize) >= old(self).fds@.len() || old(self).fds@[i as int].is_none()) ==> (
                res.is_err()
                    && (match res { Err(e) => e == EBADF, Ok(_) => false })
                    && final(self).fds@ =~= old(self).fds@
            ),
    {
        if i < 0 {
            return Err(EBADF);
        }
        let idx = i as usize;
        if idx >= self.fds.len() {
            return Err(EBADF);
        }
        match clone_fd_opt(&self.fds[idx]) {
            Some(e) => {
                vfs::vops::vec_set(&mut self.fds, idx, None);
                Ok(e)
            }
            None => Err(EBADF),
        }
    }

    pub fn close_on_exec(&mut self) -> (closed: Vec<FdEntry<F>>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_no_cloexec(),
            final(self).fds@.len() == old(self).fds@.len(),
            forall|k: int| 0 <= k < old(self).fds@.len() ==> (
                ((#[trigger] old(self).fds@[k]).is_none() ==> final(self).fds@[k].is_none())
                    && (old(self).fds@[k].is_some() && old(self).fds@[k].unwrap().cloexec
                        ==> final(self).fds@[k].is_none())
                    && (old(self).fds@[k].is_some() && !old(self).fds@[k].unwrap().cloexec
                        ==> final(self).fds@[k] == old(self).fds@[k])
            ),
    {
        let n = self.fds.len();
        let mut closed: Vec<FdEntry<F>> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.fds@.len(),
                n == old(self).fds@.len(),
                self.fds@.len() <= NR_OPEN_MAX,
                forall|k: int| 0 <= k < i && (#[trigger] self.fds@[k]).is_some()
                    ==> !self.fds@[k].unwrap().cloexec,
                forall|k: int| 0 <= k < i ==> (
                    ((#[trigger] old(self).fds@[k]).is_none() ==> self.fds@[k].is_none())
                        && (old(self).fds@[k].is_some() && old(self).fds@[k].unwrap().cloexec
                            ==> self.fds@[k].is_none())
                        && (old(self).fds@[k].is_some() && !old(self).fds@[k].unwrap().cloexec
                            ==> self.fds@[k] == old(self).fds@[k])
                ),
                forall|k: int| i <= k < n ==> (#[trigger] self.fds@[k]) == old(self).fds@[k],
            decreases n - i,
        {
            let cur = clone_fd_opt(&self.fds[i]);
            if let Some(e) = cur {
                if e.cloexec {
                    closed.push(e);
                    vfs::vops::vec_set(&mut self.fds, i, None);
                }
            }
            i += 1;
        }
        closed
    }

    pub fn close_range(
        &mut self,
        first: u32,
        last: u32,
        flags: u32,
    ) -> (res: Result<Vec<FdEntry<F>>, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            ((flags & !CLOSE_RANGE_FLAGS_MASK) != 0u32
                || ((flags & (CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY))
                    == (CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY))
                || first > last) ==> (
                res.is_err()
                    && (match res { Err(e) => e == EINVAL, Ok(_) => false })
                    && final(self).fds@ =~= old(self).fds@
            ),
            ((flags & !CLOSE_RANGE_FLAGS_MASK) == 0u32
                && ((flags & (CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY))
                    != (CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY))
                && first <= last) ==> ({
                let mark_cloexec = (flags & CLOSE_RANGE_CLOEXEC) != 0u32;
                let except_mode = (flags & CLOSE_RANGE_EXCEPT) != 0u32;
                let cloexec_only = (flags & CLOSE_RANGE_CLOEXEC_ONLY) != 0u32;
                res.is_ok()
                    && final(self).fds@.len() == old(self).fds@.len()
                    && (forall|k: int| 0 <= k < old(self).fds@.len() ==> ({
                        let in_target = if except_mode {
                            k < (first as int) || k > (last as int)
                        } else {
                            (first as int) <= k && k <= (last as int)
                        };
                        if !in_target {
                            (#[trigger] final(self).fds@[k]) == old(self).fds@[k]
                        } else if mark_cloexec {
                            (old(self).fds@[k].is_some() ==> (
                                (#[trigger] final(self).fds@[k]).is_some()
                                    && final(self).fds@[k].unwrap().cloexec
                            ))
                                && (old(self).fds@[k].is_none() ==> (#[trigger] final(self).fds@[k]).is_none())
                        } else if cloexec_only {
                            (old(self).fds@[k].is_some() && old(self).fds@[k].unwrap().cloexec
                                ==> (#[trigger] final(self).fds@[k]).is_none())
                                && (old(self).fds@[k].is_some() && !old(self).fds@[k].unwrap().cloexec
                                    ==> (#[trigger] final(self).fds@[k]) == old(self).fds@[k])
                                && (old(self).fds@[k].is_none() ==> (#[trigger] final(self).fds@[k]).is_none())
                        } else {
                            (#[trigger] final(self).fds@[k]).is_none()
                        }
                    }))
            }),
    {
        let conflict = CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY;
        if (flags & !CLOSE_RANGE_FLAGS_MASK) != 0 || (flags & conflict) == conflict || first > last {
            return Err(EINVAL);
        }
        let mut closed: Vec<FdEntry<F>> = Vec::new();
        let n = self.fds.len();
        let mark_cloexec = (flags & CLOSE_RANGE_CLOEXEC) != 0;
        let except_mode = (flags & CLOSE_RANGE_EXCEPT) != 0;
        let cloexec_only = (flags & CLOSE_RANGE_CLOEXEC_ONLY) != 0;
        proof {
            assert(!((flags & 4u32) != 0u32 && (flags & 16u32) != 0u32)) by (bit_vector)
                requires (flags & (4u32 | 16u32)) != (4u32 | 16u32);
        }
        if n == 0 || (!except_mode && (first as u64) >= (n as u64)) {
            return Ok(closed);
        }
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.fds@.len(),
                n == old(self).fds@.len(),
                n <= NR_OPEN_MAX,
                mark_cloexec == ((flags & CLOSE_RANGE_CLOEXEC) != 0u32),
                except_mode == ((flags & CLOSE_RANGE_EXCEPT) != 0u32),
                cloexec_only == ((flags & CLOSE_RANGE_CLOEXEC_ONLY) != 0u32),
                !(mark_cloexec && cloexec_only),
                forall|k: int| (i as int) <= k < n ==> (#[trigger] self.fds@[k]) == old(self).fds@[k],
                forall|k: int| 0 <= k < (i as int) ==> ({
                    let in_target = if except_mode {
                        k < (first as int) || k > (last as int)
                    } else {
                        (first as int) <= k && k <= (last as int)
                    };
                    if !in_target {
                        (#[trigger] self.fds@[k]) == old(self).fds@[k]
                    } else if mark_cloexec {
                        (old(self).fds@[k].is_some() ==> (
                            (#[trigger] self.fds@[k]).is_some()
                                && self.fds@[k].unwrap().cloexec
                        ))
                            && (old(self).fds@[k].is_none() ==> (#[trigger] self.fds@[k]).is_none())
                    } else if cloexec_only {
                        (old(self).fds@[k].is_some() && old(self).fds@[k].unwrap().cloexec
                            ==> (#[trigger] self.fds@[k]).is_none())
                            && (old(self).fds@[k].is_some() && !old(self).fds@[k].unwrap().cloexec
                                ==> (#[trigger] self.fds@[k]) == old(self).fds@[k])
                            && (old(self).fds@[k].is_none() ==> (#[trigger] self.fds@[k]).is_none())
                    } else {
                        (#[trigger] self.fds@[k]).is_none()
                    }
                }),
            decreases n - i,
        {
            let iu = i as u64;
            let in_target = if except_mode {
                iu < (first as u64) || iu > (last as u64)
            } else {
                iu >= (first as u64) && iu <= (last as u64)
            };
            if in_target {
                if let Some(e) = clone_fd_opt(&self.fds[i]) {
                    if mark_cloexec {
                        let upd = FdEntry { file: e.file, cloexec: true };
                        vfs::vops::vec_set(&mut self.fds, i, Some(upd));
                    } else if cloexec_only {
                        if e.cloexec {
                            closed.push(e);
                            vfs::vops::vec_set(&mut self.fds, i, None);
                        }
                    } else {
                        closed.push(e);
                        vfs::vops::vec_set(&mut self.fds, i, None);
                    }
                }
            }
            i += 1;
        }
        Ok(closed)
    }
}

// ---- verified PID, pgid, sid bounds ----------------------------------------------

pub open spec fn spec_clamp_pid_max(raw: u32) -> u32 {
    if raw < PID_MAX_MIN {
        PID_MAX_MIN
    } else if raw > PID_MAX_LIMIT {
        PID_MAX_LIMIT
    } else {
        raw
    }
}

pub const fn clamp_pid_max(raw: u32) -> (res: u32)
    ensures
        res == spec_clamp_pid_max(raw),
        PID_MAX_MIN <= res && res <= PID_MAX_LIMIT,
        (PID_MAX_MIN <= raw && raw <= PID_MAX_LIMIT) ==> res == raw,
{
    if raw < PID_MAX_MIN {
        PID_MAX_MIN
    } else if raw > PID_MAX_LIMIT {
        PID_MAX_LIMIT
    } else {
        raw
    }
}

pub const fn next_pid_step(cur_next: u32, raw_max_pid: u32) -> (res: (u32, u32))
    ensures
        ({
            let max_pid = spec_clamp_pid_max(raw_max_pid);
            let (cand, nxt) = res;
            1u32 <= cand && cand <= max_pid
                && cand < max_pid
                && 1u32 <= nxt && nxt < max_pid
        }),
{
    let max_pid = clamp_pid_max(raw_max_pid);
    let wrap_base: u32 = if max_pid > 300 { 300 } else { 2 };
    let cur = if cur_next >= max_pid || cur_next == 0 { wrap_base } else { cur_next };
    let nxt = if cur + 1 >= max_pid { wrap_base } else { cur + 1 };
    (cur, nxt)
}

pub const fn validate_set_last_pid(val: u32, raw_max_pid: u32) -> (res: Result<u32, i32>)
    ensures
        ({
            let max_pid = spec_clamp_pid_max(raw_max_pid);
            (val >= max_pid ==> res == Err::<u32, i32>(EINVAL))
                && (val < max_pid ==> (
                    res.is_ok()
                        && 1u32 <= res.unwrap()
                        && res.unwrap() < max_pid
                ))
        }),
{
    let max_pid = clamp_pid_max(raw_max_pid);
    if val >= max_pid {
        Err(EINVAL)
    } else {
        let next = if val + 1 >= max_pid { 1 } else { val + 1 };
        Ok(next)
    }
}

pub open spec fn spec_valid_proc_ids(pid: u32, pgid: u32, sid: u32, max_pid: u32) -> bool {
    1u32 <= pid && pid <= max_pid
        && 1u32 <= pgid && pgid <= max_pid
        && 1u32 <= sid && sid <= max_pid
}

#[allow(dead_code)]
pub const fn validate_setpgid(
    caller_pid: u32,
    caller_sid: u32,
    target_pid: u32,
    target_parent_pid: u32,
    target_sid: u32,
    target_did_exec: bool,
    req_pgid: u32,
    same_session_pgid_exists: bool,
) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> ({
            let pg = res.unwrap();
            target_pid != target_sid
                && (target_pid != caller_pid ==> (target_parent_pid == caller_pid && !target_did_exec && target_sid == caller_sid))
                && (req_pgid == 0u32 ==> pg == target_pid)
                && (req_pgid != 0u32 ==> pg == req_pgid)
                && (pg != target_pid ==> same_session_pgid_exists)
                && (target_pid >= 1u32 ==> pg >= 1u32)
        }),
{
    if target_pid != caller_pid {
        if target_parent_pid != caller_pid {
            return Err(ESRCH);
        }
        if target_did_exec {
            return Err(EACCES);
        }
        if target_sid != caller_sid {
            return Err(EPERM);
        }
    }
    if target_pid == target_sid {
        return Err(EPERM);
    }
    let pg = if req_pgid == 0 { target_pid } else { req_pgid };
    if pg != target_pid && !same_session_pgid_exists {
        return Err(EPERM);
    }
    Ok(pg)
}

#[allow(dead_code)]
pub const fn setsid_transition(pid: u32, pgid: u32) -> (res: Result<(u32, u32), i32>)
    ensures
        pgid == pid ==> res == Err::<(u32, u32), i32>(EPERM),
        pgid != pid ==> res == Ok::<(u32, u32), i32>((pid, pid)),
{
    if pgid == pid {
        Err(EPERM)
    } else {
        Ok((pid, pid))
    }
}

pub const fn wait_pid_matches(filter: i64, child_pid: u32, child_pgid: u32, caller_pgid: u32) -> (m: bool)
    ensures
        filter == -1i64 ==> m,
        filter == 0i64 ==> (m <==> child_pgid == caller_pgid),
        filter > 0i64 ==> (m <==> (child_pid as i64) == filter),
        filter < -1i64 ==> (m <==> (filter != i64::MIN && (-filter) <= (u32::MAX as i64) && child_pgid == ((-filter) as u32))),
{
    if filter == -1 {
        true
    } else if filter == 0 {
        child_pgid == caller_pgid
    } else if filter > 0 {
        (child_pid as i64) == filter
    } else if filter == i64::MIN {
        false
    } else {
        let neg = -filter;
        neg <= (u32::MAX as i64) && child_pgid == (neg as u32)
    }
}

// ---- verified rlimit bounds ------------------------------------------------------

pub open spec fn spec_valid_rlimit_pair(lim: [u64; 2]) -> bool {
    lim[0] <= lim[1]
}

pub open spec fn spec_valid_rlimits(r: [[u64; 2]; 16], nr_open: u64) -> bool {
    (forall|i: int| 0 <= i < 16 ==> spec_valid_rlimit_pair(#[trigger] r[i]))
        && r[7][1] <= nr_open
}

pub fn default_rlimits() -> (r: [[u64; 2]; 16])
    ensures
        spec_valid_rlimits(r, NR_OPEN_DEFAULT as u64),
        r[3][0] == STACK_MAX && r[3][1] == u64::MAX,
        r[4][0] == 0u64 && r[4][1] == u64::MAX,
        r[7][0] == (NOFILE as u64) && r[7][1] == (NR_OPEN_DEFAULT as u64),
        r[8][0] == STACK_MAX && r[8][1] == STACK_MAX,
{
    [
        [u64::MAX, u64::MAX], // 0 CPU
        [u64::MAX, u64::MAX], // 1 FSIZE
        [u64::MAX, u64::MAX], // 2 DATA
        [STACK_MAX, u64::MAX], // 3 STACK
        [0, u64::MAX],         // 4 CORE
        [u64::MAX, u64::MAX], // 5 RSS
        [7788, 7788],         // 6 NPROC
        [NOFILE as u64, NR_OPEN_DEFAULT as u64], // 7 NOFILE
        [STACK_MAX, STACK_MAX], // 8 MEMLOCK
        [u64::MAX, u64::MAX], // 9 AS
        [u64::MAX, u64::MAX], // 10 LOCKS
        [7788, 7788],         // 11 SIGPENDING
        [819_200, 819_200],   // 12 MSGQUEUE
        [0, 0],               // 13 NICE
        [0, 0],               // 14 RTPRIO
        [u64::MAX, u64::MAX], // 15 RTTIME
    ]
}

pub const RLIMIT_NPROC: u32 = 6;

pub const fn check_rlimit_nproc(cur_count: u64, limit: u64, is_priv: bool) -> (ok: bool)
    ensures
        ok <==> (is_priv || limit == u64::MAX || cur_count < limit),
{
    is_priv || limit == u64::MAX || cur_count < limit
}

#[allow(dead_code)]
pub fn validate_prlimit_update(
    res_idx: u32,
    cur_pair: [u64; 2],
    new_pair: [u64; 2],
    cred: &Cred,
    nr_open: u64,
) -> (res: Result<[u64; 2], i32>)
    ensures
        res_idx >= (RLIM_NLIMITS as u32) ==> res == Err::<[u64; 2], i32>(EINVAL),
        res.is_ok() ==> ({
            let out = res.unwrap();
            (res_idx as usize) < RLIM_NLIMITS
                && spec_valid_rlimit_pair(out)
                && out == new_pair
                && (out[1] > cur_pair[1] ==> spec_cred_has(*cred, CAP_SYS_RESOURCE))
                && (res_idx == RLIMIT_NOFILE ==> (out[0] <= nr_open && out[1] <= nr_open))
        }),
{
    if res_idx >= (RLIM_NLIMITS as u32) {
        return Err(EINVAL);
    }
    if new_pair[0] > new_pair[1] {
        return Err(EINVAL);
    }
    if new_pair[1] > cur_pair[1] && !cred.has(CAP_SYS_RESOURCE) {
        return Err(EPERM);
    }
    if res_idx == RLIMIT_NOFILE && (new_pair[0] > nr_open || new_pair[1] > nr_open) {
        return Err(EPERM);
    }
    Ok(new_pair)
}

// ---- verified oom_score_adj clamp ------------------------------------------------

pub open spec fn spec_valid_oom_score_adj(v: i32) -> bool {
    OOM_SCORE_ADJ_MIN <= v && v <= OOM_SCORE_ADJ_MAX
}

#[allow(dead_code)]
pub const fn clamp_oom_score_adj(v: i32) -> (r: i32)
    ensures
        spec_valid_oom_score_adj(r),
        v < OOM_SCORE_ADJ_MIN ==> r == OOM_SCORE_ADJ_MIN,
        v > OOM_SCORE_ADJ_MAX ==> r == OOM_SCORE_ADJ_MAX,
        (OOM_SCORE_ADJ_MIN <= v && v <= OOM_SCORE_ADJ_MAX) ==> r == v,
{
    if v < OOM_SCORE_ADJ_MIN {
        OOM_SCORE_ADJ_MIN
    } else if v > OOM_SCORE_ADJ_MAX {
        OOM_SCORE_ADJ_MAX
    } else {
        v
    }
}

#[allow(dead_code)]
pub fn validate_oom_score_adj_write(
    val: i32,
    cur: i32,
    cred: &Cred,
) -> (res: Result<i32, i32>)
    ensures
        (val < OOM_SCORE_ADJ_MIN || val > OOM_SCORE_ADJ_MAX) ==> res == Err::<i32, i32>(EINVAL),
        res.is_ok() ==> ({
            let out = res.unwrap();
            out == val
                && spec_valid_oom_score_adj(out)
                && (out < cur ==> spec_cred_has(*cred, CAP_SYS_RESOURCE))
        }),
{
    if val < OOM_SCORE_ADJ_MIN || val > OOM_SCORE_ADJ_MAX {
        return Err(EINVAL);
    }
    if val < cur && !cred.has(CAP_SYS_RESOURCE) {
        return Err(EACCES);
    }
    Ok(val)
}

// ---- verified exit status & wait encoding ----------------------------------------

#[allow(dead_code)]
pub const fn encode_wait_exit(code: i32) -> (st: i32) {
    (code & 0xff) << 8
}

#[allow(dead_code)]
pub const fn encode_wait_signal(sig: u32, core_dumped: bool) -> (st: i32) {
    ((sig as i32) & 0x7f) | (if core_dumped { 0x80 } else { 0 })
}

pub const fn encode_wait_stop(sig: u32) -> (st: i32) {
    (((sig as i32) & 0xff) << 8) | 0x7f
}

pub const fn encode_wait_continued() -> (st: i32) {
    WAIT_CONTINUED_STATUS
}

#[allow(dead_code)]
pub const fn wifexited(st: i32) -> (b: bool) {
    (st & 0x7f) == 0
}

#[allow(dead_code)]
pub const fn wexitstatus(st: i32) -> (code: i32) {
    (st >> 8) & 0xff
}

#[allow(dead_code)]
pub const fn wifsignaled(st: i32) -> (b: bool) {
    let low = st & 0x7f;
    low != 0 && low != 0x7f
}

#[allow(dead_code)]
pub const fn wtermsig(st: i32) -> (sig: i32) {
    st & 0x7f
}

#[allow(dead_code)]
pub const fn wcoredump(st: i32) -> (dumped: bool) {
    (st & 0x80) != 0
}

#[allow(dead_code)]
pub const fn wifstopped(st: i32) -> (b: bool) {
    (st & 0xff) == 0x7f
}

#[allow(dead_code)]
pub const fn wstopsig(st: i32) -> (sig: i32) {
    (st >> 8) & 0xff
}

#[allow(dead_code)]
pub const fn wifcontinued(st: i32) -> (b: bool) {
    st == WAIT_CONTINUED_STATUS
}

pub open spec fn spec_encode_wait_exit(code: i32) -> i32 {
    (code & 0xffi32) << 8i32
}

pub open spec fn spec_encode_wait_signal(sig: u32, core_dumped: bool) -> i32 {
    ((sig as i32) & 0x7fi32) | (if core_dumped { 0x80i32 } else { 0i32 })
}

pub open spec fn spec_encode_wait_stop(sig: u32) -> i32 {
    (((sig as i32) & 0xffi32) << 8i32) | 0x7fi32
}

pub open spec fn spec_wifexited(st: i32) -> bool {
    (st & 0x7fi32) == 0i32
}

pub open spec fn spec_wexitstatus(st: i32) -> i32 {
    (st >> 8i32) & 0xffi32
}

pub open spec fn spec_wifsignaled(st: i32) -> bool {
    let low = st & 0x7fi32;
    low != 0i32 && low != 0x7fi32
}

pub open spec fn spec_wtermsig(st: i32) -> i32 {
    st & 0x7fi32
}

pub open spec fn spec_wcoredump(st: i32) -> bool {
    (st & 0x80i32) != 0i32
}

pub open spec fn spec_wifstopped(st: i32) -> bool {
    (st & 0xffi32) == 0x7fi32
}

pub open spec fn spec_wstopsig(st: i32) -> i32 {
    (st >> 8i32) & 0xffi32
}

pub open spec fn spec_wifcontinued(st: i32) -> bool {
    st == 0xffffi32
}

pub proof fn lemma_wait_status_disjoint_and_roundtrip(code: i32, sig: u32, dumped: bool)
    requires
        1u32 <= sig && sig <= 126u32,
    ensures
        ({
            let ex = spec_encode_wait_exit(code);
            spec_wifexited(ex)
                && spec_wexitstatus(ex) == (code & 0xffi32)
                && !spec_wifsignaled(ex)
                && !spec_wifstopped(ex)
                && !spec_wifcontinued(ex)
        }),
        ({
            let sg = spec_encode_wait_signal(sig, dumped);
            !spec_wifexited(sg)
                && spec_wifsignaled(sg)
                && spec_wtermsig(sg) == (sig as i32)
                && spec_wcoredump(sg) == dumped
                && !spec_wifstopped(sg)
                && !spec_wifcontinued(sg)
        }),
        ({
            let sp = spec_encode_wait_stop(sig);
            !spec_wifexited(sp)
                && !spec_wifsignaled(sp)
                && spec_wifstopped(sp)
                && spec_wstopsig(sp) == (sig as i32)
                && !spec_wifcontinued(sp)
        }),
        !spec_wifexited(WAIT_CONTINUED_STATUS)
            && !spec_wifsignaled(WAIT_CONTINUED_STATUS)
            && !spec_wifstopped(WAIT_CONTINUED_STATUS)
            && spec_wifcontinued(WAIT_CONTINUED_STATUS),
{
    let dump_bit: i32 = if dumped { 0x80i32 } else { 0i32 };
    let sig_i: i32 = sig as i32;
    assert(
        ((((code & 0xffi32) << 8i32) & 0x7fi32) == 0i32)
        && (((((code & 0xffi32) << 8i32) >> 8i32) & 0xffi32) == (code & 0xffi32))
        && ((((code & 0xffi32) << 8i32) & 0xffi32) != 0x7fi32)
        && (((code & 0xffi32) << 8i32) != 0xffffi32)
        && ((((sig_i & 0x7fi32) | dump_bit) & 0x7fi32) == sig_i)
        && ((((sig_i & 0x7fi32) | dump_bit) & 0x80i32) != 0i32 <==> dumped)
        && ((((sig_i & 0x7fi32) | dump_bit) & 0xffi32) != 0x7fi32)
        && (((sig_i & 0x7fi32) | dump_bit) != 0xffffi32)
        && (((((sig_i & 0xffi32) << 8i32) | 0x7fi32) & 0x7fi32) == 0x7fi32)
        && (((((sig_i & 0xffi32) << 8i32) | 0x7fi32) & 0xffi32) == 0x7fi32)
        && ((((((sig_i & 0xffi32) << 8i32) | 0x7fi32) >> 8i32) & 0xffi32) == sig_i)
        && ((((sig_i & 0xffi32) << 8i32) | 0x7fi32) != 0xffffi32)
        && ((0xffffi32 & 0x7fi32) == 0x7fi32)
        && ((0xffffi32 & 0xffi32) == 0xffi32)
    ) by (bit_vector)
        requires
            1i32 <= sig_i && sig_i <= 126i32,
            dumped ==> dump_bit == 0x80i32,
            !dumped ==> dump_bit == 0i32;
}

} // verus!
