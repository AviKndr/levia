//! Shared zero-dependency Linux aarch64 syscall, cgroup v2, eBPF, and IPC helpers
//! for `avos-lifecycled`, `avos-dozed`, and `avos-memd`.

pub mod pftrace;
pub mod netd;

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::io::{AsRawFd, RawFd};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

// ---- Linux aarch64 syscall numbers ----
pub const SYS_IOCTL: i64 = 29;
pub const SYS_EPOLL_CREATE1: i64 = 20;
pub const SYS_EPOLL_CTL: i64 = 21;
pub const SYS_EPOLL_PWAIT: i64 = 22;
pub const SYS_TIMERFD_CREATE: i64 = 85;
pub const SYS_TIMERFD_SETTIME: i64 = 86;
pub const SYS_TIMERFD_GETTIME: i64 = 87;
pub const SYS_PTRACE: i64 = 117;
pub const SYS_WAIT4: i64 = 260;
pub const SYS_PRCTL: i64 = 167;
pub const SYS_PROCESS_VM_READV: i64 = 270;
pub const SYS_PROCESS_VM_WRITEV: i64 = 271;
pub const SYS_SCHED_SETATTR: i64 = 274;
pub const SYS_SCHED_GETATTR: i64 = 275;
pub const SYS_BPF: i64 = 280;
pub const SYS_PIDFD_OPEN: i64 = 434;
pub const SYS_PROCESS_MADVISE: i64 = 440;

// ---- Constants ----
pub const CLOCK_REALTIME_ALARM: i32 = 8;
pub const CLOCK_BOOTTIME_ALARM: i32 = 9;
pub const CLOCK_MONOTONIC: i32 = 1;

pub const TFD_NONBLOCK: i32 = 0o4000;
pub const TFD_CLOEXEC: i32 = 0o2000000;

pub const EPOLL_CLOEXEC: i32 = 0o2000000;
pub const EPOLL_CTL_ADD: i32 = 1;
pub const EPOLL_CTL_DEL: i32 = 2;
pub const EPOLL_CTL_MOD: i32 = 3;
pub const EPOLLIN: u32 = 0x001;
pub const EPOLLPRI: u32 = 0x002;
pub const EPOLLERR: u32 = 0x008;
pub const EPOLLHUP: u32 = 0x010;
pub const EPOLLWAKEUP: u32 = 1u32 << 29;

pub const MADV_COLD: i32 = 20;
pub const MADV_PAGEOUT: i32 = 21;

pub const PR_SET_TIMERSLACK: i32 = 29;
pub const PR_GET_TIMERSLACK: i32 = 30;

pub const SCHED_NORMAL: u32 = 0;
pub const SCHED_DEADLINE: u32 = 6;
pub const SCHED_FLAG_UTIL_CLAMP_MIN: u64 = 0x20;
pub const SCHED_FLAG_UTIL_CLAMP_MAX: u64 = 0x40;

// ---- eBPF constants ----
pub const BPF_MAP_CREATE: i32 = 0;
pub const BPF_MAP_LOOKUP_ELEM: i32 = 1;
pub const BPF_MAP_UPDATE_ELEM: i32 = 2;
pub const BPF_PROG_LOAD: i32 = 5;
pub const BPF_PROG_ATTACH: i32 = 8;
pub const BPF_PROG_DETACH: i32 = 9;

pub const BPF_MAP_TYPE_ARRAY: u32 = 2;
pub const BPF_PROG_TYPE_CGROUP_SKB: u32 = 8;
pub const BPF_CGROUP_INET_INGRESS: u32 = 0;
pub const BPF_CGROUP_INET_EGRESS: u32 = 1;
pub const BPF_ANY: u64 = 0;

// ---- ptrace constants ----
pub const PTRACE_TRACEME: u32 = 0;
pub const PTRACE_CONT: u32 = 7;
pub const PTRACE_KILL: u32 = 8;
pub const PTRACE_ATTACH: u32 = 16;
pub const PTRACE_DETACH: u32 = 17;
pub const PTRACE_GETREGSET: u32 = 0x4204;
pub const PTRACE_SETREGSET: u32 = 0x4205;
pub const NT_PRSTATUS: usize = 1;
pub const NT_ARM_TLS: usize = 0x401;

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct IoVec {
    pub iov_base: u64,
    pub iov_len: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct Timespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct ITimerSpec {
    pub it_interval: Timespec,
    pub it_value: Timespec,
}

#[repr(C, packed)]
#[derive(Clone, Copy, Debug, Default)]
pub struct EpollEvent {
    pub events: u32,
    pub data: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct SchedAttr {
    pub size: u32,
    pub sched_policy: u32,
    pub sched_flags: u64,
    pub sched_nice: i32,
    pub sched_priority: u32,
    pub sched_runtime: u64,
    pub sched_deadline: u64,
    pub sched_period: u64,
    pub sched_util_min: u32,
    pub sched_util_max: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct UserPtRegs {
    pub regs: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub pstate: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct BpfInsn {
    pub code: u8,
    pub dst_src: u8,
    pub off: i16,
    pub imm: i32,
}

impl BpfInsn {
    pub const fn new(code: u8, dst: u8, src: u8, off: i16, imm: i32) -> Self {
        Self {
            code,
            dst_src: (dst & 0xf) | ((src & 0xf) << 4),
            off,
            imm,
        }
    }
}

// Raw libc bindings provided automatically by std linking libc on Linux.
extern "C" {
    pub fn syscall(num: i64, ...) -> i64;
    pub fn close(fd: i32) -> i32;
    pub fn read(fd: i32, buf: *mut std::ffi::c_void, count: usize) -> isize;
    pub fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    pub fn kill(pid: i32, sig: i32) -> i32;
}

#[inline]
pub fn last_err(rc: i64) -> io::Result<i64> {
    if rc < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(rc)
    }
}

pub fn pidfd_open(pid: i32, flags: u32) -> io::Result<RawFd> {
    let rc = unsafe { syscall(SYS_PIDFD_OPEN, pid as i64, flags as i64) };
    last_err(rc).map(|v| v as RawFd)
}

pub fn process_madvise(pidfd: RawFd, vecs: &[IoVec], advice: i32, flags: u32) -> io::Result<usize> {
    let rc = unsafe {
        syscall(
            SYS_PROCESS_MADVISE,
            pidfd as i64,
            vecs.as_ptr() as i64,
            vecs.len() as i64,
            advice as i64,
            flags as i64,
        )
    };
    last_err(rc).map(|v| v as usize)
}

pub fn timerfd_create(clockid: i32, flags: i32) -> io::Result<RawFd> {
    let rc = unsafe { syscall(SYS_TIMERFD_CREATE, clockid as i64, flags as i64) };
    last_err(rc).map(|v| v as RawFd)
}

pub fn timerfd_settime_rel(fd: RawFd, delay_ms: u64, interval_ms: u64) -> io::Result<()> {
    let its = ITimerSpec {
        it_interval: Timespec {
            tv_sec: (interval_ms / 1000) as i64,
            tv_nsec: ((interval_ms % 1000) * 1_000_000) as i64,
        },
        it_value: Timespec {
            tv_sec: (delay_ms / 1000) as i64,
            tv_nsec: ((delay_ms % 1000) * 1_000_000) as i64,
        },
    };
    let rc = unsafe {
        syscall(
            SYS_TIMERFD_SETTIME,
            fd as i64,
            0i64,
            &its as *const ITimerSpec as i64,
            0i64,
        )
    };
    last_err(rc).map(|_| ())
}

pub fn drain_u64_fd(fd: RawFd) -> u64 {
    let mut val = 0u64;
    let mut total = 0u64;
    loop {
        let n = unsafe { read(fd, &mut val as *mut u64 as *mut std::ffi::c_void, 8) };
        if n == 8 {
            total = total.saturating_add(val);
        } else {
            break;
        }
    }
    total
}

pub fn epoll_create1(flags: i32) -> io::Result<RawFd> {
    let rc = unsafe { syscall(SYS_EPOLL_CREATE1, flags as i64) };
    last_err(rc).map(|v| v as RawFd)
}

pub fn epoll_ctl(epfd: RawFd, op: i32, fd: RawFd, events: u32, data: u64) -> io::Result<()> {
    let mut ev = EpollEvent { events, data };
    let rc = unsafe {
        syscall(
            SYS_EPOLL_CTL,
            epfd as i64,
            op as i64,
            fd as i64,
            &mut ev as *mut EpollEvent as i64,
        )
    };
    last_err(rc).map(|_| ())
}

pub fn epoll_wait(epfd: RawFd, out: &mut [EpollEvent], timeout_ms: i32) -> io::Result<usize> {
    let rc = unsafe {
        syscall(
            SYS_EPOLL_PWAIT,
            epfd as i64,
            out.as_mut_ptr() as i64,
            out.len() as i64,
            timeout_ms as i64,
            0i64,
            0i64,
        )
    };
    last_err(rc).map(|v| v as usize)
}

pub fn sched_setattr_uclamp(pid: i32, min: u32, max: u32) -> io::Result<()> {
    let attr = SchedAttr {
        size: std::mem::size_of::<SchedAttr>() as u32,
        sched_policy: SCHED_NORMAL,
        sched_flags: SCHED_FLAG_UTIL_CLAMP_MIN | SCHED_FLAG_UTIL_CLAMP_MAX,
        sched_util_min: min.min(1024),
        sched_util_max: max.min(1024),
        ..Default::default()
    };
    let rc = unsafe {
        syscall(
            SYS_SCHED_SETATTR,
            pid as i64,
            &attr as *const SchedAttr as i64,
            0i64,
        )
    };
    last_err(rc).map(|_| ())
}

pub fn sched_setattr_deadline(pid: i32, runtime_ns: u64, deadline_ns: u64, period_ns: u64) -> io::Result<()> {
    let attr = SchedAttr {
        size: std::mem::size_of::<SchedAttr>() as u32,
        sched_policy: SCHED_DEADLINE,
        sched_runtime: runtime_ns,
        sched_deadline: deadline_ns,
        sched_period: period_ns,
        ..Default::default()
    };
    let rc = unsafe {
        syscall(
            SYS_SCHED_SETATTR,
            pid as i64,
            &attr as *const SchedAttr as i64,
            0i64,
        )
    };
    last_err(rc).map(|_| ())
}

pub fn adpf_create_session(id: u32, target_ns: u64, tids: &[i32]) -> io::Result<()> {
    if tids.is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "empty adpf tids"));
    }
    let mut cmd = format!("create {id} {target_ns}");
    for tid in tids {
        cmd.push_str(&format!(" {tid}"));
    }
    cmd.push('\n');
    write_str("/proc/levia/adpf", &cmd)
}

pub fn adpf_report_actual(id: u32, actual_ns: u64) -> io::Result<()> {
    write_str("/proc/levia/adpf", &format!("actual {id} {actual_ns}\n"))
}

pub fn adpf_close_session(id: u32) -> io::Result<()> {
    write_str("/proc/levia/adpf", &format!("close {id}\n"))
}

pub fn ptrace_attach(pid: i32) -> io::Result<()> {
    let rc = unsafe { syscall(SYS_PTRACE, PTRACE_ATTACH as i64, pid as i64, 0i64, 0i64) };
    last_err(rc)?;
    let mut st = 0i32;
    let w = unsafe { waitpid(pid, &mut st as *mut i32, 0) };
    if w < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

pub fn ptrace_detach(pid: i32) -> io::Result<()> {
    let rc = unsafe { syscall(SYS_PTRACE, PTRACE_DETACH as i64, pid as i64, 0i64, 0i64) };
    last_err(rc).map(|_| ())
}

pub fn ptrace_get_regs(pid: i32) -> io::Result<UserPtRegs> {
    let mut regs = UserPtRegs::default();
    let mut iov = IoVec {
        iov_base: &mut regs as *mut UserPtRegs as u64,
        iov_len: std::mem::size_of::<UserPtRegs>() as u64,
    };
    let rc = unsafe {
        syscall(
            SYS_PTRACE,
            PTRACE_GETREGSET as i64,
            pid as i64,
            NT_PRSTATUS as i64,
            &mut iov as *mut IoVec as i64,
        )
    };
    last_err(rc)?;
    Ok(regs)
}

pub fn ptrace_set_regs(pid: i32, regs: &UserPtRegs) -> io::Result<()> {
    let mut copy = *regs;
    let mut iov = IoVec {
        iov_base: &mut copy as *mut UserPtRegs as u64,
        iov_len: std::mem::size_of::<UserPtRegs>() as u64,
    };
    let rc = unsafe {
        syscall(
            SYS_PTRACE,
            PTRACE_SETREGSET as i64,
            pid as i64,
            NT_PRSTATUS as i64,
            &mut iov as *mut IoVec as i64,
        )
    };
    last_err(rc).map(|_| ())
}

pub fn ptrace_get_tls(pid: i32) -> io::Result<u64> {
    let mut tls = 0u64;
    let mut iov = IoVec {
        iov_base: &mut tls as *mut u64 as u64,
        iov_len: 8,
    };
    let rc = unsafe {
        syscall(
            SYS_PTRACE,
            PTRACE_GETREGSET as i64,
            pid as i64,
            NT_ARM_TLS as i64,
            &mut iov as *mut IoVec as i64,
        )
    };
    last_err(rc)?;
    Ok(tls)
}

pub fn ptrace_set_tls(pid: i32, tls: u64) -> io::Result<()> {
    let mut val = tls;
    let mut iov = IoVec {
        iov_base: &mut val as *mut u64 as u64,
        iov_len: 8,
    };
    let rc = unsafe {
        syscall(
            SYS_PTRACE,
            PTRACE_SETREGSET as i64,
            pid as i64,
            NT_ARM_TLS as i64,
            &mut iov as *mut IoVec as i64,
        )
    };
    last_err(rc).map(|_| ())
}

pub fn process_vm_read(pid: i32, remote_addr: u64, dst: &mut [u8]) -> io::Result<usize> {
    let local = IoVec {
        iov_base: dst.as_mut_ptr() as u64,
        iov_len: dst.len() as u64,
    };
    let remote = IoVec {
        iov_base: remote_addr,
        iov_len: dst.len() as u64,
    };
    let rc = unsafe {
        syscall(
            SYS_PROCESS_VM_READV,
            pid as i64,
            &local as *const IoVec as i64,
            1i64,
            &remote as *const IoVec as i64,
            1i64,
            0i64,
        )
    };
    last_err(rc).map(|v| v as usize)
}

pub fn process_vm_write(pid: i32, remote_addr: u64, src: &[u8]) -> io::Result<usize> {
    let local = IoVec {
        iov_base: src.as_ptr() as u64,
        iov_len: src.len() as u64,
    };
    let remote = IoVec {
        iov_base: remote_addr,
        iov_len: src.len() as u64,
    };
    let rc = unsafe {
        syscall(
            SYS_PROCESS_VM_WRITEV,
            pid as i64,
            &local as *const IoVec as i64,
            1i64,
            &remote as *const IoVec as i64,
            1i64,
            0i64,
        )
    };
    last_err(rc).map(|v| v as usize)
}

// ---- eBPF CGROUP_SKB gate builder ----
pub fn sys_bpf(cmd: i32, attr: &mut [u8]) -> io::Result<i64> {
    let rc = unsafe {
        syscall(
            SYS_BPF,
            cmd as i64,
            attr.as_mut_ptr() as i64,
            attr.len() as i64,
        )
    };
    last_err(rc)
}

pub fn bpf_map_create_array(key_size: u32, value_size: u32, max_entries: u32, name: &[u8]) -> io::Result<RawFd> {
    let mut attr = [0u8; 72];
    attr[0..4].copy_from_slice(&BPF_MAP_TYPE_ARRAY.to_le_bytes());
    attr[4..8].copy_from_slice(&key_size.to_le_bytes());
    attr[8..12].copy_from_slice(&value_size.to_le_bytes());
    attr[12..16].copy_from_slice(&max_entries.to_le_bytes());
    let nlen = name.len().min(15);
    attr[28..28 + nlen].copy_from_slice(&name[..nlen]);
    sys_bpf(BPF_MAP_CREATE, &mut attr).map(|fd| fd as RawFd)
}

pub fn bpf_map_update_u32(map_fd: RawFd, key: u32, value: u32) -> io::Result<()> {
    let mut attr = [0u8; 32];
    let mut k = key;
    let mut v = value;
    attr[0..4].copy_from_slice(&(map_fd as u32).to_le_bytes());
    attr[8..16].copy_from_slice(&((&mut k as *mut u32) as u64).to_le_bytes());
    attr[16..24].copy_from_slice(&((&mut v as *mut u32) as u64).to_le_bytes());
    attr[24..32].copy_from_slice(&BPF_ANY.to_le_bytes());
    sys_bpf(BPF_MAP_UPDATE_ELEM, &mut attr).map(|_| ())
}

pub fn bpf_map_lookup_u32(map_fd: RawFd, key: u32) -> io::Result<u32> {
    let mut attr = [0u8; 32];
    let mut k = key;
    let mut v = 0u32;
    attr[0..4].copy_from_slice(&(map_fd as u32).to_le_bytes());
    attr[8..16].copy_from_slice(&((&mut k as *mut u32) as u64).to_le_bytes());
    attr[16..24].copy_from_slice(&((&mut v as *mut u32) as u64).to_le_bytes());
    sys_bpf(BPF_MAP_LOOKUP_ELEM, &mut attr)?;
    Ok(v)
}

/// Loads a minimal `BPF_PROG_TYPE_CGROUP_SKB` program backed by an ArrayMap(key=u32, val=u32).
/// Map key 0 == 0 => allow (return 1); Map key 0 != 0 => drop (return 0).
pub fn bpf_load_cgroup_skb_gate(map_fd: RawFd) -> io::Result<RawFd> {
    // Store key = 0 into *(r10 - 4)
    // Call bpf_map_lookup_elem(map_fd, r10 - 4) [helper id = 1]
    // If r0 == 0 => allow (ret 1)
    // r0 = *(u32*)(r0 + 0); if r0 == 0 => ret 1 else ret 0.
    // Pseudo-map-fd load takes 2 insns (`BPF_LD | BPF_DW | BPF_IMM` with src_reg = BPF_PSEUDO_MAP_FD = 1).
    let insns: [BpfInsn; 12] = [
        BpfInsn::new(0xb7, 1, 0, 0, 0),            // 0: r1 = 0
        BpfInsn::new(0x63, 10, 1, -4, 0),          // 1: *(u32 *)(r10 - 4) = r1
        BpfInsn::new(0x18, 1, 1, 0, map_fd),       // 2: ld_imm64 r1, map_fd (PSEUDO_MAP_FD=1)
        BpfInsn::new(0x00, 0, 0, 0, 0),            // 3: imm64 hi = 0
        BpfInsn::new(0xbf, 2, 10, 0, 0),           // 4: r2 = r10
        BpfInsn::new(0x07, 2, 0, 0, -4),           // 5: r2 += -4
        BpfInsn::new(0x85, 0, 0, 0, 1),            // 6: call bpf_map_lookup_elem (#1)
        BpfInsn::new(0x15, 0, 0, 2, 0),            // 7: if r0 == 0 goto +2 (insn 10: allow)
        BpfInsn::new(0x61, 1, 0, 0, 0),            // 8: r1 = *(u32 *)(r0 + 0)
        BpfInsn::new(0x15, 1, 0, 2, 0),            // 9: if r1 == 0 goto +2 (doesn't happen; fix offsets below!)
        BpfInsn::new(0xb7, 0, 0, 0, 0),            // 10: dummy placeholder
        BpfInsn::new(0x95, 0, 0, 0, 0),            // 11: exit
    ];
    // Fix branch offsets explicitly:
    // 7: if r0 == 0 goto ALLOW (insn 10 -> off = +2)
    // 8: r1 = *(u32 *)(r0 + 0)
    // 9: if r1 != 0 goto DROP (insn 11? let's make 10=ALLOW(+1 skip exit), better: 10=r0=1;exit? No, keep 1 exit!)
    let mut prog = insns;
    // Cleaner 13-insn control flow:
    let clean: [BpfInsn; 13] = [
        BpfInsn::new(0xb7, 1, 0, 0, 0),            // 0: r1 = 0
        BpfInsn::new(0x63, 10, 1, -4, 0),          // 1: *(u32 *)(r10 - 4) = r1
        BpfInsn::new(0x18, 1, 1, 0, map_fd),       // 2: r1 = map_fd (PSEUDO_MAP_FD=1)
        BpfInsn::new(0x00, 0, 0, 0, 0),            // 3: hi=0
        BpfInsn::new(0xbf, 2, 10, 0, 0),           // 4: r2 = r10
        BpfInsn::new(0x07, 2, 0, 0, -4),           // 5: r2 += -4
        BpfInsn::new(0x85, 0, 0, 0, 1),            // 6: call map_lookup_elem
        BpfInsn::new(0x15, 0, 0, 3, 0),            // 7: if r0 == 0 goto 11 (ALLOW)
        BpfInsn::new(0x61, 1, 0, 0, 0),            // 8: r1 = *(u32 *)(r0 + 0)
        BpfInsn::new(0xb7, 0, 0, 0, 0),            // 9: r0 = 0 (DROP)
        BpfInsn::new(0x55, 1, 0, 1, 0),            // 10: if r1 != 0 goto 12 (EXIT with r0=0)
        BpfInsn::new(0xb7, 0, 0, 0, 1),            // 11: r0 = 1 (ALLOW)
        BpfInsn::new(0x95, 0, 0, 0, 0),            // 12: exit
    ];
    let _ = &mut prog;
    let license = b"GPL\0";
    let mut log_buf = vec![0u8; 4096];
    let mut attr = [0u8; 144];
    attr[0..4].copy_from_slice(&BPF_PROG_TYPE_CGROUP_SKB.to_le_bytes());
    attr[4..8].copy_from_slice(&(clean.len() as u32).to_le_bytes());
    attr[8..16].copy_from_slice(&(clean.as_ptr() as u64).to_le_bytes());
    attr[16..24].copy_from_slice(&(license.as_ptr() as u64).to_le_bytes());
    attr[24..28].copy_from_slice(&1u32.to_le_bytes()); // log_level = 1
    attr[28..32].copy_from_slice(&(log_buf.len() as u32).to_le_bytes());
    attr[32..40].copy_from_slice(&(log_buf.as_mut_ptr() as u64).to_le_bytes());
    let name = b"avos_doze_skb\0";
    let nlen = name.len().min(15);
    attr[48..48 + nlen].copy_from_slice(&name[..nlen]);
    match sys_bpf(BPF_PROG_LOAD, &mut attr) {
        Ok(fd) => Ok(fd as RawFd),
        Err(e) => {
            let lmsg = String::from_utf8_lossy(&log_buf);
            let trimmed = lmsg.trim_end_matches('\0');
            if !trimmed.is_empty() {
                eprintln!("[avos-dozed] bpf verifier log: {trimmed}");
            }
            Err(e)
        }
    }
}

pub fn bpf_prog_attach_cgroup(cgroup_path: &str, prog_fd: RawFd, attach_type: u32) -> io::Result<()> {
    let dir = File::open(cgroup_path)?;
    let mut attr = [0u8; 32];
    attr[0..4].copy_from_slice(&(dir.as_raw_fd() as u32).to_le_bytes());
    attr[4..8].copy_from_slice(&(prog_fd as u32).to_le_bytes());
    attr[8..12].copy_from_slice(&attach_type.to_le_bytes());
    sys_bpf(BPF_PROG_ATTACH, &mut attr).map(|_| ())
}

pub fn bpf_prog_detach_cgroup(cgroup_path: &str, prog_fd: RawFd, attach_type: u32) -> io::Result<()> {
    let dir = File::open(cgroup_path)?;
    let mut attr = [0u8; 32];
    attr[0..4].copy_from_slice(&(dir.as_raw_fd() as u32).to_le_bytes());
    attr[4..8].copy_from_slice(&(prog_fd as u32).to_le_bytes());
    attr[8..12].copy_from_slice(&attach_type.to_le_bytes());
    sys_bpf(BPF_PROG_DETACH, &mut attr).map(|_| ())
}

// ---- cgroup v2 & procfs helpers ----
pub fn write_str(path: &str, val: &str) -> io::Result<()> {
    fs::write(path, val.as_bytes())
}

pub fn read_trimmed(path: &str) -> io::Result<String> {
    Ok(fs::read_to_string(path)?.trim().to_string())
}

pub fn ensure_cgroup_dir(path: &str, enable_controllers: Option<&str>) -> io::Result<()> {
    fs::create_dir_all(path)?;
    if let Some(ctrls) = enable_controllers {
        let sc = format!("{path}/cgroup.subtree_control");
        for c in ctrls.split_whitespace() {
            let _ = fs::write(&sc, c.as_bytes());
        }
    }
    Ok(())
}

pub fn add_pid_to_cgroup(cgroup_dir: &str, pid: i32) -> io::Result<()> {
    let procs = format!("{cgroup_dir}/cgroup.procs");
    fs::write(procs, format!("{pid}\n"))
}

pub fn read_cgroup_events_frozen(cgroup_dir: &str) -> bool {
    let p = format!("{cgroup_dir}/cgroup.events");
    if let Ok(txt) = fs::read_to_string(p) {
        for line in txt.lines() {
            if let Some(rest) = line.strip_prefix("frozen ") {
                return rest.trim() == "1";
            }
        }
    }
    false
}

pub fn pid_alive(pid: i32) -> bool {
    if pid <= 0 {
        return false;
    }
    Path::new(&format!("/proc/{pid}")).exists()
}

pub fn read_proc_tids(pid: i32) -> Vec<i32> {
    let mut out = Vec::new();
    if let Ok(rd) = fs::read_dir(format!("/proc/{pid}/task")) {
        for ent in rd.flatten() {
            if let Ok(n) = ent.file_name().to_string_lossy().parse::<i32>() {
                out.push(n);
            }
        }
    }
    if out.is_empty() && pid_alive(pid) {
        out.push(pid);
    }
    out
}

pub fn write_proc_timerslack_ns(pid: i32, slack_ns: u64) {
    let s = format!("{slack_ns}\n");
    for tid in read_proc_tids(pid) {
        let _ = fs::write(format!("/proc/{tid}/timerslack_ns"), &s);
    }
    let _ = fs::write(format!("/proc/{pid}/timerslack_ns"), &s);
}

pub fn read_proc_status_kv(pid: i32) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    if let Ok(txt) = fs::read_to_string(format!("/proc/{pid}/status")) {
        for line in txt.lines() {
            if let Some((k, v)) = line.split_once(':') {
                map.insert(k.trim().to_string(), v.trim().to_string());
            }
        }
    }
    map
}

pub fn now_unix_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

pub fn verify_peer_uid(stream: &UnixStream) -> io::Result<u32> {
    #[cfg(target_os = "linux")]
    {
        #[repr(C)]
        struct Ucred {
            pid: i32,
            uid: u32,
            gid: u32,
        }
        extern "C" {
            fn getsockopt(
                sockfd: i32,
                level: i32,
                optname: i32,
                optval: *mut std::ffi::c_void,
                optlen: *mut u32,
            ) -> i32;
        }
        let mut cred = Ucred { pid: 0, uid: u32::MAX, gid: u32::MAX };
        let mut len = std::mem::size_of::<Ucred>() as u32;
        let rc = unsafe {
            getsockopt(
                stream.as_raw_fd(),
                1,  // SOL_SOCKET on Linux
                17, // SO_PEERCRED on Linux
                &mut cred as *mut Ucred as *mut std::ffi::c_void,
                &mut len as *mut u32,
            )
        };
        if rc != 0 || (len as usize) < std::mem::size_of::<Ucred>() {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "SO_PEERCRED failed"));
        }
        Ok(cred.uid)
    }
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        extern "C" {
            fn getpeereid(sockfd: i32, euid: *mut u32, egid: *mut u32) -> i32;
        }
        let mut euid = u32::MAX;
        let mut egid = u32::MAX;
        let rc = unsafe { getpeereid(stream.as_raw_fd(), &mut euid, &mut egid) };
        if rc != 0 {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "getpeereid failed"));
        }
        Ok(euid)
    }
}

pub fn verify_peer_root(stream: &UnixStream) -> io::Result<u32> {
    let uid = verify_peer_uid(stream)?;
    if uid != 0 {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            format!("peer uid {uid} is not root"),
        ));
    }
    Ok(uid)
}

pub fn validate_snapshot_id(id: &str) -> Result<(), String> {
    if id.is_empty() || id.len() > 64 {
        return Err("snapshot id must be 1..=64 characters".to_string());
    }
    if !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
        return Err("snapshot id contains invalid characters".to_string());
    }
    Ok(())
}

pub fn parse_proc_status_creds(status_txt: &str) -> Result<((u32, u32, u32), (u32, u32, u32), Vec<u32>), String> {
    let mut uids: Option<(u32, u32, u32)> = None;
    let mut gids: Option<(u32, u32, u32)> = None;
    let mut groups: Vec<u32> = Vec::new();
    for line in status_txt.lines() {
        if let Some(rest) = line.strip_prefix("Uid:") {
            let vals: Vec<u32> = rest
                .split_whitespace()
                .filter_map(|t| t.parse::<u32>().ok())
                .collect();
            if vals.len() >= 3 {
                uids = Some((vals[0], vals[1], vals[2]));
            }
        } else if let Some(rest) = line.strip_prefix("Gid:") {
            let vals: Vec<u32> = rest
                .split_whitespace()
                .filter_map(|t| t.parse::<u32>().ok())
                .collect();
            if vals.len() >= 3 {
                gids = Some((vals[0], vals[1], vals[2]));
            }
        } else if let Some(rest) = line.strip_prefix("Groups:") {
            for t in rest.split_whitespace() {
                let g = t.parse::<u32>().map_err(|_| "invalid supplemental gid".to_string())?;
                groups.push(g);
            }
        }
    }
    let u = uids.ok_or_else(|| "missing Uid in /proc/<pid>/status".to_string())?;
    let g = gids.ok_or_else(|| "missing Gid in /proc/<pid>/status".to_string())?;
    Ok((u, g, groups))
}

pub fn drop_privileges_triple(
    uid: (u32, u32, u32),
    gid: (u32, u32, u32),
    groups: &[u32],
) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    {
        extern "C" {
            fn setgroups(size: usize, list: *const u32) -> i32;
            fn setresgid(rgid: u32, egid: u32, sgid: u32) -> i32;
            fn setresuid(ruid: u32, euid: u32, suid: u32) -> i32;
        }
        unsafe {
            let gp = if groups.is_empty() { std::ptr::null() } else { groups.as_ptr() };
            if setgroups(groups.len(), gp) != 0 {
                return Err(io::Error::last_os_error());
            }
            if setresgid(gid.0, gid.1, gid.2) != 0 {
                return Err(io::Error::last_os_error());
            }
            if setresuid(uid.0, uid.1, uid.2) != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(())
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (uid, gid, groups);
        Ok(())
    }
}

// ---- Minimal JSON-free KV / Unix socket server helpers ----
pub fn bind_unix_socket(sock_path: &str) -> io::Result<UnixListener> {
    use std::os::unix::fs::PermissionsExt;
    let p = Path::new(sock_path);
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent)?;
        if parent.file_name().and_then(|s| s.to_str()) == Some("avos") {
            let _ = fs::set_permissions(parent, PermissionsExt::from_mode(0o700));
        }
    }
    let _ = fs::remove_file(p);
    let listener = UnixListener::bind(p)?;
    fs::set_permissions(p, PermissionsExt::from_mode(0o600))?;
    Ok(listener)
}

pub fn unix_request(sock_path: &str, line: &str) -> io::Result<String> {
    let mut stream = UnixStream::connect(sock_path)?;
    stream.write_all(line.as_bytes())?;
    if !line.ends_with('\n') {
        stream.write_all(b"\n")?;
    }
    stream.flush()?;
    let mut reader = BufReader::new(stream);
    let mut resp = String::new();
    reader.read_line(&mut resp)?;
    Ok(resp.trim_end_matches(['\r', '\n']).to_string())
}

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push(' '),
            c => out.push(c),
        }
    }
    out
}

pub fn read_file_bytes(path: &str) -> io::Result<Vec<u8>> {
    let mut f = OpenOptions::new().read(true).custom_flags(0).open(path)?;
    let mut buf = Vec::new();
    f.read_to_end(&mut buf)?;
    Ok(buf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn snapshot_id_validation() {
        assert!(validate_snapshot_id("app_1-beta").is_ok());
        assert!(validate_snapshot_id("A").is_ok());
        assert!(validate_snapshot_id(&"x".repeat(64)).is_ok());
        assert!(validate_snapshot_id("").is_err());
        assert!(validate_snapshot_id(&"x".repeat(65)).is_err());
        assert!(validate_snapshot_id("../etc/passwd").is_err());
        assert!(validate_snapshot_id("a/b").is_err());
        assert!(validate_snapshot_id(".").is_err());
        assert!(validate_snapshot_id("..").is_err());
        assert!(validate_snapshot_id("bad\0id").is_err());
        assert!(validate_snapshot_id("bad id").is_err());
    }

    #[test]
    fn proc_status_cred_parsing() {
        let sample = "Name:\tapp\nUid:\t1000\t1000\t1000\t1000\nGid:\t2000\t2000\t2000\t2000\nGroups:\t10 20 30 \n";
        let (u, g, grps) = parse_proc_status_creds(sample).unwrap();
        assert_eq!(u, (1000, 1000, 1000));
        assert_eq!(g, (2000, 2000, 2000));
        assert_eq!(grps, vec![10, 20, 30]);
        assert!(parse_proc_status_creds("Name:\tmissing\n").is_err());
    }

    #[test]
    fn unix_socket_mode_and_peercred() {
        let dir = format!("/tmp/avos-test-{}/avos", std::process::id());
        let sock = format!("{dir}/test.sock");
        let listener = bind_unix_socket(&sock).expect("bind test socket");
        let dmode = fs::metadata(&dir).unwrap().permissions().mode() & 0o777;
        let smode = fs::metadata(&sock).unwrap().permissions().mode() & 0o777;
        assert_eq!(dmode, 0o700);
        assert_eq!(smode, 0o600);

        let _client = UnixStream::connect(&sock).unwrap();
        let (srv, _) = listener.accept().unwrap();
        let uid = verify_peer_uid(&srv).unwrap();
        if uid != 0 {
            assert!(verify_peer_root(&srv).is_err());
        } else {
            assert!(verify_peer_root(&srv).is_ok());
        }
        let _ = fs::remove_file(&sock);
        let _ = fs::remove_dir_all(format!("/tmp/avos-test-{}", std::process::id()));
    }
}
