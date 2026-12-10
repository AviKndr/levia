//! `avos-memd`: AvOS PSI memory governance, zram swap initialization, `process_madvise(MADV_PAGEOUT)`,
//! and non-destructive aarch64 checkpoint/resume (with both native ptrace/VMA snapshot & CRIU support).

use avos_daemons::{
    add_pid_to_cgroup, bind_unix_socket, close, drop_privileges_triple, epoll_create1, epoll_ctl,
    epoll_wait, json_escape, parse_proc_status_creds, pid_alive, pidfd_open, process_madvise,
    process_vm_read, process_vm_write, ptrace_attach, ptrace_detach, ptrace_get_regs,
    ptrace_get_tls, ptrace_set_regs, ptrace_set_tls, read_proc_status_kv, read_trimmed, syscall,
    unix_request, validate_snapshot_id, verify_peer_root, waitpid, EpollEvent, IoVec, UserPtRegs,
    EPOLLPRI, EPOLL_CTL_ADD, MADV_COLD, MADV_PAGEOUT, PTRACE_TRACEME, SYS_PTRACE,
};
use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::io::AsRawFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const SOCK_PATH: &str = "/run/avos/memd.sock";
const SNAP_DIR: &str = "/var/lib/avos/snapshots";
const TIER0_DIR: &str = "/sys/fs/cgroup/avos.slice/tier-0";

#[derive(Clone, Debug)]
struct MapRegion {
    start: u64,
    end: u64,
    perms: String,
    offset: u64,
    inode: u64,
    path: String,
}

#[derive(Clone, Debug)]
struct SavedFd {
    fd: i32,
    path: String,
    offset: u64,
    flags: u32,
}

struct SnapshotMeta {
    id: String,
    exe: String,
    cmdline: Vec<String>,
    cwd: String,
    snap_path: String,
    rss_kb_reclaimed: u64,
    criu_dir: Option<String>,
    uid: (u32, u32, u32),
    gid: (u32, u32, u32),
    groups: Vec<u32>,
}

struct MemdState {
    zram_ready: bool,
    psi_supported: bool,
    psi_events: u64,
    last_psi_line: String,
    snapshots: BTreeMap<String, SnapshotMeta>,
}

impl MemdState {
    fn new() -> Self {
        let _ = fs::create_dir_all(SNAP_DIR);
        let _ = fs::set_permissions(SNAP_DIR, std::os::unix::fs::PermissionsExt::from_mode(0o700));
        let zram_ready = ensure_zram_swap();
        let psi_supported = Path::new("/proc/pressure/memory").exists();
        let last_psi_line = fs::read_to_string("/proc/pressure/memory").unwrap_or_default();
        Self {
            zram_ready,
            psi_supported,
            psi_events: 0,
            last_psi_line,
            snapshots: BTreeMap::new(),
        }
    }
}

fn ensure_zram_swap() -> bool {
    if let Ok(swaps) = fs::read_to_string("/proc/swaps") {
        if swaps.lines().count() > 1 {
            return true;
        }
    }
    if !Path::new("/sys/block/zram0").exists() {
        let _ = Command::new("modprobe")
            .args(["-d", "/run/current-system/kernel-modules", "-q", "zram"])
            .status();
    }
    if !Path::new("/sys/block/zram0").exists() {
        return false;
    }
    let _ = fs::write("/sys/block/zram0/reset", b"1\n");
    let _ = fs::write("/sys/block/zram0/comp_algorithm", b"lz4\n");
    if fs::write("/sys/block/zram0/disksize", b"536870912\n").is_err() {
        return false;
    }
    let mk = Command::new("mkswap").arg("/dev/zram0").status();
    if mk.map(|s| s.success()).unwrap_or(false) {
        let sw = Command::new("swapon").arg("/dev/zram0").status();
        return sw.map(|s| s.success()).unwrap_or(false);
    }
    false
}

fn parse_maps(pid: i32) -> Result<Vec<MapRegion>, String> {
    let txt = fs::read_to_string(format!("/proc/{pid}/maps"))
        .map_err(|e| format!("read /proc/{pid}/maps: {e}"))?;
    let mut out = Vec::new();
    for line in txt.lines() {
        let cols: Vec<&str> = line.split_whitespace().collect();
        if cols.len() < 5 {
            continue;
        }
        let Some((s_str, e_str)) = cols[0].split_once('-') else {
            continue;
        };
        let start = u64::from_str_radix(s_str, 16).unwrap_or(0);
        let end = u64::from_str_radix(e_str, 16).unwrap_or(0);
        let perms = cols[1].to_string();
        let offset = u64::from_str_radix(cols[2], 16).unwrap_or(0);
        let inode = cols[4].parse::<u64>().unwrap_or(0);
        let path = if cols.len() >= 6 {
            cols[5..].join(" ")
        } else {
            String::new()
        };
        if end > start {
            out.push(MapRegion {
                start,
                end,
                perms,
                offset,
                inode,
                path,
            });
        }
    }
    Ok(out)
}

fn parse_rss_swap_kb(pid: i32) -> (u64, u64) {
    let kv = read_proc_status_kv(pid);
    let parse_k = |key: &str| -> u64 {
        kv.get(key)
            .and_then(|v| v.split_whitespace().next())
            .and_then(|n| n.parse::<u64>().ok())
            .unwrap_or(0)
    };
    (parse_k("VmRSS"), parse_k("VmSwap"))
}

fn do_process_madvise(pid: i32, cold_only: bool) -> Result<String, String> {
    if !pid_alive(pid) {
        return Err(format!("pid {pid} not alive"));
    }
    let (rss0, swap0) = parse_rss_swap_kb(pid);
    let maps = parse_maps(pid)?;
    let mut vecs = Vec::new();
    for r in &maps {
        let is_priv_rw = r.perms.starts_with("rw-p") || r.perms.starts_with("rwxp");
        let is_special = r.path.starts_with("[vvar") || r.path.starts_with("[vdso");
        if is_priv_rw && !is_special && (r.inode == 0 || r.path.is_empty() || r.path == "[heap]" || r.path == "[stack]" || r.path.starts_with("[anon")) {
            let len = r.end - r.start;
            if len >= 4096 {
                vecs.push(IoVec {
                    iov_base: r.start,
                    iov_len: len,
                });
            }
        }
    }
    if vecs.is_empty() {
        return Err("no eligible private anonymous VMAs".to_string());
    }
    let pidfd = pidfd_open(pid, 0).map_err(|e| format!("pidfd_open({pid}): {e}"))?;
    let advice = if cold_only { MADV_COLD } else { MADV_PAGEOUT };
    let mut total_advised: usize = 0;
    for chunk in vecs.chunks(1024) {
        match process_madvise(pidfd, chunk, advice, 0) {
            Ok(n) => total_advised += n,
            Err(e) => {
                unsafe { close(pidfd) };
                return Err(format!("process_madvise: {e}"));
            }
        }
    }
    unsafe { close(pidfd) };
    let (rss1, swap1) = parse_rss_swap_kb(pid);
    Ok(format!(
        r#"{{"ok":true,"pid":{pid},"advised_bytes":{total_advised},"rss_before_kb":{rss0},"rss_after_kb":{rss1},"swap_before_kb":{swap0},"swap_after_kb":{swap1}}}"#
    ))
}

// ---- Native Non-Destructive Checkpoint / Restore Engine ----
// Binary format:
//   magic[8] = b"AVOSSNP1"
//   regs: UserPtRegs (272 bytes)
//   tls: u64 (8 bytes)
//   fd_count: u32
//     for each fd: i32 fd, u64 offset, u32 flags, u32 path_len, path[u8]
//   ro_file_count: u32
//     for each RO/RX file-backed segment: u64 start, u64 len, u32 prot_bits, u64 file_off, u32 path_len, path[u8]
//   region_count: u32
//     for each rw private anon/data region: u64 start, u64 len, u32 prot_bits, data[len]

const SNAP_MAGIC: &[u8; 8] = b"AVOSSNP1";

fn prot_bits(perms: &str) -> u32 {
    let mut p = 0u32;
    let b = perms.as_bytes();
    if b.first() == Some(&b'r') {
        p |= 1;
    }
    if b.get(1) == Some(&b'w') {
        p |= 2;
    }
    if b.get(2) == Some(&b'x') {
        p |= 4;
    }
    p
}

fn collect_open_fds(pid: i32) -> Vec<SavedFd> {
    let mut fds = Vec::new();
    let Ok(rd) = fs::read_dir(format!("/proc/{pid}/fd")) else {
        return fds;
    };
    for ent in rd.flatten() {
        let Ok(fd_num) = ent.file_name().to_string_lossy().parse::<i32>() else {
            continue;
        };
        if fd_num <= 2 {
            continue;
        }
        let Ok(target) = fs::read_link(ent.path()) else {
            continue;
        };
        let tstr = target.to_string_lossy().to_string();
        if !tstr.starts_with('/') || tstr.starts_with("/proc") || tstr.starts_with("/dev") {
            continue;
        }
        let mut offset = 0u64;
        let mut flags = 0o2u32; // O_RDWR default
        if let Ok(info) = fs::read_to_string(format!("/proc/{pid}/fdinfo/{fd_num}")) {
            for line in info.lines() {
                if let Some(pos) = line.strip_prefix("pos:") {
                    offset = pos.trim().parse().unwrap_or(0);
                } else if let Some(fl) = line.strip_prefix("flags:") {
                    flags = u32::from_str_radix(fl.trim(), 8).unwrap_or(0o2);
                }
            }
        }
        fds.push(SavedFd {
            fd: fd_num,
            path: tstr,
            offset,
            flags,
        });
    }
    fds
}

fn native_checkpoint(id: &str, pid: i32) -> Result<SnapshotMeta, String> {
    validate_snapshot_id(id)?;
    if !pid_alive(pid) {
        return Err(format!("pid {pid} not alive"));
    }
    let status_txt = fs::read_to_string(format!("/proc/{pid}/status"))
        .map_err(|e| format!("read /proc/{pid}/status: {e}"))?;
    let (uid, gid, groups) = parse_proc_status_creds(&status_txt)?;
    let exe = fs::read_link(format!("/proc/{pid}/exe"))
        .map(|p| p.to_string_lossy().to_string())
        .map_err(|e| format!("readlink exe: {e}"))?;
    let cwd = fs::read_link(format!("/proc/{pid}/cwd"))
        .map(|p| p.to_string_lossy().to_string())
        .unwrap_or_else(|_| "/".to_string());
    let raw_cmd = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
    let cmdline: Vec<String> = raw_cmd
        .split(|&b| b == 0)
        .filter(|s| !s.is_empty())
        .map(|s| String::from_utf8_lossy(s).to_string())
        .collect();
    let (rss_before, _) = parse_rss_swap_kb(pid);

    ptrace_attach(pid).map_err(|e| format!("ptrace_attach({pid}): {e}"))?;
    let res = (|| -> Result<SnapshotMeta, String> {
        let regs = ptrace_get_regs(pid).map_err(|e| format!("ptrace_get_regs: {e}"))?;
        let tls = ptrace_get_tls(pid).unwrap_or(0);
        let regions = parse_maps(pid)?;
        let fds = collect_open_fds(pid);

        let mut rw_dumps: Vec<(u64, u32, Vec<u8>)> = Vec::new();
        let mut ro_files: Vec<(u64, u64, u32, u64, String)> = Vec::new();
        for r in &regions {
            let p_bytes = r.perms.as_bytes();
            let is_r = p_bytes.first() == Some(&b'r');
            let is_w = p_bytes.get(1) == Some(&b'w');
            let is_x = p_bytes.get(2) == Some(&b'x');
            let is_priv = p_bytes.get(3) == Some(&b'p');
            let is_special = r.path.starts_with('[') || r.path.is_empty();
            if r.path.starts_with("[vvar") || r.path.starts_with("[vdso") || (!is_r && !is_w) {
                continue;
            }
            if is_x && !is_w && is_priv && !is_special && r.inode != 0 && r.path.starts_with('/') {
                ro_files.push((r.start, r.end - r.start, prot_bits(&r.perms), r.offset, r.path.clone()));
                continue;
            }
            // Capture ALL writable regions AND non-exec RELRO (r--p) regions that may hold dynamic linker relocations.
            if (is_w || !is_x) && is_priv {
                let len = (r.end - r.start) as usize;
                let mut buf = vec![0u8; len];
                let mut got = 0usize;
                let mut ok = true;
                while got < len {
                    let take = (len - got).min(1024 * 1024);
                    match process_vm_read(pid, r.start + got as u64, &mut buf[got..got + take]) {
                        Ok(n) if n > 0 => got += n,
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && got == len {
                    rw_dumps.push((r.start, prot_bits(&r.perms), buf));
                }
            }
        }

        let snap_path = format!("{SNAP_DIR}/{id}.snap");
        let mut f = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .mode(0o600)
            .open(&snap_path)
            .map_err(|e| format!("create {snap_path}: {e}"))?;
        f.write_all(SNAP_MAGIC).map_err(|e| e.to_string())?;
        let regs_bytes: &[u8] = unsafe {
            std::slice::from_raw_parts(
                &regs as *const UserPtRegs as *const u8,
                std::mem::size_of::<UserPtRegs>(),
            )
        };
        f.write_all(regs_bytes).map_err(|e| e.to_string())?;
        f.write_all(&tls.to_le_bytes()).map_err(|e| e.to_string())?;
        f.write_all(&(fds.len() as u32).to_le_bytes()).map_err(|e| e.to_string())?;
        for fd in &fds {
            f.write_all(&fd.fd.to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(&fd.offset.to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(&fd.flags.to_le_bytes()).map_err(|e| e.to_string())?;
            let pb = fd.path.as_bytes();
            f.write_all(&(pb.len() as u32).to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(pb).map_err(|e| e.to_string())?;
        }
        f.write_all(&(ro_files.len() as u32).to_le_bytes()).map_err(|e| e.to_string())?;
        for (start, len, prot, foff, path) in &ro_files {
            f.write_all(&start.to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(&len.to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(&prot.to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(&foff.to_le_bytes()).map_err(|e| e.to_string())?;
            let pb = path.as_bytes();
            f.write_all(&(pb.len() as u32).to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(pb).map_err(|e| e.to_string())?;
        }
        f.write_all(&(rw_dumps.len() as u32).to_le_bytes()).map_err(|e| e.to_string())?;
        for (start, prot, data) in &rw_dumps {
            f.write_all(&start.to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(&(data.len() as u64).to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(&prot.to_le_bytes()).map_err(|e| e.to_string())?;
            f.write_all(data).map_err(|e| e.to_string())?;
        }
        Ok(SnapshotMeta {
            id: id.to_string(),
            exe,
            cmdline,
            cwd,
            snap_path,
            rss_kb_reclaimed: rss_before,
            criu_dir: None,
            uid,
            gid,
            groups,
        })
    })();

    match res {
        Ok(meta) => {
            // Reclaim 100% RAM by terminating checkpointed process cleanly
            unsafe {
                avos_daemons::kill(pid, 9);
                let mut st = 0i32;
                waitpid(pid, &mut st as *mut i32, 0);
            }
            let _ = ptrace_detach(pid);
            Ok(meta)
        }
        Err(e) => {
            let _ = ptrace_detach(pid);
            Err(e)
        }
    }
}

fn read_u32_le(r: &mut impl Read) -> Result<u32, String> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b).map_err(|e| e.to_string())?;
    Ok(u32::from_le_bytes(b))
}

fn read_i32_le(r: &mut impl Read) -> Result<i32, String> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b).map_err(|e| e.to_string())?;
    Ok(i32::from_le_bytes(b))
}

fn read_u64_le(r: &mut impl Read) -> Result<u64, String> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b).map_err(|e| e.to_string())?;
    Ok(u64::from_le_bytes(b))
}

extern "C" {
    fn personality(persona: u64) -> i32;
    fn dup2(oldfd: i32, newfd: i32) -> i32;
    fn fcntl(fd: i32, cmd: i32, arg: i32) -> i32;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
}

/// Restores a native snapshot into a freshly spawned tracee paused at entry,
/// restores anonymous/writable VMAs + TLS + registers via `ptrace` + `process_vm_writev`,
/// and detaches to resume execution from exact saved `PC`.
fn native_restore(meta: &SnapshotMeta) -> Result<(i32, u64), String> {
    let t0 = Instant::now();
    let mut f = File::open(&meta.snap_path).map_err(|e| format!("open snap: {e}"))?;
    let mut magic = [0u8; 8];
    f.read_exact(&mut magic).map_err(|e| e.to_string())?;
    if &magic != SNAP_MAGIC {
        return Err("invalid snapshot magic".to_string());
    }
    let mut regs = UserPtRegs::default();
    let regs_slice: &mut [u8] = unsafe {
        std::slice::from_raw_parts_mut(
            &mut regs as *mut UserPtRegs as *mut u8,
            std::mem::size_of::<UserPtRegs>(),
        )
    };
    f.read_exact(regs_slice).map_err(|e| e.to_string())?;
    let tls = read_u64_le(&mut f)?;
    let n_fds = read_u32_le(&mut f)? as usize;
    let mut saved_fds = Vec::with_capacity(n_fds);
    for _ in 0..n_fds {
        let fd = read_i32_le(&mut f)?;
        let offset = read_u64_le(&mut f)?;
        let flags = read_u32_le(&mut f)?;
        let plen = read_u32_le(&mut f)? as usize;
        let mut pbuf = vec![0u8; plen];
        f.read_exact(&mut pbuf).map_err(|e| e.to_string())?;
        saved_fds.push(SavedFd {
            fd,
            path: String::from_utf8_lossy(&pbuf).to_string(),
            offset,
            flags,
        });
    }
    let n_ro = read_u32_le(&mut f)? as usize;
    let mut ro_files = Vec::with_capacity(n_ro);
    for _ in 0..n_ro {
        let start = read_u64_le(&mut f)?;
        let len = read_u64_le(&mut f)?;
        let prot = read_u32_le(&mut f)?;
        let foff = read_u64_le(&mut f)?;
        let plen = read_u32_le(&mut f)? as usize;
        let mut pbuf = vec![0u8; plen];
        f.read_exact(&mut pbuf).map_err(|e| e.to_string())?;
        ro_files.push((start, len, prot, foff, String::from_utf8_lossy(&pbuf).to_string()));
    }
    let n_reg = read_u32_le(&mut f)? as usize;
    let mut regions = Vec::with_capacity(n_reg);
    for _ in 0..n_reg {
        let start = read_u64_le(&mut f)?;
        let len = read_u64_le(&mut f)? as usize;
        let prot = read_u32_le(&mut f)?;
        let mut data = vec![0u8; len];
        f.read_exact(&mut data).map_err(|e| e.to_string())?;
        regions.push((start, prot, data));
    }

    let mut cmd = Command::new(&meta.exe);
    if meta.cmdline.len() > 1 {
        cmd.args(&meta.cmdline[1..]);
    }
    cmd.current_dir(&meta.cwd);
    unsafe {
        let fds_clone = saved_fds.clone();
        let drop_uid = meta.uid;
        let drop_gid = meta.gid;
        let drop_groups = meta.groups.clone();
        cmd.pre_exec(move || {
            // Drop privileges before opening any restored FDs or execing the target.
            drop_privileges_triple(drop_uid, drop_gid, &drop_groups)?;
            for sfd in &fds_clone {
                let mut opts = OpenOptions::new();
                let acc = sfd.flags & 0o3;
                opts.read(acc == 0 || acc == 2);
                opts.write(acc == 1 || acc == 2);
                opts.custom_flags((sfd.flags & !(0o3)) as i32);
                if let Ok(file) = opts.open(&sfd.path) {
                    let raw = file.as_raw_fd();
                    if raw != sfd.fd {
                        dup2(raw, sfd.fd);
                        std::mem::forget(file);
                    } else {
                        fcntl(sfd.fd, 2, 0); // clear O_CLOEXEC so FD survives exec
                        std::mem::forget(file);
                    }
                    lseek(sfd.fd, sfd.offset as i64, 0);
                }
            }
            let _ = personality(0x0040_000);
            let rc = syscall(SYS_PTRACE, PTRACE_TRACEME as i64, 0i64, 0i64, 0i64);
            if rc < 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = cmd.spawn().map_err(|e| format!("spawn restore {}: {e}", meta.exe))?;
    let cpid = child.id() as i32;
    let mut wst = 0i32;
    let w = unsafe { waitpid(cpid, &mut wst as *mut i32, 0) };
    if w < 0 {
        return Err("waitpid after exec failed".to_string());
    }

    let child_maps = parse_maps(cpid)?;
    let entry_regs = ptrace_get_regs(cpid).map_err(|e| format!("get entry regs: {e}"))?;

    let missing_ro: Vec<(u64, u64, u32, u64, String)> = ro_files
        .iter()
        .filter(|(s, len, _p, _o, _path)| {
            let e = s + len;
            !child_maps.iter().any(|cm| cm.start <= *s && cm.end >= e)
        })
        .cloned()
        .collect();

    // Remap every dumped data/RELRO/stack/heap region writable via MAP_FIXED before process_vm_write
    let missing_rw: Vec<(u64, usize, u32)> = regions
        .iter()
        .filter(|(s, _p, d)| {
            let e = s + d.len() as u64;
            !(*s <= entry_regs.pc && entry_regs.pc < e)
        })
        .map(|(s, p, d)| (*s, d.len(), *p))
        .collect();

    if !missing_ro.is_empty() || !missing_rw.is_empty() {
        let mem_path = format!("/proc/{cpid}/mem");
        if let Ok(mut memf) = OpenOptions::new().read(true).write(true).open(&mem_path) {
            use std::io::{Seek, SeekFrom};
            let mut orig_insn = [0u8; 8];
            if memf.seek(SeekFrom::Start(entry_regs.pc)).is_ok() && memf.read_exact(&mut orig_insn).is_ok() {
                let tramp: [u8; 8] = [0x01, 0x00, 0x00, 0xd4, 0x00, 0x00, 0x20, 0xd4]; // svc #0; brk #0
                let _ = memf.seek(SeekFrom::Start(entry_regs.pc));
                let _ = memf.write_all(&tramp);

                let call_remote = |nr: u64, a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64| -> Option<u64> {
                    let mut mregs = entry_regs;
                    mregs.regs[8] = nr;
                    mregs.regs[0] = a0;
                    mregs.regs[1] = a1;
                    mregs.regs[2] = a2;
                    mregs.regs[3] = a3;
                    mregs.regs[4] = a4;
                    mregs.regs[5] = a5;
                    mregs.pc = entry_regs.pc;
                    if ptrace_set_regs(cpid, &mregs).is_err() {
                        return None;
                    }
                    let _ = unsafe { syscall(SYS_PTRACE, avos_daemons::PTRACE_CONT as i64, cpid as i64, 0i64, 0i64) };
                    let mut st = 0i32;
                    let _ = unsafe { waitpid(cpid, &mut st as *mut i32, 0) };
                    ptrace_get_regs(cpid).ok().map(|r| r.regs[0])
                };

                // Allocate one scratch page below entry SP for path strings if we have RO files to open
                let scratch = if !missing_ro.is_empty() {
                    call_remote(222, 0, 4096, 3, 0x22, u64::MAX, 0).unwrap_or(0)
                } else {
                    0
                };
                for (addr, len, prot, foff, path) in &missing_ro {
                    if *addr <= entry_regs.pc && entry_regs.pc < addr.saturating_add(*len) {
                        continue;
                    }
                    if scratch != 0 && (scratch as i64) > 0 {
                        let mut cstr = path.as_bytes().to_vec();
                        cstr.push(0);
                        if process_vm_write(cpid, scratch, &cstr).is_ok() {
                            if let Some(rfd) = call_remote(56, (-100i64) as u64, scratch, 0, 0, 0, 0) {
                                if (rfd as i64) >= 0 {
                                    let _ = call_remote(222, *addr, *len, (*prot as u64) | 1, 0x12, rfd, *foff);
                                    let _ = call_remote(57, rfd, 0, 0, 0, 0, 0);
                                }
                            }
                        }
                    }
                }
                if scratch != 0 && (scratch as i64) > 0 {
                    let _ = call_remote(215, scratch, 4096, 0, 0, 0, 0);
                }

                for (addr, len, prot) in &missing_rw {
                    let _ = call_remote(222, *addr, *len as u64, (*prot as u64) | 3, 0x32, u64::MAX, 0);
                }
                let _ = memf.seek(SeekFrom::Start(entry_regs.pc));
                let _ = memf.write_all(&orig_insn);
            }
        }
    }

    for (start, _prot, data) in &regions {
        let mut written = 0usize;
        while written < data.len() {
            let take = (data.len() - written).min(1024 * 1024);
            if process_vm_write(cpid, start + written as u64, &data[written..written + take]).is_err() {
                break;
            }
            written += take;
        }
    }

    // Restore original read-only (RELRO) protection for non-writable regions
    let ro_prot_fix: Vec<(u64, usize, u32)> = regions
        .iter()
        .filter(|(s, p, d)| (*p & 2) == 0 && !(*s <= entry_regs.pc && entry_regs.pc < s + d.len() as u64))
        .map(|(s, p, d)| (*s, d.len(), *p))
        .collect();
    if !ro_prot_fix.is_empty() {
        let mem_path = format!("/proc/{cpid}/mem");
        if let Ok(mut memf) = OpenOptions::new().read(true).write(true).open(&mem_path) {
            use std::io::{Seek, SeekFrom};
            let mut orig_insn = [0u8; 8];
            if memf.seek(SeekFrom::Start(entry_regs.pc)).is_ok() && memf.read_exact(&mut orig_insn).is_ok() {
                let tramp: [u8; 8] = [0x01, 0x00, 0x00, 0xd4, 0x00, 0x00, 0x20, 0xd4];
                let _ = memf.seek(SeekFrom::Start(entry_regs.pc));
                let _ = memf.write_all(&tramp);
                for (addr, len, prot) in &ro_prot_fix {
                    let mut mregs = entry_regs;
                    mregs.regs[8] = 226; // __NR_mprotect
                    mregs.regs[0] = *addr;
                    mregs.regs[1] = *len as u64;
                    mregs.regs[2] = *prot as u64;
                    mregs.pc = entry_regs.pc;
                    if ptrace_set_regs(cpid, &mregs).is_ok() {
                        let _ = unsafe { syscall(SYS_PTRACE, avos_daemons::PTRACE_CONT as i64, cpid as i64, 0i64, 0i64) };
                        let mut st = 0i32;
                        let _ = unsafe { waitpid(cpid, &mut st as *mut i32, 0) };
                    }
                }
                let _ = memf.seek(SeekFrom::Start(entry_regs.pc));
                let _ = memf.write_all(&orig_insn);
            }
        }
    }

    if tls != 0 {
        let _ = ptrace_set_tls(cpid, tls);
    }
    ptrace_set_regs(cpid, &regs).map_err(|e| format!("ptrace_set_regs: {e}"))?;
    ptrace_detach(cpid).map_err(|e| format!("ptrace_detach: {e}"))?;
    thread::spawn(move || {
        let _ = child.wait();
    });
    let elapsed_ms = t0.elapsed().as_millis() as u64;
    Ok((cpid, elapsed_ms))
}

fn run_psi_watcher(state: Arc<Mutex<MemdState>>) {
    let Ok(mut f) = OpenOptions::new().read(true).write(true).custom_flags(0o4000).open("/proc/pressure/memory") else {
        return;
    };
    if f.write_all(b"some 25000 500000\0").is_err() {
        return;
    }
    let Ok(epfd) = epoll_create1(0) else { return };
    if epoll_ctl(epfd, EPOLL_CTL_ADD, f.as_raw_fd(), EPOLLPRI, 1).is_err() {
        unsafe { close(epfd) };
        return;
    }
    let mut evs = [EpollEvent::default(); 2];
    loop {
        if let Ok(n) = epoll_wait(epfd, &mut evs, 2000) {
            let txt = fs::read_to_string("/proc/pressure/memory").unwrap_or_default();
            let mut st = state.lock().unwrap();
            if n > 0 {
                st.psi_events += 1;
            }
            st.last_psi_line = txt;
        }
    }
}

fn handle_cmd(state: &Arc<Mutex<MemdState>>, line: &str) -> String {
    let parts: Vec<&str> = line.split_whitespace().collect();
    if parts.is_empty() {
        return r#"{"ok":false,"err":"empty command"}"#.to_string();
    }
    match parts[0] {
        "ping" => r#"{"ok":true,"pong":"memd"}"#.to_string(),
        "status" => {
            let mut st = state.lock().unwrap();
            st.psi_supported = Path::new("/proc/pressure/memory").exists();
            if st.psi_supported {
                st.last_psi_line = read_trimmed("/proc/pressure/memory").unwrap_or_default();
            }
            let swaps = read_trimmed("/proc/swaps").unwrap_or_default();
            st.zram_ready = swaps.contains("zram");
            format!(
                r#"{{"ok":true,"zram_ready":{},"psi_supported":{},"psi_events":{},"snapshots":{},"psi":"{}"}}"#,
                st.zram_ready,
                st.psi_supported,
                st.psi_events,
                st.snapshots.len(),
                json_escape(&st.last_psi_line)
            )
        }
        "psi" => match fs::read_to_string("/proc/pressure/memory") {
            Ok(txt) => format!(r#"{{"ok":true,"memory":"{}"}}"#, json_escape(txt.trim())),
            Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e.to_string())),
        },
        "pageout" if parts.len() >= 2 => {
            let pid: i32 = parts[1].parse().unwrap_or(-1);
            match do_process_madvise(pid, false) {
                Ok(j) => j,
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "cold" if parts.len() >= 2 => {
            let pid: i32 = parts[1].parse().unwrap_or(-1);
            match do_process_madvise(pid, true) {
                Ok(j) => j,
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "checkpoint" if parts.len() >= 3 => {
            let id = parts[1];
            if let Err(e) = validate_snapshot_id(id) {
                return format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e));
            }
            let pid: i32 = parts[2].parse().unwrap_or(-1);
            match native_checkpoint(id, pid) {
                Ok(meta) => {
                    let rss = meta.rss_kb_reclaimed;
                    let path = meta.snap_path.clone();
                    state.lock().unwrap().snapshots.insert(id.to_string(), meta);
                    let _ = unix_request("/run/avos/lifecycled.sock", &format!("unregister {id}"));
                    format!(r#"{{"ok":true,"id":"{}","rss_reclaimed_kb":{rss},"snap":"{}"}}"#, json_escape(id), json_escape(&path))
                }
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "restore" if parts.len() >= 2 => {
            let id = parts[1];
            if let Err(e) = validate_snapshot_id(id) {
                return format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e));
            }
            let meta = match state.lock().unwrap().snapshots.get(id) {
                Some(m) => SnapshotMeta {
                    id: m.id.clone(),
                    exe: m.exe.clone(),
                    cmdline: m.cmdline.clone(),
                    cwd: m.cwd.clone(),
                    snap_path: m.snap_path.clone(),
                    rss_kb_reclaimed: m.rss_kb_reclaimed,
                    criu_dir: m.criu_dir.clone(),
                    uid: m.uid,
                    gid: m.gid,
                    groups: m.groups.clone(),
                },
                None => return format!(r#"{{"ok":false,"err":"no snapshot {}"}}"#, json_escape(id)),
            };
            match native_restore(&meta) {
                Ok((new_pid, ms)) => {
                    state.lock().unwrap().snapshots.remove(id);
                    format!(r#"{{"ok":true,"id":"{}","pid":{new_pid},"restore_ms":{ms}}}"#, json_escape(id))
                }
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e)),
            }
        }
        "restore_if_needed" if parts.len() >= 2 => {
            let id = parts[1];
            if let Err(e) = validate_snapshot_id(id) {
                return format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e));
            }
            let has = state.lock().unwrap().snapshots.contains_key(id);
            if !has {
                return r#"{"ok":true,"restored":false}"#.to_string();
            }
            handle_cmd(state, &format!("restore {id}"))
        }
        "checkpoint_criu" if parts.len() >= 3 => {
            let id = parts[1];
            if let Err(e) = validate_snapshot_id(id) {
                return format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e));
            }
            let pid: i32 = parts[2].parse().unwrap_or(-1);
            let dir = format!("{SNAP_DIR}/criu-{id}");
            let _ = fs::remove_dir_all(&dir);
            let _ = fs::create_dir_all(&dir);
            let _ = fs::set_permissions(&dir, std::os::unix::fs::PermissionsExt::from_mode(0o700));
            let out = Command::new("criu")
                .args(["dump", "-t", &pid.to_string(), "-D", &dir, "--shell-job", "-o", "dump.log"])
                .output();
            match out {
                Ok(o) if o.status.success() => {
                    let status_txt = fs::read_to_string(format!("/proc/{pid}/status")).unwrap_or_default();
                    let (uid, gid, groups) = parse_proc_status_creds(&status_txt)
                        .unwrap_or(((65534, 65534, 65534), (65534, 65534, 65534), Vec::new()));
                    let meta = SnapshotMeta {
                        id: id.to_string(),
                        exe: String::new(),
                        cmdline: Vec::new(),
                        cwd: "/".to_string(),
                        snap_path: dir.clone(),
                        rss_kb_reclaimed: 0,
                        criu_dir: Some(dir.clone()),
                        uid,
                        gid,
                        groups,
                    };
                    state.lock().unwrap().snapshots.insert(id.to_string(), meta);
                    format!(r#"{{"ok":true,"id":"{}","criu_dir":"{}"}}"#, json_escape(id), json_escape(&dir))
                }
                Ok(o) => {
                    let log = fs::read_to_string(format!("{dir}/dump.log")).unwrap_or_default();
                    let err = format!("rc={:?} stderr={} log={}", o.status.code(), String::from_utf8_lossy(&o.stderr), &log[log.len().saturating_sub(400)..]);
                    format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&err))
                }
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e.to_string())),
            }
        }
        "restore_criu" if parts.len() >= 2 => {
            let id = parts[1];
            if let Err(e) = validate_snapshot_id(id) {
                return format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e));
            }
            let dir = format!("{SNAP_DIR}/criu-{id}");
            let t0 = Instant::now();
            let out = Command::new("criu")
                .args(["restore", "-D", &dir, "--shell-job", "-d", "-o", "restore.log"])
                .output();
            match out {
                Ok(o) if o.status.success() => {
                    state.lock().unwrap().snapshots.remove(id);
                    format!(r#"{{"ok":true,"id":"{}","restore_ms":{}}}"#, json_escape(id), t0.elapsed().as_millis())
                }
                Ok(o) => {
                    let log = fs::read_to_string(format!("{dir}/restore.log")).unwrap_or_default();
                    let err = format!("rc={:?} stderr={} log={}", o.status.code(), String::from_utf8_lossy(&o.stderr), &log[log.len().saturating_sub(400)..]);
                    format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&err))
                }
                Err(e) => format!(r#"{{"ok":false,"err":"{}"}}"#, json_escape(&e.to_string())),
            }
        }
        _ => format!(r#"{{"ok":false,"err":"unknown command {}"}}"#, json_escape(parts[0])),
    }
}

fn handle_client(state: Arc<Mutex<MemdState>>, mut stream: UnixStream) {
    if verify_peer_root(&stream).is_err() {
        let _ = stream.write_all(b"{\"ok\":false,\"err\":\"permission denied\"}\n");
        let _ = stream.flush();
        return;
    }
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut line = String::new();
    while let Ok(n) = reader.read_line(&mut line) {
        if n == 0 {
            break;
        }
        let resp = handle_cmd(&state, &line);
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.write_all(b"\n");
        let _ = stream.flush();
        line.clear();
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() > 1 && args[1] != "serve" {
        let cmd = args[1..].join(" ");
        match unix_request(SOCK_PATH, &cmd) {
            Ok(resp) => {
                println!("{resp}");
                return;
            }
            Err(e) => {
                eprintln!("avos-memd ipc error: {e}");
                std::process::exit(1);
            }
        }
    }

    let _ = fs::create_dir_all(TIER0_DIR);
    let _ = add_pid_to_cgroup(TIER0_DIR, std::process::id() as i32);

    let state = Arc::new(Mutex::new(MemdState::new()));
    let pw_st = Arc::clone(&state);
    thread::spawn(move || run_psi_watcher(pw_st));

    let listener = bind_unix_socket(SOCK_PATH).expect("bind /run/avos/memd.sock");
    eprintln!("[avos-memd] listening on {SOCK_PATH}");
    for conn in listener.incoming().flatten() {
        let st = Arc::clone(&state);
        thread::spawn(move || handle_client(st, conn));
    }
}
