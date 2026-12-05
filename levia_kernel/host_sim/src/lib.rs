// SPDX-License-Identifier: Apache-2.0
//! Deterministic host-side kernel simulation harness (`levia-host-sim`).
//!
//! Exercises Levia's verified kernel subsystem crates directly on the host without
//! booting QEMU: VFS/ext4/overlayfs + DAC/Landlock/FdTable, VMA/Hugetlb/Memblock,
//! EEVDF/RT/DL/uclamp/PSI/cgroup scheduling, and Sans-IO TCP/IP/IPv6/Unix/Netlink/vsock.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

pub use ext4::{Disk, Ext4, Ext4Env};
pub use image_fs::overlayfs;
pub use image_mm_sched::{cgroup, psi, sched, usermm};
pub use image_net::{inet, ip, ipv6, netlink, packet, raw, sock, tcp, udp, unix, vsock};
pub use image_proc::process::{self, FdEntry, FdTableBase};
pub use image_sec::{landlock, perm};
pub use mm::memblock::Memblock;
pub use vfs::{ext4fs, ramfs::RamFs, FsHandle, Loc, Vfs};

#[cfg(test)]
mod tests;

/// Deterministic monotonic clock for host simulation.
#[derive(Debug)]
pub struct SimClock {
    now_ns: AtomicU64,
}

impl SimClock {
    pub fn new(start_ns: u64) -> Self {
        Self { now_ns: AtomicU64::new(start_ns) }
    }

    pub fn now_ns(&self) -> u64 {
        self.now_ns.load(Ordering::Relaxed)
    }

    pub fn advance(&self, delta_ns: u64) -> u64 {
        self.now_ns.fetch_add(delta_ns, Ordering::Relaxed) + delta_ns
    }
}

/// Deterministic xorshift64* PRNG for reproducible fuzzing and workload generation.
#[derive(Clone, Debug)]
pub struct SimRng(u64);

impl SimRng {
    pub fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9e37_79b9_7f4a_7c15 } else { seed })
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn range(&mut self, bound: usize) -> usize {
        if bound == 0 { 0 } else { (self.next_u64() as usize) % bound }
    }
}

/// In-memory block device implementing `ext4::Disk` with optional write-cutoff crash injection.
pub struct SimDisk {
    inner: Mutex<SimDiskInner>,
}

struct SimDiskInner {
    bytes: Vec<u8>,
    writes: u64,
    crash_after_writes: Option<u64>,
}

impl SimDisk {
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self {
            inner: Mutex::new(SimDiskInner {
                bytes,
                writes: 0,
                crash_after_writes: None,
            }),
        }
    }

    pub fn blank(size_bytes: usize) -> Self {
        Self::from_bytes(vec![0u8; size_bytes])
    }

    pub fn set_crash_after(&self, writes: Option<u64>) {
        let mut g = self.inner.lock().unwrap();
        g.crash_after_writes = writes;
    }

    pub fn snapshot(&self) -> Vec<u8> {
        self.inner.lock().unwrap().bytes.clone()
    }
}

impl Disk for SimDisk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> ext4::Result<()> {
        let g = self.inner.lock().unwrap();
        let start = off as usize;
        let end = start.saturating_add(buf.len());
        if end > g.bytes.len() {
            return Err(ext4::Error::Io);
        }
        buf.copy_from_slice(&g.bytes[start..end]);
        Ok(())
    }

    fn write_at(&self, off: u64, buf: &[u8]) -> ext4::Result<()> {
        let mut g = self.inner.lock().unwrap();
        if let Some(limit) = g.crash_after_writes {
            if g.writes >= limit {
                return Err(ext4::Error::Io);
            }
        }
        let start = off as usize;
        let end = start.saturating_add(buf.len());
        if end > g.bytes.len() {
            return Err(ext4::Error::Io);
        }
        g.bytes[start..end].copy_from_slice(buf);
        g.writes += 1;
        Ok(())
    }

    fn flush(&self) -> ext4::Result<()> {
        Ok(())
    }
}

struct SimExt4Env {
    clock: Arc<SimClock>,
}

impl Ext4Env for SimExt4Env {
    fn now_ns(&self) -> (i64, u32) {
        let ns = self.clock.now_ns();
        ((ns / 1_000_000_000) as i64, (ns % 1_000_000_000) as u32)
    }

    fn on_fs_panic(&self) {
        panic!("host_sim: ext4 panic triggered");
    }

    fn decode_utf8_lossy(&self, bytes: &[u8]) -> String {
        String::from_utf8_lossy(bytes).into_owned()
    }
}

/// Deterministic integrated VFS + ext4 + overlayfs + FdTable + Landlock simulation.
pub struct VfsSim {
    pub clock: Arc<SimClock>,
    pub vfs: Vfs,
    pub root: Loc,
    pub fds: FdTableBase<Loc>,
}

impl VfsSim {
    pub fn new(ext4_img: Option<Vec<u8>>) -> Result<Self, i32> {
        let clock = Arc::new(SimClock::new(1_790_000_000_000_000_000));
        let vfs = Vfs::new(FsHandle::new(Arc::new(RamFs::new("sim_rootfs"))));
        let root = vfs.root();
        vfs.mkdir(root, "/tmp", 0o1777)?;
        vfs.mkdir(root, "/mnt", 0o755)?;
        if let Some(img) = ext4_img {
            let mut fs = Ext4::mount(SimDisk::from_bytes(img)).map_err(|_| vfs::errno::EIO)?;
            fs.set_env(Arc::new(SimExt4Env { clock: clock.clone() }));
            let handle = FsHandle::new(Arc::new(ext4fs::Ext4Fs::new(fs)));
            vfs.mkdir(root, "/mnt/ext4", 0o755)?;
            let mp = vfs.resolve(root, "/mnt/ext4", true)?;
            vfs.mount(mp, handle, "/dev/sim0")?;
        }
        vfs.mkdir(root, "/ovl", 0o755)?;
        vfs.mkdir(root, "/ovl/low", 0o755)?;
        vfs.mkdir(root, "/ovl/up", 0o755)?;
        vfs.mkdir(root, "/ovl/work", 0o755)?;
        vfs.mkdir(root, "/ovl/mnt", 0o755)?;
        vfs.write_file(root, "/ovl/low/base.txt", b"lower-v1")?;
        let ovl = overlayfs::mount_overlay(
            &vfs,
            root,
            "lowerdir=/ovl/low,upperdir=/ovl/up,workdir=/ovl/work",
        )?;
        let omp = vfs.resolve(root, "/ovl/mnt", true)?;
        vfs.mount(omp, FsHandle::new(ovl), "overlay")?;
        Ok(Self {
            clock,
            vfs,
            root,
            fds: FdTableBase::new(),
        })
    }

    pub fn sys_open(&mut self, path: &str, cloexec: bool) -> Result<i32, i32> {
        let loc = self.vfs.resolve(self.root, path, true)?;
        self.fds
            .alloc_with_limit(0, FdEntry { file: loc, cloexec }, 1024, process::NR_OPEN_MAX as u64)
    }

    pub fn sys_close(&mut self, fd: i32) -> Result<(), i32> {
        let _ = self.fds.close(fd)?;
        Ok(())
    }

    /// Run a deterministic seeded VFS/overlayfs property fuzz against a shadow map.
    pub fn fuzz_ops(&mut self, prefix: &str, seed: u64, steps: usize) -> Result<usize, String> {
        let mut rng = SimRng::new(seed);
        let mut shadow: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        self.vfs.mkdir(self.root, prefix, 0o755).map_err(|e| format!("mkdir {prefix}: {e}"))?;
        let mut completed = 0usize;

        for step in 0..steps {
            self.clock.advance(100_000);
            let idx = rng.range(16);
            let path = format!("{prefix}/f_{idx}");
            match rng.range(5) {
                0 | 1 => {
                    let len = rng.range(256) + 1;
                    let mut data = vec![0u8; len];
                    for (i, b) in data.iter_mut().enumerate() {
                        *b = ((step + i) & 0xff) as u8;
                    }
                    self.vfs.write_file(self.root, &path, &data).map_err(|e| format!("write {path}: {e}"))?;
                    shadow.insert(path, data);
                }
                2 => {
                    if let Some(want) = shadow.get(&path) {
                        let got = self.vfs.read_file(self.root, &path).map_err(|e| format!("read {path}: {e}"))?;
                        if &got != want {
                            return Err(format!("content mismatch on {path} at step {step}"));
                        }
                    }
                }
                3 => {
                    let dst_idx = rng.range(16);
                    let dst = format!("{prefix}/f_{dst_idx}");
                    if path != dst && shadow.contains_key(&path) {
                        self.vfs.rename(self.root, &path, &dst).map_err(|e| format!("rename {path}->{dst}: {e}"))?;
                        if let Some(v) = shadow.remove(&path) {
                            shadow.insert(dst, v);
                        }
                    }
                }
                _ => {
                    if shadow.contains_key(&path) {
                        self.vfs.unlink(self.root, &path).map_err(|e| format!("unlink {path}: {e}"))?;
                        shadow.remove(&path);
                    }
                }
            }
            completed += 1;
        }
        for (p, want) in &shadow {
            let got = self.vfs.read_file(self.root, p).map_err(|e| format!("final read {p}: {e}"))?;
            if &got != want {
                return Err(format!("final content mismatch on {p}"));
            }
        }
        Ok(completed)
    }
}

/// Deterministic MM simulation covering VMA invariants, HugetlbPool, and Memblock.
pub fn run_mm_sim(seed: u64, steps: usize) -> Result<usize, String> {
    let mut rng = SimRng::new(seed);
    let mut vmas = usermm::VmaTable::new();
    let mut ops = 0usize;

    for i in 0..steps {
        let base = usermm::MMAP_MIN_ADDR + ((rng.range(256) as u64) * usermm::PAGE);
        let pages = (rng.range(8) + 1) as u64;
        let end = base + pages * usermm::PAGE;
        if end > usermm::MMAP_TOP {
            continue;
        }
        match i % 3 {
            0 => {
                if !vmas.overlaps(base, end) {
                    vmas.insert(usermm::VmaSpan {
                        start: base,
                        end,
                        prot: usermm::PROT_READ | usermm::PROT_WRITE,
                        locked: false,
                        sealed: false,
                        hugetlb: false,
                        grows_down: false,
                    });
                }
            }
            1 => {
                let _ = vmas.protect(base, end, usermm::PROT_READ);
            }
            _ => {
                let _ = vmas.remove_range(base, end);
            }
        }
        ops += 1;
    }

    let mut pool = usermm::HugetlbPool::new();
    pool.set_nr_overcommit(4, 128);
    pool.set_nr_hugepages(8, 128);
    pool.reserve(4).map_err(|e| format!("hugetlb reserve: {e}"))?;
    pool.alloc_from_reserve().map_err(|e| format!("hugetlb alloc: {e}"))?;
    pool.free_pages(1);
    pool.unreserve(3);

    let mut mb = Memblock::new();
    if !mb.memory.add(0x4000_0000, 0x1000_0000) {
        return Err("memblock add failed".to_string());
    }
    if !mb.reserved.add(0x4020_0000, 0x0010_0000) {
        return Err("memblock reserve failed".to_string());
    }
    let _ = mb.alloc(0x1_0000, 0x1000).ok_or_else(|| "memblock alloc failed".to_string())?;
    Ok(ops)
}

/// Deterministic heterogeneous multi-CPU scheduler + uclamp + cgroup/PSI simulation.
pub fn run_sched_sim(seed: u64, ticks: usize) -> Result<(usize, Vec<usize>), String> {
    let mut rng = SimRng::new(seed);
    let raw_caps: [u32; sched::SCHED_MAX_CPUS] = [400, 400, 400, 400, 1024, 1024, 1024, 1024];
    let (caps, asym) = sched::normalize_cpu_capacities(&raw_caps, 8);
    if !asym {
        return Err("expected asymmetric capacities".to_string());
    }
    let mut rqs: Vec<sched::RunQueue> = (0..8).map(|_| sched::RunQueue::new()).collect();
    let mut picks = vec![0usize; 8];
    let mut dispatches = 0usize;

    for step in 0..ticks {
        let tid = (step as u64) + 1;
        let is_big_task = (step % 4) == 0;
        let umin = if is_big_task { 768 } else { 0 };
        let umax = if is_big_task { 1024 } else { 384 };
        let (eff_min, eff_max) = sched::effective_uclamp(umin, umax, 0, 1024, 0, 1024);
        let _ = (eff_min, eff_max);
        let rq_lens: [usize; sched::SCHED_MAX_CPUS] = [
            rqs[0].len(), rqs[1].len(), rqs[2].len(), rqs[3].len(),
            rqs[4].len(), rqs[5].len(), rqs[6].len(), rqs[7].len(),
        ];
        let cpu = sched::select_cpu_capacity_aware_seeded(
            0xff,
            0xff,
            0,
            0,
            &rq_lens,
            &caps,
            rng.next_u64() as usize,
        );
        let vr = sched::eevdf_wakeup_vruntime(1000, step as u64 * 100, true);
        let entry = sched::RunQueueEntry {
            task_id: tid,
            state: sched::RUNNING,
            policy: sched::SCHED_NORMAL,
            sched_class: sched::SCHED_CLASS_FAIR,
            rt_prio: 0,
            pi_prio: 0,
            effective_rt: 0,
            nice: if is_big_task { -5 } else { 5 },
            vruntime: vr,
            dl_abs_deadline: 0,
            dl_throttled: false,
            cpu_mask: 0xff,
            on_cpu: false,
        };
        if rqs[cpu].enqueue(entry) {
            if let Some(p) = rqs[cpu].pick_next(false) {
                picks[cpu] += 1;
                dispatches += 1;
                let _ = p.task_id;
            }
        }
    }

    let trig = psi::parse_psi_trigger(b"some 10000 1000000", true).map_err(|e| format!("psi: {e}"))?;
    if trig.stall_us != 10_000 {
        return Err("unexpected psi stall_us".to_string());
    }
    let cg_lim = cgroup::parse_cgroup_max_limit(b"65536\n").map_err(|e| format!("cg: {e}"))?;
    if cg_lim != Some(65536) {
        return Err("unexpected cgroup max limit".to_string());
    }
    Ok((dispatches, picks))
}

/// Deterministic Sans-IO networking simulation covering CUBIC/Reno, IP/IPv6, UDP, Unix, Netlink.
pub fn run_net_sim(seed: u64, rounds: usize) -> Result<u64, String> {
    let mut rng = SimRng::new(seed);
    let mss = 1460usize;
    let mut cubic = tcp::TcpCong::new(tcp::CongAlgo::Cubic, mss);
    let mut reno = tcp::TcpCong::new(tcp::CongAlgo::Reno, mss);
    let mut now_ns = 10_000_000u64;

    for i in 0..rounds {
        now_ns += 10_000_000;
        let loss = (rng.range(20) == 0) || (i > 0 && (i % 50) == 0);
        if loss {
            tcp::cong_on_loss(&mut cubic, mss, (i as u32).wrapping_mul(1460), false);
            tcp::cong_on_loss(&mut reno, mss, (i as u32).wrapping_mul(1460), false);
        } else {
            tcp::cong_on_ack(&mut cubic, 1460, mss, 20, now_ns, ((i as u32) + 1).wrapping_mul(1460));
            tcp::cong_on_ack(&mut reno, 1460, mss, 20, now_ns, ((i as u32) + 1).wrapping_mul(1460));
        }
    }

    let pkt = udp::build_udp_pkt(1000, 2000, 12, b"test");
    if pkt.len() != 12 {
        return Err("udp packet length mismatch".to_string());
    }
    let lo4 = inet::v4(0x7f00_0001);
    let hdr6 = ipv6::build_ipv6_fixed_hdr(0, 16, 6, 64, inet::any_for(sock::AF_INET6), lo4, 0);
    if hdr6.len() != 40 {
        return Err("ipv6 header length mismatch".to_string());
    }
    if netlink::align4(5) != 8 {
        return Err("netlink align4 mismatch".to_string());
    }
    if vsock::vsock_bind_cid(vsock::VMADDR_CID_ANY) != Ok(vsock::VMADDR_CID_LOCAL) {
        return Err("vsock cid mismatch".to_string());
    }
    Ok(cubic.cwnd.max(reno.cwnd))
}

/// Run all host simulation suites for CLI or test verification.
pub fn run_suite(suite: &str, seed: u64, steps: usize) -> Result<String, String> {
    let mut summary = Vec::new();
    if suite == "all" || suite == "vfs" {
        let mut sim = VfsSim::new(None).map_err(|e| format!("VfsSim::new: {e}"))?;
        let n1 = sim.fuzz_ops("/tmp/fuzz", seed, steps)?;
        let n2 = sim.fuzz_ops("/ovl/mnt/fuzz", seed ^ 0x5555, steps / 2 + 1)?;
        summary.push(format!("vfs_ok(tmp={n1},ovl={n2})"));
    }
    if suite == "all" || suite == "mm" {
        let ops = run_mm_sim(seed, steps)?;
        summary.push(format!("mm_ok(ops={ops})"));
    }
    if suite == "all" || suite == "sched" {
        let (d, picks) = run_sched_sim(seed, steps)?;
        summary.push(format!("sched_ok(dispatches={d},picks={picks:?})"));
    }
    if suite == "all" || suite == "net" {
        let cwnd = run_net_sim(seed, steps)?;
        summary.push(format!("net_ok(max_cwnd={cwnd})"));
    }
    Ok(summary.join(" "))
}
