// SPDX-License-Identifier: Apache-2.0
//! Lane B, milestone M1: the standalone Rust image boots on QEMU `virt`,
//! reads its device tree, turns the MMU on, takes timer and UART interrupts
//! through both GIC generations, and powers itself off through PSCI.
//!
//! Nothing here is C. The shape follows arch/arm64/kernel/head.S and
//! init/main.c closely enough that a reader of either can follow the other.
#![no_std]
#![no_main]

extern crate alloc;

#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
pub use image_arch::validate_machine_spec;

pub use image_arch::{
    acpi, clock, console, efi, fw_cfg, gic, highmap, memory, mmu, pci, percpu, psci, random, rtc,
    sysreg, timer, uart, virtio,
    be32, default_machine, detect_boot_mode, dispatch_boot_tag, fdt_totalsize_checked, read_le64,
    validate_machine,
    BootMode, EFI_HANDOFF_MAGIC, FDT_MAGIC, FDT_MIN_HDR_SIZE, Machine,
};
use crate::console::KLine;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::vec::Vec;
use vfs::vops;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

mod acct;
mod aio;
mod anon;
mod binder;
pub mod blk;
mod boot;
mod bpf;
mod cgroup;
pub mod crypto;
mod devices;
mod devmodel;
mod dm;
mod drm;
mod elf;
mod exceptions;
mod fanotify;
mod fuse;
mod futex;
mod hotplug;
mod input;
mod io_uring;
mod ipc;
mod kexec_pm;
mod keys;
mod kunit;
mod landlock;
mod locks;
mod loopdev;
mod module;
mod mqueue;
mod net;
mod nsproxy;
mod numa_mm;
mod obs;
pub use image_fs::overlayfs;
mod perm;
mod platform_devs;
mod pmu;
mod process;
mod procfs;
mod psi;
pub mod pstore_quota;
mod ptrace;
mod rcu;
mod sched;
mod seccomp;
mod selinux;
mod selftest;
mod signal;
mod smp;
mod softirq;
mod storage;
mod syscall;
mod syscall_fs;
mod syscall_mm;
mod time;
mod trace;
mod tty;
mod uaccess;
mod uffd;
mod usermm;
mod vdso;
mod virtio_balloon;
mod virtio_blk;
mod virtio_console;
pub mod virtio_fs;
mod virtio_gpu;
mod virtio_net;
mod virtio_rng;
mod virtio_snd;
mod workqueue;
mod zram;

// (Boot types & FDT/EFI dispatch live in `image_arch` and are re-exported above.)

verus! {

#[cfg(not(verus_keep_ghost))]
include!(env!("AVOS_UTS_RELEASE_RS"));
#[cfg(verus_keep_ghost)]
pub const BASE_UTS_RELEASE: &str = "7.2.3-verus";
#[cfg(verus_keep_ghost)]
pub const UTS_RELEASE: &str = "7.2.3-verus-rust";
#[cfg(verus_keep_ghost)]
pub const UTS_RELEASE_26: &str = "2.6.40-verus-rust";

fn klog(s: &str) {
    let mut kl = KLine::new();
    kl.push_str(s);
    kl.print_line();
}

fn str_to_string(s: &str) -> String {
    let mut out = String::new();
    out.push_str(s);
    out
}

fn boot_bytes_to_str(b: &'static [u8]) -> Option<&'static str> {
    let mut out: Option<&'static str> = None;
    let _ = sched::arch_sched_op(sched::ArchSchedOp::BootBytesToStr { b, out: &mut out });
    out
}

/// Locate the primary `/memory` DT node across QEMU `virt` (`/memory@40000000`) and real
/// ARMv8.4+ boards (Apple M1, Snapdragon 8 Elite `/memory@80000000` or `/memory@800000000`),
/// checking standard `device_type = "memory"` when `/memory@40000000` is absent.
fn find_fdt_memory_node<'a>(f: &dt::Fdt<'a>) -> Option<dt::Node<'a>> {
    if let Some(n) = f.find("/memory@40000000") {
        return Some(n);
    }
    if let Some(n) = f.find("/memory") {
        return Some(n);
    }
    let mut it = f.nodes();
    while let Some(n) = it.next_node()
        invariant
            it.spec_fdt() == *f,
            it.spec_wf(),
        decreases f.spec_structs_len() - it.spec_pos(),
    {
        if let Some(p) = f.prop(n, "device_type") {
            if let Some(b) = p.as_cstr_bytes() {
                if vops::bytes_eq(b, &b"memory"[..]) {
                    return Some(n);
                }
            }
        }
    }
    f.find_compatible("memory")
}

fn chosen_u64_prop(f: &dt::Fdt<'_>, n: dt::Node<'_>, name: &str) -> Option<u64> {
    let p = match f.prop(n, name) {
        Some(p) => p,
        None => return None,
    };
    match p.cells_count() {
        1 => match p.cell(0) {
            Some(v) => Some(v as u64),
            None => None,
        },
        2 => {
            let hi = match p.cell(0) {
                Some(v) => v as u64,
                None => return None,
            };
            let lo = match p.cell(1) {
                Some(v) => v as u64,
                None => return None,
            };
            Some((hi << 32u64) | lo)
        }
        _ => None,
    }
}

fn parse_ws_tokens(s: &str) -> Vec<String> {
    let bs = s.as_bytes();
    let n = bs.len();
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == bs@.len(),
        decreases n - i,
    {
        let ghost prev_i = i;
        while i < n && (bs[i] == b' ' || bs[i] == b'\t' || bs[i] == b'\n' || bs[i] == b'\r')
            invariant
                prev_i <= i <= n,
                n == bs@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i >= n {
            break;
        }
        let start = i;
        i += 1;
        while i < n && bs[i] != b' ' && bs[i] != b'\t' && bs[i] != b'\n' && bs[i] != b'\r'
            invariant
                prev_i <= start,
                start < i <= n,
                n == bs@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if let Ok(tok) = vops::bytes_slice_to_utf8_string(&bs[start..i]) {
            out.push(tok);
        }
    }
    out
}

fn parse_cmdline_i32(b: &[u8]) -> Option<i32> {
    if b.is_empty() {
        return None;
    }
    let mut neg = false;
    let mut i: usize = 0;
    if b[0] == b'-' {
        neg = true;
        i = 1;
    } else if b[0] == b'+' {
        i = 1;
    }
    if i >= b.len() {
        return None;
    }
    let mut acc: i64 = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            0 <= acc <= 20_000_000_000i64,
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            return None;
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
    if v < (i32::MIN as i64) {
        Some(i32::MIN)
    } else if v > (i32::MAX as i64) {
        Some(i32::MAX)
    } else {
        Some(v as i32)
    }
}

fn find_arg_val(tokens: &[String], pfx: &str) -> Option<String> {
    let n = tokens.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == tokens@.len(),
        decreases n - i,
    {
        let t = &tokens[i];
        if vops::str_starts_with(t.as_str(), pfx) {
            let bs = t.as_str().as_bytes();
            let plen = pfx.len();
            if plen <= bs.len() {
                if let Ok(val) = vops::bytes_slice_to_utf8_string(&bs[plen..bs.len()]) {
                    return Some(val);
                }
            }
        }
        i += 1;
    }
    None
}

fn has_kunit_arg(tokens: &[String]) -> bool {
    let n = tokens.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == tokens@.len(),
        decreases n - i,
    {
        let s = tokens[i].as_str();
        if vops::str_eq(s, "kunit=1") || vops::str_eq(s, "avos.kunit=1") {
            return true;
        }
        i += 1;
    }
    false
}

fn scan_ro_arg(tokens: &[String]) -> bool {
    let n = tokens.len();
    let mut i: usize = 0;
    let mut root_ro = false;
    while i < n
        invariant
            0 <= i <= n,
            n == tokens@.len(),
        decreases n - i,
    {
        let s = tokens[i].as_str();
        if vops::str_eq(s, "ro") {
            root_ro = true;
        } else if vops::str_eq(s, "rw") {
            root_ro = false;
        }
        i += 1;
    }
    root_ro
}

fn is_known_cmdline_key(k: &[u8]) -> bool {
    vops::bytes_eq(k, &b"console"[..])
        || vops::bytes_eq(k, &b"earlycon"[..])
        || vops::bytes_eq(k, &b"rdinit"[..])
        || vops::bytes_eq(k, &b"init"[..])
        || vops::bytes_eq(k, &b"root"[..])
        || vops::bytes_eq(k, &b"rootwait"[..])
        || vops::bytes_eq(k, &b"ro"[..])
        || vops::bytes_eq(k, &b"rw"[..])
        || vops::bytes_eq(k, &b"panic"[..])
        || vops::bytes_eq(k, &b"loglevel"[..])
        || vops::bytes_eq(k, &b"quiet"[..])
        || vops::bytes_eq(k, &b"debug"[..])
        || vops::bytes_eq(k, &b"nokaslr"[..])
        || vops::bytes_eq(k, &b"kunit"[..])
        || vops::bytes_eq(k, &b"avos.kunit"[..])
        || vops::bytes_eq(k, &b"initrd"[..])
        || vops::bytes_eq(k, &b"ip"[..])
        || vops::bytes_eq(k, &b"nfsaddrs"[..])
        || vops::bytes_eq(k, &b"dhcpclass"[..])
        || vops::bytes_eq(k, &b"carrier_timeout"[..])
        || vops::bytes_eq(k, &b"tcpmhash_entries"[..])
}

fn split_bootargs_for_init(tokens: &[String]) -> (Vec<String>, Vec<String>) {
    let mut argv_rest: Vec<String> = Vec::new();
    let mut envp: Vec<String> = Vec::new();
    envp.push(str_to_string("HOME=/"));
    envp.push(str_to_string("TERM=linux"));
    let mut after_dashes = false;
    let n = tokens.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == tokens@.len(),
        decreases n - i,
    {
        let w = tokens[i].as_str();
        if vops::str_eq(w, "--") {
            after_dashes = true;
            i += 1;
            continue;
        }
        if after_dashes {
            argv_rest.push(str_to_string(w));
            i += 1;
            continue;
        }
        let wb = w.as_bytes();
        let wlen = wb.len();
        let mut eq_pos = wlen;
        let mut has_eq = false;
        let mut has_dot_before_eq = false;
        let mut j: usize = 0;
        while j < wlen
            invariant
                0 <= j <= wlen,
                wlen == wb@.len(),
                eq_pos <= wlen,
            decreases wlen - j,
        {
            if wb[j] == b'=' {
                eq_pos = j;
                has_eq = true;
                break;
            }
            if wb[j] == b'.' {
                has_dot_before_eq = true;
            }
            j += 1;
        }
        if !is_known_cmdline_key(&wb[..eq_pos]) && !has_dot_before_eq {
            if has_eq {
                envp.push(str_to_string(w));
            } else {
                argv_rest.push(str_to_string(w));
            }
        }
        i += 1;
    }
    (argv_rest, envp)
}

exec static SOCKMAP_INGRESS_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("sockmap_ingress");
exec static SOCKMAP_INGRESS: sync::spin::SpinLock<BTreeMap<u64, VecDeque<u8>>> =
    sync::spin::SpinLock::new(&SOCKMAP_INGRESS_CLASS, BTreeMap::new());

fn main_net_proc_fn(name: &str) -> String {
    match net::proc_net_extra(name) {
        Some(s) => s,
        None => net::proc_net(name),
    }
}

fn main_drm_uevent_hook(prop: &str) {
    let pb = prop.as_bytes();
    let n = pb.len();
    let mut eq_pos: Option<usize> = None;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == pb@.len(),
            eq_pos.is_some() ==> eq_pos.unwrap() < n,
        decreases n - i,
    {
        if pb[i] == b'=' {
            eq_pos = Some(i);
            break;
        }
        i += 1;
    }
    match eq_pos {
        Some(p) => {
            if let (Ok(k), Ok(v)) = (
                vops::bytes_slice_to_utf8_string(&pb[..p]),
                vops::bytes_slice_to_utf8_string(&pb[p + 1..n]),
            ) {
                let pairs: [(&str, &str); 1] = [(k.as_str(), v.as_str())];
                devmodel::emit_uevent_event(
                    "change", "devices/virtual/drm/card0", "drm",
                    Some("dri/card0"), Some((226, 0)), &pairs,
                );
                return;
            }
            let pairs: [(&str, &str); 1] = [("HOTPLUG", "1")];
            devmodel::emit_uevent_event(
                "change", "devices/virtual/drm/card0", "drm",
                Some("dri/card0"), Some((226, 0)), &pairs,
            );
        }
        None => {
            let pairs: [(&str, &str); 1] = [("HOTPLUG", "1")];
            devmodel::emit_uevent_event(
                "change", "devices/virtual/drm/card0", "drm",
                Some("dri/card0"), Some((226, 0)), &pairs,
            );
        }
    }
}

fn main_entropy_get_bits() -> i32 {
    random::entropy_bits() as i32
}

fn main_entropy_add_bits(delta: i32) -> i32 {
    if delta > 0 {
        random::add_entropy(&[], delta as u32);
    } else if delta < 0 {
        let sum = vfs::vops::i64_saturating_add(random::entropy_bits() as i64, delta as i64);
        let rem = if sum > 0 { sum as u32 } else { 0u32 };
        random::clear_entropy_pool();
        if rem > 0 {
            random::add_entropy(&[], rem);
        }
    }
    random::entropy_bits() as i32
}

fn main_kmsg_write(b: &[u8]) {
    let _ = procfs::kmsg_write(b);
}

fn main_netlink_crypto_hook(req: &[u8], seq: u32, pid: u32) -> Result<Vec<Vec<u8>>, i32> {
    if req.len() < 16 {
        return Err(vfs::errno::EINVAL);
    }
    let nl_type = vops::u16_from_le([req[4], req[5]]);
    let nl_flags = vops::u16_from_le([req[6], req[7]]);
    crypto::handle_netlink_crypto(nl_type, nl_flags, seq, pid, &req[16..])
}

struct MainCryptoAfAlgHook;
impl module::CryptoAfAlgHook for MainCryptoAfAlgHook {
    fn call(&self, _name: &str, _up: bool) {
        crypto::init();
    }
}
exec static MAIN_CRYPTO_AF_ALG_HOOK: MainCryptoAfAlgHook = MainCryptoAfAlgHook;

struct MainNetlinkCryptoHook;
impl module::NetlinkCryptoHook for MainNetlinkCryptoHook {
    fn call(&self, msg: &[u8]) -> Result<Vec<u8>, i32> {
        if msg.len() < 16 {
            return Err(vfs::errno::EINVAL);
        }
        let nl_type = vops::u16_from_le([msg[4], msg[5]]);
        let nl_flags = vops::u16_from_le([msg[6], msg[7]]);
        let seq = vops::u32_from_le([msg[8], msg[9], msg[10], msg[11]]);
        let pid = vops::u32_from_le([msg[12], msg[13], msg[14], msg[15]]);
        let replies = crypto::handle_netlink_crypto(nl_type, nl_flags, seq, pid, &msg[16..])?;
        let mut out: Vec<u8> = Vec::new();
        let n = replies.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == replies@.len(),
            decreases n - i,
        {
            vops::vec_extend_from_slice(&mut out, replies[i].as_slice());
            i += 1;
        }
        Ok(out)
    }
}
exec static MAIN_NETLINK_CRYPTO_HOOK: MainNetlinkCryptoHook = MainNetlinkCryptoHook;

struct MainCryptoProcHook;
impl storage::CryptoProcHook for MainCryptoProcHook {
    fn call(&self) -> String { crypto::proc_crypto() }
}
exec static MAIN_CRYPTO_PROC_HOOK: MainCryptoProcHook = MainCryptoProcHook;

struct MainNetProcHook;
impl storage::NetProcHook for MainNetProcHook {
    fn call(&self, name: &str) -> String { main_net_proc_fn(name) }
}
exec static MAIN_NET_PROC_HOOK: MainNetProcHook = MainNetProcHook;

struct MainDrmUeventHook;
impl drm::DrmUeventHook for MainDrmUeventHook {
    fn call(&self, prop: &str) { main_drm_uevent_hook(prop) }
}
exec static MAIN_DRM_UEVENT_HOOK: MainDrmUeventHook = MainDrmUeventHook;

struct MainEntropyHooks;
impl devices::EntropyHooks for MainEntropyHooks {
    fn mix(&self, b: &[u8]) { random::mix_entropy(b); }
    fn get_bits(&self) -> Option<i32> { Some(main_entropy_get_bits()) }
    fn add_bits(&self, delta: i32) -> Option<i32> { Some(main_entropy_add_bits(delta)) }
    fn clear(&self) -> bool { random::clear_entropy_pool(); true }
}
exec static MAIN_ENTROPY_HOOKS: MainEntropyHooks = MainEntropyHooks;

struct MainKmsgHooks;
impl devices::KmsgHooks for MainKmsgHooks {
    fn on_write(&self, b: &[u8]) { main_kmsg_write(b); }
    fn on_clear(&self) {}
}
exec static MAIN_KMSG_HOOKS: MainKmsgHooks = MainKmsgHooks;

struct MainNetNlCryptoHook;
impl net::netlink::NetlinkCryptoHook for MainNetNlCryptoHook {
    fn call(&self, req: &[u8], seq: u32, pid: u32) -> Result<Vec<Vec<u8>>, i32> {
        main_netlink_crypto_hook(req, seq, pid)
    }
}
exec static MAIN_NET_NL_CRYPTO_HOOK: MainNetNlCryptoHook = MainNetNlCryptoHook;

struct MainBpfSockmapHook;
impl net::BpfSockmapHook for MainBpfSockmapHook {
    fn on_tx(&self, cookie: u64, is_tcp: bool, data: &[u8]) -> Result<Option<usize>, i32> {
        main_sockmap_on_tx(cookie, is_tcp, data)
    }
    fn on_rx(&self, cookie: u64, is_tcp: bool, data: &[u8]) -> Option<bool> {
        main_sockmap_on_rx(cookie, is_tcp, data)
    }
    fn take_ingress(&self, cookie: u64, buf: &mut [u8], peek: bool) -> Option<usize> {
        main_sockmap_take_ingress(cookie, buf, peek)
    }
    fn ingress_avail(&self, cookie: u64) -> usize {
        main_sockmap_ingress_avail(cookie)
    }
    fn on_release(&self, cookie: u64) {
        main_sockmap_on_release(cookie)
    }
}
exec static MAIN_BPF_SOCKMAP_HOOK: MainBpfSockmapHook = MainBpfSockmapHook;

struct MainKexecTrampHook;

impl kexec_pm::KexecTrampHook for MainKexecTrampHook {
    fn copy_trampoline(&self, dst: &mut [u8]) -> usize {
        let (_len, copied) = module::arch_exec_op(
            module::ArchExecOp::KexecTrampolineCopy,
            0,
            0,
            0,
            dst,
            &[],
        );
        copied as usize
    }
}

exec static MAIN_KEXEC_TRAMP_HOOK: MainKexecTrampHook = MainKexecTrampHook;

struct MainTraceBpfHook;

impl trace::TraceBpfHook for MainTraceBpfHook {
    fn run(&self, attach_kind: u32, target_id: u64, ctx: &mut [u8]) {
        bpf::run_trace_bpf_hooks(attach_kind, target_id, ctx);
    }
}

exec static MAIN_TRACE_BPF_HOOK: MainTraceBpfHook = MainTraceBpfHook;

struct MainNetTunnelHook;

impl net::ip::NetTunnelHook for MainNetTunnelHook {
    fn xmit_nh(&self, i: &net::iface::Iface, et: u16, inner: &[u8], nh6: u128) -> bool {
        net::ip::tunnel_xmit_nh(i, et, inner, nh6)
    }
}

exec static MAIN_NET_TUNNEL_HOOK: MainNetTunnelHook = MainNetTunnelHook;

struct MainNdpSolicitHook;

impl net::ipv6::NdpSolicitHook for MainNdpSolicitHook {
    fn solicit(&self, i: &net::iface::Iface, target: net::inet::Addr) {
        net::ipv6::solicit(i, target);
    }
}

exec static MAIN_NDP_SOLICIT_HOOK: MainNdpSolicitHook = MainNdpSolicitHook;

struct MainEpollPollFileHook;

impl anon::EpollPollFileHook for MainEpollPollFileHook {
    fn poll_file_ex(&self, f: &process::File, want: u16, consume: bool) -> u16 {
        syscall::poll_file_ex(f, want, consume)
    }
}

exec static MAIN_EPOLL_POLL_FILE_HOOK: MainEpollPollFileHook = MainEpollPollFileHook;

struct MainChaCha4xHook;

impl random::ChaCha4xHook for MainChaCha4xHook {
    fn block4x(&self, state: &[u32; 16], out: &mut [u8; 256]) {
        let _ = sched::arch_sched_op(sched::ArchSchedOp::ChaCha20Neon4x { state, out: &mut out[..], off: 0 });
    }
}

exec static MAIN_CHACHA4X_HOOK: MainChaCha4xHook = MainChaCha4xHook;

fn main_sockmap_push_bytes(target_cookie: u64, data: &[u8]) {
    let mut g = SOCKMAP_INGRESS.lock_irqsave();
    match g.get_mut(&target_cookie) {
        Some(q) => {
            let n = data.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == data@.len(),
                decreases n - i,
            {
                q.push_back(data[i]);
                i += 1;
            }
        }
        None => {
            let mut q: VecDeque<u8> = VecDeque::new();
            let n = data.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == data@.len(),
                decreases n - i,
            {
                q.push_back(data[i]);
                i += 1;
            }
            g.insert(target_cookie, q);
        }
    }
}

fn main_sockmap_on_tx(cookie: u64, _is_tcp: bool, data: &[u8]) -> Result<Option<usize>, i32> {
    let d = bpf::bpf_sockmap_eval_msg(cookie, data);
    if d.verdict == 0 {
        return Err(vfs::errno::EACCES);
    }
    if d.target_cookie != 0 {
        main_sockmap_push_bytes(d.target_cookie, data);
        net::wake_cookie(d.target_cookie);
        return Ok(Some(data.len()));
    }
    Ok(None)
}

fn main_sockmap_on_rx(cookie: u64, _is_tcp: bool, data: &[u8]) -> Option<bool> {
    let d = bpf::bpf_sockmap_eval_skb(cookie, data);
    if d.verdict == 0 {
        return Some(false);
    }
    if d.target_cookie != 0 {
        main_sockmap_push_bytes(d.target_cookie, data);
        net::wake_cookie(d.target_cookie);
        return Some(false);
    }
    Some(true)
}

fn main_sockmap_take_ingress(cookie: u64, buf: &mut [u8], peek: bool) -> Option<usize> {
    let mut g = SOCKMAP_INGRESS.lock_irqsave();
    let q = match g.get_mut(&cookie) {
        Some(q) => q,
        None => return None,
    };
    if q.len() == 0 {
        return None;
    }
    let n = if buf.len() < q.len() { buf.len() } else { q.len() };
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n <= buf@.len(),
            n <= q@.len(),
        decreases n - i,
    {
        buf[i] = q[i];
        i += 1;
    }
    if !peek {
        let mut j: usize = 0;
        while j < n
            invariant
                0 <= j <= n,
            decreases n - j,
        {
            let _ = q.pop_front();
            j += 1;
        }
    }
    Some(n)
}

fn main_sockmap_ingress_avail(cookie: u64) -> usize {
    match SOCKMAP_INGRESS.lock_irqsave().get(&cookie) {
        Some(q) => q.len(),
        None => 0,
    }
}

fn main_sockmap_on_release(cookie: u64) {
    SOCKMAP_INGRESS.lock_irqsave().remove(&cookie);
    bpf::bpf_sockmap_on_close(cookie);
}

/// Entered from boot.rs with the MMU off, a stack, zeroed BSS, and the
/// device tree's physical address in `dtb`.
#[cfg_attr(not(verus_keep_ghost), no_mangle)]
pub extern "C" fn rust_start(dtb: *const u8) -> ! {
    // This CPU is logical CPU 0 before anything reads TPIDR_EL1.
    percpu::set_this_cpu(0);
    // The MMU is already on: boot.rs builds the tables and enables it before
    // the first Rust, which now runs in the high half (M6). It has to come
    // on first regardless: with it off every access is Device memory, where
    // core::fmt's first unaligned load faults with no vectors to take it.
    // Vectors next, before anything that could fault, so a fault is an oops
    // with a PC in it rather than a jump to address zero.
    exceptions::install();

    let arg_pa = dtb as u64;
    let dtb_va = memory::p2v(arg_pa);
    let efi_handoff = efi::parse_handoff(dtb_va);

    let mut m = default_machine();
    let mut model = "unknown";
    let mut bootargs: Option<&'static str> = None;
    let mut initrd: Option<(u64, u64)> = None;
    let mut total: usize = 0;
    let mut fdt: Option<dt::Fdt<'static>> = None;
    let mut acpi_early: Option<acpi::AcpiEarlyInfo> = None;

    if let Some((efi_info, efi_cmd)) = efi_handoff {
        total = efi_info.total_size as usize;
        m.ram_base = efi_info.ram_base;
        m.ram_size = efi_info.usable_ram_end.saturating_sub(efi_info.ram_base);
        bootargs = efi_cmd;
        if efi_info.initrd_pa != 0 && efi_info.initrd_size > 0 {
            if let Some(end) = efi_info.initrd_pa.checked_add(efi_info.initrd_size) {
                initrd = Some((efi_info.initrd_pa, end));
            }
        }
        let rsdp_pa = if efi_info.acpi20_pa != 0 { efi_info.acpi20_pa } else { efi_info.acpi10_pa };
        acpi_early = acpi::init_early(rsdp_pa);
        if let Some(ac) = acpi_early {
            model = "QEMU virt (UEFI/ACPI)";
            if let Some(u) = ac.uart_base { m.uart = u; }
            if let Some(ui) = ac.uart_irq { m.uart_irq = ui; }
            if let Some(ti) = ac.timer_irq { m.timer_irq = ti; }
            m.psci_hvc = ac.psci_hvc;
            if ac.gicd_base != 0 && (ac.gic_version >= 3 || ac.gicr_base != 0) {
                let redist = if ac.gicr_base != 0 { ac.gicr_base } else { 0x080a_0000 };
                m.gic = gic::Kind::V3 { dist: ac.gicd_base, redist };
            } else if ac.gicd_base != 0 && ac.gicc_base != 0 {
                m.gic = gic::Kind::V2 { dist: ac.gicd_base, cpu: ac.gicc_base };
            }
        }
    } else {
        let mut blob_opt: Option<&'static [u8]> = None;
        let _ = sched::arch_sched_op(sched::ArchSchedOp::BootFdtBlob {
            dtb_va,
            out_blob: &mut blob_opt,
            out_total: &mut total,
        });
        fdt = match blob_opt {
            Some(blob) => match dt::Fdt::new(blob) {
                Ok(parsed) => Some(parsed),
                Err(_) => None,
            },
            None => None,
        };
    }

    if let Some(f) = fdt {
        if let Some(n) = f.find_compatible("arm,pl011") {
            if let Some((a, _)) = f.reg(n, 0) { m.uart = a; }
            if let Some(p) = f.prop(n, "interrupts") {
                if let Some(i) = p.nth_gic_interrupt(0) { m.uart_irq = i.intid(); }
            }
        }
        if let Some(n) = find_fdt_memory_node(&f) {
            if let Some((a, s)) = f.reg(n, 0) { m.ram_base = a; m.ram_size = s; }
        }
        if let Some(n) = f.find_compatible("arm,gic-v3") {
            let d = match f.reg(n, 0) { Some(r) => r.0, None => 0x0800_0000 };
            let r = match f.reg(n, 1) { Some(r) => r.0, None => 0x080a_0000 };
            m.gic = gic::Kind::V3 { dist: d, redist: r };
        } else {
            let gic2_node = match f.find_compatible("arm,cortex-a15-gic") {
                Some(n) => Some(n),
                None => f.find_compatible("arm,gic-400"),
            };
            if let Some(n) = gic2_node {
                let d = match f.reg(n, 0) { Some(r) => r.0, None => 0x0800_0000 };
                let c = match f.reg(n, 1) { Some(r) => r.0, None => 0x0801_0000 };
                m.gic = gic::Kind::V2 { dist: d, cpu: c };
            }
        }
        if let Some(n) = f.find_compatible("arm,armv8-timer") {
            // secure, physical, VIRTUAL, hypervisor: the third is ours at EL1
            if let Some(p) = f.prop(n, "interrupts") {
                if let Some(i) = p.nth_gic_interrupt(2) { m.timer_irq = i.intid(); }
            }
        }
        if let Some(n) = f.find("/psci") {
            let is_smc = match f.prop(n, "method") {
                Some(p) => match p.as_cstr_bytes() {
                    Some(b) => vops::bytes_eq(b, &b"smc"[..]),
                    None => false,
                },
                None => false,
            };
            m.psci_hvc = !is_smc;
        }
        if let Some(n) = f.find("/") {
            let model_prop = match f.prop(n, "model") {
                Some(p) => Some(p),
                None => f.prop(n, "compatible"),
            };
            if let Some(p) = model_prop {
                if let Some(b) = p.as_cstr_bytes() {
                    if let Some(s) = boot_bytes_to_str(b) {
                        model = s;
                    }
                }
            }
        }
        if let Some(n) = f.find("/chosen") {
            if let Some(p) = f.prop(n, "bootargs") {
                if let Some(b) = p.as_cstr_bytes() {
                    bootargs = boot_bytes_to_str(b);
                }
            }
            if let (Some(s), Some(e)) = (
                chosen_u64_prop(&f, n, "linux,initrd-start"),
                chosen_u64_prop(&f, n, "linux,initrd-end"),
            ) {
                initrd = Some((s, e));
            }
        }
    }

    // Ensure DT/EFI RAM > 4 GiB is mapped in boot_l1 before memory::init().
    highmap::map_early_ram_range(m.ram_base, m.ram_size);

    // Device addresses from firmware are physical; the kernel reaches them
    // through the linear map.
    m.uart = memory::p2v(m.uart);
    m.gic = match m.gic {
        gic::Kind::V3 { dist, redist } => gic::Kind::V3 { dist: memory::p2v(dist), redist: memory::p2v(redist) },
        gic::Kind::V2 { dist, cpu } => gic::Kind::V2 { dist: memory::p2v(dist), cpu: memory::p2v(cpu) },
        k => k,
    };
    console::init(m.uart);
    {
        let mut kl = KLine::new();
        kl.push_str("Linux version ");
        kl.push_str(UTS_RELEASE);
        kl.push_str(" (rust_kernel) (rustc 1.90.0, ld.lld) #1 SMP PREEMPT avos");
        kl.print_line();
    }
    if let Some(ac) = acpi_early {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: machine ");
        kl.push_str(model);
        kl.push_str(", ACPI RSDP at 0x");
        kl.push_hex_u64(ac.rsdp_pa);
        kl.push_str(", EFI boot info at 0x");
        kl.push_hex_u64(arg_pa);
        kl.push_str(" (");
        kl.push_dec_u64(total as u64);
        kl.push_str(" bytes)");
        kl.print_line();
    } else {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: machine ");
        kl.push_str(model);
        kl.push_str(", device tree at 0x");
        kl.push_hex_u64(arg_pa);
        kl.push_str(" (");
        kl.push_dec_u64(total as u64);
        kl.push_str(" bytes)");
        kl.print_line();
    }
    {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: RAM 0x");
        kl.push_hex_u64(m.ram_base);
        kl.push_str("..0x");
        kl.push_hex_u64(m.ram_base.wrapping_add(m.ram_size));
        kl.push_str(" (");
        kl.push_dec_u64(m.ram_size >> 20u64);
        kl.push_str(" MiB)");
        kl.print_line();
    }
    if let Some(args) = bootargs {
        let mut kl = KLine::new();
        kl.push_str("Kernel command line: ");
        kl.push_str(args);
        kl.print_line();
    }

    {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: running in the high half at 0x");
        kl.push_hex_u64(sched::arch_sched_op(sched::ArchSchedOp::BootRustStartAddr));
        kl.push_str(": linear map of RAM on TTBR1, TTBR0 free for user space");
        kl.print_line();
    }

    let mi = memory::init(&m, arg_pa, total as u64, initrd);
    {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: memory: ");
        kl.push_dec_u64(mi.total_kb as u64);
        kl.push_str(" kB total, ");
        kl.push_dec_u64(mi.free_kb as u64);
        kl.push_str(" kB free, ");
        kl.push_dec_u64(mi.reserved_kb as u64);
        kl.push_str(" kB reserved (boot stub, image, device tree");
        if initrd.is_some() {
            kl.push_str(", initrd");
        }
        kl.push_str("), ");
        kl.push_dec_u64(mi.metadata_kb as u64);
        kl.push_str(" kB page metadata");
        kl.print_line();
    }
    let quick_boot = match bootargs {
        Some(a) => {
            let toks = parse_ws_tokens(a);
            if let Some(pval) = find_arg_val(toks.as_slice(), "panic=") {
                if let Some(pv) = parse_cmdline_i32(pval.as_str().as_bytes()) {
                    memory::PANIC_TIMEOUT_SECS.store(pv);
                }
            }
            !has_kunit_arg(toks.as_slice())
                && (find_arg_val(toks.as_slice(), "root=").is_some()
                    || find_arg_val(toks.as_slice(), "rdinit=").is_some()
                    || find_arg_val(toks.as_slice(), "init=").is_some())
        }
        None => initrd.is_some(),
    };
    let stress_iters: u32 = if quick_boot { 64 } else { 20_000 };
    match memory::stress(stress_iters) {
        Ok((allocs, peak)) => {
            let mut kl = KLine::new();
            kl.push_str("avos-rust: kmalloc stress: ");
            kl.push_dec_u64(allocs as u64);
            kl.push_str(" allocations, peak ");
            kl.push_dec_u64((peak / 1024usize) as u64);
            kl.push_str(" kB live, all freed, accounting restored");
            kl.print_line();
        }
        Err(e) => {
            let mut kl = KLine::new();
            kl.push_str("avos-rust: kmalloc stress FAILED: ");
            kl.push_str(e);
            kl.print_line();
        }
    }
    match memory::with_zone!(|z| highmap::init(z, m.ram_base, m.ram_size)) {
        Ok(h) => {
            let mut kl = KLine::new();
            kl.push_str("avos-rust: high half: linear map of RAM at 0x");
            kl.push_hex_u64(mm::pgtable::LINEAR_BASE.wrapping_add(m.ram_base));
            kl.push_str(" on TTBR1, ");
            kl.push_dec_u64(h.tables as u64);
            kl.push_str(" table frames, aliases agree");
            kl.print_line();
        }
        Err(e) => {
            // Without the fine-grained high-half map the kernel would keep
            // running on the 1 GiB RWX boot block: fail closed (A2.1.1).
            let mut kl = KLine::new();
            kl.push_str("avos-rust: high half FAILED: ");
            kl.push_str(e);
            kl.print_line();
            memory::fatal_halt("kernel W^X: high-half map failed; refusing to run on the RWX boot map");
        }
    }
    let (free_kb, slab_kb) = memory::meminfo();
    {
        let mut l1 = KLine::new();
        l1.push_str("MemTotal: ");
        l1.push_dec_u64(mi.total_kb as u64);
        l1.push_str(" kB");
        l1.print_line();
        let mut l2 = KLine::new();
        l2.push_str("MemFree: ");
        l2.push_dec_u64(free_kb as u64);
        l2.push_str(" kB");
        l2.print_line();
        let mut l3 = KLine::new();
        l3.push_str("Slab: ");
        l3.push_dec_u64(slab_kb as u64);
        l3.push_str(" kB");
        l3.print_line();
    }
    if acpi_early.is_some() {
        acpi::collect_tables();
    }

    // ---- M4: the core runtime ------------------------------------------
    usermm::enable_fp(); // CPACR_EL1.FPEN: EL0 may use FP/SIMD; kernel uses NEON/CE only inside IRQ-masked stack-saved asm
    crypto::mark_fp_ready();
    random::set_chacha4x_hook(&MAIN_CHACHA4X_HOOK);
    uaccess::enable_pan(); // before the secondaries copy SCTLR_EL1
    if uaccess::is_pan_enabled() {
        klog("avos-rust: PAN on (ARMv8.4+ static PAN + LDTR/STTR)");
    }
    mmu::init_arm84_features(); // before secondaries copy TCR_EL1/TTBR1_EL1/SCTLR_EL1 (ASID16, HAFDBS, IPS, CnP, BT1)
    usermm::configure_asid_width();
    {
        let wx = highmap::audit_kernel_wx(0);
        let wx_ok = wx.rwx_leaves == 0
            && wx.text_rx
            && wx.sysroot_rx
            && wx.head_ro_pxn
            && wx.rodata_ro_pxn
            && wx.data_rw_pxn
            && wx.ram_rw_pxn;
        let mut kl = KLine::new();
        kl.push_str(if wx_ok { "avos-rust: kernel W^X+PXN verified: rwx=" } else { "avos-rust: kernel W^X+PXN audit FAILED: rwx=" });
        kl.push_dec_u64(wx.rwx_leaves as u64);
        kl.push_str(" text_rx=");
        kl.push_dec_u64(if wx.text_rx && wx.sysroot_rx { 1 } else { 0 });
        kl.push_str(" ro_pxn=");
        kl.push_dec_u64(if wx.head_ro_pxn && wx.rodata_ro_pxn { 1 } else { 0 });
        kl.push_str(" data_pxn=");
        kl.push_dec_u64(if wx.data_rw_pxn && wx.ram_rw_pxn { 1 } else { 0 });
        kl.print_line();
        if !wx_ok {
            memory::fatal_halt("kernel W^X audit failed: writable+executable or mis-permissioned kernel mapping");
        }
    }
    {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: ARMv8.4+ ISA: lse rcpc2 crc32 ttl pa=");
        kl.push_dec_u64(mmu::hw_pa_bits() as u64);
        kl.push_str("b");
        if uaccess::is_pan_enabled() { kl.push_str(" pan2"); }
        if mmu::has_asid16() { kl.push_str(" asid16"); }
        if mmu::has_tlbirange() { kl.push_str(" tlbirange"); }
        if mmu::has_cnp() { kl.push_str(" cnp"); }
        if mmu::hafdbs_level() >= 2 { kl.push_str(" hafdbs"); } else if mmu::hafdbs_level() == 1 { kl.push_str(" hwaf"); }
        if sched::arch_sched_op(sched::ArchSchedOp::KernelPacStatus) != 0 {
            kl.push_str(" pauth=on");
        } else if mmu::has_pauth() {
            kl.push_str(" pauth");
        }
        if mmu::has_bti() { kl.push_str(" bti"); }
        if mmu::has_dit() { kl.push_str(" dit"); }
        if mmu::has_sb() { kl.push_str(" sb"); }
        if mmu::has_ecv() { kl.push_str(" ecv"); }
        if mmu::has_wfxt() { kl.push_str(" wfxt"); }
        if mmu::has_aes_ce() { kl.push_str(" aes"); }
        if mmu::has_sha256_ce() { kl.push_str(" sha256"); }
        if mmu::has_tgran16() { kl.push_str(" tgran16"); }
        if uaccess::is_dc_zva_64_enabled() { kl.push_str(" dczva64"); }
        kl.print_line();
    }
    sync::hooks::set(&sched::HOOKS);
    time::init();
    vdso::init(); // after time (the clock's mult) and memory (its frames)
    psci::set_conduit(m.psci_hvc);
    let psci_standby = psci::probe_suspend_support();
    let (psci_maj, psci_min) = psci::version();
    let boot_load_pa = sched::arch_sched_op(sched::ArchSchedOp::BootLoadPa);
    let ncpus = if let Some(f) = fdt {
        smp::enumerate(&f)
    } else if let Some(ac) = acpi_early {
        let nr = if ac.nr_cpus <= ac.mpidrs.len() { ac.nr_cpus } else { ac.mpidrs.len() };
        smp::enumerate_acpi(&ac.mpidrs[..nr])
    } else {
        1
    };
    smp::apply_cmdline_topology(bootargs, ncpus);
    {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: PSCI v");
        kl.push_dec_u64(psci_maj as u64);
        kl.push_byte(b'.');
        kl.push_dec_u64(psci_min as u64);
        kl.push_str(if m.psci_hvc { " (hvc)" } else { " (smc)" });
        if psci::has_dt_standby_idle() {
            kl.push_str(", idle=psci-dt(0x");
            kl.push_hex_u64(psci::dt_idle_standby_param() as u64);
            kl.push_byte(b')');
        } else if psci_standby {
            kl.push_str(", idle=wfi (psci suspend ready)");
        } else {
            kl.push_str(", idle=wfi");
        }
        if boot_load_pa != 0 && boot_load_pa != 0x4020_0000 {
            kl.push_str(", relocated load_pa=0x");
            kl.push_hex_u64(boot_load_pa);
        }
        kl.print_line();
    }
    if percpu::is_asymmetric_cpu() {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: asymmetric SMP capacities:");
        let mut ci: usize = 0;
        let lim = if ncpus < percpu::MAX_CPUS { ncpus } else { percpu::MAX_CPUS };
        while ci < lim
            invariant
                0 <= ci <= lim <= percpu::MAX_CPUS,
                kl.spec_wf(),
            decreases lim - ci,
        {
            kl.push_str(" cpu");
            kl.push_dec_u64(ci as u64);
            kl.push_byte(b'=');
            kl.push_dec_u64(percpu::cpu_capacity(ci) as u64);
            ci += 1;
        }
        kl.print_line();
    }
    let gic_name = gic::init(&m);
    trace::register_irq_hook();
    {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: interrupt controller ");
        kl.push_str(gic_name);
        kl.push_str(", timer PPI ");
        kl.push_dec_u64(m.timer_irq as u64);
        kl.push_str(", uart SPI ");
        kl.push_dec_u64(m.uart_irq as u64);
        kl.print_line();
    }
    // CPU 0 becomes its own idle task; the code below keeps running in it.
    sched::init_idle(0);
    rcu::cpu_online(0);
    time::cpu_start();
    pmu::init_cpu();
    uart::enable_rx_irq(m.uart);
    sched::start();
    sysreg::enable_irqs();
    {
        let mut kl = KLine::new();
        kl.push_str("clocksource: ");
        kl.push_str(time::CLOCKSOURCE);
        kl.push_str(": ");
        kl.push_dec_u64(timer::frequency());
        kl.push_str(" Hz, HZ=");
        kl.push_dec_u64(time::HZ);
        kl.push_str(", sched: preemptive round-robin, per-CPU run queues");
        kl.print_line();
    }
    let mut cpu: usize = 0;
    while cpu < ncpus
        invariant
            0 <= cpu <= ncpus,
        decreases ncpus - cpu,
    {
        softirq::start(cpu);
        workqueue::start(cpu);
        cpu += 1;
    }
    rcu::init();
    pstore_quota::register_panic_sink();
    let boot_dtb_va: usize = if fdt.is_some() { dtb_va as usize } else { 0 };
    storage::set_boot_info(boot_dtb_va, initrd, bootargs);

    let tokens: Vec<String> = match bootargs {
        Some(a) => parse_ws_tokens(a),
        None => Vec::new(),
    };
    let mut lli: usize = 0;
    while lli < tokens.len()
        invariant 0 <= lli <= tokens@.len(),
        decreases tokens@.len() - lli,
    {
        let s = tokens[lli].as_str();
        let b = s.as_bytes();
        if vops::str_eq(s, "quiet") {
            procfs::CONSOLE_LOGLEVEL.store(4);
        } else if vops::str_eq(s, "debug") {
            procfs::CONSOLE_LOGLEVEL.store(8);
        } else if b.len() == 10 && vops::str_starts_with(s, "loglevel=") && b[9] >= b'0' && b[9] <= b'8' {
            procfs::CONSOLE_LOGLEVEL.store((b[9] - b'0') as u32);
        }
        lli += 1;
    }
    let rdinit = find_arg_val(tokens.as_slice(), "rdinit=");
    let root_dev = if rdinit.is_some() {
        None
    } else {
        find_arg_val(tokens.as_slice(), "root=")
    };
    let run_kunit = has_kunit_arg(tokens.as_slice());
    let init_opt = find_arg_val(tokens.as_slice(), "init=");
    let root_ro = scan_ro_arg(tokens.as_slice());
    let (argv_rest, envp) = split_bootargs_for_init(tokens.as_slice());

    // rest_init(): the work happens in a thread; this context becomes idle.
    let _ = sched::spawn("init", 0, move || {
        init_thread_main(ncpus, rdinit, root_dev, root_ro, run_kunit, m, init_opt, bootargs, argv_rest, envp, boot_dtb_va)
    });
    sched::idle_loop()
}

fn init_thread_main(
    ncpus: usize,
    rdinit: Option<String>,
    root_dev: Option<String>,
    root_ro: bool,
    run_kunit: bool,
    m: Machine,
    init_opt: Option<String>,
    bootargs: Option<&'static str>,
    argv_rest: Vec<String>,
    envp: Vec<String>,
    boot_dtb_va: usize,
) -> ! {
    smp::prepare_boot_params();
    let mut cpu: usize = 1;
    while cpu < ncpus
        invariant
            (1 <= cpu && cpu <= ncpus) || ncpus == 0,
        decreases (if cpu < ncpus { ncpus - cpu } else { 0 }),
    {
        let _ = hotplug::cpu_up(cpu);
        cpu += 1;
    }
    let () = {
        let mut kl = KLine::new();
        kl.push_str("smp: Brought up 1 node, ");
        kl.push_dec_u64(smp::num_online() as u64);
        kl.push_str(" CPUs");
        kl.print_line();
    };
    usermm::detach_boot_ttbr0();

    // Wire cross-subsystem Track 8 hooks before storage::init() / devices::register_hw().
    crypto::init();
    storage::set_crypto_proc_fn(&MAIN_CRYPTO_PROC_HOOK);
    storage::set_net_proc_fn(&MAIN_NET_PROC_HOOK);
    drm::set_drm_uevent_hook(&MAIN_DRM_UEVENT_HOOK);
    devices::set_entropy_hooks(&MAIN_ENTROPY_HOOKS);
    devices::set_kmsg_hooks(&MAIN_KMSG_HOOKS);
    net::netlink::set_netlink_crypto_hook(&MAIN_NET_NL_CRYPTO_HOOK);
    module::set_crypto_af_alg_hook(&MAIN_CRYPTO_AF_ALG_HOOK);
    module::set_netlink_crypto_hook(&MAIN_NETLINK_CRYPTO_HOOK);
    net::set_bpf_sockmap_hooks(&MAIN_BPF_SOCKMAP_HOOK);
    numa_mm::init();
    kexec_pm::set_boot_dtb_va(boot_dtb_va as u64);
    kexec_pm::set_kexec_tramp_hook(&MAIN_KEXEC_TRAMP_HOOK);
    trace::set_trace_bpf_hook(&MAIN_TRACE_BPF_HOOK);
    net::ip::set_net_tunnel_hook(&MAIN_NET_TUNNEL_HOOK);
    net::ipv6::set_ndp_solicit_hook(&MAIN_NDP_SOLICIT_HOOK);
    anon::set_epoll_poll_file_hook(&MAIN_EPOLL_POLL_FILE_HOOK);
    kexec_pm::init();
    virtio_fs::init();
    platform_devs::init(boot_dtb_va);

    let root_dev_ref: Option<&str> = match root_dev {
        Some(ref s) => Some(s.as_str()),
        None => None,
    };
    let storage = storage::init(rdinit.is_none() && root_dev.is_none(), root_dev_ref, root_ro);
    devices::register(&storage::ns());
    devices::register_hw(&storage::ns());
    let ba_str: &str = match bootargs {
        Some(s) => s,
        None => "",
    };
    net::boot_net_init(ba_str);
    perm::install(); // from here the VFS checks the caller's credentials
    // rdinit= / root=: run a user program as PID 1 (kernel_init()'s run_init_process).
    // Without either (and unless kunit=1 runs alone), run the M2-M5 self-tests and power off.
    if run_kunit {
        let _ = kunit::run_all();
        if rdinit.is_none() && root_dev.is_none() {
            let mut kl = KLine::new();
            kl.push_str("avos-rust: powering off via PSCI (");
            kl.push_str(if m.psci_hvc { "hvc" } else { "smc" });
            kl.push_byte(b')');
            kl.print_line();
            psci::system_off(m.psci_hvc)
        }
    }
    if rdinit.is_some() || root_dev.is_some() {
        procfs::start_kmsg_console_thread();
        let mut envp_refs: Vec<&str> = Vec::new();
        let mut ei: usize = 0;
        while ei < envp.len()
            invariant
                0 <= ei <= envp@.len(),
            decreases envp@.len() - ei,
        {
            envp_refs.push(envp[ei].as_str());
            ei += 1;
        }
        let custom_init: Option<&str> = match rdinit {
            Some(ref s) => Some(s.as_str()),
            None => match init_opt {
                Some(ref s) => Some(s.as_str()),
                None => None,
            },
        };
        let mut last_err: i32 = 0;
        if let Some(p) = custom_init {
            let mut argv: Vec<&str> = Vec::new();
            argv.push(p);
            let mut ai: usize = 0;
            while ai < argv_rest.len()
                invariant
                    0 <= ai <= argv_rest@.len(),
                decreases argv_rest@.len() - ai,
            {
                argv.push(argv_rest[ai].as_str());
                ai += 1;
            }
            last_err = process::exec_init(p, argv.as_slice(), envp_refs.as_slice());
        } else {
            let defaults: [&str; 4] = ["/sbin/init", "/etc/init", "/bin/init", "/bin/sh"];
            let mut ci: usize = 0;
            while ci < 4
                invariant
                    0 <= ci <= 4,
                decreases 4 - ci,
            {
                let init_path = defaults[ci];
                let mut argv: Vec<&str> = Vec::new();
                argv.push(init_path);
                let mut ai: usize = 0;
                while ai < argv_rest.len()
                    invariant
                        0 <= ai <= argv_rest@.len(),
                    decreases argv_rest@.len() - ai,
                {
                    argv.push(argv_rest[ai].as_str());
                    ai += 1;
                }
                last_err = process::exec_init(init_path, argv.as_slice(), envp_refs.as_slice());
                ci += 1;
            }
        }
        let mut kl = KLine::new();
        kl.push_str("Requested init failed (error ");
        if last_err < 0 {
            kl.push_byte(b'-');
            kl.push_dec_u64((-(last_err as i64)) as u64);
        } else {
            kl.push_dec_u64(last_err as u64);
        }
        kl.push_str(")");
        kl.print_line();
        memory::kernel_panic_halt("Requested init failed")
    }
    selftest::run(&storage);
    {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: powering off via PSCI (");
        kl.push_str(if m.psci_hvc { "hvc" } else { "smc" });
        kl.push_byte(b')');
        kl.print_line();
    }
    psci::system_off(m.psci_hvc)
}

#[cfg(not(verus_keep_ghost))]
struct StackPanicFmt {
    buf: [u8; 384],
    len: usize,
}

#[cfg(not(verus_keep_ghost))]
impl core::fmt::Write for StackPanicFmt {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let sb = s.as_bytes();
        let rem = 384usize.saturating_sub(self.len);
        let take = sb.len().min(rem);
        self.buf[self.len..self.len + take].copy_from_slice(&sb[..take]);
        self.len += take;
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    sysreg::disable_irqs();
    let mut w = StackPanicFmt { buf: [0u8; 384], len: 0 };
    if let Some(loc) = info.location() {
        let _ = core::fmt::write(&mut w, format_args!("{}:{}: {}", loc.file(), loc.line(), info.message()));
    } else {
        let _ = core::fmt::write(&mut w, format_args!("{}", info.message()));
    }
    let msg = core::str::from_utf8(&w.buf[..w.len]).unwrap_or("kernel panic");
    memory::kernel_panic_halt(msg)
}

} // verus!
