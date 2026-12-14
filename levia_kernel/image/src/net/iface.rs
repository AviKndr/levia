// SPDX-License-Identifier: Apache-2.0
//! Network namespaces and their interfaces: net/core/net_namespace.c's
//! struct net, dev.c's net_device list (lo in every namespace, eth0 in the
//! initial one), IPv4 addresses (devinet.c) and IPv6 ones (addrconf.c), and
//! the two routing tables -- lists searched for the longest prefix, as
//! fib_trie.c and ip6_fib.c answer.
//!
//! A new namespace has only lo, down and unaddressed; bringing it up gives
//! it 127.0.0.1/8 and ::1 (inetdev_event() and addrconf's init_loopback()).
//! An address is this host's only while its interface is up: the C removes
//! the local routes on NETDEV_DOWN.
extern crate alloc;
use super::{
    bytes_split_once_byte, max_u32, min_u32,
};
use crate::nsproxy::UserNs;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU32Cell, AtomicU64Cell, AtomicU8Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::iface::*;

verus! {

exec static NEXT_IFINDEX: AtomicU32Cell = AtomicU32Cell::new(2);

pub fn alloc_ifindex() -> u32 { NEXT_IFINDEX.fetch_add(1) }

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RouteMetrics {
    pub locks: u32,
    pub mtu: u32,
    pub window: u32,
    pub rtt: u32,
    pub rttvar: u32,
    pub ssthresh: u32,
    pub cwnd: u32,
    pub advmss: u32,
    pub reordering: u32,
    pub hoplimit: u32,
    pub initcwnd: u32,
    pub features: u32,
    pub rto_min: u32,
    pub initrwnd: u32,
    pub quickack: u32,
    pub cc_algo: Option<(bool, super::tcp::CongAlgo)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddrLabelEntry {
    pub prefix: u128,
    pub prefixlen: u8,
    pub ifindex: u32,
    pub label: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct FlowLabelEntry {
    pub label: u32, // 20-bit flow label
    pub dst: u128,
    pub share: u8,  // 1=excl, 2=shared, 3=user
    pub uid: u32,
    pub gid: u32,
    pub refcnt: u32,
    pub linger_until_ns: u64,
    pub expires_ns: u64,
}

#[derive(Clone, Debug, Default)]
pub struct IoamNsEntry {
    pub id: u16,
    pub data: u32,
    pub data64: u64,
    pub schema_id: u32,
}

#[derive(Clone, Debug)]
pub struct IoamScEntry {
    pub id: u32,
    pub data: Vec<u8>,
}

impl Default for IoamScEntry {
    fn default() -> Self {
        IoamScEntry { id: 0, data: Vec::new() }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct BrMcastStats {
    pub igmp_v1_rx: u64,
    pub igmp_v2_rx: u64,
    pub igmp_v3_rx: u64,
    pub igmp_v1_tx: u64,
    pub igmp_v2_tx: u64,
    pub igmp_v3_tx: u64,
    pub mld_v1_rx: u64,
    pub mld_v2_rx: u64,
    pub mld_v1_tx: u64,
    pub mld_v2_tx: u64,
    pub igmp_query_rx: u64,
    pub igmp_query_tx: u64,
    pub mld_query_rx: u64,
    pub mld_query_tx: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TunnelCfg {
    pub local: u32,
    pub remote: u32,
    pub ttl: u8,
    pub tos: u8,
    pub flags: u16,
    pub ikey: u32,
    pub okey: u32,
    pub link_idx: u32,
    pub pmtudisc: u8,
    pub proto: u8,
    pub fwmark: u32,
    pub underlay_net_id: u32,
    pub is_fallback: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Addr6Meta {
    pub addr: u128,
    pub prefix: u8,
    pub flags: u32,
    pub dad_tries: u8,
    pub dad_deadline: u64,
    pub valid_until: u64,
    pub pref_until: u64,
}

/// Shared TUN/TAP per-device packet queue for Stage 2 userspace `TunDev` wiring.
pub struct TunQueue {
    pub flags: AtomicU32Cell,
    pub(crate) tx: SpinLock<VecDeque<Vec<u8>>>,
    pub wq: crate::sched::WaitQueue,
}

exec static TUN_Q_CLASS: LockClass = LockClass::new("tun_q");
exec static TUN_WQ_CLASS: LockClass = LockClass::new("tun_wq");

impl TunQueue {
    pub fn new(flags: u16) -> Arc<Self> {
        Arc::new(Self {
            flags: AtomicU32Cell::new(flags as u32),
            tx: SpinLock::new(&TUN_Q_CLASS, VecDeque::new()),
            wq: crate::sched::WaitQueue::with_class(&TUN_WQ_CLASS),
        })
    }

    pub fn set_flags(&self, flags: u16) {
        self.flags.store(flags as u32);
    }

    pub fn has_rx(&self) -> bool { self.tx.lock_irqsave().len() != 0 }

    pub fn pop_to_user(&self) -> Option<Vec<u8>> { self.tx.lock_irqsave().pop_front() }

    pub fn push_from_kernel(&self, frame: &[u8], ethertype: u16) {
        let fl = self.flags.load() as u16;
        let Some(pkt) = tun_strip_for_user(fl & !0x4100u16, frame, ethertype) else { return };
        let out = if (fl & 0x4000) != 0 {
            if pkt.len() > usize::MAX - 10 { return; }
            let mut v = vfs::vops::vec_zeroed(10 + pkt.len());
            vfs::vops::slice_copy(&mut v.as_mut_slice()[10..], &pkt);
            v
        } else {
            pkt
        };
        let mut q = self.tx.lock_irqsave();
        if q.len() < 512 { q.push_back(out); }
        vfs::vops::drop_val(q);
        self.wq.wake_all();
        crate::anon::global_poll_hub().notify();
    }

    pub fn inject_from_user(&self, iface: &Shared<Iface>, data: &[u8]) -> Result<usize, i32> {
        let fl = self.flags.load() as u16;
        let after_vnet = if (fl & 0x4000) != 0 {
            if data.len() < 10 { return Err(vfs::errno::EINVAL); }
            &data[10..]
        } else {
            data
        };
        let no_pi = (fl & IFF_NO_PI) != 0;
        let payload = if no_pi { after_vnet } else {
            let Some((_, off)) = parse_tun_pi(after_vnet) else { return Err(vfs::errno::EINVAL) };
            if off > after_vnet.len() { return Err(vfs::errno::EINVAL); }
            &after_vnet[off..]
        };
        if payload.is_empty() { return Err(vfs::errno::EINVAL); }
        if (fl & IFF_TAP) != 0 {
            if payload.len() < 14 { return Err(vfs::errno::EINVAL); }
            super::ip::rx_enqueue(iface.clone(), vfs::vops::vec_from_slice(payload));
        } else {
            let ver = payload[0] >> 4;
            let et = match ver { 4 => 0x0800u16, 6 => 0x86ddu16, _ => return Err(vfs::errno::EINVAL) };
            let mut f = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut f, &iface.mac());
            vfs::vops::vec_extend_from_slice(&mut f, &[0; 6]);
            vfs::vops::vec_extend_from_slice(&mut f, &vfs::vops::u16_to_be(et));
            vfs::vops::vec_extend_from_slice(&mut f, payload);
            super::ip::rx_enqueue(iface.clone(), f);
        }
        Ok(data.len())
    }
}

/// Kernel runtime qdisc state attached per interface (`pfifo_fast` / `fq_codel` / `tbf` / `noqueue`).
pub struct NetQdisc {
    pub kind: QdiscKind,
    pub handle: u32,
    pub parent: u32,
    pub limit: u32,
    pub target_us: u32,
    pub interval_us: u32,
    pub quantum: u32,
    pub rate_bps: u64,
    pub bands: [VecDeque<(Vec<u8>, u64)>; 3],
    pub fq_bins: Vec<VecDeque<(Vec<u8>, u64)>>,
    pub codel: Vec<CodelState>,
    pub rr_idx: usize,
    pub drops: u32,
    pub overlimits: u32,
    pub requeues: u32,
    pub sent_packets: u64,
    pub sent_bytes: u64,
}

fn fq_bins_push(bins: &mut Vec<VecDeque<(Vec<u8>, u64)>>, target_bin: usize, item: (Vec<u8>, u64))
    ensures
        (*final(bins))@.len() == (*old(bins))@.len(),
{
    let _nbins = bins.len();
    let mut old = vfs::vops::mem_replace(bins, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        invariant
            rev@.len() + old@.len() == _nbins,
        decreases old@.len(),
    {
        if let Some(q) = old.pop() { rev.push(q); }
    }
    let mut idx: usize = 0;
    let mut item_opt = Some(item);
    while !rev.is_empty()
        invariant
            idx == bins@.len(),
            idx + rev@.len() == _nbins,
        decreases rev@.len(),
    {
        if let Some(mut q) = rev.pop() {
            if idx == target_bin {
                if let Some(it) = item_opt.take() { q.push_back(it); }
            }
            bins.push(q);
            idx += 1;
        }
    }
}

fn fq_bin_pop_front(bins: &mut Vec<VecDeque<(Vec<u8>, u64)>>, target_bin: usize) -> (Option<(Vec<u8>, u64)>, usize)
    ensures
        (*final(bins))@.len() == (*old(bins))@.len(),
{
    let _nbins = bins.len();
    let mut old = vfs::vops::mem_replace(bins, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        invariant
            rev@.len() + old@.len() == _nbins,
        decreases old@.len(),
    {
        if let Some(q) = old.pop() { rev.push(q); }
    }
    let mut idx: usize = 0;
    let mut popped: Option<(Vec<u8>, u64)> = None;
    let mut rem: usize = 0;
    while !rev.is_empty()
        invariant
            idx == bins@.len(),
            idx + rev@.len() == _nbins,
        decreases rev@.len(),
    {
        if let Some(mut q) = rev.pop() {
            if idx == target_bin {
                popped = q.pop_front();
                rem = q.len();
            }
            bins.push(q);
            idx += 1;
        }
    }
    (popped, rem)
}

impl NetQdisc {
    pub fn new(kind: QdiscKind) -> Self {
        let nbins: usize = if kind == QdiscKind::FqCodel { 64 } else { 0 };
        let mut fq_bins = Vec::new();
        let mut codel = Vec::new();
        let mut i: usize = 0;
        while i < nbins
            invariant
                0 <= i <= nbins,
            decreases nbins - i,
        {
            fq_bins.push(VecDeque::new());
            codel.push(CodelState::empty());
            i += 1;
        }
        Self {
            kind,
            handle: 0,
            parent: TC_H_ROOT,
            limit: if kind == QdiscKind::FqCodel { 1024 } else { 1000 },
            target_us: 5000,
            interval_us: 100_000,
            quantum: 1514,
            rate_bps: 0,
            bands: [VecDeque::new(), VecDeque::new(), VecDeque::new()],
            fq_bins,
            codel,
            rr_idx: 0,
            drops: 0,
            overlimits: 0,
            requeues: 0,
            sent_packets: 0,
            sent_bytes: 0,
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn enqueue_dequeue(&mut self, pkt: &[u8], tos: u8, now_ns: u64) -> Option<Vec<u8>> {
        match self.kind {
            QdiscKind::Noqueue | QdiscKind::Tbf => {
                self.sent_packets = self.sent_packets.wrapping_add(1);
                self.sent_bytes = self.sent_bytes.wrapping_add(pkt.len() as u64);
                Some(vfs::vops::vec_from_slice(pkt))
            }
            QdiscKind::PfifoFast => {
                let qlen = self.bands[0].len().saturating_add(self.bands[1].len()).saturating_add(self.bands[2].len());
                if qlen >= self.limit as usize {
                    self.drops = self.drops.saturating_add(1);
                    self.overlimits = self.overlimits.saturating_add(1);
                    return None;
                }
                let band = pfifo_fast_band(tos, 0);
                let [ref mut b0, ref mut b1, ref mut b2] = self.bands;
                let item = (vfs::vops::vec_from_slice(pkt), now_ns);
                if band == 0 { b0.push_back(item); }
                else if band == 1 { b1.push_back(item); }
                else { b2.push_back(item); }
                if let Some((out, _)) = b0.pop_front() {
                    self.sent_packets = self.sent_packets.wrapping_add(1);
                    self.sent_bytes = self.sent_bytes.wrapping_add(out.len() as u64);
                    return Some(out);
                }
                if let Some((out, _)) = b1.pop_front() {
                    self.sent_packets = self.sent_packets.wrapping_add(1);
                    self.sent_bytes = self.sent_bytes.wrapping_add(out.len() as u64);
                    return Some(out);
                }
                if let Some((out, _)) = b2.pop_front() {
                    self.sent_packets = self.sent_packets.wrapping_add(1);
                    self.sent_bytes = self.sent_bytes.wrapping_add(out.len() as u64);
                    return Some(out);
                }
                None
            }
            QdiscKind::FqCodel => {
                if self.fq_bins.is_empty() {
                    while self.fq_bins.len() < 64 { self.fq_bins.push(VecDeque::new()); }
                    while self.codel.len() < 64 { self.codel.push(CodelState::empty()); }
                }
                let nbins = self.fq_bins.len();
                if nbins == 0 {
                    return None;
                }
                while self.codel.len() < nbins
                    invariant
                        nbins == self.fq_bins@.len(),
                        nbins > 0,
                {
                    self.codel.push(CodelState::empty());
                }
                let mut qlen: usize = 0;
                let mut bi: usize = 0;
                while bi < nbins
                    invariant
                        0 <= bi <= nbins,
                        nbins == self.fq_bins@.len(),
                        nbins <= self.codel@.len(),
                        nbins > 0,
                {
                    qlen = qlen.saturating_add(self.fq_bins[bi].len());
                    bi += 1;
                }
                if qlen >= self.limit as usize {
                    self.drops = self.drops.saturating_add(1);
                    self.overlimits = self.overlimits.saturating_add(1);
                    return None;
                }
                let bin = fq_codel_flow_hash(pkt, nbins);
                fq_bins_push(&mut self.fq_bins, bin, (vfs::vops::vec_from_slice(pkt), now_ns));
                let target_ns = (self.target_us as u64) * 1000;
                let interval_ns = (self.interval_us as u64) * 1000;
                let mut step: usize = 0;
                while step < nbins
                    invariant
                        0 <= step <= nbins,
                        nbins == self.fq_bins@.len(),
                        nbins <= self.codel@.len(),
                        nbins > 0,
                {
                    let b = self.rr_idx % nbins;
                    self.rr_idx = (b + 1) % nbins;
                    loop
                        invariant
                            b < nbins,
                            nbins == self.fq_bins@.len(),
                            nbins <= self.codel@.len(),
                            nbins > 0,
                    {
                        let (popped, rem) = fq_bin_pop_front(&mut self.fq_bins, b);
                        let Some((out, t0)) = popped else { break };
                        let sojourn = now_ns.saturating_sub(t0);
                        let mut cs = self.codel[b];
                        let drop_it = codel_step(&mut cs, now_ns, sojourn, target_ns, interval_ns, rem.saturating_add(1));
                        vfs::vops::vec_set(&mut self.codel, b, cs);
                        if drop_it {
                            self.drops = self.drops.saturating_add(1);
                            continue;
                        }
                        self.sent_packets = self.sent_packets.wrapping_add(1);
                        self.sent_bytes = self.sent_bytes.wrapping_add(out.len() as u64);
                        return Some(out);
                    }
                    step += 1;
                }
                None
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IfAddr4 {
    pub addr: u32,
    pub prefix: u8,
    pub label: String,
    pub scope: u8,
}

#[derive(Clone)]
pub struct Neigh4 {
    pub mac: Option<[u8; 6]>,
    pub ifindex: u32,
    pub next: u64,
    pub tries: u8,
    pub state: u16,
    pub pending: Vec<Vec<u8>>,
}

#[derive(Clone)]
pub struct Neigh6 {
    pub mac: Option<[u8; 6]>,
    pub ifindex: u32,
    pub next: u64,
    pub tries: u8,
    pub state: u16,
    pub pending: Vec<Vec<u8>>,
}

pub struct Stats {
    pub rx_packets: AtomicU64Cell,
    pub rx_bytes: AtomicU64Cell,
    pub tx_packets: AtomicU64Cell,
    pub tx_bytes: AtomicU64Cell,
    pub rx_dropped: AtomicU64Cell,
    pub tx_dropped: AtomicU64Cell,
    pub rx_errors: AtomicU64Cell,
    pub tx_errors: AtomicU64Cell,
}

impl Stats {
    pub const fn new() -> Self {
        Stats {
            rx_packets: AtomicU64Cell::new(0),
            rx_bytes: AtomicU64Cell::new(0),
            tx_packets: AtomicU64Cell::new(0),
            tx_bytes: AtomicU64Cell::new(0),
            rx_dropped: AtomicU64Cell::new(0),
            tx_dropped: AtomicU64Cell::new(0),
            rx_errors: AtomicU64Cell::new(0),
            tx_errors: AtomicU64Cell::new(0),
        }
    }
}

impl Default for Stats {
    fn default() -> Self {
        Self::new()
    }
}

pub struct Iface {
    pub index: u32,
    /// The namespace's id, and the namespace (weak: it holds us).
    pub ns_id: AtomicU32Cell,
    pub net: SpinLock<WeakShared<NetNs>>,
    pub name: SpinLock<String>,
    pub mac: SpinLock<[u8; 6]>,
    pub mtu: AtomicU32Cell,
    pub flags: AtomicU32Cell,
    pub link_kind: LinkKind,
    pub peer: SpinLock<Option<WeakShared<Iface>>>,
    pub parent: SpinLock<Option<WeakShared<Iface>>>,
    pub master: SpinLock<Option<WeakShared<Iface>>>,
    pub children: SpinLock<Vec<WeakShared<Iface>>>,
    pub fdb: SpinLock<Vec<FdbEntry>>,
    pub bridge_cfg: SpinLock<(u32, u32, u8)>,
    pub br_mcast_snoop: AtomicU8Cell,
    pub br_mcast_router: AtomicU8Cell,
    pub br_mcast_querier: AtomicU8Cell,
    pub br_mcast_mld_ver: AtomicU8Cell,
    pub br_mcast_q6: SpinLock<(u128, u32, u64)>,
    pub inet6_token: SpinLock<u128>,
    pub tun_cfg: SpinLock<TunnelCfg>,
    pub tun_q: SpinLock<Option<Arc<TunQueue>>>,
    pub qdisc_st: SpinLock<NetQdisc>,
    pub promisc: AtomicU32Cell,
    pub offload_flags: AtomicU32Cell,
    pub tx_queue_len: AtomicU32Cell,
    pub qdisc: &'static str,
    pub ifalias: SpinLock<String>,
    /// IPv4 addresses (host order), prefix lengths, and optional alias label.
    pub addrs: SpinLock<Vec<IfAddr4>>,
    /// Lock-free hint: `true` iff `addrs` has an IPv4 address matching `127/8` (`prefix <= 8`).
    pub has_127_slash8: AtomicBoolCell,
    /// Lock-free hint: `true` iff `addrs6` has `::1`.
    pub has_lo6: AtomicBoolCell,
    /// IPv6 addresses and prefix lengths.
    pub addrs6: SpinLock<Vec<(u128, u8)>>,
    pub addrs6_meta: SpinLock<Vec<Addr6Meta>>,
    pub ra_routes: SpinLock<Vec<(u128, u64)>>,
    /// Joined IPv4 multicast groups: (addr, refcount).
    pub mc4: SpinLock<Vec<(u32, u32)>>,
    /// Joined IPv6 multicast groups: (addr, refcount).
    pub mc6: SpinLock<Vec<(u128, u32)>>,
    pub stats: Stats,
    pub dev: Option<Arc<crate::virtio_net::VirtioNet>>,
}

exec static ADDR_CLASS: LockClass = LockClass::new("net_ifaddrs");
exec static ADDR6_CLASS: LockClass = LockClass::new("net_ifaddrs6");
exec static ADDR6_META_CLASS: LockClass = LockClass::new("net_ifaddrs6_meta");
exec static RA_ROUTES_CLASS: LockClass = LockClass::new("net_ra_routes");
exec static MC4_CLASS: LockClass = LockClass::new("net_ifmc4");
exec static MC6_CLASS: LockClass = LockClass::new("net_ifmc6");
exec static IF_NET_CLASS: LockClass = LockClass::new("net_if_net");
exec static IF_NAME_CLASS: LockClass = LockClass::new("net_if_name");
exec static IF_MAC_CLASS: LockClass = LockClass::new("net_if_mac");
exec static IF_PEER_CLASS: LockClass = LockClass::new("net_if_peer");
exec static IF_PARENT_CLASS: LockClass = LockClass::new("net_if_parent");
exec static IF_MASTER_CLASS: LockClass = LockClass::new("net_if_master");
exec static IF_CHILD_CLASS: LockClass = LockClass::new("net_if_child");
exec static IF_FDB_CLASS: LockClass = LockClass::new("net_if_fdb");
exec static IF_TUN_CLASS: LockClass = LockClass::new("net_if_tun");
exec static IF_QDISC_CLASS: LockClass = LockClass::new("net_if_qdisc");
exec static IF_ALIAS_CLASS: LockClass = LockClass::new("net_if_alias");
exec static GLOBAL_IF_CLASS: LockClass = LockClass::new("net_global_ifaces");
exec static IF_TOPO_CLASS: LockClass = LockClass::new("net_if_topo");
exec static GLOBAL_IFACES: SpinLock<BTreeMap<u32, WeakShared<Iface>>> = SpinLock::new(&GLOBAL_IF_CLASS, BTreeMap::new());
exec static BRIDGE_TOPO_LOCK: SpinLock<()> = SpinLock::new(&IF_TOPO_CLASS, ());

pub fn iface_by_global_index(idx: u32) -> Option<Shared<Iface>> {
    if idx == 0 { return None; }
    let mut g = GLOBAL_IFACES.lock_irqsave();
    let res = match g.get(&idx) { Some(w) => w.upgrade(), None => None };
    if res.is_none() { g.remove(&idx); }
    res
}

fn weak_iface_upgrade(slot: &Option<WeakShared<Iface>>) -> Option<Shared<Iface>> {
    match slot { Some(w) => w.upgrade(), None => None }
}

fn vec_push_front_addr4(v: &mut Vec<IfAddr4>, item: IfAddr4) {
    let mut old = vfs::vops::mem_replace(v, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        decreases old@.len(),
    {
        if let Some(x) = old.pop() { rev.push(x); }
    }
    v.push(item);
    while !rev.is_empty()
        decreases rev@.len(),
    {
        if let Some(x) = rev.pop() { v.push(x); }
    }
}

fn vec_push_front_addr6(v: &mut Vec<(u128, u8)>, item: (u128, u8)) {
    let old = vfs::vops::mem_replace(v, Vec::new());
    v.push(item);
    let mut i: usize = 0;
    while i < old.len()
        invariant
            0 <= i <= old@.len(),
        decreases old@.len() - i,
    {
        v.push(old[i]);
        i += 1;
    }
}

fn mac_vec_contains(v: &[[u8; 6]], m: &[u8; 6]) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        decreases v@.len() - i,
    {
        if vfs::vops::bytes_eq(&v[i], m) { return true; }
        i += 1;
    }
    false
}

impl Iface {
    pub fn name(&self) -> String { self.name.lock_irqsave().clone() }
    pub fn mac(&self) -> [u8; 6] { *self.mac.lock_irqsave() }
    pub fn net(&self) -> Option<Shared<NetNs>> { self.net.lock_irqsave().upgrade() }
    pub fn master(&self) -> Option<Shared<Iface>> { weak_iface_upgrade(&*self.master.lock_irqsave()) }
    pub fn attach_tun(&self, q: Arc<TunQueue>) { *self.tun_q.lock_irqsave() = Some(q); }
    pub fn detach_tun(&self) { *self.tun_q.lock_irqsave() = None; }

    pub fn set_master(&self, bridge: Option<&Shared<Iface>>, self_shared: &Shared<Iface>) -> Result<(), i32> {
        let _topo = BRIDGE_TOPO_LOCK.lock_irqsave();
        if let Some(b) = bridge {
            if b.index == self.index {
                return Err(super::ELOOP);
            }
            if self.is_loopback() {
                return Err(super::EINVAL);
            }
            match self.link_kind {
                LinkKind::Bridge { .. } => return Err(super::ELOOP),
                _ => {}
            }
            // Verify neither `b`'s ancestor chain (master/parent) nor `self`'s parent chain forms a cycle.
            let mut cur_b: Option<Shared<Iface>> = Some(b.clone());
            let mut hops: usize = 0;
            while let Some(n) = cur_b
                decreases 64 - hops,
            {
                if hops >= 64 {
                    return Err(super::ELOOP);
                }
                let next_opt = {
                    let m = weak_iface_upgrade(&*n.master.lock_irqsave());
                    if m.is_some() { m } else { weak_iface_upgrade(&*n.parent.lock_irqsave()) }
                };
                if let Some(ref nx) = next_opt {
                    if nx.index == self.index {
                        return Err(super::ELOOP);
                    }
                }
                cur_b = next_opt;
                hops += 1;
            }
            let mut cur_p: Option<Shared<Iface>> = weak_iface_upgrade(&*self.parent.lock_irqsave());
            let mut phops: usize = 0;
            while let Some(p) = cur_p
                decreases 64 - phops,
            {
                if phops >= 64 || p.index == b.index {
                    return Err(super::ELOOP);
                }
                cur_p = weak_iface_upgrade(&*p.parent.lock_irqsave());
                phops += 1;
            }
        }
        let old = weak_iface_upgrade(&self.master.lock_irqsave().take());
        if let Some(o) = old {
            let mut ch = o.children.lock_irqsave();
            let mut old_ch = vfs::vops::mem_replace(&mut *ch, Vec::new());
            let mut rev = Vec::new();
            while !old_ch.is_empty()
                decreases old_ch@.len(),
            {
                if let Some(w) = old_ch.pop() { rev.push(w); }
            }
            while !rev.is_empty()
                decreases rev@.len(),
            {
                if let Some(w) = rev.pop() {
                    if let Some(c) = w.upgrade() {
                        if c.index != self.index { ch.push(w); }
                    }
                }
            }
        }
        if let Some(b) = bridge {
            *self.master.lock_irqsave() = Some(Shared::downgrade(b));
            {
                let mut ch = b.children.lock_irqsave();
                let mut found = false;
                {
                    let ch_ref = ch.borrow();
                    let mut ci: usize = 0;
                    while ci < ch_ref.len()
                        invariant
                            0 <= ci <= ch_ref@.len(),
                        decreases ch_ref@.len() - ci,
                    {
                        if let Some(c) = ch_ref[ci].upgrade() {
                            if c.index == self.index { found = true; break; }
                        }
                        ci += 1;
                    }
                }
                if !found {
                    ch.borrow_mut().push(Shared::downgrade(self_shared));
                }
            }
            fdb_learn(&mut b.fdb.lock_irqsave(), self.mac(), self.index, crate::time::now_ns(), true, true);
        }
        Ok(())
    }

    pub fn up(&self) -> bool { self.flags.load() & IFF_UP != 0 }
    pub fn is_loopback(&self) -> bool { self.flags.load() & IFF_LOOPBACK != 0 }

    pub fn has_carrier(&self) -> bool {
        self.has_carrier_depth(8)
    }

    fn has_carrier_depth(&self, depth: u8) -> bool
        decreases depth,
    {
        if !self.up() { return false; }
        match self.link_kind {
            LinkKind::Veth => {
                let peer = weak_iface_upgrade(&*self.peer.lock_irqsave());
                match peer { Some(p) => p.up(), None => false }
            }
            LinkKind::Vlan { .. } | LinkKind::Macvlan { .. } => {
                let mut cur = weak_iface_upgrade(&*self.parent.lock_irqsave());
                let mut hop: usize = 0;
                while hop < 8
                    invariant
                        0 <= hop <= 8,
                    decreases 8 - hop,
                {
                    let Some(p) = cur else { return false; };
                    if !p.up() { return false; }
                    match p.link_kind {
                        LinkKind::Veth => {
                            let peer = weak_iface_upgrade(&*p.peer.lock_irqsave());
                            return match peer { Some(q) => q.up(), None => false };
                        }
                        LinkKind::Vlan { .. } | LinkKind::Macvlan { .. } => {
                            cur = weak_iface_upgrade(&*p.parent.lock_irqsave());
                        }
                        _ => return true,
                    }
                    hop += 1;
                }
                false
            }
            LinkKind::Virtio => match self.dev {
                Some(ref d) => d.link_up(),
                None => true,
            },
            LinkKind::Bridge { .. } => {
                if depth == 0 {
                    return false;
                }
                let mut ch: Vec<Shared<Iface>> = Vec::new();
                {
                    let cg = self.children.lock_irqsave();
                    let cg_ref = cg.borrow();
                    let mut ci: usize = 0;
                    while ci < cg_ref.len()
                        invariant
                            0 <= ci <= cg_ref@.len(),
                        decreases cg_ref@.len() - ci,
                    {
                        if let Some(c) = cg_ref[ci].upgrade() { ch.push(c); }
                        ci += 1;
                    }
                }
                if ch.is_empty() { return true; }
                let mut ci: usize = 0;
                while ci < ch.len()
                    invariant
                        0 <= ci <= ch@.len(),
                        depth > 0,
                    decreases ch@.len() - ci,
                {
                    if ch[ci].has_carrier_depth(depth - 1) { return true; }
                    ci += 1;
                }
                false
            }
            _ => true,
        }
    }

    pub fn operstate(&self) -> &'static str {
        compute_operstate(self.up(), self.is_loopback(), self.has_carrier())
    }

    /// The flags as SIOCGIFFLAGS reports them: RUNNING and LOWER_UP follow carrier.
    pub fn flags(&self) -> u32 {
        compute_iface_flags(
            self.flags.load(),
            self.has_carrier(),
            self.promisc.load(),
        )
    }

    pub fn join_mc4(&self, g: u32) {
        let mut v = self.mc4.lock_irqsave();
        let old = vfs::vops::mem_replace(&mut *v, Vec::new());
        let mut found = false;
        let mut i: usize = 0;
        while i < old.len()
            invariant
                0 <= i <= old@.len(),
            decreases old@.len() - i,
        {
            let mut e = old[i];
            if !found && e.0 == g { e.1 = e.1.saturating_add(1); found = true; }
            v.push(e);
            i += 1;
        }
        if !found { v.push((g, 1)); }
    }

    pub fn leave_mc4(&self, g: u32) {
        let mut v = self.mc4.lock_irqsave();
        let old = vfs::vops::mem_replace(&mut *v, Vec::new());
        let mut handled = false;
        let mut i: usize = 0;
        while i < old.len()
            invariant
                0 <= i <= old@.len(),
            decreases old@.len() - i,
        {
            let mut e = old[i];
            let mut keep = true;
            if !handled && e.0 == g {
                handled = true;
                if e.1 > 1 { e.1 -= 1; } else { keep = false; }
            }
            if keep { v.push(e); }
            i += 1;
        }
    }

    pub fn join_mc6(&self, g: u128) {
        let mut v = self.mc6.lock_irqsave();
        let old = vfs::vops::mem_replace(&mut *v, Vec::new());
        let mut found = false;
        let mut i: usize = 0;
        while i < old.len()
            invariant
                0 <= i <= old@.len(),
            decreases old@.len() - i,
        {
            let mut e = old[i];
            if !found && e.0 == g { e.1 = e.1.saturating_add(1); found = true; }
            v.push(e);
            i += 1;
        }
        if !found { v.push((g, 1)); }
    }

    pub fn leave_mc6(&self, g: u128) {
        let mut v = self.mc6.lock_irqsave();
        let old = vfs::vops::mem_replace(&mut *v, Vec::new());
        let mut handled = false;
        let mut i: usize = 0;
        while i < old.len()
            invariant
                0 <= i <= old@.len(),
            decreases old@.len() - i,
        {
            let mut e = old[i];
            let mut keep = true;
            if !handled && e.0 == g {
                handled = true;
                if e.1 > 1 { e.1 -= 1; } else { keep = false; }
            }
            if keep { v.push(e); }
            i += 1;
        }
    }

    pub fn has_mc4(&self, g: u32) -> bool {
        let v = self.mc4.lock_irqsave();
        let vref = v.borrow();
        let mut i: usize = 0;
        while i < vref.len()
            invariant
                0 <= i <= vref@.len(),
            decreases vref@.len() - i,
        {
            if vref[i].0 == g { return true; }
            i += 1;
        }
        false
    }

    pub fn has_mc6(&self, g: u128) -> bool {
        let v = self.mc6.lock_irqsave();
        let vref = v.borrow();
        let mut i: usize = 0;
        while i < vref.len()
            invariant
                0 <= i <= vref@.len(),
            decreases vref@.len() - i,
        {
            if vref[i].0 == g { return true; }
            i += 1;
        }
        false
    }

    /// dev_change_flags(IFF_UP): up gives lo its loopback addresses and an
    /// ethernet device its link-local one; down takes the link-local away.
    pub fn set_up(&self, up: bool) {
        let was = self.up();
        if up { self.flags.fetch_or(IFF_UP); } else { self.flags.fetch_and(!IFF_UP); }
        if up && !was {
            if !self.has_mc4(0xe000_0001) { self.mc4.lock_irqsave().push((0xe000_0001, 1)); }
            if !self.has_mc6(0xff02_0000_0000_0000_0000_0000_0000_0001) {
                self.mc6.lock_irqsave().push((0xff02_0000_0000_0000_0000_0000_0000_0001, 1));
            }
            if self.is_loopback() {
                let mut a = self.addrs.lock_irqsave();
                let mut has_127 = false;
                {
                    let aref = a.borrow();
                    let mut ai: usize = 0;
                    while ai < aref.len()
                        invariant
                            0 <= ai <= aref@.len(),
                        decreases aref@.len() - ai,
                    {
                        if aref[ai].addr >> 24 == 127 { has_127 = true; break; }
                        ai += 1;
                    }
                }
                if !has_127 { vec_push_front_addr4(&mut *a.borrow_mut(), IfAddr4 { addr: LOOP4, prefix: 8, label: String::new(), scope: 254 }); }
                self.sync_addr4_hints(a.borrow().as_slice());
                vfs::vops::drop_val(a);
                let mut a6 = self.addrs6.lock_irqsave();
                let mut has_lo6 = false;
                {
                    let a6_ref = a6.borrow();
                    let mut i6: usize = 0;
                    while i6 < a6_ref.len()
                        invariant
                            0 <= i6 <= a6_ref@.len(),
                        decreases a6_ref@.len() - i6,
                    {
                        if a6_ref[i6].0 == LOOP6 { has_lo6 = true; break; }
                        i6 += 1;
                    }
                }
                if !has_lo6 { vec_push_front_addr6(&mut *a6.borrow_mut(), (LOOP6, 128)); }
                self.has_lo6.store(true);
            } else {
                let disable_v6 = match self.net() {
                    Some(n) => n.conf6(self.name().as_str(), "disable_ipv6") != 0,
                    None => false,
                };
                if !disable_v6 {
                    let (is_sit_isatap, isatap_local) = match self.link_kind {
                        LinkKind::Sit { .. } => {
                            let tc = *self.tun_cfg.lock_irqsave();
                            ((tc.flags & 0x0001) != 0, tc.local)
                        }
                        _ => (false, 0),
                    };
                    let ll_opt = if is_sit_isatap {
                        super::ipv6::isatap_ll_from_v4(isatap_local)
                    } else {
                        Some(link_local(self.mac()))
                    };
                    if let Some(ll) = ll_opt {
                        let mut a6 = self.addrs6.lock_irqsave();
                        let mut has_ll = false;
                        {
                            let a6_ref = a6.borrow();
                            let mut i6: usize = 0;
                            while i6 < a6_ref.len()
                                invariant
                                    0 <= i6 <= a6_ref@.len(),
                                decreases a6_ref@.len() - i6,
                            {
                                if a6_ref[i6].0 == ll { has_ll = true; break; }
                                i6 += 1;
                            }
                        }
                        if !has_ll { vec_push_front_addr6(&mut *a6.borrow_mut(), (ll, 64)); }
                        vfs::vops::drop_val(a6);
                    }
                    let do_rs = if is_sit_isatap {
                        false
                    } else {
                        match self.net() {
                            Some(n) => n.conf6(self.name().as_str(), "router_solicitations") > 0,
                            None => true,
                        }
                    };
                    if do_rs {
                        super::ipv6::router_solicit(self);
                    }
                }
            }
        } else if !up && was && !self.is_loopback() {
            // addrconf_ifdown(): the autoconfigured addresses go
            self.addrs6.lock_irqsave().clear();
            self.has_lo6.store(false);
        }
    }

    pub fn sync_addr4_hints(&self, addrs: &[IfAddr4]) {
        let mut has = false;
        let mut k: usize = 0;
        while k < addrs.len()
            invariant 0 <= k <= addrs@.len(),
            decreases addrs@.len() - k,
        {
            if (addrs[k].addr >> 24) == 127 && addrs[k].prefix <= 8 {
                has = true;
                break;
            }
            k += 1;
        }
        self.has_127_slash8.store(has);
    }

    pub fn first_addr(&self) -> Option<u32> {
        let a = self.addrs.lock_irqsave();
        let aref = a.borrow();
        if aref.is_empty() { None } else { Some(aref[0].addr) }
    }

    pub fn link_local6(&self) -> Option<u128> {
        let a6 = self.addrs6.lock_irqsave();
        let a6_ref = a6.borrow();
        let mut i: usize = 0;
        while i < a6_ref.len()
            invariant
                0 <= i <= a6_ref@.len(),
            decreases a6_ref@.len() - i,
        {
            if is_link_local6(a6_ref[i].0) { return Some(a6_ref[i].0); }
            i += 1;
        }
        None
    }

    pub fn dev_mcast_macs(&self) -> Vec<[u8; 6]> {
        let mut out: Vec<[u8; 6]> = Vec::new();
        {
            let mc4 = self.mc4.lock_irqsave();
            let m4ref = mc4.borrow();
            let mut i: usize = 0;
            while i < m4ref.len()
                invariant
                    0 <= i <= m4ref@.len(),
                decreases m4ref@.len() - i,
            {
                let m = mcast4_mac(m4ref[i].0);
                if !mac_vec_contains(&out, &m) { out.push(m); }
                i += 1;
            }
        }
        {
            let mc6 = self.mc6.lock_irqsave();
            let m6ref = mc6.borrow();
            let mut i: usize = 0;
            while i < m6ref.len()
                invariant
                    0 <= i <= m6ref@.len(),
                decreases m6ref@.len() - i,
            {
                let m = mcast6_mac(m6ref[i].0);
                if !mac_vec_contains(&out, &m) { out.push(m); }
                i += 1;
            }
        }
        {
            let a6 = self.addrs6.lock_irqsave();
            let a6_ref = a6.borrow();
            let mut i: usize = 0;
            while i < a6_ref.len()
                invariant
                    0 <= i <= a6_ref@.len(),
                decreases a6_ref@.len() - i,
            {
                let sn = super::ipv6::solicited_node(a6_ref[i].0);
                let m = mcast6_mac(sn);
                if !mac_vec_contains(&out, &m) { out.push(m); }
                i += 1;
            }
        }
        out
    }
}

pub exec static BUSY_READ: AtomicI32Cell = AtomicI32Cell::new(0);
pub exec static BUSY_POLL: AtomicI32Cell = AtomicI32Cell::new(0);

pub struct NetSysctl {
    pub igmp_max_memberships: AtomicI32Cell,
    pub igmp_max_msf: AtomicI32Cell,
    pub igmp_qrv: AtomicI32Cell,
    pub mld_max_msf: AtomicI32Cell,
    pub mld_qrv: AtomicI32Cell,
    pub icmp_echo_ignore_broadcasts: AtomicI32Cell,
    pub icmp_echo_ignore_all: AtomicI32Cell,
    pub icmp_msgs_per_sec: AtomicI32Cell,
    pub icmp_msgs_burst: AtomicI32Cell,
    pub icmp_ratelimit: AtomicI32Cell,
    pub icmp_ratemask: AtomicI32Cell,
    pub ip_forward: AtomicI32Cell,
    pub ip6_forwarding: AtomicI32Cell,
    pub ip_no_pmtu_disc: AtomicI32Cell,
    pub ipfrag_high_thresh: AtomicI32Cell,
    pub ipfrag_low_thresh: AtomicI32Cell,
    pub ip6frag_high_thresh: AtomicI32Cell,
    pub ip6frag_low_thresh: AtomicI32Cell,
    pub tcp_syn_retries: AtomicI32Cell,
    pub tcp_fastopen: AtomicI32Cell,
    pub tcp_fin_timeout: AtomicI32Cell,
    pub somaxconn: AtomicI32Cell,
    /// net.unix.max_dgram_qlen: what a new unix socket takes as its queue limit.
    pub max_dgram_qlen: AtomicI32Cell,
    pub rmem_max: AtomicI32Cell,
    pub wmem_max: AtomicI32Cell,
    pub rmem_default: AtomicI32Cell,
    pub wmem_default: AtomicI32Cell,
    pub optmem_max: AtomicI32Cell,
    pub netdev_max_backlog: AtomicI32Cell,
    pub dev_weight: AtomicI32Cell,
    pub tcp_cong_algo: AtomicU8Cell,
    pub tcp_sack: AtomicI32Cell,
    pub tcp_timestamps: AtomicI32Cell,
    pub tcp_window_scaling: AtomicI32Cell,
    pub tcp_no_metrics_save: AtomicU8Cell,
    pub tcp_no_ssthresh_metrics_save: AtomicU8Cell,
    pub tcp_plb_enabled: AtomicU8Cell,
    pub tcp_plb_rehash_rounds: AtomicU8Cell,
    pub tcp_plb_idle_rehash_rounds: AtomicU8Cell,
    pub tcp_plb_suspend_rto_sec: AtomicU8Cell,
    pub tcp_plb_cong_thresh: AtomicI32Cell,
    pub tcp_fastopen_blackhole_timeout_sec: AtomicI32Cell,
    pub tcp_fastopen_key: SpinLock<([u32; 4], Option<[u32; 4]>)>,
    pub tcp_reordering: AtomicI32Cell,
    pub tcp_max_reordering: AtomicI32Cell,
    pub tcp_retries1: AtomicI32Cell,
    pub tcp_retries2: AtomicI32Cell,
    pub tcp_mtu_probing: AtomicI32Cell,
    pub tcp_abort_on_overflow: AtomicI32Cell,
    pub tcp_rfc1337: AtomicI32Cell,
    pub tcp_ecn: AtomicI32Cell,
    pub ip_local_port_range: SpinLock<(u16, u16)>,
    pub ip_unprivileged_port_start: AtomicI32Cell,
    pub ip_local_reserved_ports: SpinLock<Vec<(u16, u16)>>,
    pub ip_local_reserved_ports_nonempty: AtomicBoolCell,
    pub ping_group_range: SpinLock<(u32, u32)>,
    pub ip_forward_use_pmtu: AtomicI32Cell,
    pub ip_forward_update_priority: AtomicI32Cell,
    pub ipfrag_time: AtomicI32Cell,
    pub ip6frag_time: AtomicI32Cell,
    pub ipfrag_max_dist: AtomicI32Cell,
    pub ip_default_ttl: AtomicI32Cell,
    pub bindv6only: AtomicI32Cell,
    pub flowlabel_state_ranges: AtomicI32Cell,
    pub flowlabel_consistency: AtomicI32Cell,
    pub auto_flowlabels: AtomicI32Cell,
    pub max_addresses: AtomicI32Cell,
    pub inet_peer_threshold: AtomicI32Cell,
    pub inet_peer_minttl: AtomicI32Cell,
    pub inet_peer_maxttl: AtomicI32Cell,
    pub tcp_ehash_entries: AtomicI32Cell,
    pub udp_hash_entries: AtomicI32Cell,
    pub tcp_tw_reuse: AtomicI32Cell,
    pub tcp_max_tw_buckets: AtomicUsizeCell,
    pub tcp_child_ehash_entries: AtomicI32Cell,
    pub fib_sync_mem: AtomicI32Cell,
    pub tcp_mem: SpinLock<[i32; 3]>,
    pub udp_mem: SpinLock<[i32; 3]>,
}

impl Default for NetSysctl {
    fn default() -> Self {
        Self {
            igmp_max_memberships: AtomicI32Cell::new(20),
            igmp_max_msf: AtomicI32Cell::new(10),
            igmp_qrv: AtomicI32Cell::new(2),
            mld_max_msf: AtomicI32Cell::new(64),
            mld_qrv: AtomicI32Cell::new(2),
            icmp_echo_ignore_broadcasts: AtomicI32Cell::new(1),
            icmp_echo_ignore_all: AtomicI32Cell::new(0),
            icmp_msgs_per_sec: AtomicI32Cell::new(1000),
            icmp_msgs_burst: AtomicI32Cell::new(50),
            icmp_ratelimit: AtomicI32Cell::new(1000),
            icmp_ratemask: AtomicI32Cell::new(6168),
            ip_forward: AtomicI32Cell::new(0),
            ip6_forwarding: AtomicI32Cell::new(0),
            ip_no_pmtu_disc: AtomicI32Cell::new(0),
            ipfrag_high_thresh: AtomicI32Cell::new(4194304),
            ipfrag_low_thresh: AtomicI32Cell::new(3145728),
            ip6frag_high_thresh: AtomicI32Cell::new(4194304),
            ip6frag_low_thresh: AtomicI32Cell::new(3145728),
            tcp_syn_retries: AtomicI32Cell::new(6),
            tcp_fastopen: AtomicI32Cell::new(1),
            tcp_fin_timeout: AtomicI32Cell::new(60),
            somaxconn: AtomicI32Cell::new(4096),
            max_dgram_qlen: AtomicI32Cell::new(image_net::unix::UNIX_DEFAULT_MAX_DGRAM_QLEN),
            rmem_max: AtomicI32Cell::new(212992),
            wmem_max: AtomicI32Cell::new(212992),
            rmem_default: AtomicI32Cell::new(212992),
            wmem_default: AtomicI32Cell::new(212992),
            optmem_max: AtomicI32Cell::new(20480),
            netdev_max_backlog: AtomicI32Cell::new(1000),
            dev_weight: AtomicI32Cell::new(64),
            tcp_cong_algo: AtomicU8Cell::new(0),
            tcp_sack: AtomicI32Cell::new(1),
            tcp_timestamps: AtomicI32Cell::new(1),
            tcp_window_scaling: AtomicI32Cell::new(1),
            tcp_no_metrics_save: AtomicU8Cell::new(0),
            tcp_no_ssthresh_metrics_save: AtomicU8Cell::new(1),
            tcp_plb_enabled: AtomicU8Cell::new(0),
            tcp_plb_rehash_rounds: AtomicU8Cell::new(12),
            tcp_plb_idle_rehash_rounds: AtomicU8Cell::new(0),
            tcp_plb_suspend_rto_sec: AtomicU8Cell::new(60),
            tcp_plb_cong_thresh: AtomicI32Cell::new(128),
            tcp_fastopen_blackhole_timeout_sec: AtomicI32Cell::new(3600),
            tcp_fastopen_key: SpinLock::new(&ND_CLASS, ([0u32; 4], None)),
            tcp_reordering: AtomicI32Cell::new(3),
            tcp_max_reordering: AtomicI32Cell::new(300),
            tcp_retries1: AtomicI32Cell::new(3),
            tcp_retries2: AtomicI32Cell::new(15),
            tcp_mtu_probing: AtomicI32Cell::new(0),
            tcp_abort_on_overflow: AtomicI32Cell::new(0),
            tcp_rfc1337: AtomicI32Cell::new(0),
            tcp_ecn: AtomicI32Cell::new(2),
            ip_local_port_range: SpinLock::new(&ND_CLASS, (32768, 60999)),
            ip_unprivileged_port_start: AtomicI32Cell::new(1024),
            ip_local_reserved_ports: SpinLock::new(&ND_CLASS, Vec::new()),
            ip_local_reserved_ports_nonempty: AtomicBoolCell::new(false),
            ping_group_range: SpinLock::new(&ND_CLASS, (1, 0)),
            ip_forward_use_pmtu: AtomicI32Cell::new(0),
            ip_forward_update_priority: AtomicI32Cell::new(1),
            ipfrag_time: AtomicI32Cell::new(30),
            ip6frag_time: AtomicI32Cell::new(60),
            ipfrag_max_dist: AtomicI32Cell::new(64),
            ip_default_ttl: AtomicI32Cell::new(64),
            bindv6only: AtomicI32Cell::new(0),
            flowlabel_state_ranges: AtomicI32Cell::new(0),
            flowlabel_consistency: AtomicI32Cell::new(1),
            auto_flowlabels: AtomicI32Cell::new(1),
            max_addresses: AtomicI32Cell::new(16),
            inet_peer_threshold: AtomicI32Cell::new(65664),
            inet_peer_minttl: AtomicI32Cell::new(120),
            inet_peer_maxttl: AtomicI32Cell::new(600),
            tcp_ehash_entries: AtomicI32Cell::new(4096),
            udp_hash_entries: AtomicI32Cell::new(1024),
            tcp_tw_reuse: AtomicI32Cell::new(2),
            tcp_max_tw_buckets: AtomicUsizeCell::new(16384),
            tcp_child_ehash_entries: AtomicI32Cell::new(0),
            fib_sync_mem: AtomicI32Cell::new(524288),
            tcp_mem: SpinLock::new(&ND_CLASS, [4096, 8192, 16384]),
            udp_mem: SpinLock::new(&ND_CLASS, [4096, 8192, 16384]),
        }
    }
}

pub struct SnmpCounters {
    pub ip_in_receives: AtomicU64Cell,
    pub ip_in_hdr_errors: AtomicU64Cell,
    pub ip_in_addr_errors: AtomicU64Cell,
    pub ip_forw_datagrams: AtomicU64Cell,
    pub ip_in_unknown_protos: AtomicU64Cell,
    pub ip_in_discards: AtomicU64Cell,
    pub ip_in_delivers: AtomicU64Cell,
    pub ip_out_requests: AtomicU64Cell,
    pub ip_out_discards: AtomicU64Cell,
    pub ip_out_no_routes: AtomicU64Cell,
    pub ip_reasm_reqds: AtomicU64Cell,
    pub ip_reasm_oks: AtomicU64Cell,
    pub ip_reasm_fails: AtomicU64Cell,
    pub ip_frag_oks: AtomicU64Cell,
    pub ip_frag_fails: AtomicU64Cell,
    pub ip_frag_creates: AtomicU64Cell,
    pub icmp_in_msgs: AtomicU64Cell,
    pub icmp_in_errors: AtomicU64Cell,
    pub icmp_in_dest_unreachs: AtomicU64Cell,
    pub icmp_in_time_excds: AtomicU64Cell,
    pub icmp_in_redirects: AtomicU64Cell,
    pub icmp_in_echos: AtomicU64Cell,
    pub icmp_in_echo_reps: AtomicU64Cell,
    pub icmp_out_msgs: AtomicU64Cell,
    pub icmp_out_dest_unreachs: AtomicU64Cell,
    pub icmp_out_time_excds: AtomicU64Cell,
    pub icmp_out_echos: AtomicU64Cell,
    pub icmp_out_echo_reps: AtomicU64Cell,
    pub tcp_active_opens: AtomicU64Cell,
    pub tcp_passive_opens: AtomicU64Cell,
    pub tcp_attempt_fails: AtomicU64Cell,
    pub tcp_estab_resets: AtomicU64Cell,
    pub tcp_in_segs: AtomicU64Cell,
    pub tcp_out_segs: AtomicU64Cell,
    pub tcp_retrans_segs: AtomicU64Cell,
    pub tcp_in_errs: AtomicU64Cell,
    pub tcp_out_rsts: AtomicU64Cell,
    pub tcp_in_csum_errors: AtomicU64Cell,
    pub tcp_delayed_acks: AtomicU64Cell,
    pub tcp_listen_overflows: AtomicU64Cell,
    pub tcp_listen_drops: AtomicU64Cell,
    pub tcp_fast_retrans: AtomicU64Cell,
    pub tcp_timeouts: AtomicU64Cell,
    pub tcp_paws_estab: AtomicU64Cell,
    pub udp_in_datagrams: AtomicU64Cell,
    pub udp_no_ports: AtomicU64Cell,
    pub udp_in_errors: AtomicU64Cell,
    pub udp_out_datagrams: AtomicU64Cell,
    pub udp_rcvbuf_errors: AtomicU64Cell,
    pub udp_csum_errors: AtomicU64Cell,
    pub ip6_in_receives: AtomicU64Cell,
    pub ip6_in_hdr_errors: AtomicU64Cell,
    pub ip6_in_too_big_errors: AtomicU64Cell,
    pub ip6_in_no_routes: AtomicU64Cell,
    pub ip6_in_addr_errors: AtomicU64Cell,
    pub ip6_in_unknown_protos: AtomicU64Cell,
    pub ip6_in_discards: AtomicU64Cell,
    pub ip6_in_delivers: AtomicU64Cell,
    pub ip6_out_forw_datagrams: AtomicU64Cell,
    pub ip6_out_requests: AtomicU64Cell,
    pub ip6_out_discards: AtomicU64Cell,
    pub ip6_out_no_routes: AtomicU64Cell,
    pub ip6_reasm_timeout: AtomicU64Cell,
    pub ip6_reasm_reqds: AtomicU64Cell,
    pub ip6_reasm_oks: AtomicU64Cell,
    pub ip6_reasm_fails: AtomicU64Cell,
    pub ip6_frag_oks: AtomicU64Cell,
    pub ip6_frag_fails: AtomicU64Cell,
    pub ip6_frag_creates: AtomicU64Cell,
    pub ip6_in_mcast_pkts: AtomicU64Cell,
    pub ip6_out_mcast_pkts: AtomicU64Cell,
    pub ip_reasm_timeout: AtomicU64Cell,
    pub icmp6_in_msgs: AtomicU64Cell,
    pub icmp6_in_errors: AtomicU64Cell,
    pub icmp6_out_msgs: AtomicU64Cell,
    pub icmp6_in_time_excds: AtomicU64Cell,
    pub icmp6_out_time_excds: AtomicU64Cell,
    pub icmp6_in_pkt_too_bigs: AtomicU64Cell,
    pub icmp6_out_pkt_too_bigs: AtomicU64Cell,
    pub icmp6_in_echos: AtomicU64Cell,
    pub icmp6_in_echo_reps: AtomicU64Cell,
    pub icmp6_out_echos: AtomicU64Cell,
    pub icmp6_out_echo_reps: AtomicU64Cell,
    pub udp6_in_datagrams: AtomicU64Cell,
    pub udp6_out_datagrams: AtomicU64Cell,
    pub udp6_no_ports: AtomicU64Cell,
    pub udp6_in_errors: AtomicU64Cell,
    pub tcp_retrans_fail: AtomicU64Cell,
}

impl SnmpCounters {
    pub const fn new() -> Self {
        Self {
            ip_in_receives: AtomicU64Cell::new(0),
            ip_in_hdr_errors: AtomicU64Cell::new(0),
            ip_in_addr_errors: AtomicU64Cell::new(0),
            ip_forw_datagrams: AtomicU64Cell::new(0),
            ip_in_unknown_protos: AtomicU64Cell::new(0),
            ip_in_discards: AtomicU64Cell::new(0),
            ip_in_delivers: AtomicU64Cell::new(0),
            ip_out_requests: AtomicU64Cell::new(0),
            ip_out_discards: AtomicU64Cell::new(0),
            ip_out_no_routes: AtomicU64Cell::new(0),
            ip_reasm_reqds: AtomicU64Cell::new(0),
            ip_reasm_oks: AtomicU64Cell::new(0),
            ip_reasm_fails: AtomicU64Cell::new(0),
            ip_frag_oks: AtomicU64Cell::new(0),
            ip_frag_fails: AtomicU64Cell::new(0),
            ip_frag_creates: AtomicU64Cell::new(0),
            icmp_in_msgs: AtomicU64Cell::new(0),
            icmp_in_errors: AtomicU64Cell::new(0),
            icmp_in_dest_unreachs: AtomicU64Cell::new(0),
            icmp_in_time_excds: AtomicU64Cell::new(0),
            icmp_in_redirects: AtomicU64Cell::new(0),
            icmp_in_echos: AtomicU64Cell::new(0),
            icmp_in_echo_reps: AtomicU64Cell::new(0),
            icmp_out_msgs: AtomicU64Cell::new(0),
            icmp_out_dest_unreachs: AtomicU64Cell::new(0),
            icmp_out_time_excds: AtomicU64Cell::new(0),
            icmp_out_echos: AtomicU64Cell::new(0),
            icmp_out_echo_reps: AtomicU64Cell::new(0),
            tcp_active_opens: AtomicU64Cell::new(0),
            tcp_passive_opens: AtomicU64Cell::new(0),
            tcp_attempt_fails: AtomicU64Cell::new(0),
            tcp_estab_resets: AtomicU64Cell::new(0),
            tcp_in_segs: AtomicU64Cell::new(0),
            tcp_out_segs: AtomicU64Cell::new(0),
            tcp_retrans_segs: AtomicU64Cell::new(0),
            tcp_in_errs: AtomicU64Cell::new(0),
            tcp_out_rsts: AtomicU64Cell::new(0),
            tcp_in_csum_errors: AtomicU64Cell::new(0),
            tcp_delayed_acks: AtomicU64Cell::new(0),
            tcp_listen_overflows: AtomicU64Cell::new(0),
            tcp_listen_drops: AtomicU64Cell::new(0),
            tcp_fast_retrans: AtomicU64Cell::new(0),
            tcp_timeouts: AtomicU64Cell::new(0),
            tcp_paws_estab: AtomicU64Cell::new(0),
            udp_in_datagrams: AtomicU64Cell::new(0),
            udp_no_ports: AtomicU64Cell::new(0),
            udp_in_errors: AtomicU64Cell::new(0),
            udp_out_datagrams: AtomicU64Cell::new(0),
            udp_rcvbuf_errors: AtomicU64Cell::new(0),
            udp_csum_errors: AtomicU64Cell::new(0),
            ip6_in_receives: AtomicU64Cell::new(0),
            ip6_in_hdr_errors: AtomicU64Cell::new(0),
            ip6_in_too_big_errors: AtomicU64Cell::new(0),
            ip6_in_no_routes: AtomicU64Cell::new(0),
            ip6_in_addr_errors: AtomicU64Cell::new(0),
            ip6_in_unknown_protos: AtomicU64Cell::new(0),
            ip6_in_discards: AtomicU64Cell::new(0),
            ip6_in_delivers: AtomicU64Cell::new(0),
            ip6_out_forw_datagrams: AtomicU64Cell::new(0),
            ip6_out_requests: AtomicU64Cell::new(0),
            ip6_out_discards: AtomicU64Cell::new(0),
            ip6_out_no_routes: AtomicU64Cell::new(0),
            ip6_reasm_timeout: AtomicU64Cell::new(0),
            ip6_reasm_reqds: AtomicU64Cell::new(0),
            ip6_reasm_oks: AtomicU64Cell::new(0),
            ip6_reasm_fails: AtomicU64Cell::new(0),
            ip6_frag_oks: AtomicU64Cell::new(0),
            ip6_frag_fails: AtomicU64Cell::new(0),
            ip6_frag_creates: AtomicU64Cell::new(0),
            ip6_in_mcast_pkts: AtomicU64Cell::new(0),
            ip6_out_mcast_pkts: AtomicU64Cell::new(0),
            ip_reasm_timeout: AtomicU64Cell::new(0),
            icmp6_in_msgs: AtomicU64Cell::new(0),
            icmp6_in_errors: AtomicU64Cell::new(0),
            icmp6_out_msgs: AtomicU64Cell::new(0),
            icmp6_in_time_excds: AtomicU64Cell::new(0),
            icmp6_out_time_excds: AtomicU64Cell::new(0),
            icmp6_in_pkt_too_bigs: AtomicU64Cell::new(0),
            icmp6_out_pkt_too_bigs: AtomicU64Cell::new(0),
            icmp6_in_echos: AtomicU64Cell::new(0),
            icmp6_in_echo_reps: AtomicU64Cell::new(0),
            icmp6_out_echos: AtomicU64Cell::new(0),
            icmp6_out_echo_reps: AtomicU64Cell::new(0),
            udp6_in_datagrams: AtomicU64Cell::new(0),
            udp6_out_datagrams: AtomicU64Cell::new(0),
            udp6_no_ports: AtomicU64Cell::new(0),
            udp6_in_errors: AtomicU64Cell::new(0),
            tcp_retrans_fail: AtomicU64Cell::new(0),
        }
    }
}

impl Default for SnmpCounters {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NexthopObj {
    pub id: u32,
    pub family: u8,
    pub oif: u32,
    pub gw4: u32,
    pub gw6: u128,
    pub group: Vec<(u32, u8)>,
}

/// struct net.
pub struct NetNs {
    pub id: u32,
    /// The user namespace that owns it: CAP_NET_ADMIN and CAP_NET_RAW are
    /// asked there (ns_capable(net->user_ns, ...)).
    pub owner: Arc<UserNs>,
    pub lo: Shared<Iface>,
    pub(crate) ifaces: SpinLock<Vec<Shared<Iface>>>,
    pub(crate) routes: SpinLock<Vec<Route>>,
    pub(crate) routes6: SpinLock<Vec<Route6>>,
    /// net.ipv4.conf.<all|default|dev>.<name> (struct ipv4_devconf), set ones only.
    pub devconf: SpinLock<BTreeMap<(String, &'static str), i32>>,
    /// net.ipv6.conf.<all|default|dev>.<name>.
    pub devconf6: SpinLock<BTreeMap<(String, &'static str), i32>>,
    /// net.ipv4.neigh.<all|default|dev>.<name>
    pub neigh4: SpinLock<BTreeMap<(String, &'static str), i32>>,
    /// net.ipv6.neigh.<all|default|dev>.<name>
    pub neigh6: SpinLock<BTreeMap<(String, &'static str), i32>>,
    pub arp: SpinLock<BTreeMap<u32, Neigh4>>,
    pub nd: SpinLock<BTreeMap<u128, Neigh6>>,
    pub pmtu4: SpinLock<BTreeMap<u32, (u32, u64)>>,
    pub pmtu6: SpinLock<BTreeMap<u128, (u32, u64)>>,
    pub pmtu4_nonempty: AtomicBoolCell,
    pub pmtu6_nonempty: AtomicBoolCell,
    pub nexthops: SpinLock<Vec<NexthopObj>>,
    pub tcp_metrics: SpinLock<BTreeMap<u128, (u32, u32, u32)>>,
    pub route_metrics: SpinLock<BTreeMap<(bool, u128, u8, u32), RouteMetrics>>,
    pub route_metrics_nonempty: AtomicBoolCell,
    pub route_mtu_nonempty: AtomicBoolCell,
    pub route6_mtu_nonempty: AtomicBoolCell,
    pub lo_route_custom: AtomicBoolCell,
    pub addr_labels: SpinLock<Vec<AddrLabelEntry>>,
    pub flowlabels: SpinLock<Vec<FlowLabelEntry>>,
    pub ioam_namespaces: SpinLock<Vec<IoamNsEntry>>,
    pub ioam_schemas: SpinLock<Vec<IoamScEntry>>,
    pub seg6_tunsrc4: AtomicU32Cell,
    pub seg6_tunsrc6: SpinLock<u128>,
    pub br_mcast_stats: SpinLock<BTreeMap<u32, BrMcastStats>>,
    pub stable_secret: SpinLock<BTreeMap<String, Option<u128>>>,
    pub tcp_allowed_cc: AtomicU8Cell,
    pub ioam6_id: AtomicU32Cell,
    pub ioam6_id_wide: AtomicU64Cell,
    pub peer_last_seen: SpinLock<BTreeMap<u128, u64>>,
    pub route_nhids: SpinLock<BTreeMap<(bool, u128, u8, u32), u32>>,
    pub extra_sysctls: SpinLock<BTreeMap<String, String>>,
    pub snmp: SnmpCounters,
    pub nsids: SpinLock<BTreeMap<u32, i32>>,
    pub next_nsid: AtomicU32Cell,
    pub sysctl: NetSysctl,
    pub(crate) fib_rules: SpinLock<Vec<FibRule>>,
    pub(crate) has_custom_rules: AtomicBoolCell,
    pub(crate) xtables: SpinLock<Option<super::xtables::XtNsTables>>,
    pub tw_count: AtomicUsizeCell,
}

impl NetNs {
    fn drop_inner(&mut self) {
        super::tcp::flush_metrics_ns(self.id);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for NetNs {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

exec static IF_CLASS: LockClass = LockClass::new("net_ifaces");
exec static RT_CLASS: LockClass = LockClass::new("net_routes");
exec static RT_METRICS_CLASS: LockClass = LockClass::new("net_route_metrics");
exec static NEXTHOPS_CLASS: LockClass = LockClass::new("net_nexthops");
exec static RT_NHIDS_CLASS: LockClass = LockClass::new("net_route_nhids");
exec static RT6_CLASS: LockClass = LockClass::new("net_routes6");
exec static DEVCONF_CLASS: LockClass = LockClass::new("net_devconf");
exec static DEVCONF6_CLASS: LockClass = LockClass::new("net_devconf6");
exec static NEIGH4_CLASS: LockClass = LockClass::new("net_neigh4");
exec static NEIGH6_CLASS: LockClass = LockClass::new("net_neigh6");
exec static ARP_CLASS: LockClass = LockClass::new("net_arp");
exec static ND_CLASS: LockClass = LockClass::new("net_nd");
exec static NSID_CLASS: LockClass = LockClass::new("net_nsid");
exec static FIB_RULES_CLASS: LockClass = LockClass::new("net_fib_rules");
exec static XTABLES_CLASS: LockClass = LockClass::new("net_xtables");
exec static ALL_NETNS_CLASS: LockClass = LockClass::new("net_all_ns");

pub fn make_iface(
    index: u32,
    ns_id: u32,
    net: WeakShared<NetNs>,
    name: String,
    mac: [u8; 6],
    mtu: u32,
    flags: u32,
    link_kind: LinkKind,
    qdisc: &'static str,
    dev: Option<Arc<crate::virtio_net::VirtioNet>>,
) -> Shared<Iface> {
    make_iface_ex(index, ns_id, net, name, mac, mtu, flags, link_kind, qdisc, dev, false)
}

fn make_iface_ex(
    index: u32,
    ns_id: u32,
    net: WeakShared<NetNs>,
    name: String,
    mac: [u8; 6],
    mtu: u32,
    flags: u32,
    link_kind: LinkKind,
    qdisc: &'static str,
    dev: Option<Arc<crate::virtio_net::VirtioNet>>,
    is_fallback: bool,
) -> Shared<Iface> {
    let bcfg = match link_kind {
        LinkKind::Bridge { stp, ageing_time, vlan_filtering } => (stp, ageing_time, vlan_filtering),
        _ => (0, 30000, 0),
    };
    let mut tcfg = match link_kind {
        LinkKind::Sit { local, remote, ttl, tos, flags, link_idx } => {
            TunnelCfg {
                local, remote, ttl, tos, flags, ikey: 0, okey: 0, link_idx,
                pmtudisc: if ttl != 0 { 1 } else { 0 }, proto: 0, fwmark: 0,
                underlay_net_id: ns_id, is_fallback: false,
            }
        }
        LinkKind::Ipip { local, remote, ttl, tos, flags, link_idx } => {
            TunnelCfg {
                local, remote, ttl, tos, flags, ikey: 0, okey: 0, link_idx,
                pmtudisc: if ttl != 0 { 1 } else { 0 }, proto: 4, fwmark: 0,
                underlay_net_id: ns_id, is_fallback: false,
            }
        }
        LinkKind::Gre { local, remote, ttl, tos, flags, ikey, okey, link_idx } => {
            TunnelCfg {
                local, remote, ttl, tos, flags, ikey, okey, link_idx,
                pmtudisc: if ttl != 0 { 1 } else { 0 }, proto: 47, fwmark: 0,
                underlay_net_id: ns_id, is_fallback: false,
            }
        }
        _ => TunnelCfg::default(),
    };
    if is_fallback {
        tcfg.is_fallback = true;
    }
    let qk = match QdiscKind::from_name_bytes(qdisc.as_bytes()) {
        Some(q) => q,
        None => QdiscKind::PfifoFast,
    };
    let iface = Shared::new(Iface {
        index,
        ns_id: AtomicU32Cell::new(ns_id),
        net: SpinLock::new(&IF_NET_CLASS, net),
        name: SpinLock::new(&IF_NAME_CLASS, name),
        mac: SpinLock::new(&IF_MAC_CLASS, mac),
        mtu: AtomicU32Cell::new(mtu),
        flags: AtomicU32Cell::new(flags),
        link_kind,
        peer: SpinLock::new(&IF_PEER_CLASS, None),
        parent: SpinLock::new(&IF_PARENT_CLASS, None),
        master: SpinLock::new(&IF_MASTER_CLASS, None),
        children: SpinLock::new(&IF_CHILD_CLASS, Vec::new()),
        fdb: SpinLock::new(&IF_FDB_CLASS, Vec::new()),
        bridge_cfg: SpinLock::new(&IF_FDB_CLASS, bcfg),
        br_mcast_snoop: AtomicU8Cell::new(1),
        br_mcast_router: AtomicU8Cell::new(1),
        br_mcast_querier: AtomicU8Cell::new(0),
        br_mcast_mld_ver: AtomicU8Cell::new(1),
        br_mcast_q6: SpinLock::new(&IF_FDB_CLASS, (0, 0, 0)),
        inet6_token: SpinLock::new(&IF_NAME_CLASS, 0),
        tun_cfg: SpinLock::new(&IF_TUN_CLASS, tcfg),
        tun_q: SpinLock::new(&IF_TUN_CLASS, None),
        qdisc_st: SpinLock::new(&IF_QDISC_CLASS, NetQdisc::new(qk)),
        promisc: AtomicU32Cell::new(0),
        offload_flags: AtomicU32Cell::new(DEFAULT_OFFLOAD_FLAGS | 2048),
        tx_queue_len: AtomicU32Cell::new(1000),
        qdisc,
        ifalias: SpinLock::new(&IF_ALIAS_CLASS, String::new()),
        addrs: SpinLock::new(&ADDR_CLASS, Vec::new()),
        has_127_slash8: AtomicBoolCell::new(false),
        has_lo6: AtomicBoolCell::new(false),
        addrs6: SpinLock::new(&ADDR6_CLASS, Vec::new()),
        addrs6_meta: SpinLock::new(&ADDR6_META_CLASS, Vec::new()),
        ra_routes: SpinLock::new(&RA_ROUTES_CLASS, Vec::new()),
        mc4: SpinLock::new(&MC4_CLASS, Vec::new()),
        mc6: SpinLock::new(&MC6_CLASS, Vec::new()),
        stats: Stats::new(),
        dev,
    });
    if index != 1 && !tcfg.is_fallback {
        GLOBAL_IFACES.lock_irqsave().borrow_mut().insert(index, Shared::downgrade(&iface));
    }
    iface
}

fn new_lo_down(ns: &WeakShared<NetNs>, id: u32) -> Shared<Iface> {
    make_iface(
        1,
        id,
        ns.clone(),
        String::from("lo"),
        [0; 6],
        65536,
        IFF_LOOPBACK | IFF_NOARP,
        LinkKind::Loopback,
        "noqueue",
        None,
    )
}

fn new_lo(ns: &WeakShared<NetNs>, id: u32, up: bool) -> Shared<Iface> {
    let lo = new_lo_down(ns, id);
    if up { lo.set_up(true); }
    lo
}

fn new_sit0(ns: &WeakShared<NetNs>, id: u32, index: u32) -> Shared<Iface> {
    let sit0 = make_iface_ex(
        index,
        id,
        ns.clone(),
        String::from("sit0"),
        [0; 6],
        1480,
        IFF_NOARP,
        LinkKind::Sit { local: 0, remote: 0, ttl: 64, tos: 0, flags: 0, link_idx: 0 },
        "noqueue",
        None,
        true,
    );
    *sit0.tun_cfg.lock_irqsave() = TunnelCfg {
        local: 0,
        remote: 0,
        ttl: 64,
        tos: 0,
        flags: 0,
        ikey: 0,
        okey: 0,
        link_idx: 0,
        pmtudisc: 0,
        proto: 41,
        fwmark: 0,
        underlay_net_id: id,
        is_fallback: true,
    };
    sit0
}

fn clone_init_conf_with_lo(src: &BTreeMap<(String, &'static str), i32>) -> BTreeMap<(String, &'static str), i32> {
    let mut out = BTreeMap::new();
    let mut lo_entries: Vec<(&'static str, i32)> = Vec::new();
    let ents = vfs::vops::btree_entries(src);
    let mut ei: usize = 0;
    while ei < ents.len()
        invariant ei <= ents@.len(),
        decreases ents@.len() - ei,
    {
        let (ref dk, v) = ents[ei];
        let d = &dk.0;
        let n = dk.1;
        let is_all = vfs::vops::str_eq(d.as_str(), "all");
        let is_def = vfs::vops::str_eq(d.as_str(), "default");
        if is_all || is_def {
            out.insert((d.clone(), n), v);
            if is_def {
                lo_entries.push((n, v));
            }
        }
        ei += 1;
    }
    let mut i: usize = 0;
    while i < lo_entries.len()
        invariant i <= lo_entries@.len(),
        decreases lo_entries@.len() - i,
    {
        out.insert((String::from("lo"), lo_entries[i].0), lo_entries[i].1);
        i += 1;
    }
    out
}

fn map_rename_iface(m: &mut BTreeMap<(String, &'static str), i32>, old_name: &str, new_name: &str) {
    let mut moved: Vec<(&'static str, i32)> = Vec::new();
    let mut drop_keys: Vec<(String, &'static str)> = Vec::new();
    let ents = vfs::vops::btree_entries(m);
    let mut ei: usize = 0;
    while ei < ents.len()
        invariant ei <= ents@.len(),
        decreases ents@.len() - ei,
    {
        let (ref dk, v) = ents[ei];
        if vfs::vops::str_eq(dk.0.as_str(), old_name) {
            moved.push((dk.1, v));
            drop_keys.push((dk.0.clone(), dk.1));
        }
        ei += 1;
    }
    let mut i: usize = 0;
    while i < drop_keys.len()
        invariant i <= drop_keys@.len(),
        decreases drop_keys@.len() - i,
    {
        m.remove(&drop_keys[i]);
        i += 1;
    }
    i = 0;
    while i < moved.len()
        invariant i <= moved@.len(),
        decreases moved@.len() - i,
    {
        m.insert((String::from(new_name), moved[i].0), moved[i].1);
        i += 1;
    }
}

fn map_remove_iface(m: &mut BTreeMap<(String, &'static str), i32>, name: &str) {
    let mut drop_keys: Vec<(String, &'static str)> = Vec::new();
    let keys = vfs::vops::btree_keys(m);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if vfs::vops::str_eq(keys[ki].0.as_str(), name) {
            drop_keys.push((keys[ki].0.clone(), keys[ki].1));
        }
        ki += 1;
    }
    let mut i: usize = 0;
    while i < drop_keys.len()
        invariant i <= drop_keys@.len(),
        decreases drop_keys@.len() - i,
    {
        m.remove(&drop_keys[i]);
        i += 1;
    }
}

fn map_has_i32_val(m: &BTreeMap<u32, i32>, target: i32) -> bool {
    let keys = vfs::vops::btree_keys(m);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some(&v) = m.get(&keys[ki]) {
            if v == target { return true; }
        }
        ki += 1;
    }
    false
}

fn abs_max_1(x: i32) -> (res: i32)
    ensures
        res >= 1,
{
    let a = if x < 0 { vfs::vops::i32_saturating_neg(x) } else { x };
    if a > 1 { a } else { 1 }
}

fn net_devpath(name: &str) -> String {
    let mut s = String::from("devices/virtual/net/");
    s.push_str(name);
    s
}

fn net_devpath_old(name: &str) -> String {
    let mut s = String::from("/devices/virtual/net/");
    s.push_str(name);
    s
}

fn u32_dec_str(v: u32) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v as u64);
    s
}

fn pick_src6_dst(lbls: &[(u128, u8, u32, u32)], dst: u128, i: &Iface, prefer_ll: bool) -> Option<u128> {
    let a6 = i.addrs6.lock_irqsave();
    let a6_ref = a6.borrow();
    if a6_ref.is_empty() { return None; }
    if a6_ref.len() == 1 { return Some(a6_ref[0].0); }
    let d_lbl = ipv6_addr_label_pick(lbls, dst, i.index);
    if prefer_ll {
        let mut k: usize = 0;
        while k < a6_ref.len()
            invariant
                0 <= k <= a6_ref@.len(),
                a6_ref@.len() >= 1,
            decreases a6_ref@.len() - k,
        {
            if is_link_local6(a6_ref[k].0) { return Some(a6_ref[k].0); }
            k += 1;
        }
        return Some(a6_ref[0].0);
    }
    let mut k: usize = 0;
    while k < a6_ref.len()
        invariant
            0 <= k <= a6_ref@.len(),
        decreases a6_ref@.len() - k,
    {
        if !is_link_local6(a6_ref[k].0) && ipv6_addr_label_pick(lbls, a6_ref[k].0, i.index) == d_lbl {
            return Some(a6_ref[k].0);
        }
        k += 1;
    }
    k = 0;
    while k < a6_ref.len()
        invariant
            0 <= k <= a6_ref@.len(),
        decreases a6_ref@.len() - k,
    {
        if !is_link_local6(a6_ref[k].0) { return Some(a6_ref[k].0); }
        k += 1;
    }
    k = 0;
    while k < a6_ref.len()
        invariant
            0 <= k <= a6_ref@.len(),
        decreases a6_ref@.len() - k,
    {
        if is_link_local6(a6_ref[k].0) { return Some(a6_ref[k].0); }
        k += 1;
    }
    None
}

impl NetNs {
    /// copy_net_ns(): a namespace with its own loopback, down.
    pub fn new(id: u32, owner: Arc<UserNs>) -> Shared<NetNs> {
        // devinet_init_net(): "all" and "default" copied from init_net
        // (devconf_inherit_init_net 0); the devices start from "default"
        let init_ref = init_ns();
        let conf = clone_init_conf_with_lo(&*init_ref.devconf.lock_irqsave());
        let conf6 = clone_init_conf_with_lo(&*init_ref.devconf6.lock_irqsave());
        let n4 = clone_init_conf_with_lo(&*init_ref.neigh4.lock_irqsave());
        let n6 = clone_init_conf_with_lo(&*init_ref.neigh6.lock_irqsave());
        let inherited_cc = init_ref.sysctl.tcp_cong_algo.load();
        let parent = crate::nsproxy::current().net;
        let child_ehash = parent.sysctl.tcp_child_ehash_entries.load();
        let child_uhash: i32 = match parent.extra_sysctls.lock_irqsave().get(&String::from("ipv4/udp_child_hash_entries")) {
            Some(v) => match vfs::vops::parse_i64_dec(v.as_str().as_bytes()) {
                Some(x) if x >= i32::MIN as i64 && x <= i32::MAX as i64 => x as i32,
                _ => 0,
            },
            None => 0,
        };
        let init_labels = init_ref.addr_labels.lock_irqsave().clone();
        let sysctl = NetSysctl::default();
        sysctl.tcp_cong_algo.store(inherited_cc);
        let base_ehash = abs_max_1(init_ref.sysctl.tcp_ehash_entries.load());
        let base_uhash = abs_max_1(init_ref.sysctl.udp_hash_entries.load());
        sysctl.tcp_ehash_entries.store(if child_ehash > 0 { child_ehash } else { -base_ehash });
        sysctl.udp_hash_entries.store(if child_uhash > 0 { child_uhash } else { -base_uhash });
        let (slot, me) = Shared::new_slot();
        let lo = new_lo_down(&me, id);
        let mut init_ifaces = Vec::new();
        init_ifaces.push(lo.clone());
        if super::ip::sit_active() {
            init_ifaces.push(new_sit0(&me, id, 2));
        }
        let n = slot.finish(NetNs {
            id,
            owner,
            lo,
            ifaces: SpinLock::new(&IF_CLASS, init_ifaces),
            routes: SpinLock::new(&RT_CLASS, Vec::new()),
            routes6: SpinLock::new(&RT6_CLASS, Vec::new()),
            devconf: SpinLock::new(&DEVCONF_CLASS, conf),
            devconf6: SpinLock::new(&DEVCONF6_CLASS, conf6),
            neigh4: SpinLock::new(&NEIGH4_CLASS, n4),
            neigh6: SpinLock::new(&NEIGH6_CLASS, n6),
            arp: SpinLock::new(&ARP_CLASS, BTreeMap::new()),
            nd: SpinLock::new(&ND_CLASS, BTreeMap::new()),
            pmtu4: SpinLock::new(&ARP_CLASS, BTreeMap::new()),
            pmtu6: SpinLock::new(&ND_CLASS, BTreeMap::new()),
            pmtu4_nonempty: AtomicBoolCell::new(false),
            pmtu6_nonempty: AtomicBoolCell::new(false),
            nexthops: SpinLock::new(&NEXTHOPS_CLASS, Vec::new()),
            tcp_metrics: SpinLock::new(&ND_CLASS, BTreeMap::new()),
            route_metrics: SpinLock::new(&RT_METRICS_CLASS, BTreeMap::new()),
            route_metrics_nonempty: AtomicBoolCell::new(false),
            route_mtu_nonempty: AtomicBoolCell::new(false),
            route6_mtu_nonempty: AtomicBoolCell::new(false),
            lo_route_custom: AtomicBoolCell::new(false),
            addr_labels: SpinLock::new(&RT6_CLASS, init_labels),
            flowlabels: SpinLock::new(&ND_CLASS, Vec::new()),
            ioam_namespaces: SpinLock::new(&ND_CLASS, Vec::new()),
            ioam_schemas: SpinLock::new(&ND_CLASS, Vec::new()),
            seg6_tunsrc4: AtomicU32Cell::new(0),
            seg6_tunsrc6: SpinLock::new(&ND_CLASS, 0),
            br_mcast_stats: SpinLock::new(&ND_CLASS, BTreeMap::new()),
            stable_secret: SpinLock::new(&ND_CLASS, BTreeMap::new()),
            tcp_allowed_cc: AtomicU8Cell::new(3),
            ioam6_id: AtomicU32Cell::new(0xffff),
            ioam6_id_wide: AtomicU64Cell::new(0xffff_ffff_ffff_ffff),
            peer_last_seen: SpinLock::new(&ND_CLASS, BTreeMap::new()),
            route_nhids: SpinLock::new(&RT_NHIDS_CLASS, BTreeMap::new()),
            extra_sysctls: SpinLock::new(&ND_CLASS, BTreeMap::new()),
            snmp: SnmpCounters::new(),
            nsids: SpinLock::new(&NSID_CLASS, BTreeMap::new()),
            next_nsid: AtomicU32Cell::new(0),
            sysctl,
            fib_rules: SpinLock::new(&FIB_RULES_CLASS, default_fib_rules()),
            has_custom_rules: AtomicBoolCell::new(false),
            xtables: SpinLock::new(&XTABLES_CLASS, None),
            tw_count: AtomicUsizeCell::new(0),
        });
        register_netns(&n);
        n
    }

    pub fn best_route_metrics(&self, dst: u128, is_v4: bool) -> Option<RouteMetrics> {
        if !self.route_metrics_nonempty.load_relaxed() { return None; }
        if self.route_metrics.lock_irqsave().is_empty() { return None; }
        let key = if is_v4 {
            let d = dst as u32;
            let routes = self.routes.lock_irqsave();
            let best = select_best_route4(&routes, d, 0)?;
            (false, best.dst as u128, best.prefix, best.metric)
        } else {
            let routes6 = self.routes6.lock_irqsave();
            let best = select_best_route6(&routes6, dst, 0)?;
            (true, best.dst, best.prefix, best.metric)
        };
        match self.route_metrics.lock_irqsave().get(&key) {
            Some(m) => Some(*m),
            None => None,
        }
    }

    pub fn neigh(&self, v6: bool, dev: &str, name: &'static str) -> i32 {
        let g = if v6 { self.neigh6.lock_irqsave() } else { self.neigh4.lock_irqsave() };
        if g.is_empty() { return default_neigh_bytes(name.as_bytes()); }
        if let Some(&v) = g.get(&(String::from(dev), name)) { return v; }
        if !vfs::vops::str_eq(dev, "all") && !vfs::vops::str_eq(dev, "default") {
            if let Some(&v) = g.get(&(String::from("default"), name)) { return v; }
        }
        default_neigh_bytes(name.as_bytes())
    }

    pub fn set_neigh(&self, v6: bool, dev: &str, name: &'static str, val: i32) {
        let mut g = if v6 { self.neigh6.lock_irqsave() } else { self.neigh4.lock_irqsave() };
        g.insert((String::from(dev), name), val);
    }

    /// A net.ipv4.conf value: the device's, else default, else kernel default.
    pub fn conf(&self, dev: &str, name: &'static str) -> i32 {
        let g = self.devconf.lock_irqsave();
        if g.is_empty() { return default_conf4_bytes(name.as_bytes()); }
        if let Some(&v) = g.get(&(String::from(dev), name)) { return v; }
        if !vfs::vops::str_eq(dev, "all") && !vfs::vops::str_eq(dev, "default") {
            if let Some(&v) = g.get(&(String::from("default"), name)) { return v; }
        }
        default_conf4_bytes(name.as_bytes())
    }

    pub fn set_conf(&self, dev: &str, name: &'static str, val: i32) {
        self.devconf.lock_irqsave().insert((String::from(dev), name), val);
        if vfs::vops::str_eq(dev, "all") && vfs::vops::str_eq(name, "forwarding") {
            self.sysctl.ip_forward.store(if val != 0 { 1 } else { 0 });
            self.devconf.lock_irqsave().insert((String::from("default"), "forwarding"), val);
            let all = self.all();
            let mut ii: usize = 0;
            while ii < all.len()
                invariant
                    0 <= ii <= all@.len(),
                decreases all@.len() - ii,
            {
                self.devconf.lock_irqsave().insert((all[ii].name(), "forwarding"), val);
                ii += 1;
            }
        }
    }

    /// A net.ipv6.conf value: the device's, else default, else kernel default.
    pub fn conf6(&self, dev: &str, name: &'static str) -> i32 {
        if vfs::vops::str_eq(name, "mtu") {
            if let Some(i) = self.by_name(dev) { return i.mtu.load() as i32; }
        }
        let g = self.devconf6.lock_irqsave();
        if let Some(&v) = g.get(&(String::from(dev), name)) { return v; }
        if !vfs::vops::str_eq(dev, "all") && !vfs::vops::str_eq(dev, "default") {
            if let Some(&v) = g.get(&(String::from("default"), name)) { return v; }
        }
        default_conf6_bytes(name.as_bytes())
    }

    fn restore_v6_ll(&self, i: &Iface) {
        if !i.up() { return; }
        if i.is_loopback() {
            let mut a6_g = i.addrs6.lock_irqsave();
            let mut has_lo6 = false;
            {
                let a6 = a6_g.borrow();
                let a6_len = a6.len();
                let mut k: usize = 0;
                while k < a6_len
                    invariant k <= a6_len == a6@.len(),
                    decreases a6_len - k,
                {
                    if a6[k].0 == LOOP6 { has_lo6 = true; break; }
                    k += 1;
                }
            }
            if !has_lo6 { vec_push_front_addr6(a6_g.borrow_mut(), (LOOP6, 128)); }
            i.has_lo6.store(true);
        } else {
            let ll = link_local(i.mac());
            let mut a6_g = i.addrs6.lock_irqsave();
            let mut has_ll = false;
            {
                let a6 = a6_g.borrow();
                let a6_len = a6.len();
                let mut k: usize = 0;
                while k < a6_len
                    invariant k <= a6_len == a6@.len(),
                    decreases a6_len - k,
                {
                    if a6[k].0 == ll { has_ll = true; break; }
                    k += 1;
                }
            }
            if !has_ll { vec_push_front_addr6(a6_g.borrow_mut(), (ll, 64)); }
            vfs::vops::drop_val(a6_g);
            if self.conf6(i.name().as_str(), "router_solicitations") > 0 {
                super::ipv6::router_solicit(i);
            }
        }
    }

    pub fn set_conf6(&self, dev: &str, name: &'static str, val: i32) {
        if vfs::vops::str_eq(name, "mtu") && val >= 1280 {
            if let Some(i) = self.by_name(dev) { i.mtu.store(val as u32); }
        }
        if vfs::vops::str_eq(dev, "all") && vfs::vops::str_eq(name, "forwarding") {
            self.sysctl.ip6_forwarding.store(if val != 0 { 1 } else { 0 });
            let all = self.all();
            let mut ii: usize = 0;
            while ii < all.len()
                invariant ii <= all.len(),
                decreases all.len() - ii,
            {
                self.devconf6.lock_irqsave().borrow_mut().insert((all[ii].name(), "forwarding"), val);
                ii += 1;
            }
        }
        self.devconf6.lock_irqsave().borrow_mut().insert((String::from(dev), name), val);
        if vfs::vops::str_eq(name, "disable_ipv6") {
            if val != 0 {
                if vfs::vops::str_eq(dev, "all") {
                    self.devconf6.lock_irqsave().borrow_mut().insert((String::from("default"), "disable_ipv6"), val);
                    let all = self.all();
                    let mut ii: usize = 0;
                    while ii < all.len()
                        invariant ii <= all.len(),
                        decreases all.len() - ii,
                    {
                        self.devconf6.lock_irqsave().borrow_mut().insert((all[ii].name(), "disable_ipv6"), val);
                        all[ii].addrs6.lock_irqsave().borrow_mut().clear();
                        ii += 1;
                    }
                } else if let Some(i) = self.by_name(dev) {
                    i.addrs6.lock_irqsave().borrow_mut().clear();
                }
            } else {
                if vfs::vops::str_eq(dev, "all") {
                    self.devconf6.lock_irqsave().borrow_mut().insert((String::from("default"), "disable_ipv6"), 0);
                    let all = self.all();
                    let mut ii: usize = 0;
                    while ii < all.len()
                        invariant ii <= all.len(),
                        decreases all.len() - ii,
                    {
                        self.devconf6.lock_irqsave().borrow_mut().insert((all[ii].name(), "disable_ipv6"), 0);
                        self.restore_v6_ll(&all[ii]);
                        ii += 1;
                    }
                } else if let Some(i) = self.by_name(dev) {
                    self.restore_v6_ll(&i);
                }
            }
        }
    }

    pub fn record_pmtu(&self, dst: u128, is_v4: bool, mtu: u32) {
        let now = crate::time::now_ns();
        let exp = now.saturating_add(600_000_000_000);
        if is_v4 {
            let k = (dst & 0xffff_ffff) as u32;
            let m = max_u32(mtu, 68);
            let mut g_lock = self.pmtu4.lock_irqsave();
            let g = g_lock.borrow_mut();
            let all_keys = vfs::vops::btree_keys(g);
            let mut drop_keys = Vec::new();
            let mut aki: usize = 0;
            while aki < all_keys.len()
                invariant aki <= all_keys@.len(),
                decreases all_keys@.len() - aki,
            {
                let key = all_keys[aki];
                if let Some(&(_, e)) = g.get(&key) {
                    if e <= now { drop_keys.push(key); }
                }
                aki += 1;
            }
            let mut di: usize = 0;
            while di < drop_keys.len()
                invariant di <= drop_keys.len(),
                decreases drop_keys.len() - di,
            {
                g.remove(&drop_keys[di]);
                di += 1;
            }
            if !g.contains_key(&k) && g.len() >= 1024usize {
                let rem_keys = vfs::vops::btree_keys(g);
                let mut victim: Option<u32> = None;
                let mut best_exp: u64 = u64::MAX;
                let mut rki: usize = 0;
                while rki < rem_keys.len()
                    invariant rki <= rem_keys@.len(),
                    decreases rem_keys@.len() - rki,
                {
                    let rk = rem_keys[rki];
                    if let Some(&(_, re)) = g.get(&rk) {
                        if victim.is_none() || re < best_exp {
                            best_exp = re;
                            victim = Some(rk);
                        }
                    }
                    rki += 1;
                }
                if let Some(vk) = victim {
                    g.remove(&vk);
                }
            }
            let cur = match g.get(&k) { Some(x) => x.0, None => u32::MAX };
            g.insert(k, (min_u32(cur, m), exp));
            self.pmtu4_nonempty.store(true);
        } else {
            let m = max_u32(mtu, 1280);
            let mut g_lock = self.pmtu6.lock_irqsave();
            let g = g_lock.borrow_mut();
            let all_keys = vfs::vops::btree_keys(g);
            let mut drop_keys = Vec::new();
            let mut aki: usize = 0;
            while aki < all_keys.len()
                invariant aki <= all_keys@.len(),
                decreases all_keys@.len() - aki,
            {
                let key = all_keys[aki];
                if let Some(&(_, e)) = g.get(&key) {
                    if e <= now { drop_keys.push(key); }
                }
                aki += 1;
            }
            let mut di: usize = 0;
            while di < drop_keys.len()
                invariant di <= drop_keys.len(),
                decreases drop_keys.len() - di,
            {
                g.remove(&drop_keys[di]);
                di += 1;
            }
            if !g.contains_key(&dst) && g.len() >= 1024usize {
                let rem_keys = vfs::vops::btree_keys(g);
                let mut victim: Option<u128> = None;
                let mut best_exp: u64 = u64::MAX;
                let mut rki: usize = 0;
                while rki < rem_keys.len()
                    invariant rki <= rem_keys@.len(),
                    decreases rem_keys@.len() - rki,
                {
                    let rk = rem_keys[rki];
                    if let Some(&(_, re)) = g.get(&rk) {
                        if victim.is_none() || re < best_exp {
                            best_exp = re;
                            victim = Some(rk);
                        }
                    }
                    rki += 1;
                }
                if let Some(vk) = victim {
                    g.remove(&vk);
                }
            }
            let cur = match g.get(&dst) { Some(x) => x.0, None => u32::MAX };
            g.insert(dst, (min_u32(cur, m), exp));
            self.pmtu6_nonempty.store(true);
        }
    }

    pub fn effective_pmtu(&self, dst: u128, is_v4: bool, base: u32) -> u32 {
        if is_v4 {
            if !self.pmtu4_nonempty.load_relaxed() {
                return super::ip::pmtu_effective(base, 0, 68);
            }
            let g = self.pmtu4.lock_irqsave();
            if g.is_empty() { return super::ip::pmtu_effective(base, 0, 68); }
            let now = crate::time::now_ns();
            let k = (dst & 0xffff_ffff) as u32;
            let cached = match g.get(&k) {
                Some(&(m, e)) if e > now => m,
                _ => 0,
            };
            super::ip::pmtu_effective(base, cached, 68)
        } else {
            if !self.pmtu6_nonempty.load_relaxed() {
                return super::ip::pmtu_effective(base, 0, 1280);
            }
            let g = self.pmtu6.lock_irqsave();
            if g.is_empty() { return super::ip::pmtu_effective(base, 0, 1280); }
            let now = crate::time::now_ns();
            let cached = match g.get(&dst) {
                Some(&(m, e)) if e > now => m,
                _ => 0,
            };
            super::ip::pmtu_effective(base, cached, 1280)
        }
    }

    pub fn all(&self) -> Vec<Shared<Iface>> { self.ifaces.lock_irqsave().clone() }

    pub fn by_index(&self, i: u32) -> Option<Shared<Iface>> {
        let list_g = self.ifaces.lock_irqsave();
        let list = list_g.borrow();
        let n = list.len();
        let mut k: usize = 0;
        while k < n
            invariant k <= n == list@.len(),
            decreases n - k,
        {
            if list[k].index == i { return Some(list[k].clone()); }
            k += 1;
        }
        None
    }

    pub fn by_name(&self, n: &str) -> Option<Shared<Iface>> {
        let nb = n.as_bytes();
        let base_b = match bytes_split_once_byte(nb, b':') { Some((b, _)) => b, None => nb };
        let list_g = self.ifaces.lock_irqsave();
        let list = list_g.borrow();
        let len = list.len();
        let mut k: usize = 0;
        while k < len
            invariant k <= len == list@.len(),
            decreases len - k,
        {
            if vfs::vops::bytes_eq(list[k].name.lock_irqsave().borrow().as_str().as_bytes(), nb) {
                return Some(list[k].clone());
            }
            k += 1;
        }
        if !vfs::vops::bytes_eq(base_b, nb) {
            k = 0;
            while k < len
                invariant k <= len == list@.len(),
                decreases len - k,
            {
                if vfs::vops::bytes_eq(list[k].name.lock_irqsave().borrow().as_str().as_bytes(), base_b) {
                    return Some(list[k].clone());
                }
                k += 1;
            }
        }
        None
    }

    pub fn by_exact_name(&self, n: &str) -> Option<Shared<Iface>> {
        let nb = n.as_bytes();
        let list_g = self.ifaces.lock_irqsave();
        let list = list_g.borrow();
        let len = list.len();
        let mut k: usize = 0;
        while k < len
            invariant k <= len == list@.len(),
            decreases len - k,
        {
            if vfs::vops::bytes_eq(list[k].name.lock_irqsave().borrow().as_str().as_bytes(), nb) {
                return Some(list[k].clone());
            }
            k += 1;
        }
        None
    }

    pub fn loopback(&self) -> Shared<Iface> {
        self.lo.clone()
    }

    pub fn add_iface(&self, i: Shared<Iface>) {
        if i.index != 1 && !i.tun_cfg.lock_irqsave().is_fallback {
            GLOBAL_IFACES.lock_irqsave().borrow_mut().insert(i.index, Shared::downgrade(&i));
        }
        let nm = i.name();
        let idx = i.index;
        let inserted = {
            let mut g_lock = self.ifaces.lock_irqsave();
            let g = g_lock.borrow_mut();
            let mut found = false;
            let mut k: usize = 0;
            while k < g.len()
                invariant k <= g.len(),
                decreases g.len() - k,
            {
                if g[k].index == i.index { found = true; break; }
                k += 1;
            }
            if !found { g.push(i); true } else { false }
        };
        if inserted && idx != 1 {
            let dp = net_devpath(nm.as_str());
            let idxs = u32_dec_str(idx);
            crate::devmodel::emit_uevent_event("add", dp.as_str(), "net", None, None, &[("INTERFACE", nm.as_str()), ("IFINDEX", idxs.as_str())]);
        }
    }

    pub fn remove_iface(&self, idx: u32) -> Option<Shared<Iface>> {
        if idx == 1 { return None; }
        let removed_opt = {
            let mut g_lock = self.ifaces.lock_irqsave();
            let g = g_lock.borrow_mut();
            let mut old = vfs::vops::mem_replace(g, Vec::new());
            let mut rev = Vec::new();
            while !old.is_empty()
                decreases old@.len(),
            {
                if let Some(x) = old.pop() { rev.push(x); }
            }
            let mut rem: Option<Shared<Iface>> = None;
            while !rev.is_empty()
                decreases rev@.len(),
            {
                if let Some(x) = rev.pop() {
                    if rem.is_none() && x.index == idx { rem = Some(x); }
                    else { g.push(x); }
                }
            }
            rem
        };
        let Some(removed) = removed_opt else { return None; };
        if !removed.tun_cfg.lock_irqsave().is_fallback {
            GLOBAL_IFACES.lock_irqsave().borrow_mut().remove(&idx);
        }
        let _ = removed.set_master(None, &removed);
        let nm = removed.name();
        removed.set_up(false);
        removed.addrs.lock_irqsave().borrow_mut().clear();
        removed.has_127_slash8.store(false);
        removed.has_lo6.store(false);
        removed.addrs6.lock_irqsave().borrow_mut().clear();
        {
            let mut rts_lock = self.routes.lock_irqsave();
            let rts = rts_lock.borrow_mut();
            let old = vfs::vops::mem_replace(rts, Vec::new());
            let mut k: usize = 0;
            while k < old.len()
                invariant k <= old.len(),
                decreases old.len() - k,
            {
                if old[k].ifindex != idx { rts.push(old[k]); }
                k += 1;
            }
        }
        {
            let mut rts6_lock = self.routes6.lock_irqsave();
            let rts6 = rts6_lock.borrow_mut();
            let old = vfs::vops::mem_replace(rts6, Vec::new());
            let mut k: usize = 0;
            while k < old.len()
                invariant k <= old.len(),
                decreases old.len() - k,
            {
                if old[k].ifindex != idx { rts6.push(old[k]); }
                k += 1;
            }
        }
        {
            let mut arp_lock = self.arp.lock_irqsave();
            let arp = arp_lock.borrow_mut();
            let akeys = vfs::vops::btree_keys(arp);
            let mut drops = Vec::new();
            let mut aki: usize = 0;
            while aki < akeys.len()
                invariant aki <= akeys@.len(),
                decreases akeys@.len() - aki,
            {
                let k = akeys[aki];
                if let Some(n) = arp.get(&k) { if n.ifindex == idx { drops.push(k); } }
                aki += 1;
            }
            let mut k: usize = 0;
            while k < drops.len()
                invariant k <= drops.len(),
                decreases drops.len() - k,
            {
                arp.remove(&drops[k]);
                k += 1;
            }
        }
        {
            let mut nd_lock = self.nd.lock_irqsave();
            let nd = nd_lock.borrow_mut();
            let nkeys = vfs::vops::btree_keys(nd);
            let mut drops = Vec::new();
            let mut nki: usize = 0;
            while nki < nkeys.len()
                invariant nki <= nkeys@.len(),
                decreases nkeys@.len() - nki,
            {
                let k = nkeys[nki];
                if let Some(n) = nd.get(&k) { if n.ifindex == idx { drops.push(k); } }
                nki += 1;
            }
            let mut k: usize = 0;
            while k < drops.len()
                invariant k <= drops.len(),
                decreases drops.len() - k,
            {
                nd.remove(&drops[k]);
                k += 1;
            }
        }
        map_remove_iface(self.devconf.lock_irqsave().borrow_mut(), nm.as_str());
        map_remove_iface(self.devconf6.lock_irqsave().borrow_mut(), nm.as_str());
        map_remove_iface(self.neigh4.lock_irqsave().borrow_mut(), nm.as_str());
        map_remove_iface(self.neigh6.lock_irqsave().borrow_mut(), nm.as_str());
        let dp = net_devpath(nm.as_str());
        let idxs = u32_dec_str(idx);
        crate::devmodel::emit_uevent_event("remove", dp.as_str(), "net", None, None, &[("INTERFACE", nm.as_str()), ("IFINDEX", idxs.as_str())]);
        Some(removed)
    }

    pub fn rename_iface(&self, idx: u32, new_name: &str) -> Result<(), i32> {
        if !is_valid_ifname_bytes(new_name.as_bytes()) {
            return Err(vfs::errno::EINVAL);
        }
        let Some(i) = self.by_index(idx) else { return Err(vfs::errno::ENODEV); };
        if i.up() { return Err(vfs::errno::EBUSY); }
        let old_name = i.name();
        if vfs::vops::str_eq(old_name.as_str(), new_name) { return Ok(()); }
        {
            let g_lock = self.ifaces.lock_irqsave();
            let g = g_lock.borrow();
            let g_len = g.len();
            let mut k: usize = 0;
            while k < g_len
                invariant k <= g_len == g@.len(),
                decreases g_len - k,
            {
                if g[k].index != idx && vfs::vops::str_eq(g[k].name.lock_irqsave().borrow().as_str(), new_name) {
                    return Err(vfs::errno::EEXIST);
                }
                k += 1;
            }
            *i.name.lock_irqsave().borrow_mut() = String::from(new_name);
        }
        map_rename_iface(self.devconf.lock_irqsave().borrow_mut(), old_name.as_str(), new_name);
        map_rename_iface(self.devconf6.lock_irqsave().borrow_mut(), old_name.as_str(), new_name);
        map_rename_iface(self.neigh4.lock_irqsave().borrow_mut(), old_name.as_str(), new_name);
        map_rename_iface(self.neigh6.lock_irqsave().borrow_mut(), old_name.as_str(), new_name);
        let dp = net_devpath(new_name);
        let dp_old = net_devpath_old(old_name.as_str());
        let idxs = u32_dec_str(idx);
        crate::devmodel::emit_uevent_event("move", dp.as_str(), "net", None, None, &[("INTERFACE", new_name), ("IFINDEX", idxs.as_str()), ("DEVPATH_OLD", dp_old.as_str())]);
        Ok(())
    }

    pub fn move_iface(&self, idx: u32, dst: &Shared<NetNs>, new_name: Option<&str>) -> Result<Shared<Iface>, i32> {
        if self.id == dst.id {
            if let Some(nn) = new_name { self.rename_iface(idx, nn)?; }
            return match self.by_index(idx) { Some(d) => Ok(d), None => Err(vfs::errno::ENODEV) };
        }
        if idx == 1 { return Err(vfs::errno::EINVAL); }
        let Some(dev) = self.by_index(idx) else { return Err(vfs::errno::ENODEV); };
        let cur_name = dev.name();
        let target_name = match new_name { Some(s) => String::from(s), None => cur_name };
        if !is_valid_ifname_bytes(target_name.as_str().as_bytes()) {
            return Err(vfs::errno::EINVAL);
        }
        {
            let dg_lock = dst.ifaces.lock_irqsave();
            let dg = dg_lock.borrow();
            let dg_len = dg.len();
            let mut k: usize = 0;
            while k < dg_len
                invariant k <= dg_len == dg@.len(),
                decreases dg_len - k,
            {
                if vfs::vops::str_eq(dg[k].name.lock_irqsave().borrow().as_str(), target_name.as_str()) {
                    return Err(vfs::errno::EEXIST);
                }
                k += 1;
            }
        }
        let Some(dev) = self.remove_iface(idx) else { return Err(vfs::errno::ENODEV); };
        *dev.name.lock_irqsave().borrow_mut() = target_name;
        dev.ns_id.store(dst.id);
        *dev.net.lock_irqsave().borrow_mut() = Shared::downgrade(dst);
        dst.add_iface(dev.clone());
        Ok(dev)
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn nsid_for(&self, target_id: u32, alloc: bool) -> i32 {
        if target_id == self.id { return -1; }
        let mut g_lock = self.nsids.lock_irqsave();
        let g = g_lock.borrow_mut();
        if let Some(&id) = g.get(&target_id) { return id; }
        if !alloc { return -1; }
        let mut candidate = self.next_nsid.fetch_add(1) as i32;
        while map_has_i32_val(&*g, candidate) {
            candidate = self.next_nsid.fetch_add(1) as i32;
        }
        g.insert(target_id, candidate);
        candidate
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn set_nsid(&self, target_id: u32, requested: Option<i32>) -> Result<i32, i32> {
        if target_id == self.id { return Err(vfs::errno::EINVAL); }
        let mut g_lock = self.nsids.lock_irqsave();
        let g = g_lock.borrow_mut();
        if let Some(&existing) = g.get(&target_id) {
            if let Some(req) = requested {
                if req >= 0 && req != existing { return Err(vfs::errno::EEXIST); }
            }
            return Ok(existing);
        }
        let id = match requested {
            Some(req) if req >= 0 => {
                if map_has_i32_val(&*g, req) { return Err(vfs::errno::EEXIST); }
                req
            }
            _ => {
                let mut c = self.next_nsid.fetch_add(1) as i32;
                while map_has_i32_val(&*g, c) {
                    c = self.next_nsid.fetch_add(1) as i32;
                }
                c
            }
        };
        g.insert(target_id, id);
        Ok(id)
    }

    pub fn target_net_by_nsid(&self, nsid: i32) -> Option<u32> {
        let g_lock = self.nsids.lock_irqsave();
        let g = g_lock.borrow();
        let keys = vfs::vops::btree_keys(g);
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            let k = keys[ki];
            if let Some(&v) = g.get(&k) {
                if v == nsid { return Some(k); }
            }
            ki += 1;
        }
        None
    }

    /// Is `a` one of this namespace's addresses, on an interface that is up?
    pub fn is_local(&self, a: u32) -> bool {
        if (a >> 24) == 127 && self.lo.up() {
            if self.lo.has_127_slash8.load_relaxed() {
                return true;
            }
            let addrs_g = self.lo.addrs.lock_irqsave();
            let addrs = addrs_g.borrow();
            let a_len = addrs.len();
            let mut ai: usize = 0;
            while ai < a_len
                invariant ai <= a_len == addrs@.len(),
                decreases a_len - ai,
            {
                let x = &addrs[ai];
                if x.addr == a || (a & mask(x.prefix)) == (x.addr & mask(x.prefix)) {
                    return true;
                }
                ai += 1;
            }
        }
        let all = self.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant ii <= all.len(),
            decreases all.len() - ii,
        {
            let i = &all[ii];
            if i.up() {
                let is_lo = i.is_loopback();
                let addrs_g = i.addrs.lock_irqsave();
                let addrs = addrs_g.borrow();
                let a_len = addrs.len();
                let mut ai: usize = 0;
                while ai < a_len
                    invariant ai <= a_len == addrs@.len(),
                    decreases a_len - ai,
                {
                    let x = &addrs[ai];
                    if x.addr == a || (is_lo && a & mask(x.prefix) == x.addr & mask(x.prefix)) {
                        return true;
                    }
                    ai += 1;
                }
            }
            ii += 1;
        }
        false
    }

    /// Is `a` a broadcast address of some interface (or limited broadcast)?
    pub fn is_broadcast(&self, a: u32) -> bool {
        if a == 0xffff_ffff { return true; }
        if (a >> 24) == 127 { return false; }
        let all = self.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant ii <= all.len(),
            decreases all.len() - ii,
        {
            let i = &all[ii];
            if !i.is_loopback() {
                let addrs_g = i.addrs.lock_irqsave();
                let addrs = addrs_g.borrow();
                let a_len = addrs.len();
                let mut ai: usize = 0;
                while ai < a_len
                    invariant ai <= a_len == addrs@.len(),
                    decreases a_len - ai,
                {
                    let x = &addrs[ai];
                    if x.prefix < 31 && a == (x.addr | !mask(x.prefix)) {
                        return true;
                    }
                    ai += 1;
                }
            }
            ii += 1;
        }
        false
    }

    pub fn routes(&self) -> Vec<Route> {
        // connected routes come from the addresses of interfaces that are up
        let mut v: Vec<Route> = Vec::new();
        let all = self.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant ii <= all.len(),
            decreases all.len() - ii,
        {
            let i = &all[ii];
            if i.up() && !i.is_loopback() {
                let addrs_g = i.addrs.lock_irqsave();
                let addrs = addrs_g.borrow();
                let a_len = addrs.len();
                let mut ai: usize = 0;
                while ai < a_len
                    invariant ai <= a_len == addrs@.len(),
                    decreases a_len - ai,
                {
                    let x = &addrs[ai];
                    v.push(Route {
                        dst: x.addr & mask(x.prefix),
                        prefix: x.prefix,
                        gw: 0,
                        ifindex: i.index,
                        metric: 0,
                        proto: 2,
                        scope: 253,
                        prefsrc: x.addr,
                        mtu: 0,
                        rtype: 1,
                        table: RT_TABLE_MAIN,
                    });
                    ai += 1;
                }
            }
            ii += 1;
        }
        let rts_g = self.routes.lock_irqsave();
        let rts = rts_g.borrow();
        let r_len = rts.len();
        let mut ri: usize = 0;
        while ri < r_len
            invariant ri <= r_len == rts@.len(),
            decreases r_len - ri,
        {
            v.push(rts[ri]);
            ri += 1;
        }
        v
    }

    pub fn fib_rules_snapshot(&self) -> Vec<FibRule> {
        self.fib_rules.lock_irqsave().clone()
    }

    pub fn next_free_rule_prio(&self, family: u8) -> u32 {
        let g_lock = self.fib_rules.lock_irqsave();
        let g = g_lock.borrow();
        let g_len = g.len();
        let mut best: u32 = 32766;
        let mut i: usize = 0;
        while i < g_len
            invariant 0 <= i <= g_len == g@.len(),
            decreases g_len - i,
        {
            if g[i].family == family && g[i].priority > 0 && g[i].priority <= best {
                best = g[i].priority - 1;
            }
            i += 1;
        }
        best
    }

    pub fn add_fib_rule(&self, mut r: FibRule) -> Result<(), i32> {
        if r.priority == 0 && !r.permanent {
            r.priority = self.next_free_rule_prio(r.family);
        }
        {
            let mut g = self.fib_rules.lock_irqsave();
            insert_fib_rule_sorted(&mut *g, r);
        }
        self.has_custom_rules.store(true);
        Ok(())
    }

    pub fn del_fib_rule(&self, target: &FibRule, match_prio: bool, match_table: bool) -> Result<FibRule, i32> {
        let mut g_lock = self.fib_rules.lock_irqsave();
        let g = g_lock.borrow_mut();
        let old = vfs::vops::mem_replace(g, Vec::new());
        let mut removed: Option<FibRule> = None;
        let mut permanent_hit = false;
        let mut k: usize = 0;
        while k < old.len()
            invariant k <= old.len(),
            decreases old.len() - k,
        {
            let x = old[k];
            let m = removed.is_none()
                && x.family == target.family
                && (!match_prio || x.priority == target.priority)
                && (!match_table || x.table == target.table)
                && (target.action == 0 || x.action == target.action)
                && (target.fwmark == 0 || x.fwmark == target.fwmark)
                && (target.fwmask == 0 || x.fwmask == target.fwmask)
                && (!target.has_uid_range || (x.has_uid_range && x.uid_start == target.uid_start && x.uid_end == target.uid_end))
                && (target.dst_prefix == 0 || (x.dst_prefix == target.dst_prefix && x.dst4 == target.dst4 && x.dst6 == target.dst6))
                && (target.oif_idx == 0 || x.oif_idx == target.oif_idx);
            if m {
                if x.permanent {
                    permanent_hit = true;
                    g.push(x);
                } else {
                    removed = Some(x);
                }
            } else {
                g.push(x);
            }
            k += 1;
        }
        match removed {
            Some(r) => {
                let mut custom = false;
                let mut gi: usize = 0;
                while gi < g.len()
                    invariant gi <= g@.len(),
                    decreases g@.len() - gi,
                {
                    if !g[gi].permanent {
                        custom = true;
                        break;
                    }
                    gi += 1;
                }
                self.has_custom_rules.store(custom);
                Ok(r)
            }
            None => Err(if permanent_hit { vfs::errno::EOPNOTSUPP } else { vfs::errno::ENOENT }),
        }
    }

    pub fn add_route_opts(&self, r: Route, replace: bool, append: bool) -> Result<(), i32> {
        if r.mtu != 0 {
            self.route_mtu_nonempty.store(true);
            if r.ifindex == self.lo.index || (r.dst >> 24) == 127 {
                self.lo_route_custom.store(true);
            }
        }
        let mut g_lock = self.routes.lock_irqsave();
        let g = g_lock.borrow_mut();
        if !append {
            let old = vfs::vops::mem_replace(g, Vec::new());
            let mut found = false;
            let mut k: usize = 0;
            while k < old.len()
                invariant k <= old.len(),
                decreases old.len() - k,
            {
                let mut x = old[k];
                if !found && x.table == r.table && x.dst == r.dst && x.prefix == r.prefix && x.metric == r.metric {
                    found = true;
                    if replace {
                        x = r;
                    }
                }
                g.push(x);
                k += 1;
            }
            if found {
                return if replace { Ok(()) } else { Err(vfs::errno::EEXIST) };
            }
        }
        g.push(r);
        Ok(())
    }

    pub fn del_route_match_table(&self, dst: u32, prefix: u8, gw: u32, ifindex: u32, table: u32) -> Result<(), i32> {
        let eff_tbl = if table == 0 { RT_TABLE_MAIN } else { table };
        let mut g_lock = self.routes.lock_irqsave();
        let g = g_lock.borrow_mut();
        let old = vfs::vops::mem_replace(g, Vec::new());
        let mut removed = false;
        let mut k: usize = 0;
        while k < old.len()
            invariant k <= old.len(),
            decreases old.len() - k,
        {
            let x = old[k];
            let matches = x.table == eff_tbl
                && x.dst == dst
                && x.prefix == prefix
                && (gw == 0 || x.gw == gw)
                && (ifindex == 0 || x.ifindex == ifindex);
            if !removed && matches {
                removed = true;
            } else {
                g.push(x);
            }
            k += 1;
        }
        if removed { Ok(()) } else { Err(super::ESRCH_) }
    }

    pub fn del_route_match(&self, dst: u32, prefix: u8, gw: u32, ifindex: u32) -> Result<(), i32> {
        self.del_route_match_table(dst, prefix, gw, ifindex, RT_TABLE_MAIN)
    }

    fn resolve_local4(&self, dst: u32, oif: u32) -> Option<(Shared<Iface>, u32, u32)> {
        if (dst >> 24) == 127 {
            if oif > 1 {
                let i = self.by_index(oif)?;
                if !i.up() || self.conf(i.name().as_str(), "route_localnet") == 0 { return None; }
                let src = i.first_addr()?;
                return Some((i, dst, src));
            }
            if self.lo.up() {
                if self.lo.has_127_slash8.load_relaxed() {
                    return Some((self.lo.clone(), dst, LOOP4));
                }
                let mut matched = false;
                {
                    let addrs_g = self.lo.addrs.lock_irqsave();
                    let addrs = addrs_g.borrow();
                    let a_len = addrs.len();
                    let mut ai: usize = 0;
                    while ai < a_len
                        invariant ai <= a_len == addrs@.len(),
                        decreases a_len - ai,
                    {
                        let x = &addrs[ai];
                        if x.addr == dst || (dst & mask(x.prefix)) == (x.addr & mask(x.prefix)) {
                            matched = true;
                            break;
                        }
                        ai += 1;
                    }
                }
                if matched {
                    return Some((self.lo.clone(), dst, LOOP4));
                }
            }
        }
        if self.is_local(dst) && (oif == 0 || oif == 1) {
            let lo = self.loopback();
            if lo.up() {
                return Some((lo, dst, if dst >> 24 == 127 { LOOP4 } else { dst }));
            }
        }
        None
    }

    fn resolve_route4_entry(&self, best: &Route, dst: u32) -> Option<(Shared<Iface>, u32, u32)> {
        if best.rtype >= 6 && best.rtype <= 9 { return None; }
        let i = self.by_index(best.ifindex)?;
        if !i.up() { return None; }
        let src = if best.prefsrc != 0 {
            Some(best.prefsrc)
        } else {
            let a_g = i.addrs.lock_irqsave();
            let a = a_g.borrow();
            let a_len = a.len();
            let mut found: Option<u32> = None;
            let mut k: usize = 0;
            while k < a_len
                invariant k <= a_len == a@.len(),
                decreases a_len - k,
            {
                let x = &a[k];
                if best.gw == 0 || best.gw & mask(x.prefix) == x.addr & mask(x.prefix) {
                    found = Some(x.addr);
                    break;
                }
                k += 1;
            }
            if found.is_none() && a_len > 0 { found = Some(a[0].addr); }
            found
        };
        match src {
            Some(s) => Some((i, if best.gw != 0 { best.gw } else { dst }, s)),
            None => None,
        }
    }

    /// fib_lookup(): (interface, next hop, source address) for `dst` honoring FIB policy rules.
    pub fn lookup_oif_mark(&self, dst: u32, oif: u32, fwmark: u32, uid: u32) -> Option<(Shared<Iface>, u32, u32)> {
        if !self.has_custom_rules.load_relaxed() {
            if let Some(res) = self.resolve_local4(dst, oif) {
                return Some(res);
            }
            let rts = self.routes();
            let best = select_best_route4(&rts, dst, oif);
            if let Some(best) = best {
                if let Some(res) = self.resolve_route4_entry(&best, dst) {
                    return Some(res);
                }
            }
        } else {
            let rules = self.fib_rules_snapshot();
            let rts = self.routes();
            let mut ri: usize = 0;
            while ri < rules.len()
                invariant 0 <= ri <= rules@.len(),
                decreases rules@.len() - ri,
            {
                let rule = &rules[ri];
                if fib_rule_matches(rule, 2 /* AF_INET */, dst, 0, fwmark, uid, oif) {
                    if rule.action == FR_ACT_BLACKHOLE || rule.action == FR_ACT_UNREACHABLE || rule.action == FR_ACT_PROHIBIT {
                        return None;
                    }
                    if rule.action == FR_ACT_TO_TBL {
                        if rule.table == RT_TABLE_LOCAL {
                            if let Some(res) = self.resolve_local4(dst, oif) {
                                return Some(res);
                            }
                        } else if let Some(best) = select_best_route4_table(&rts, dst, oif, rule.table) {
                            let suppressed = rule.suppress_prefixlen >= 0 && (best.prefix as i32) <= rule.suppress_prefixlen;
                            if !suppressed {
                                if best.rtype >= 6 && best.rtype <= 9 {
                                    return None;
                                }
                                if let Some(res) = self.resolve_route4_entry(&best, dst) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
                ri += 1;
            }
        }
        if dst >> 28 == 0xe || dst == 0xffff_ffff {
            let i = if oif != 0 {
                let dev = self.by_index(oif)?;
                if !dev.up() { return None; }
                dev
            } else {
                let all = self.all();
                let mut picked: Option<Shared<Iface>> = None;
                let mut k: usize = 0;
                while k < all.len()
                    invariant k <= all.len(),
                    decreases all.len() - k,
                {
                    if all[k].up() && !all[k].is_loopback() && all[k].first_addr().is_some() {
                        picked = Some(all[k].clone());
                        break;
                    }
                    k += 1;
                }
                match picked {
                    Some(dev) => dev,
                    None => {
                        let lo = self.loopback();
                        if lo.up() { lo } else { return None; }
                    }
                }
            };
            let src = match i.first_addr() { Some(a) => a, None => 0 };
            return Some((i, dst, src));
        }
        None
    }

    /// fib_lookup(): (interface, next hop, source address) for `dst`.
    pub fn lookup_oif(&self, dst: u32, oif: u32) -> Option<(Shared<Iface>, u32, u32)> {
        self.lookup_oif_mark(dst, oif, 0, 0)
    }

    pub fn route_mtu(&self, dst: u32) -> Option<u32> {
        let base = if self.is_local(dst) {
            let lo = self.loopback();
            if lo.up() { lo.mtu.load() } else { return None }
        } else {
            let rts = self.routes();
            let best = select_best_route4(&rts, dst, 0)?;
            if best.rtype >= 6 && best.rtype <= 9 { return None; }
            let dev_mtu = match self.by_index(best.ifindex) { Some(i) => i.mtu.load(), None => 1500 };
            let rmtu = if best.mtu != 0 {
                best.mtu
            } else {
                match self.best_route_metrics(dst as u128, true) { Some(m) => m.mtu, None => 0 }
            };
            if rmtu != 0 { min_u32(rmtu, dev_mtu) } else { dev_mtu }
        };
        Some(self.effective_pmtu(dst as u128, true, base))
    }

    // ---- IPv6 ----

    pub fn is_local6(&self, a: u128) -> bool {
        let all = self.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant ii <= all.len(),
            decreases all.len() - ii,
        {
            let i = &all[ii];
            if i.up() {
                let mut has_addr = false;
                {
                    let a6_g = i.addrs6.lock_irqsave();
                    let a6 = a6_g.borrow();
                    let a6_len = a6.len();
                    let mut k: usize = 0;
                    while k < a6_len
                        invariant k <= a6_len == a6@.len(),
                        decreases a6_len - k,
                    {
                        if a6[k].0 == a { has_addr = true; break; }
                        k += 1;
                    }
                }
                if has_addr {
                    let metas_g = i.addrs6_meta.lock_irqsave();
                    let metas = metas_g.borrow();
                    let m_len = metas.len();
                    let mut bad = false;
                    let mut mk: usize = 0;
                    while mk < m_len
                        invariant mk <= m_len == metas@.len(),
                        decreases m_len - mk,
                    {
                        let m = &metas[mk];
                        if m.addr == a && (m.flags & (super::ipv6::IFA_F_TENTATIVE | super::ipv6::IFA_F_DADFAILED)) != 0 {
                            bad = true;
                            break;
                        }
                        mk += 1;
                    }
                    if !bad { return true; }
                }
            }
            ii += 1;
        }
        false
    }

    pub fn routes6(&self) -> Vec<Route6> {
        let mut v: Vec<Route6> = Vec::new();
        let all = self.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant ii <= all.len(),
            decreases all.len() - ii,
        {
            let i = &all[ii];
            if i.up() {
                let is_lo = i.is_loopback();
                let a6_g = i.addrs6.lock_irqsave();
                let a6 = a6_g.borrow();
                let a6_len = a6.len();
                let mut ai: usize = 0;
                while ai < a6_len
                    invariant ai <= a6_len == a6@.len(),
                    decreases a6_len - ai,
                {
                    let (a, p) = a6[ai];
                    if is_lo {
                        v.push(Route6 { dst: a, prefix: 128, gw: 0, ifindex: i.index, metric: 0, proto: 2, mtu: 0, rtype: 1, table: RT_TABLE_MAIN });
                    } else {
                        v.push(Route6 { dst: a & mask6(p), prefix: p, gw: 0, ifindex: i.index, metric: 256, proto: 2, mtu: 0, rtype: 1, table: RT_TABLE_MAIN });
                    }
                    ai += 1;
                }
            }
            ii += 1;
        }
        let rts6_g = self.routes6.lock_irqsave();
        let rts6 = rts6_g.borrow();
        let r_len = rts6.len();
        let mut ri: usize = 0;
        while ri < r_len
            invariant ri <= r_len == rts6@.len(),
            decreases r_len - ri,
        {
            v.push(rts6[ri]);
            ri += 1;
        }
        v
    }

    pub fn add_route6_opts(&self, r: Route6, replace: bool, append: bool) -> Result<(), i32> {
        let mut g_lock = self.routes6.lock_irqsave();
        let g = g_lock.borrow_mut();
        if !append {
            let old = vfs::vops::mem_replace(g, Vec::new());
            let mut found = false;
            let mut k: usize = 0;
            while k < old.len()
                invariant k <= old.len(),
                decreases old.len() - k,
            {
                let mut x = old[k];
                if !found && x.table == r.table && x.dst == r.dst && x.prefix == r.prefix && x.metric == r.metric {
                    found = true;
                    if replace {
                        x = r;
                    }
                }
                g.push(x);
                k += 1;
            }
            if found {
                if replace && r.mtu != 0 {
                    self.route6_mtu_nonempty.store(true);
                    if r.ifindex == self.lo.index || r.dst == 1u128 {
                        self.lo_route_custom.store(true);
                    }
                }
                return if replace { Ok(()) } else { Err(vfs::errno::EEXIST) };
            }
        }
        if r.mtu != 0 {
            self.route6_mtu_nonempty.store(true);
            if r.ifindex == self.lo.index || r.dst == 1u128 {
                self.lo_route_custom.store(true);
            }
        }
        g.push(r);
        Ok(())
    }

    pub fn del_route6_match_metric_table(&self, dst: u128, prefix: u8, gw: u128, ifindex: u32, req_metric: u32, table: u32) -> Result<(), i32> {
        let eff_tbl = if table == 0 { RT_TABLE_MAIN } else { table };
        let mut g_lock = self.routes6.lock_irqsave();
        let g = g_lock.borrow_mut();
        let mut best_metric: Option<u32> = None;
        let mut k: usize = 0;
        while k < g.len()
            invariant k <= g@.len(),
            decreases g@.len() - k,
        {
            let x = g[k];
            let matches = x.table == eff_tbl
                && x.dst == dst
                && x.prefix == prefix
                && (gw == 0 || x.gw == gw)
                && (ifindex == 0 || x.ifindex == ifindex)
                && (req_metric == 0 || x.metric == req_metric);
            if matches {
                best_metric = match best_metric {
                    Some(cur) => if x.metric < cur { Some(x.metric) } else { Some(cur) },
                    None => Some(x.metric),
                };
            }
            k += 1;
        }
        let Some(target_metric) = best_metric else {
            return Err(super::ESRCH_);
        };
        let old = vfs::vops::mem_replace(g, Vec::new());
        let mut removed = false;
        let mut k: usize = 0;
        while k < old.len()
            invariant k <= old.len(),
            decreases old.len() - k,
        {
            let x = old[k];
            let matches = x.table == eff_tbl
                && x.dst == dst
                && x.prefix == prefix
                && x.metric == target_metric
                && (gw == 0 || x.gw == gw)
                && (ifindex == 0 || x.ifindex == ifindex);
            if matches && (gw == 0 || !removed) {
                removed = true;
            } else {
                g.push(x);
            }
            k += 1;
        }
        if removed { Ok(()) } else { Err(super::ESRCH_) }
    }

    pub fn del_route6_match_metric(&self, dst: u128, prefix: u8, gw: u128, ifindex: u32, req_metric: u32) -> Result<(), i32> {
        self.del_route6_match_metric_table(dst, prefix, gw, ifindex, req_metric, RT_TABLE_MAIN)
    }

    pub fn del_route6_match(&self, dst: u128, prefix: u8, gw: u128, ifindex: u32) -> Result<(), i32> {
        self.del_route6_match_metric(dst, prefix, gw, ifindex, 0)
    }

    fn resolve_local6(&self, dst: u128, oif: u32) -> Option<(Shared<Iface>, u128, u128)> {
        if dst == 1u128 && (oif == 0 || oif == 1) && self.lo.up() {
            if self.lo.has_lo6.load_relaxed() {
                return Some((self.lo.clone(), 1u128, 1u128));
            }
            let mut matched = false;
            {
                let a6_g = self.lo.addrs6.lock_irqsave();
                let a6 = a6_g.borrow();
                let a6_len = a6.len();
                let mut ai: usize = 0;
                while ai < a6_len
                    invariant ai <= a6_len == a6@.len(),
                    decreases a6_len - ai,
                {
                    if a6[ai].0 == 1u128 {
                        matched = true;
                        break;
                    }
                    ai += 1;
                }
            }
            self.lo.has_lo6.store(matched);
            if matched {
                return Some((self.lo.clone(), 1u128, 1u128));
            }
        }
        if self.is_local6(dst) && (oif == 0 || oif == 1) {
            let lo = self.loopback();
            if lo.up() { return Some((lo, dst, dst)); }
        }
        None
    }

    /// ip6_route_output(): (interface, next hop, source) for `dst` honoring FIB policy rules & RFC 6724.
    pub fn lookup6_mark(&self, dst: u128, oif: u32, fwmark: u32, uid: u32) -> Option<(Shared<Iface>, u128, u128)> {
        if !self.has_custom_rules.load_relaxed() {
            if let Some(res) = self.resolve_local6(dst, oif) {
                return Some(res);
            }
        }
        let lbls: Vec<(u128, u8, u32, u32)> = {
            let g_lock = self.addr_labels.lock_irqsave();
            let g = g_lock.borrow();
            let g_len = g.len();
            let mut out = Vec::new();
            let mut k: usize = 0;
            while k < g_len
                invariant k <= g_len == g@.len(),
                decreases g_len - k,
            {
                let e = &g[k];
                out.push((e.prefix, e.prefixlen, e.ifindex, e.label));
                k += 1;
            }
            out
        };
        let scoped = is_link_local6(dst) || is_multicast6(dst);
        if scoped && !self.has_custom_rules.load_relaxed() {
            let i = if oif != 0 {
                self.by_index(oif)?
            } else {
                let all = self.all();
                let mut picked: Option<Shared<Iface>> = None;
                let mut k: usize = 0;
                while k < all.len()
                    invariant k <= all.len(),
                    decreases all.len() - k,
                {
                    if all[k].up() && !all[k].is_loopback() && !all[k].addrs6.lock_irqsave().is_empty() {
                        picked = Some(all[k].clone());
                        break;
                    }
                    k += 1;
                }
                match picked {
                    Some(dev) => dev,
                    None => {
                        let lo = self.loopback();
                        if lo.up() { lo } else { return None; }
                    }
                }
            };
            if !i.up() { return None; }
            let is_ll = is_link_local6(dst) || ((dst >> 112) & 0xff0f) == 0xff02;
            let src = pick_src6_dst(&lbls, dst, &i, is_ll)?;
            return Some((i, dst, src));
        }
        let rts = self.routes6();
        let mut cands: Vec<Route6> = Vec::new();
        let mut k: usize = 0;
        while k < rts.len()
            invariant k <= rts.len(),
            decreases rts.len() - k,
        {
            if rts[k].rtype >= 6 || rts[k].ifindex != 1 {
                cands.push(rts[k]);
            }
            k += 1;
        }
        if !self.has_custom_rules.load_relaxed() {
            let best = select_best_route6(&cands, dst, oif)?;
            if best.rtype >= 6 && best.rtype <= 9 { return None; }
            let i = self.by_index(best.ifindex)?;
            if !i.up() { return None; }
            let src = pick_src6_dst(&lbls, dst, &i, false)?;
            return Some((i, if best.gw != 0 { best.gw } else { dst }, src));
        }
        let rules = self.fib_rules_snapshot();
        let mut ri: usize = 0;
        while ri < rules.len()
            invariant 0 <= ri <= rules@.len(),
            decreases rules@.len() - ri,
        {
            let rule = &rules[ri];
            if fib_rule_matches(rule, 10 /* AF_INET6 */, 0, dst, fwmark, uid, oif) {
                if rule.action == FR_ACT_BLACKHOLE || rule.action == FR_ACT_UNREACHABLE || rule.action == FR_ACT_PROHIBIT {
                    return None;
                }
                if rule.action == FR_ACT_TO_TBL {
                    if rule.table == RT_TABLE_LOCAL {
                        if let Some(res) = self.resolve_local6(dst, oif) {
                            return Some(res);
                        }
                    } else if let Some(best) = select_best_route6_table(&cands, dst, oif, rule.table) {
                        let suppressed = rule.suppress_prefixlen >= 0 && (best.prefix as i32) <= rule.suppress_prefixlen;
                        if !suppressed {
                            if best.rtype >= 6 && best.rtype <= 9 {
                                return None;
                            }
                            let i = self.by_index(best.ifindex)?;
                            if !i.up() { return None; }
                            let src = pick_src6_dst(&lbls, dst, &i, false)?;
                            return Some((i, if best.gw != 0 { best.gw } else { dst }, src));
                        }
                    }
                }
            }
            ri += 1;
        }
        None
    }

    /// ip6_route_output(): (interface, next hop, source) for `dst` using RFC 6724 addrlabel selection.
    pub fn lookup6(&self, dst: u128, oif: u32) -> Option<(Shared<Iface>, u128, u128)> {
        self.lookup6_mark(dst, oif, 0, 0)
    }

    pub fn route_mtu6(&self, dst: u128, oif: u32) -> Option<u32> {
        let base = if self.is_local6(dst) {
            let lo = self.loopback();
            if lo.up() { lo.mtu.load() } else { return None }
        } else if is_link_local6(dst) || is_multicast6(dst) {
            let (i, _, _) = self.lookup6(dst, oif)?;
            i.mtu.load()
        } else {
            let rts = self.routes6();
            let mut cands: Vec<Route6> = Vec::new();
            let mut k: usize = 0;
            while k < rts.len()
                invariant k <= rts.len(),
                decreases rts.len() - k,
            {
                let r = rts[k];
                let keep = r.rtype >= 6 || match self.by_index(r.ifindex) {
                    Some(i) => !i.is_loopback(),
                    None => false,
                };
                if keep { cands.push(r); }
                k += 1;
            }
            let best = select_best_route6(&cands, dst, oif)?;
            if best.rtype >= 6 && best.rtype <= 9 { return None; }
            let dev_mtu = match self.by_index(best.ifindex) { Some(i) => i.mtu.load(), None => 1500 };
            if best.mtu != 0 { min_u32(best.mtu, dev_mtu) } else { dev_mtu }
        };
        Some(self.effective_pmtu(dst, false, base))
    }
}

// ---- the initial namespace ------------------------------------------------------------

exec static INIT_CLASS: LockClass = LockClass::new("init_net");
exec static INIT: SpinLock<Option<Shared<NetNs>>> = SpinLock::new(&INIT_CLASS, None);
exec static ALL_NETNS: SpinLock<Vec<WeakShared<NetNs>>> = SpinLock::new(&ALL_NETNS_CLASS, Vec::new());
exec static PINNED_NETNS: SpinLock<Vec<Shared<NetNs>>> = SpinLock::new(&ALL_NETNS_CLASS, Vec::new());

fn register_netns(n: &Shared<NetNs>) {
    let mut g_lock = ALL_NETNS.lock_irqsave();
    let g = g_lock.borrow_mut();
    let mut old = vfs::vops::mem_replace(g, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        decreases old@.len(),
    {
        if let Some(w) = old.pop() { rev.push(w); }
    }
    while !rev.is_empty()
        decreases rev@.len(),
    {
        if let Some(w) = rev.pop() {
            if w.strong_count() > 0 { g.push(w); }
        }
    }
    g.push(Shared::downgrade(n));
}

pub fn all_netns() -> Vec<Shared<NetNs>> {
    let mut g_lock = ALL_NETNS.lock_irqsave();
    let g = g_lock.borrow_mut();
    let mut out: Vec<Shared<NetNs>> = Vec::new();
    let mut k: usize = 0;
    while k < g.len()
        invariant k <= g.len(),
        decreases g.len() - k,
    {
        if let Some(n) = g[k].upgrade() {
            out.push(n);
        }
        k += 1;
    }
    if out.len() != g.len() {
        g.clear();
        k = 0;
        while k < out.len()
            invariant k <= out.len(),
            decreases out.len() - k,
        {
            g.push(Shared::downgrade(&out[k]));
            k += 1;
        }
    }
    out
}

pub fn net_by_id(id: u32) -> Option<Shared<NetNs>> {
    if id == 0 { return Some(init_ns()); }
    let all = all_netns();
    let mut k: usize = 0;
    while k < all.len()
        invariant k <= all.len(),
        decreases all.len() - k,
    {
        if all[k].id == id { return Some(all[k].clone()); }
        k += 1;
    }
    None
}

pub fn pin_netns(n: &Shared<NetNs>) {
    if n.id == 0 { return; }
    let mut g_lock = PINNED_NETNS.lock_irqsave();
    let g = g_lock.borrow_mut();
    let mut k: usize = 0;
    while k < g.len()
        invariant k <= g.len(),
        decreases g.len() - k,
    {
        if g[k].id == n.id { return; }
        k += 1;
    }
    if g.len() >= 64 {
        let mut old = vfs::vops::mem_replace(g, Vec::new());
        let mut rev = Vec::new();
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(x) = old.pop() { rev.push(x); }
        }
        let _ = rev.pop();
        while !rev.is_empty()
            decreases rev@.len(),
        {
            if let Some(x) = rev.pop() { g.push(x); }
        }
    }
    g.push(n.clone());
}

fn default_addr_labels() -> Vec<AddrLabelEntry> {
    let mut v = Vec::new();
    v.push(AddrLabelEntry { prefix: 0x0000_0000_0000_0000_0000_0000_0000_0001, prefixlen: 128, ifindex: 0, label: 0 });
    v.push(AddrLabelEntry { prefix: 0x2002_0000_0000_0000_0000_0000_0000_0000, prefixlen: 16, ifindex: 0, label: 2 });
    v.push(AddrLabelEntry { prefix: 0x0000_0000_0000_0000_0000_0000_0000_0000, prefixlen: 96, ifindex: 0, label: 3 });
    v.push(AddrLabelEntry { prefix: 0x0000_0000_0000_0000_0000_ffff_0000_0000, prefixlen: 96, ifindex: 0, label: 4 });
    v.push(AddrLabelEntry { prefix: 0x2001_0000_0000_0000_0000_0000_0000_0000, prefixlen: 32, ifindex: 0, label: 5 });
    v.push(AddrLabelEntry { prefix: 0xfc00_0000_0000_0000_0000_0000_0000_0000, prefixlen: 7, ifindex: 0, label: 6 });
    v.push(AddrLabelEntry { prefix: 0x3ffe_0000_0000_0000_0000_0000_0000_0000, prefixlen: 16, ifindex: 0, label: 12 });
    v.push(AddrLabelEntry { prefix: 0xfec0_0000_0000_0000_0000_0000_0000_0000, prefixlen: 10, ifindex: 0, label: 11 });
    v.push(AddrLabelEntry { prefix: 0x2001_0010_0000_0000_0000_0000_0000_0000, prefixlen: 28, ifindex: 0, label: 7 });
    v.push(AddrLabelEntry { prefix: 0, prefixlen: 0, ifindex: 0, label: 1 });
    v
}

/// init_net: lo up (127.0.0.1/8 and ::1, as the kernel brings it up at boot).
pub fn init_net(owner: Arc<UserNs>) -> Shared<NetNs> {
    let mut g_lock = INIT.lock_irqsave();
    let g = g_lock.borrow_mut();
    if let Some(n) = g.as_ref() { return n.clone(); }
    let (slot, me) = Shared::new_slot();
    let lo = new_lo(&me, 0, true);
    let mut init_ifaces = Vec::new();
    init_ifaces.push(lo.clone());
    let n = slot.finish(NetNs {
        id: 0,
        owner,
        lo,
        ifaces: SpinLock::new(&IF_CLASS, init_ifaces),
        routes: SpinLock::new(&RT_CLASS, Vec::new()),
        routes6: SpinLock::new(&RT6_CLASS, Vec::new()),
        devconf: SpinLock::new(&DEVCONF_CLASS, BTreeMap::new()),
        devconf6: SpinLock::new(&DEVCONF6_CLASS, BTreeMap::new()),
        neigh4: SpinLock::new(&NEIGH4_CLASS, BTreeMap::new()),
        neigh6: SpinLock::new(&NEIGH6_CLASS, BTreeMap::new()),
        arp: SpinLock::new(&ARP_CLASS, BTreeMap::new()),
        nd: SpinLock::new(&ND_CLASS, BTreeMap::new()),
        pmtu4: SpinLock::new(&ARP_CLASS, BTreeMap::new()),
        pmtu6: SpinLock::new(&ND_CLASS, BTreeMap::new()),
        pmtu4_nonempty: AtomicBoolCell::new(false),
        pmtu6_nonempty: AtomicBoolCell::new(false),
        nexthops: SpinLock::new(&NEXTHOPS_CLASS, Vec::new()),
        tcp_metrics: SpinLock::new(&ND_CLASS, BTreeMap::new()),
        route_metrics: SpinLock::new(&RT_METRICS_CLASS, BTreeMap::new()),
        route_metrics_nonempty: AtomicBoolCell::new(false),
        route_mtu_nonempty: AtomicBoolCell::new(false),
        route6_mtu_nonempty: AtomicBoolCell::new(false),
        lo_route_custom: AtomicBoolCell::new(false),
        addr_labels: SpinLock::new(&RT6_CLASS, default_addr_labels()),
        flowlabels: SpinLock::new(&ND_CLASS, Vec::new()),
        ioam_namespaces: SpinLock::new(&ND_CLASS, Vec::new()),
        ioam_schemas: SpinLock::new(&ND_CLASS, Vec::new()),
        seg6_tunsrc4: AtomicU32Cell::new(0),
        seg6_tunsrc6: SpinLock::new(&ND_CLASS, 0),
        br_mcast_stats: SpinLock::new(&ND_CLASS, BTreeMap::new()),
        stable_secret: SpinLock::new(&ND_CLASS, BTreeMap::new()),
        tcp_allowed_cc: AtomicU8Cell::new(3),
        ioam6_id: AtomicU32Cell::new(0xffff),
        ioam6_id_wide: AtomicU64Cell::new(0xffff_ffff_ffff_ffff),
        peer_last_seen: SpinLock::new(&ND_CLASS, BTreeMap::new()),
        route_nhids: SpinLock::new(&RT_NHIDS_CLASS, BTreeMap::new()),
        extra_sysctls: SpinLock::new(&ND_CLASS, BTreeMap::new()),
        snmp: SnmpCounters::new(),
        nsids: SpinLock::new(&NSID_CLASS, BTreeMap::new()),
        next_nsid: AtomicU32Cell::new(0),
        sysctl: NetSysctl::default(),
        fib_rules: SpinLock::new(&FIB_RULES_CLASS, default_fib_rules()),
        has_custom_rules: AtomicBoolCell::new(false),
        xtables: SpinLock::new(&XTABLES_CLASS, None),
        tw_count: AtomicUsizeCell::new(0),
    });
    register_netns(&n);
    *g = Some(n.clone());
    n
}

pub fn init_ns() -> Shared<NetNs> { crate::nsproxy::NsProxy::init().net }

fn virtio_wakeup_cb(_idx: u32) {
    crate::anon::global_poll_hub().notify();
}

struct VirtioWakeupHookImpl;
impl crate::virtio_net::VirtioWakeupHook for VirtioWakeupHookImpl {
    fn wake(&self, idx: u32) { virtio_wakeup_cb(idx); }
}
exec static VIRTIO_WAKEUP_HOOK: VirtioWakeupHookImpl = VirtioWakeupHookImpl;

/// Register whatever ethernet devices the probe found in the initial
/// namespace, down and unaddressed.
#[verifier::exec_allows_no_decreases_clause]
pub fn init() {
    let n = init_ns();
    let me = Shared::downgrade(&n);
    let mut devs = crate::virtio_net::devices();
    let count: u32 = if devs.len() > (u32::MAX as usize) - 2 {
        u32::MAX - 2
    } else {
        devs.len() as u32
    };
    let mut rev = Vec::new();
    while !devs.is_empty() {
        if let Some(d) = devs.pop() { rev.push(d); }
    }
    let mut v_lock = n.ifaces.lock_irqsave();
    let v = v_lock.borrow_mut();
    let mut k: u32 = 0;
    while !rev.is_empty() && k < count
        invariant k <= count <= u32::MAX - 2,
        decreases rev.len(),
    {
        if let Some(d) = rev.pop() {
            let idx = 2 + k;
            d.ifindex.store(idx);
            let mut name = String::from("eth");
            vfs::vops::push_dec_u64(&mut name, k as u64);
            let mac = d.mac;
            let mtu = d.mtu;
            v.push(make_iface(
                idx,
                0,
                me.clone(),
                name,
                mac,
                mtu,
                IFF_BROADCAST | IFF_MULTICAST,
                LinkKind::Virtio,
                "pfifo_fast",
                Some(d),
            ));
            k += 1;
        }
    }
    let has_sit0 = super::ip::sit_active();
    let target = if has_sit0 {
        let sidx = 2u32.saturating_add(k);
        v.push(new_sit0(&me, 0, sidx));
        count.saturating_add(3)
    } else {
        count.saturating_add(2)
    };
    loop {
        let cur = NEXT_IFINDEX.load();
        if cur >= target { break; }
        if NEXT_IFINDEX.compare_exchange(cur, target).is_ok() { break; }
    }
    vfs::vops::drop_val(v_lock);
    crate::virtio_net::register_wakeup_hook(&VIRTIO_WAKEUP_HOOK);
}

/// The initial namespace's interfaces (sysfs lists these).
pub fn all() -> Vec<Shared<Iface>> { init_ns().all() }

} // verus!
