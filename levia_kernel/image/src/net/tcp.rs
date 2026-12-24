// SPDX-License-Identifier: Apache-2.0
//! TCP for both families: net/ipv4/tcp*.c and net/ipv6/tcp_ipv6.c, much
//! reduced. The RFC 793 state machine with active and passive open,
//! retransmission with exponential backoff (go-back-N from the first
//! unacknowledged byte), out-of-order segments held until the gap fills,
//! FIN and RST, TIME_WAIT (1 s here), the MSS option, and window updates
//! when the reader makes room. No window scaling, SACK, timestamps or
//! congestion control (bug M7-2): the peer's window is the only limit,
//! which is what QEMU's slirp needs.
//!
//! A connection lives in the table by its namespace and 4-tuple, holding
//! itself alive after its file is closed until the close handshake ends.
//! Addresses are inet's: an AF_INET6 listener on the wildcard takes IPv4
//! peers too, as v4-mapped ones (tcp_v6_syn_recv_sock()).
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use super::inet::{self, Addr, IpOpts, Ipv6Opts};
use super::ip;
use super::ns::NetNs;
use super::*;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU16Cell, AtomicU32Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::mutex::{Mutex, TrueInv};
use sync::shared::{Shared, WeakShared};
use sync::spin::{LockInv, SpinLock};

pub use image_net::tcp::*;

verus! {

// ---- Live /sys/module/tcp_cubic/parameters & Congestion Control Registry ----------------

pub exec static CUBIC_NON_RESTRICTED: AtomicBoolCell = AtomicBoolCell::new(true);
exec static CUBIC_FAST_CONVERGENCE: AtomicI32Cell = AtomicI32Cell::new(1);
exec static CUBIC_BETA: AtomicI32Cell = AtomicI32Cell::new(717);
exec static CUBIC_INITIAL_SSTHRESH: AtomicI32Cell = AtomicI32Cell::new(0);
exec static CUBIC_BIC_SCALE: AtomicI32Cell = AtomicI32Cell::new(41);
exec static CUBIC_TCP_FRIENDLINESS: AtomicI32Cell = AtomicI32Cell::new(1);
exec static CUBIC_HYSTART: AtomicI32Cell = AtomicI32Cell::new(1);
exec static CUBIC_HYSTART_DETECT: AtomicI32Cell = AtomicI32Cell::new(3);
exec static CUBIC_HYSTART_LOW_WINDOW: AtomicI32Cell = AtomicI32Cell::new(16);
exec static CUBIC_HYSTART_ACK_DELTA_US: AtomicI32Cell = AtomicI32Cell::new(2000);

fn live_cubic_cfg() -> CubicParams {
    CubicParams {
        fast_convergence: CUBIC_FAST_CONVERGENCE.load(),
        beta: CUBIC_BETA.load(),
        initial_ssthresh: CUBIC_INITIAL_SSTHRESH.load(),
        bic_scale: CUBIC_BIC_SCALE.load(),
        tcp_friendliness: CUBIC_TCP_FRIENDLINESS.load(),
        hystart: CUBIC_HYSTART.load(),
        hystart_detect: CUBIC_HYSTART_DETECT.load(),
        hystart_low_window: CUBIC_HYSTART_LOW_WINDOW.load(),
        hystart_ack_delta_us: CUBIC_HYSTART_ACK_DELTA_US.load(),
    }
}

pub fn cubic_param_read(name: &str) -> Option<String> {
    let nb = name.as_bytes();
    let v = if vfs::vops::bytes_eq(nb, b"fast_convergence") {
        CUBIC_FAST_CONVERGENCE.load()
    } else if vfs::vops::bytes_eq(nb, b"beta") {
        CUBIC_BETA.load()
    } else if vfs::vops::bytes_eq(nb, b"initial_ssthresh") {
        CUBIC_INITIAL_SSTHRESH.load()
    } else if vfs::vops::bytes_eq(nb, b"bic_scale") {
        CUBIC_BIC_SCALE.load()
    } else if vfs::vops::bytes_eq(nb, b"tcp_friendliness") {
        CUBIC_TCP_FRIENDLINESS.load()
    } else if vfs::vops::bytes_eq(nb, b"hystart") {
        CUBIC_HYSTART.load()
    } else if vfs::vops::bytes_eq(nb, b"hystart_detect") {
        CUBIC_HYSTART_DETECT.load()
    } else if vfs::vops::bytes_eq(nb, b"hystart_low_window") {
        CUBIC_HYSTART_LOW_WINDOW.load()
    } else if vfs::vops::bytes_eq(nb, b"hystart_ack_delta_us") {
        CUBIC_HYSTART_ACK_DELTA_US.load()
    } else {
        return None;
    };
    let mut s = String::new();
    vfs::vops::push_dec_i64(&mut s, v as i64);
    s.push('\n');
    Some(s)
}

pub fn cubic_param_write(name: &str, data: &[u8]) -> Result<usize, i32> {
    let nb = name.as_bytes();
    if vfs::vops::bytes_eq(nb, b"bic_scale") {
        return Err(EACCES);
    }
    if !vfs::vops::is_valid_utf8(data) {
        return Err(EINVAL);
    }
    let trimmed = vfs::vops::bytes_trim(data);
    let v64 = match vfs::vops::parse_i64_dec(trimmed) {
        Some(n) => {
            if n < (i32::MIN as i64) || n > (i32::MAX as i64) {
                return Err(EINVAL);
            }
            n
        }
        None => return Err(EINVAL),
    };
    let v = v64 as i32;
    if vfs::vops::bytes_eq(nb, b"fast_convergence") {
        CUBIC_FAST_CONVERGENCE.store(v);
    } else if vfs::vops::bytes_eq(nb, b"beta") {
        CUBIC_BETA.store(v);
    } else if vfs::vops::bytes_eq(nb, b"initial_ssthresh") {
        CUBIC_INITIAL_SSTHRESH.store(v);
    } else if vfs::vops::bytes_eq(nb, b"tcp_friendliness") {
        CUBIC_TCP_FRIENDLINESS.store(v);
    } else if vfs::vops::bytes_eq(nb, b"hystart") {
        CUBIC_HYSTART.store(v);
    } else if vfs::vops::bytes_eq(nb, b"hystart_detect") {
        CUBIC_HYSTART_DETECT.store(v);
    } else if vfs::vops::bytes_eq(nb, b"hystart_low_window") {
        CUBIC_HYSTART_LOW_WINDOW.store(v);
    } else if vfs::vops::bytes_eq(nb, b"hystart_ack_delta_us") {
        CUBIC_HYSTART_ACK_DELTA_US.store(v);
    } else {
        return Err(ENOENT);
    }
    Ok(data.len())
}

// ---- Global TCP Metrics Hash Chain Cache (net/ipv4/tcp_metrics.c) ----------------------

#[derive(Clone)]
pub struct TcpMetricBlock {
    pub net_id: u32,
    pub is_v4: bool,
    pub saddr: u128,
    pub daddr: u128,
    pub stamp_ns: u64,
    pub locks: u32,
    pub vals: [u32; 5], // 0:rtt_raw_us, 1:rttvar_raw_us, 2:ssthresh, 3:cwnd, 4:reordering
    pub rto_min_ms: u32,
    pub fo_mss: u16,
    pub fo_syn_drops: u16,
    pub fo_syn_drop_ns: u64,
    pub fo_cookie: Vec<u8>,
}

struct TcpMetricsTable {
    nchains: usize,
    chains: BTreeMap<usize, VecDeque<TcpMetricBlock>>,
}

exec static TCPM_CLASS: LockClass = LockClass::new("tcp_metrics_hash");
exec static TCPM_TABLE: SpinLock<TcpMetricsTable> = SpinLock::new(&TCPM_CLASS, TcpMetricsTable { nchains: 0, chains: BTreeMap::new() });
exec static TCPM_CFG_ENTRIES: AtomicUsizeCell = AtomicUsizeCell::new(2048);
exec static TCPM_MIX: AtomicU32Cell = AtomicU32Cell::new(0);
exec static TCPM_NONEMPTY: sync::hooks::AtomicBoolCell = sync::hooks::AtomicBoolCell::new(false);

fn tcpm_mix() -> u32 {
    let m = TCPM_MIX.load();
    if m != 0 {
        return m;
    }
    let mut b = [0u8; 4];
    crate::random::fill(&mut b);
    let r = vfs::vops::u32_from_le(b) | 1;
    let _ = TCPM_MIX.compare_exchange(0, r);
    TCPM_MIX.load()
}

pub fn boot_tcpmhash_entries(cmdline: &str) {
    if let Some(n) = tcpm_parse_hash_entries(cmdline.as_bytes()) {
        let clamped = min_usize(max_usize(n, 1), 65536);
        TCPM_CFG_ENTRIES.store(clamped);
    }
}

fn retain_chain_not_net_id(ch: &mut VecDeque<TcpMetricBlock>, net_id: u32) {
    let mut old = vfs::vops::mem_replace(ch, VecDeque::new());
    while old.len() != 0
        decreases old@.len(),
    {
        if let Some(b) = old.pop_front() {
            if b.net_id != net_id {
                ch.push_back(b);
            }
        }
    }
}

fn tcpm_matches(b: &TcpMetricBlock, net_id: u32, dv4: bool, da: u128, saddr: Option<(bool, u128)>) -> bool {
    if b.net_id != net_id || b.is_v4 != dv4 || b.daddr != da {
        return false;
    }
    match saddr {
        Some((sv4, sa)) => b.is_v4 == sv4 && b.saddr == sa,
        None => true,
    }
}

fn flush_all_chains_for_ns(chains: &mut BTreeMap<usize, VecDeque<TcpMetricBlock>>, net_id: u32) {
    let keys = vfs::vops::btree_keys(chains);
    let mut k = 0usize;
    while k < keys.len()
        invariant
            k <= keys@.len(),
        decreases keys@.len() - k,
    {
        if let Some(ch) = chains.get_mut(&keys[k]) {
            retain_chain_not_net_id(ch, net_id);
        }
        k += 1;
    }
}

pub fn flush_metrics_ns(net_id: u32) {
    let mut tbl = TCPM_TABLE.lock_irqsave();
    flush_all_chains_for_ns(&mut tbl.borrow_mut().chains, net_id);
}

pub fn metrics_query(
    net_id: u32,
    is_del: bool,
    daddr: Option<(bool, u128)>,
    saddr: Option<(bool, u128)>,
) -> Result<Vec<TcpMetricBlock>, i32> {
    let mut tbl = TCPM_TABLE.lock_irqsave();
    let tblref = tbl.borrow_mut();
    if tblref.nchains == 0 {
        if daddr.is_some() {
            return Err(ESRCH);
        } else {
            return Ok(Vec::new());
        }
    }
    if is_del {
        let Some((dv4, da)) = daddr else {
            flush_all_chains_for_ns(&mut tblref.chains, net_id);
            return Ok(Vec::new());
        };
        let nchains = tblref.nchains;
        let idx = tcp_metric_hash_idx(net_id, da, nchains, tcpm_mix());
        let Some(ch) = tblref.chains.get_mut(&idx) else {
            return Err(ESRCH);
        };
        let mut removed = false;
        let mut old = vfs::vops::mem_replace(ch, VecDeque::new());
        while old.len() != 0
            decreases old@.len(),
        {
            if let Some(b) = old.pop_front() {
                if tcpm_matches(&b, net_id, dv4, da, saddr) {
                    removed = true;
                } else {
                    ch.push_back(b);
                }
            }
        }
        return if removed { Ok(Vec::new()) } else { Err(ESRCH) };
    }
    if let Some((dv4, da)) = daddr {
        let idx = tcp_metric_hash_idx(net_id, da, tblref.nchains, tcpm_mix());
        if let Some(ch) = tblref.chains.get(&idx) {
            let mut ci: usize = 0;
            while ci < ch.len()
                invariant ci <= ch@.len(),
                decreases ch@.len() - ci,
            {
                let b = &ch[ci];
                if tcpm_matches(b, net_id, dv4, da, saddr) {
                    let mut res = Vec::new();
                    res.push(b.clone());
                    return Ok(res);
                }
                ci += 1;
            }
        }
        return Err(ESRCH);
    }
    let mut out = Vec::new();
    let ckeys = vfs::vops::btree_keys(&tblref.chains);
    let mut cki: usize = 0;
    while cki < ckeys.len()
        invariant cki <= ckeys@.len(),
        decreases ckeys@.len() - cki,
    {
        if let Some(ch) = tblref.chains.get(&ckeys[cki]) {
            let mut bi: usize = 0;
            while bi < ch.len()
                invariant bi <= ch@.len(),
                decreases ch@.len() - bi,
            {
                let b = &ch[bi];
                if b.net_id == net_id {
                    out.push(b.clone());
                }
                bi += 1;
            }
        }
        cki += 1;
    }
    Ok(out)
}

fn tcpm_suck_dst(tm: &mut TcpMetricBlock, rm: Option<iface::RouteMetrics>, now: u64) {
    tm.stamp_ns = now;
    if let Some(m) = rm {
        let mut lk = 0u32;
        if (m.locks & (1 << 4)) != 0 { lk |= 1 << 0; } // RTT
        if (m.locks & (1 << 5)) != 0 { lk |= 1 << 1; } // RTTVAR
        if (m.locks & (1 << 6)) != 0 { lk |= 1 << 2; } // SSTHRESH
        if (m.locks & (1 << 7)) != 0 { lk |= 1 << 3; } // CWND
        if (m.locks & (1 << 9)) != 0 { lk |= 1 << 4; } // REORDERING
        tm.locks = lk;
        tm.vals[0] = m.rtt.saturating_mul(1000);
        tm.vals[1] = m.rttvar.saturating_mul(1000);
        tm.vals[2] = m.ssthresh;
        tm.vals[3] = m.cwnd;
        tm.vals[4] = m.reordering;
        tm.rto_min_ms = m.rto_min;
    }
}

fn tcp_init_metrics(t: &mut Tcb)
    requires
        old(t).core.inv(),
    ensures
        final(t).core.inv(),
{
    let now = crate::time::now_ns();
    let is_v4 = inet::is_v4(t.core.rip);
    let rm = t.net.best_route_metrics(t.core.rip, is_v4);
    if let Some(m) = rm {
        if let Some((locked, algo)) = m.cc_algo {
            t.core.set_cong_algo(algo);
            t.ca_locked = locked;
        }
    }
    let (da, sa) = if is_v4 { (inet::v4_of(t.core.rip) as u128, inet::v4_of(t.core.lip) as u128) } else { (t.core.rip, t.core.lip) };
    let no_ss = t.net.sysctl.tcp_no_ssthresh_metrics_save.load() != 0;
    let cached = if !TCPM_NONEMPTY.load_relaxed() {
        None
    } else {
        let tbl = TCPM_TABLE.lock_irqsave();
        let tblref = tbl.borrow();
        let mut hit: Option<TcpMetricBlock> = None;
        if tblref.nchains > 0 {
            let idx = tcp_metric_hash_idx(t.net.id, da, tblref.nchains, tcpm_mix());
            if let Some(ch) = tblref.chains.get(&idx) {
                let mut bi: usize = 0;
                while bi < ch.len()
                    invariant bi <= ch@.len(),
                    decreases ch@.len() - bi,
                {
                    let b = &ch[bi];
                    if tcpm_matches(b, t.net.id, is_v4, da, Some((is_v4, sa))) {
                        hit = Some(b.clone());
                        break;
                    }
                    bi += 1;
                }
            }
        }
        vfs::vops::drop_val(tbl);
        hit
    };
    if let Some(ref b) = cached {
        let expired = now.saturating_sub(b.stamp_ns) > 3600_000_000_000;
        if !expired {
            let cw_locked = (b.locks & (1 << 3)) != 0;
            t.core.apply_init_metrics(b.vals[0], b.vals[3], cw_locked, b.vals[2], !no_ss, b.vals[4], b.rto_min_ms);
            return;
        }
    }
    if let Some(m) = rm {
        let cw_locked = (m.locks & (1 << 7)) != 0;
        t.core.apply_init_metrics(m.rtt.saturating_mul(1000), m.cwnd, cw_locked, m.ssthresh, !no_ss, m.reordering, m.rto_min);
    }
}

fn pop_matching_tcpm_block(
    chain: &mut VecDeque<TcpMetricBlock>,
    net_id: u32,
    is_v4: bool,
    da: u128,
    sa: u128,
) -> Option<TcpMetricBlock> {
    let mut old = vfs::vops::mem_replace(chain, VecDeque::new());
    let mut hit: Option<TcpMetricBlock> = None;
    while old.len() != 0
        decreases old@.len(),
    {
        if let Some(b) = old.pop_front() {
            if hit.is_none() && tcpm_matches(&b, net_id, is_v4, da, Some((is_v4, sa))) {
                hit = Some(b);
            } else {
                chain.push_back(b);
            }
        }
    }
    hit
}

fn evict_oldest_if_full(chain: &mut VecDeque<TcpMetricBlock>) {
    if chain.len() < 6 {
        return;
    }
    let mut oldest_ts = u64::MAX;
    let mut oldest_idx = 0usize;
    let mut idx = 0usize;
    while idx < chain.len()
        invariant idx <= chain@.len(),
        decreases chain@.len() - idx,
    {
        let b = &chain[idx];
        if idx == 0 || b.stamp_ns < oldest_ts {
            oldest_ts = b.stamp_ns;
            oldest_idx = idx;
        }
        idx += 1;
    }
    let mut old = vfs::vops::mem_replace(chain, VecDeque::new());
    let _old_len = old.len();
    let mut k = 0usize;
    while old.len() != 0
        invariant
            k + old@.len() == _old_len,
        decreases old@.len(),
    {
        if let Some(b) = old.pop_front() {
            if k != oldest_idx {
                chain.push_back(b);
            }
            k += 1;
        }
    }
}

fn tcp_update_metrics(t: &Tcb, cookie_upd: Option<(u16, &[u8])>)
    requires
        t.core.inv(),
{
    if !t.core.was_connected || inet::is_any(t.core.rip) {
        return;
    }
    if t.net.sysctl.tcp_no_metrics_save.load() != 0 && cookie_upd.is_none() {
        return;
    }
    let now = crate::time::now_ns();
    let is_v4 = inet::is_v4(t.core.rip);
    let (da, sa) = if is_v4 { (inet::v4_of(t.core.rip) as u128, inet::v4_of(t.core.lip) as u128) } else { (t.core.rip, t.core.lip) };
    let rm = t.net.best_route_metrics(t.core.rip, is_v4);
    let no_save = t.net.sysctl.tcp_no_metrics_save.load() != 0;
    let no_ss = t.net.sysctl.tcp_no_ssthresh_metrics_save.load() != 0;
    let (sr_raw, rv_raw, ss, cw, reord, ca_st) = t.core.metrics_snapshot();
    TCPM_NONEMPTY.store(true);
    let mut tbl = TCPM_TABLE.lock_irqsave();
    let tblref = tbl.borrow_mut();
    if tblref.nchains == 0 {
        tblref.nchains = max_usize(TCPM_CFG_ENTRIES.load(), 1);
    }
    let nchains = tblref.nchains;
    let idx = tcp_metric_hash_idx(t.net.id, da, nchains, tcpm_mix());
    if !tblref.chains.contains_key(&idx) {
        tblref.chains.insert(idx, VecDeque::new());
    }
    let Some(chain) = tblref.chains.get_mut(&idx) else { return; };
    let mut tm = match pop_matching_tcpm_block(chain, t.net.id, is_v4, da, sa) {
        Some(mut entry) => {
            if now.saturating_sub(entry.stamp_ns) > 3600_000_000_000 {
                tcpm_suck_dst(&mut entry, rm, now);
            }
            entry
        }
        None => {
            evict_oldest_if_full(chain);
            let mut blk = TcpMetricBlock {
                net_id: t.net.id,
                is_v4,
                saddr: sa,
                daddr: da,
                stamp_ns: now,
                locks: 0,
                vals: [0; 5],
                rto_min_ms: 0,
                fo_mss: 0,
                fo_syn_drops: 0,
                fo_syn_drop_ns: 0,
                fo_cookie: Vec::new(),
            };
            tcpm_suck_dst(&mut blk, rm, now);
            blk
        }
    };
    if let Some((mss, ck)) = cookie_upd {
        if mss > 0 {
            tm.fo_mss = mss;
        }
        if !ck.is_empty() {
            tm.fo_cookie = vfs::vops::vec_from_slice(ck);
        }
    }
    if !no_save {
        if sr_raw > 0 {
            if (tm.locks & (1 << 0)) == 0 {
                let cur = tm.vals[0];
                tm.vals[0] = if cur == 0 || cur <= sr_raw {
                    sr_raw
                } else {
                    let d = cur - sr_raw;
                    let s = d >> 3u32;
                    proof {
                        assert(s <= d) by (bit_vector)
                            requires s == (d >> 3u32);
                    }
                    cur - s
                };
            }
            if (tm.locks & (1 << 1)) == 0 {
                let diff = if sr_raw >= tm.vals[0] { sr_raw - tm.vals[0] } else { tm.vals[0] - sr_raw };
                let m = diff >> 1;
                let dev = max_u32(m, rv_raw);
                let old = tm.vals[1];
                tm.vals[1] = if dev >= old {
                    dev
                } else {
                    let d = old - dev;
                    let s = d >> 2u32;
                    proof {
                        assert(s <= d) by (bit_vector)
                            requires s == (d >> 2u32);
                    }
                    old - s
                };
            }
        }
        if ss == 0 {
            if !no_ss && (tm.locks & (1 << 2)) == 0 && tm.vals[2] > 0 && (cw >> 1) > tm.vals[2] {
                tm.vals[2] = cw >> 1;
            }
            if (tm.locks & (1 << 3)) == 0 && cw > tm.vals[3] {
                tm.vals[3] = cw;
            }
        } else if cw >= ss && ca_st == 0 {
            if !no_ss && (tm.locks & (1 << 2)) == 0 {
                tm.vals[2] = max_u32(cw >> 1, ss);
            }
            if (tm.locks & (1 << 3)) == 0 {
                let sum_cw = (tm.vals[3] as u64) + (cw as u64);
                proof {
                    assert((sum_cw >> 1u64) <= 0xffff_ffffu64) by (bit_vector)
                        requires sum_cw <= 0x1_ffff_fffeu64;
                }
                tm.vals[3] = (sum_cw >> 1) as u32;
            }
        } else {
            if (tm.locks & (1 << 3)) == 0 {
                let sum_ss = (tm.vals[3] as u64) + (ss as u64);
                proof {
                    assert((sum_ss >> 1u64) <= 0xffff_ffffu64) by (bit_vector)
                        requires sum_ss <= 0x1_ffff_fffeu64;
                }
                tm.vals[3] = (sum_ss >> 1) as u32;
            }
            if !no_ss && (tm.locks & (1 << 2)) == 0 && tm.vals[2] > 0 && ss > tm.vals[2] {
                tm.vals[2] = ss;
            }
            if (tm.locks & (1 << 4)) == 0 && reord > 3 && reord > tm.vals[4] {
                tm.vals[4] = reord;
            }
        }
    }
    tm.stamp_ns = now;
    chain.push_front(tm);
}

// ---- TCP Socket State --------------------------------------------------------------------

pub struct Tcb {
    pub net: Shared<NetNs>,
    pub core: TcpCore,
    pub ooo: BTreeMap<u32, Vec<u8>>,
    pub backlog: VecDeque<Shared<Tcp>>,
    pub parent: WeakShared<Tcp>,
    pub opts: BTreeMap<u32, i32>,
    pub zc_errq: VecDeque<(u32, u32)>,
    pub ca_locked: bool,
    pub tfo_opt: Option<Vec<u8>>,
    pub saved_syn: Option<Vec<u8>>,
    pub repair: i32,
    pub repair_queue: u8,
    pub repair_win: [u32; 3],
    pub zc_seq: u32,
    pub released: bool,
    pub fwmark: u32,
    pub uid: u32,
    pub syn_counted: bool,
    pub loop_peer: Option<WeakShared<Tcp>>,
    pub fast_chunks: VecDeque<(Vec<u8>, usize, usize)>,
    pub fast_chunks_bytes: usize,
}

pub(crate) struct TcbInv;
impl LockInv<Tcb> for TcbInv {
    open spec fn inv(v: &Tcb) -> bool {
        v.core.inv()
    }
}

pub struct Tcp {
    common: Common,
    ip: IpOpts,
    ip6: Ipv6Opts,
    family: AtomicU16Cell,
    tx_mu: Mutex<(), TrueInv>,
    t: SpinLock<Tcb, TcbInv>,
    me: WeakShared<Tcp>,
    id: u64,
    in_listeners: AtomicBoolCell,
    in_bound: AtomicBoolCell,
    in_tw: AtomicBoolCell,
    tw_deadline_ns: AtomicU64Cell,
    peer_adv_wnd: AtomicU32Cell,
    txq: SpinLock<TxQueue>,
    txq_used: AtomicBoolCell,
}

/// Segments in the order they were built under the socket lock. They are sent
/// after it is dropped, by one CPU at a time, so that two CPUs sending on one
/// connection cannot reorder them: the peer takes that for loss.
struct TxQueue {
    q: Vec<OutSeg>,
    busy: bool,
}

exec static TCP_TXQ_CLASS: LockClass = LockClass::new("tcp_txq");
exec static TCP_TX_CLASS: LockClass = LockClass::new("tcp_tx");
exec static TCP_CLASS: LockClass = LockClass::new("tcp_sock");
exec static CONNS_CLASS: LockClass = LockClass::new("tcp_conns");
exec static LISTEN_CLASS: LockClass = LockClass::new("tcp_listen");
exec static BOUND_CLASS: LockClass = LockClass::new("tcp_bound");
type Key = (u32, Addr, u16, Addr, u16);
const CONNS_BUCKETS: usize = 64;
exec static CONNS: [SpinLock<BTreeMap<Key, Shared<Tcp>>>; 64] = [
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
    SpinLock::new(&CONNS_CLASS, BTreeMap::new()), SpinLock::new(&CONNS_CLASS, BTreeMap::new()),
];
exec static CONNS_LEN: [AtomicUsizeCell; 64] = [
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
];
exec static LISTENERS: SpinLock<Vec<WeakShared<Tcp>>> = SpinLock::new(&LISTEN_CLASS, Vec::new());
exec static BOUND: SpinLock<Vec<WeakShared<Tcp>>> = SpinLock::new(&BOUND_CLASS, Vec::new());

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn conns_bucket_idx(net_id: u32, lip: Addr, lport: u16, rip: Addr, rport: u16) -> (idx: usize)
    ensures
        idx < 64usize,
{
    let h = (net_id as usize)
        ^ ((lport as usize).wrapping_mul(131usize))
        ^ ((rport as usize).wrapping_mul(31usize))
        ^ (lip as usize)
        ^ (rip as usize);
    #[verifier::truncate]
    let idx = h & 63usize;
    proof {
        assert(((h & 63usize) < 64usize)) by (bit_vector);
    }
    idx
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn conns_get(k: &Key) -> Option<Shared<Tcp>> {
    let b = conns_bucket_idx(k.0, k.1, k.2, k.3, k.4);
    if CONNS_LEN[b].load() == 0 {
        return None;
    }
    CONNS[b].lock_irqsave().get(k).cloned()
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn conns_insert(k: Key, s: Shared<Tcp>) {
    let b = conns_bucket_idx(k.0, k.1, k.2, k.3, k.4);
    let old = {
        let mut g = CONNS[b].lock_irqsave();
        let old = g.insert(k, s);
        if old.is_none() {
            let _ = CONNS_LEN[b].fetch_add(1);
        }
        old
    };
    vfs::vops::drop_val(old);
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn conns_remove_if_id(k: &Key, id: u64) {
    let b = conns_bucket_idx(k.0, k.1, k.2, k.3, k.4);
    if CONNS_LEN[b].load() == 0 {
        return;
    }
    let removed = {
        let mut g = CONNS[b].lock_irqsave();
        let mine = match g.get(k) {
            Some(s) => s.id == id,
            None => false,
        };
        if mine {
            let r = g.remove(k);
            if r.is_some() {
                let _ = CONNS_LEN[b].fetch_sub(1);
            }
            r
        } else {
            None
        }
    };
    vfs::vops::drop_val(removed);
}

fn new_tcb(net: Shared<NetNs>, family: u16) -> (res: Tcb)
    ensures
        res.core.inv(),
{
    let any = inet::any_for(family);
    let algo = if net.sysctl.tcp_cong_algo.load() == 1 { CongAlgo::Reno } else { CongAlgo::Cubic };
    let mut core = TcpCore::new(any, algo);
    core.sync_cubic_cfg(live_cubic_cfg());
    Tcb {
        net,
        core,
        ooo: BTreeMap::new(),
        backlog: VecDeque::new(),
        parent: WeakShared::new(),
        opts: BTreeMap::new(),
        zc_errq: VecDeque::new(),
        ca_locked: false,
        tfo_opt: None,
        saved_syn: None,
        repair: 0,
        repair_queue: 0,
        repair_win: [0; 3],
        zc_seq: 0,
        released: false,
        fwmark: 0,
        uid: 0,
        syn_counted: false,
        loop_peer: None,
        fast_chunks: VecDeque::new(),
        fast_chunks_bytes: 0,
    }
}

pub fn create(family: u16) -> super::SocketHandle {
    super::SocketHandle::Tcp(new_sock(crate::nsproxy::current().net, family))
}

fn collect_all_conns() -> Vec<Shared<Tcp>> {
    let mut out = Vec::with_capacity(64);
    let mut bi: usize = 0;
    while bi < CONNS_BUCKETS
        invariant
            0 <= bi <= CONNS_BUCKETS,
        decreases CONNS_BUCKETS - bi,
    {
        if CONNS_LEN[bi].load() != 0 {
            let g = CONNS[bi].lock_irqsave();
            #[cfg(not(verus_keep_ghost))]
            {
                for s in g.values() {
                    out.push(s.clone());
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let keys = vfs::vops::btree_keys(&*g);
                let mut ki: usize = 0;
                while ki < keys.len()
                    invariant ki <= keys@.len(),
                    decreases keys@.len() - ki,
                {
                    if let Some(s) = g.get(&keys[ki]) {
                        out.push(s.clone());
                    }
                    ki += 1;
                }
            }
        }
        bi += 1;
    }
    out
}

fn collect_tickable_conns(now: u64) -> Vec<Shared<Tcp>> {
    let mut out = Vec::with_capacity(64);
    let mut bi: usize = 0;
    while bi < CONNS_BUCKETS
        invariant
            0 <= bi <= CONNS_BUCKETS,
        decreases CONNS_BUCKETS - bi,
    {
        if CONNS_LEN[bi].load() != 0 {
            let g = CONNS[bi].lock_irqsave();
            #[cfg(not(verus_keep_ghost))]
            {
                for s in g.values() {
                    let tw = s.tw_deadline_ns.load_relaxed();
                    if tw == 0 || now >= tw {
                        out.push(s.clone());
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let _ = now;
                let keys = vfs::vops::btree_keys(&*g);
                let mut ki: usize = 0;
                while ki < keys.len()
                    invariant ki <= keys@.len(),
                    decreases keys@.len() - ki,
                {
                    if let Some(s) = g.get(&keys[ki]) {
                        out.push(s.clone());
                    }
                    ki += 1;
                }
            }
        }
        bi += 1;
    }
    out
}

fn upgrade_live_weaks(lock: &SpinLock<Vec<WeakShared<Tcp>>>) -> Vec<Shared<Tcp>> {
    let mut wv = lock.lock_irqsave();
    let old = vfs::vops::mem_replace(wv.borrow_mut(), Vec::new());
    let mut out = Vec::new();
    let mut kept: Vec<WeakShared<Tcp>> = Vec::new();
    let mut k = 0usize;
    while k < old.len()
        invariant
            k <= old@.len(),
        decreases old@.len() - k,
    {
        if old[k].strong_count() > 0 {
            if let Some(s) = old[k].upgrade() {
                out.push(s);
                kept.push(old[k].clone());
            }
        }
        k += 1;
    }
    *wv.borrow_mut() = kept;
    out
}

fn remove_weak_by_id(lock: &SpinLock<Vec<WeakShared<Tcp>>>, target_id: u64) {
    let mut wv = lock.lock_irqsave();
    let wref = wv.borrow_mut();
    let old = vfs::vops::mem_replace(wref, Vec::new());
    let mut k = 0usize;
    while k < old.len()
        invariant
            k <= old@.len(),
        decreases old@.len() - k,
    {
        if old[k].id() != target_id {
            wref.push(old[k].clone());
        }
        k += 1;
    }
}

pub fn on_pmtu(net: &NetNs, dst: Addr, mtu: u32) {
    let is_v4 = inet::is_v4(dst);
    let cs = collect_all_conns();
    let mut k = 0usize;
    while k < cs.len()
        invariant
            k <= cs@.len(),
        decreases cs@.len() - k,
    {
        let s = &cs[k];
        if s.common.ns.id == net.id {
            let mut t = s.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            if tref.core.rip == dst {
                tref.core.on_pmtu(mtu, is_v4);
            }
            t.unlock();
        }
        k += 1;
    }
}

fn new_sock(net: Shared<NetNs>, family: u16) -> Shared<Tcp> {
    Shared::new_cyclic(|me| {
        let id = me.id();
        Tcp {
            common: Common::with_ns(net.clone()),
            ip: IpOpts::new(),
            ip6: Ipv6Opts::new(),
            family: AtomicU16Cell::new(family),
            tx_mu: Mutex::new(&TCP_TX_CLASS, ()),
            t: SpinLock::new_inv(&TCP_CLASS, new_tcb(net, family)),
            me,
            id,
            in_listeners: AtomicBoolCell::new(false),
            in_bound: AtomicBoolCell::new(false),
            in_tw: AtomicBoolCell::new(false),
            tw_deadline_ns: AtomicU64Cell::new(0),
            peer_adv_wnd: AtomicU32Cell::new(0),
            txq: SpinLock::new(&TCP_TXQ_CLASS, TxQueue { q: Vec::new(), busy: false }),
            txq_used: AtomicBoolCell::new(false),
        }
    })
}

fn isn_pair() -> (u32, u32) {
    let mut b = [0u8; 8];
    crate::random::fill(&mut b);
    let a = vfs::vops::u32_from_le([b[0], b[1], b[2], b[3]]);
    let c = vfs::vops::u32_from_le([b[4], b[5], b[6], b[7]]);
    (a, c | 1)
}

struct OutSeg {
    net: Shared<NetNs>,
    lip: Addr,
    rip: Addr,
    oif: u32,
    ttl: u8,
    skip_csum: bool,
    fwmark: u32,
    uid: u32,
    h: Vec<u8>,
}

exec static TCP_SEG_POOL_CLASS: LockClass = LockClass::new("tcp_seg_pool");
const fn new_tcp_seg_pool(c: &'static LockClass) -> SpinLock<Vec<Vec<u8>>> {
    SpinLock::new(c, Vec::new())
}
exec static TCP_SEG_POOL: crate::percpu::PerCpu<SpinLock<Vec<Vec<u8>>>> =
    crate::percpu::PerCpu::new(
        new_tcp_seg_pool(&TCP_SEG_POOL_CLASS), new_tcp_seg_pool(&TCP_SEG_POOL_CLASS),
        new_tcp_seg_pool(&TCP_SEG_POOL_CLASS), new_tcp_seg_pool(&TCP_SEG_POOL_CLASS),
        new_tcp_seg_pool(&TCP_SEG_POOL_CLASS), new_tcp_seg_pool(&TCP_SEG_POOL_CLASS),
        new_tcp_seg_pool(&TCP_SEG_POOL_CLASS), new_tcp_seg_pool(&TCP_SEG_POOL_CLASS),
    );

fn take_tcp_seg_buf() -> Vec<u8> {
    let mut g = TCP_SEG_POOL.this().lock_irqsave();
    match g.pop() {
        Some(mut v) => {
            v.clear();
            v
        }
        None => Vec::new(),
    }
}

fn put_tcp_seg_buf(mut v: Vec<u8>) {
    if v.len() >= 1024 && v.len() <= 73728 {
        v.clear();
        let mut g = TCP_SEG_POOL.this().lock_irqsave();
        if g.len() < 2 {
            g.push(v);
        }
    }
}

exec static TCP_64K_POOL_CLASS: LockClass = LockClass::new("tcp_64k_pool");
exec static TCP_64K_SHARED: SpinLock<Vec<Vec<u8>>> = SpinLock::new(&TCP_64K_POOL_CLASS, Vec::new());
exec static TCP_64K_POOL: crate::percpu::PerCpu<SpinLock<Vec<Vec<u8>>>> =
    crate::percpu::PerCpu::new(
        new_tcp_seg_pool(&TCP_64K_POOL_CLASS), new_tcp_seg_pool(&TCP_64K_POOL_CLASS),
        new_tcp_seg_pool(&TCP_64K_POOL_CLASS), new_tcp_seg_pool(&TCP_64K_POOL_CLASS),
        new_tcp_seg_pool(&TCP_64K_POOL_CLASS), new_tcp_seg_pool(&TCP_64K_POOL_CLASS),
        new_tcp_seg_pool(&TCP_64K_POOL_CLASS), new_tcp_seg_pool(&TCP_64K_POOL_CLASS),
    );

exec static TCP_PAGE_POOL_CLASS: LockClass = LockClass::new("tcp_page_pool");
exec static TCP_PAGE_SHARED: SpinLock<Vec<Vec<u8>>> = SpinLock::new(&TCP_PAGE_POOL_CLASS, Vec::new());
exec static TCP_PAGE_POOL: crate::percpu::PerCpu<SpinLock<Vec<Vec<u8>>>> =
    crate::percpu::PerCpu::new(
        new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS), new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS),
        new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS), new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS),
        new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS), new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS),
        new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS), new_tcp_seg_pool(&TCP_PAGE_POOL_CLASS),
    );

fn take_tcp_pages_batch(n_full: usize, out: &mut Vec<Vec<u8>>) {
    let mut got: usize = 0;
    {
        let mut g = TCP_PAGE_POOL.this().lock_irqsave();
        while got < n_full
            decreases n_full - got,
        {
            match g.pop() {
                Some(v) if v.len() == 4096usize => {
                    out.push(v);
                    got += 1;
                }
                _ => break,
            }
        }
    }
    if got < n_full {
        let mut sg = TCP_PAGE_SHARED.lock_irqsave();
        while got < n_full
            decreases n_full - got,
        {
            match sg.pop() {
                Some(v) if v.len() == 4096usize => {
                    out.push(v);
                    got += 1;
                }
                _ => break,
            }
        }
    }
    while got < n_full
        decreases n_full - got,
    {
        out.push(vfs::vops::vec_zeroed(4096usize));
        got += 1;
    }
}

fn put_tcp_pages_batch(pgs: &mut Vec<Vec<u8>>) {
    if pgs.is_empty() {
        return;
    }
    {
        let mut g = TCP_PAGE_POOL.this().lock_irqsave();
        while let Some(v) = pgs.pop()
            decreases pgs@.len(),
        {
            if v.len() == 4096usize {
                if g.len() < 32 {
                    g.push(v);
                } else {
                    pgs.push(v);
                    break;
                }
            }
        }
    }
    if !pgs.is_empty() {
        let mut sg = TCP_PAGE_SHARED.lock_irqsave();
        while let Some(v) = pgs.pop()
            decreases pgs@.len(),
        {
            if v.len() == 4096usize && sg.len() < 64 {
                sg.push(v);
            }
        }
    }
}

fn put_tcp_chunks_batch(chunks: &mut Vec<(Vec<u8>, usize, usize)>) {
    if chunks.is_empty() {
        return;
    }
    let mut g = TCP_PAGE_POOL.this().lock_irqsave();
    while let Some((v, _, _)) = chunks.pop()
        decreases chunks@.len(),
    {
        if v.len() == 4096usize && g.len() < 32 {
            g.push(v);
        }
    }
}

fn flush_tx(tx: &mut Vec<OutSeg>) {
    flush_tx_depth(tx, 4u8);
}

fn flush_tx_depth(tx: &mut Vec<OutSeg>, depth: u8)
    decreases depth, 0u8,
{
    if tx.is_empty() {
        return;
    }
    let mut old = vfs::vops::mem_replace(tx, Vec::new());
    if old.len() > 1 {
        let mut rev: Vec<OutSeg> = Vec::with_capacity(old.len());
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(s) = old.pop() {
                rev.push(s);
            }
        }
        old = rev;
    }
    while !old.is_empty()
        decreases old@.len(),
    {
        let Some(mut seg) = old.pop() else { break; };
        if inet::is_v4(seg.rip) {
            let s4 = if inet::is_any(seg.lip) { 0 } else { inet::v4_of(seg.lip) };
            let d4 = inet::v4_of(seg.rip);
            if depth > 0 {
                if let Some((rx_net, s_a, d_a)) = ip::try_loopback_tcp_fast(&seg.net, s4, d4, seg.h.len(), seg.oif) {
                    rcv_inner(&rx_net, s_a, d_a, &seg.h, false, depth - 1);
                    put_tcp_seg_buf(seg.h);
                    continue;
                }
            }
            if seg.skip_csum && seg.h.len() >= 20 {
                patch_tcp_csum(seg.lip, seg.rip, &mut seg.h);
            }
            let _ = ip::output_opts_full_mark(
                &seg.net,
                s4,
                d4,
                ip::PROTO_TCP,
                &seg.h,
                seg.ttl,
                0,
                true,
                false,
                seg.oif,
                true,
                &[],
                seg.fwmark,
                seg.uid,
            );
            put_tcp_seg_buf(seg.h);
        } else {
            if depth > 0 {
                if let Some((rx_net, s_a, d_a)) = super::ipv6::try_loopback_tcp_fast6(&seg.net, seg.lip, seg.rip, seg.h.len(), seg.oif) {
                    rcv_inner(&rx_net, s_a, d_a, &seg.h, false, depth - 1);
                    put_tcp_seg_buf(seg.h);
                    continue;
                }
            }
            if seg.skip_csum && seg.h.len() >= 20 {
                patch_tcp_csum(seg.lip, seg.rip, &mut seg.h);
            }
            let _ = super::ipv6::output_tc_mc_mark(&seg.net, seg.lip, seg.rip, ip::PROTO_TCP, &seg.h, seg.ttl, 0, None, seg.oif, 0, true, false, seg.fwmark, seg.uid);
            put_tcp_seg_buf(seg.h);
        }
    }
}

fn get_opt_i32(opts: &BTreeMap<u32, i32>, key: u32, dflt: i32) -> i32 {
    match opts.get(&key) {
        Some(&v) => v,
        None => dflt,
    }
}

impl Tcb {
    fn take_syn_parent(&mut self) -> (res: Option<Shared<Tcp>>)
        requires
            old(self).core.inv(),
        ensures
            final(self).core.inv(),
            final(self).core == old(self).core,
    {
        if self.syn_counted {
            self.syn_counted = false;
            self.parent.upgrade()
        } else {
            None
        }
    }

    /// Build and enqueue one segment for transmission after dropping `tcp_sock`.
    fn seg(&mut self, seq: u32, flags: u8, data: &[u8], cap: usize, ttl: u8, tx: &mut Vec<OutSeg>)
        requires
            old(self).core.inv(),
        ensures
            final(self).core.inv(),
            final(self).core.spec_st() == old(self).core.spec_st(),
    {
        let mut sacks: Vec<SackBlk> = Vec::new();
        if self.core.use_sack && (flags & ACK) != 0 && !self.ooo.is_empty() {
            let ooo_keys = vfs::vops::btree_keys(&self.ooo);
            let mut oki: usize = 0;
            while oki < ooo_keys.len()
                invariant
                    oki <= ooo_keys@.len(),
                    sacks@.len() <= 3,
                decreases ooo_keys@.len() - oki,
            {
                let k = ooo_keys[oki];
                if let Some(v) = self.ooo.get(&k) {
                    if sacks.len() >= 3 {
                        break;
                    }
                    if push_sack_blk(&mut sacks, k, v.len()) {
                        break;
                    }
                }
                oki += 1;
            }
        }
        let now_ns = crate::time::now_ns();
        let mut h = self.core.build_and_record_seg(seq, flags, data, cap, now_ns, &sacks);
        if (flags & SYN) != 0 {
            if let Some(mut padded) = self.tfo_opt.take() {
                if padded.len() <= 60 {
                    while padded.len() % 4 != 0
                        invariant
                            padded@.len() <= 60,
                        decreases 60usize - padded@.len(),
                    {
                        padded.push(1);
                    }
                    let b12 = h[12];
                    proof {
                        assert((b12 >> 4u8) <= 15u8) by (bit_vector);
                    }
                    let old_doff = ((b12 >> 4) as usize) * 4;
                    if padded.len() <= 60 && old_doff + padded.len() <= 60 && old_doff <= h.len() {
                        let mut nh = Vec::new();
                        vfs::vops::vec_extend_from_slice(&mut nh, &h[..old_doff]);
                        vfs::vops::vec_extend_from_slice(&mut nh, &padded);
                        vfs::vops::vec_extend_from_slice(&mut nh, &h[old_doff..]);
                        proof {
                            assert(nh@.len() == old_doff + padded@.len() + (h@.len() - old_doff));
                            assert(nh@.len() >= 20);
                        }
                        let new_doff = old_doff + padded.len();
                        let old_b12 = nh[12];
                        vfs::vops::vec_set(&mut nh, 12, (((new_doff / 4) as u8) << 4) | (old_b12 & 0x0f));
                        vfs::vops::vec_set(&mut nh, 16, 0);
                        vfs::vops::vec_set(&mut nh, 17, 0);
                        let ck = ip::csum_fold(ip::csum_add(ip::pseudo(self.core.lip, self.core.rip, ip::PROTO_TCP, nh.len()), &nh));
                        vfs::vops::slice_copy(&mut nh.as_mut_slice()[16..18], &vfs::vops::u16_to_be(ck));
                        h = nh;
                    }
                }
            }
        }
        self.net.snmp.tcp_out_segs.fetch_add(1);
        if (flags & RST) != 0 {
            self.net.snmp.tcp_out_rsts.fetch_add(1);
        }
        tx.push(OutSeg { net: self.net.clone(), lip: self.core.lip, rip: self.core.rip, oif: self.core.oif, ttl, skip_csum: false, fwmark: self.fwmark, uid: self.uid, h });
    }

    /// Build and enqueue one data segment directly from `sndbuf[off..off+len]` without a temp copy.
    fn seg_from_sndbuf(&mut self, off: usize, len: usize, seq: u32, flags: u8, cap: usize, ttl: u8, tx: &mut Vec<OutSeg>)
        requires
            old(self).core.inv(),
            off <= old(self).core.spec_sndbuf_len(),
            len <= old(self).core.spec_sndbuf_len() - off,
        ensures
            final(self).core.inv(),
            final(self).core.spec_st() == old(self).core.spec_st(),
    {
        let mut sacks: Vec<SackBlk> = Vec::new();
        if self.core.use_sack && (flags & ACK) != 0 && !self.ooo.is_empty() {
            let ooo_keys = vfs::vops::btree_keys(&self.ooo);
            let mut oki: usize = 0;
            while oki < ooo_keys.len()
                invariant
                    oki <= ooo_keys@.len(),
                    sacks@.len() <= 3,
                decreases ooo_keys@.len() - oki,
            {
                let k = ooo_keys[oki];
                if let Some(v) = self.ooo.get(&k) {
                    if sacks.len() >= 3 {
                        break;
                    }
                    if push_sack_blk(&mut sacks, k, v.len()) {
                        break;
                    }
                }
                oki += 1;
            }
        }
        let now_ns = crate::time::now_ns();
        let is_loop_v4 = inet::is_v4(self.core.rip)
            && (inet::v4_of(self.core.rip) >> 24) == 127
            && super::raw::RAW4_TCP_ACTIVE.load_relaxed() == 0
            && !super::packet::PKT_LO_IPV4.load_relaxed();
        let is_loop_v6 = self.core.rip == 1u128
            && super::raw::RAW6_TCP_ACTIVE.load_relaxed() == 0
            && !super::packet::PKT_LO_IPV6.load_relaxed();
        let skip_csum = (is_loop_v4 || is_loop_v6)
            && !super::xfrm::XFRM_ACTIVE.load_relaxed();
        self.net.snmp.tcp_out_segs.fetch_add(1);
        let mut h = take_tcp_seg_buf();
        self.core.build_and_record_seg_from_sndbuf_into(off, len, seq, flags, cap, now_ns, &sacks, skip_csum, &mut h);
        tx.push(OutSeg { net: self.net.clone(), lip: self.core.lip, rip: self.core.rip, oif: self.core.oif, ttl, skip_csum, fwmark: self.fwmark, uid: self.uid, h });
    }

    /// Retransmit one segment at `off` in `sndbuf` (selective SACK/NewReno retransmit).
    fn rexmit_one(&mut self, off: usize, len: usize, cap: usize, ttl: u8, tx: &mut Vec<OutSeg>)
        requires
            old(self).core.inv(),
        ensures
            final(self).core.inv(),
            final(self).core.spec_st() == old(self).core.spec_st(),
    {
        let Some((take, seq, last)) = self.core.prepare_rexmit(off, len) else { return; };
        let mut chunk = vfs::vops::vec_zeroed(take);
        if !self.core.copy_sndbuf_slice(off, chunk.as_mut_slice()) {
            return;
        }
        self.seg(seq, ACK | (if last { PSH } else { 0 }), &chunk, cap, ttl, tx);
        self.core.record_rexmit();
        self.net.snmp.tcp_retrans_segs.fetch_add(1);
    }

    /// tcp_write_xmit(): whatever the peer's window & cwnd allow, then FIN.
    #[verifier::exec_allows_no_decreases_clause]
    fn output(&mut self, now: u64, cap: usize, ttl: u8, tx: &mut Vec<OutSeg>)
        requires
            old(self).core.inv(),
        ensures
            final(self).core.inv(),
    {
        self.core.sync_cubic_cfg(live_cubic_cfg());
        while let Some((off, rlen)) = self.core.next_loss_rexmit()
            invariant
                self.core.inv(),
        {
            self.rexmit_one(off, rlen, cap, ttl, tx);
        }
        let cork_opt = get_opt_i32(&self.opts, 3, 0) != 0;
        let nodelay = get_opt_i32(&self.opts, 1, 0) != 0;
        let nagle_hold = !nodelay && !self.core.fin_queued && self.core.sent() > 0;
        while let Some((n, seq, last)) = self.core.next_output_chunk(nagle_hold, cork_opt)
            invariant
                self.core.inv(),
        {
            let off = self.core.sent();
            let slen0 = self.core.sndbuf_len();
            if off > slen0 || n > slen0 - off {
                break;
            }
            self.seg_from_sndbuf(off, n, seq, ACK | (if last { PSH } else { 0 }), cap, ttl, tx);
            let slen_cur = self.core.sndbuf_len();
            let sent_cur = self.core.sent();
            if sent_cur <= slen_cur && n <= slen_cur - sent_cur {
                self.core.record_output_sent(seq, n, now);
            }
        }
        if let Some(seq) = self.core.plan_fin_send() {
            self.seg(seq, FIN | ACK, &[], cap, ttl, tx);
            self.core.commit_fin_sent(now);
        }
        self.core.arm_zero_wnd_probe(now);
    }

    fn drain_fast_chunks(&mut self)
        requires
            old(self).core.inv(),
        ensures
            final(self).core.inv(),
            final(self).core.spec_st() == old(self).core.spec_st(),
    {
        while !vfs::vops::vecdeque_is_empty(&self.fast_chunks)
            invariant
                self.core.inv(),
                self.core.spec_st() == old(self).core.spec_st(),
            decreases self.fast_chunks@.len(),
        {
            if let Some((buf_fc, o_fc, e_fc)) = self.fast_chunks.pop_front() {
                if o_fc < e_fc && e_fc <= buf_fc.len() {
                    self.core.push_rcvbuf_raw(&buf_fc[o_fc..e_fc]);
                }
            }
        }
        self.fast_chunks_bytes = 0;
    }
}

impl Tcp {
    /// Queue what was built, in order. Called with the socket lock held. A
    /// loopback connection sends directly: its receiver runs in the same call.
    fn post_tx(&self, rip: Addr, tx: &mut Vec<OutSeg>)
        ensures
            final(tx)@ == old(tx)@ || final(tx)@.len() == 0,
    {
        if tx.is_empty() || rip == 1u128 || (inet::is_v4(rip) && (inet::v4_of(rip) >> 24) == 127) {
            return;
        }
        let mut new = vfs::vops::mem_replace(tx, Vec::new());
        let mut g = self.txq.lock_irqsave();
        if g.q.is_empty() {
            g.q = new;
        } else {
            g.q.append(&mut new);
        }
        self.txq_used.store(true);
    }

    /// Send what post_tx() queued, and `tx`, with the socket lock dropped. If
    /// another CPU is sending for this socket, it sends these too.
    fn send_tx(&self, tx: &mut Vec<OutSeg>, depth: u8)
        decreases depth, 1u8,
    {
        flush_tx_depth(tx, depth);
        if !self.txq_used.load_relaxed() {
            return;
        }
        let mut round: u64 = 0;
        while round < u64::MAX
            decreases u64::MAX - round,
        {
            round += 1;
            let mut batch = {
                let mut g = self.txq.lock_irqsave();
                if g.busy || g.q.is_empty() {
                    return;
                }
                g.busy = true;
                vfs::vops::mem_replace(&mut g.q, Vec::new())
            };
            flush_tx_depth(&mut batch, depth);
            self.txq.lock_irqsave().busy = false;
        }
    }

    fn mark_in_tw(&self) {
        if !self.in_tw.swap(true) {
            let _ = self.common.ns.tw_count.fetch_add(1);
        }
    }

    fn clear_in_tw(&self) {
        if self.in_tw.swap(false) {
            let _ = self.common.ns.tw_count.fetch_sub(1);
        }
    }

    fn unhash(&self) {
        self.clear_in_tw();
        let k = {
            let t = self.t.lock_irqsave_inv();
            let tref = t.borrow();
            (tref.net.id, tref.core.lip, tref.core.lport, tref.core.rip, tref.core.rport)
        };
        conns_remove_if_id(&k, self.id);
    }

    /// Enter CLOSED with an error for the reader and writer.
    fn abort(&self, e: i32) {
        let dec_syn_parent = {
            let mut t = self.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            let p = tref.take_syn_parent();
            tref.core.on_abort();
            tref.ooo.clear();
            tref.opts.clear();
            tref.zc_errq.clear();
            tref.loop_peer = None;
            t.unlock();
            p
        };
        if let Some(p) = dec_syn_parent {
            let mut pt = p.t.lock_irqsave_inv();
            pt.borrow_mut().core.dec_syn_backlog();
            pt.unlock();
        }
        if e != 0 {
            self.common.err.store(e);
        }
        self.unhash();
        self.common.wake();
    }

    /// inet_csk_bind_conflict() over this namespace's bound sockets and
    /// connections.
    fn port_used(&self, port: u16, lip: Addr, reuse: bool) -> bool {
        let ns = self.common.ns.id;
        let fam = self.family.load();
        let v6 = fam == AF_INET6 && self.ip6.v6only.load();
        let me = (lip, fam, v6);
        let my_rp = self.common.reuseport.load();
        let my_uid = self.common.uid.load();
        let bound = upgrade_live_weaks(&BOUND);
        let mut k = 0usize;
        while k < bound.len()
            invariant
                k <= bound@.len(),
            decreases bound@.len() - k,
        {
            let s = &bound[k];
            if s.id != self.id && s.common.ns.id == ns {
                let sfam = s.family.load();
                let sv6 = sfam == AF_INET6 && s.ip6.v6only.load();
                let t = s.t.lock_irqsave_inv();
                let tref = t.borrow();
                if tref.core.lport == port && inet::overlap((tref.core.lip, sfam, sv6), me) {
                    if !(my_rp && s.common.reuseport.load() && my_uid == s.common.uid.load()) {
                        let ok_reuse = reuse && s.common.reuseaddr.load() && tref.core.st() != St::Listen;
                        if !ok_reuse {
                            t.unlock();
                            return true;
                        }
                    }
                }
                t.unlock();
            }
            k += 1;
        }
        if !reuse && !my_rp {
            let mut bi: usize = 0;
            while bi < CONNS_BUCKETS
                invariant 0 <= bi <= CONNS_BUCKETS,
                decreases CONNS_BUCKETS - bi,
            {
                if CONNS_LEN[bi].load() != 0 {
                    let conns = CONNS[bi].lock_irqsave();
                    #[cfg(not(verus_keep_ghost))]
                    {
                        for ck in conns.keys() {
                            if ck.0 == ns && ck.2 == port && (ck.1 == lip || inet::is_any(lip)) {
                                return true;
                            }
                        }
                    }
                    #[cfg(verus_keep_ghost)]
                    {
                        let ckeys = vfs::vops::btree_keys(&*conns);
                        let mut cki: usize = 0;
                        while cki < ckeys.len()
                            invariant cki <= ckeys@.len(),
                            decreases ckeys@.len() - cki,
                        {
                            let ck = &ckeys[cki];
                            if ck.0 == ns && ck.2 == port && (ck.1 == lip || inet::is_any(lip)) {
                                return true;
                            }
                            cki += 1;
                        }
                    }
                }
                bi += 1;
            }
        }
        false
    }

    /// tcp_disconnect(): connect(AF_UNSPEC). Back to CLOSED as if new,
    /// with a reset for a peer that expected more; the local port is kept
    /// only if bind() named it.
    fn disconnect(&self) {
        let cap = self.common.rcvbuf.load() as usize;
        let rip = self.t.lock_irqsave_inv().borrow().core.rip;
        let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
        let mut tx = Vec::new();
        let mut children: Vec<Shared<Tcp>> = Vec::new();
        let old = {
            let mut t = self.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            let old = tref.core.st();
            if old == St::Listen {
                while !vfs::vops::vecdeque_is_empty(&tref.backlog)
                    decreases tref.backlog@.len(),
                {
                    if let Some(c) = tref.backlog.pop_front() {
                        children.push(c);
                    }
                }
            } else if tref.core.disconnect_needs_reset() {
                let s = tref.core.snd_nxt();
                tref.seg(s, RST | ACK, &[], cap, ttl, &mut tx);
                self.common.err.store(ECONNRESET);
            } else if old == St::SynSent {
                self.common.err.store(ECONNRESET);
            }
            t.unlock();
            old
        };
        flush_tx(&mut tx);
        let mut ci = 0usize;
        while ci < children.len()
            invariant
                ci <= children@.len(),
            decreases children@.len() - ci,
        {
            children[ci].release();
            ci += 1;
        }
        if old == St::Listen && self.in_listeners.swap(false) {
            remove_weak_by_id(&LISTENERS, self.id);
        }
        self.unhash();
        let fam = self.family.load();
        let keep_port = {
            let mut t = self.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            let keep = tref.core.on_disconnect(inet::any_for(fam));
            tref.ooo.clear();
            t.unlock();
            keep
        };
        if !keep_port && self.in_bound.swap(false) {
            remove_weak_by_id(&BOUND, self.id);
        }
        self.common.wake();
    }

    /// IPV6_ADDRFORM to PF_INET: an established connection whose peer is
    /// v4-mapped becomes an AF_INET socket.
    fn addrform(&self, v: &[u8]) -> Result<(), i32> {
        if v.len() < 4 {
            return Err(EINVAL);
        }
        if vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]]) != (AF_INET as i32) {
            return Err(EINVAL);
        }
        let t = self.t.lock_irqsave_inv();
        let tref = t.borrow();
        if tref.core.st() != St::Established {
            return Err(ENOTCONN);
        }
        let v6only = self.family.load() == AF_INET6 && self.ip6.v6only.load();
        if v6only || !inet::is_v4(tref.core.rip) {
            return Err(EADDRNOTAVAIL);
        }
        t.unlock();
        self.family.store(AF_INET);
        Ok(())
    }

    fn poll_mask_cur(&self) -> u16 {
        let cap = self.common.rcvbuf.load() as usize;
        let t = self.t.lock_irqsave_inv();
        let tref = t.borrow();
        let e = self.common.err.load();
        let lowat = min_usize(max_usize(self.common.rcvlowat.load() as usize, 1), max_usize(cap, 1));
        let mut mask = tref.core.poll_events(
            e,
            lowat,
            self.common.sndbuf.load() as usize,
            tref.zc_errq.len() != 0,
            !vfs::vops::vecdeque_is_empty(&tref.backlog),
        );
        if tref.fast_chunks_bytes >= lowat {
            mask |= POLLIN;
        }
        t.unlock();
        if super::BPF_SOCKMAP_ACTIVE.load() {
            let hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
            let hit = match hook {
                Some(h) => h.ingress_avail(self.common.cookie) > 0,
                None => false,
            };
            if hit {
                mask |= POLLIN;
            }
        }
        mask
    }
}

/// A segment for which no socket exists: RST, unless it is one.
fn send_rst_depth(net: &Shared<NetNs>, src: Addr, dst: Addr, sport: u16, dport: u16, seq: u32, ack: u32, flags: u8, len: u32, depth: u8)
    decreases depth, 1u8,
{
    if (flags & RST) != 0 {
        return;
    }
    let mut t = new_tcb(net.clone(), AF_INET6);
    t.core.set_tuple_for_rst(dst, dport, src, sport);
    let mut tx = Vec::new();
    if (flags & ACK) != 0 {
        t.seg(ack, RST, &[], 0, 64, &mut tx);
    } else {
        t.core.set_rst_reply_ack(seq, len as usize, flags);
        t.seg(0, RST | ACK, &[], 0, 64, &mut tx);
    }
    flush_tx_depth(&mut tx, depth);
}

fn pick_listener_for_syn(net_id: u32, src: Addr, dst: Addr, sport: u16, dport: u16) -> Option<Shared<Tcp>> {
    let v = upgrade_live_weaks(&LISTENERS);
    let mut exact: Vec<Shared<Tcp>> = Vec::new();
    let mut wild: Vec<Shared<Tcp>> = Vec::new();
    let mut k = 0usize;
    while k < v.len()
        invariant
            k <= v@.len(),
        decreases v@.len() - k,
    {
        let x = &v[k];
        if x.common.ns.id == net_id {
            let xfam = x.family.load();
            let xv6 = xfam == AF_INET6 && x.ip6.v6only.load();
            let (match_ok, is_w) = {
                let t = x.t.lock_irqsave_inv();
                let tref = t.borrow();
                let res = if tref.core.st() == St::Listen && tref.core.lport == dport && inet::accepts(tref.core.lip, xfam, xv6, dst) {
                    (true, inet::is_any(tref.core.lip))
                } else {
                    (false, false)
                };
                t.unlock();
                res
            };
            if match_ok {
                if is_w {
                    wild.push(x.clone());
                } else {
                    exact.push(x.clone());
                }
            }
        }
        k += 1;
    }
    let pool = if !exact.is_empty() { exact } else { wild };
    if pool.is_empty() {
        return None;
    }
    let h = tcp_listener_hash(src, dst, sport, dport, pool.len());
    Some(pool[h].clone())
}

fn ooo_max_key_le(ooo: &BTreeMap<u32, Vec<u8>>, nxt: u32) -> Option<u32> {
    let mut found: Option<u32> = None;
    let keys = vfs::vops::btree_keys(ooo);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if k <= nxt {
            found = Some(k);
        } else {
            break;
        }
        ki += 1;
    }
    found
}

/// tcp_v4_rcv() / tcp_v6_rcv().
pub fn rcv(net: &Shared<NetNs>, src: Addr, dst: Addr, d: &[u8]) {
    rcv_inner(net, src, dst, d, true, 4u8);
}

fn rcv_passive_syn(
    net: &Shared<NetNs>,
    l: &Shared<Tcp>,
    src: Addr,
    dst: Addr,
    hdr: &TcpHdr,
    d: &[u8],
    data: &[u8],
    now: u64,
    depth: u8,
)
    requires
        hdr.doff <= d@.len(),
        hdr.doff <= 60,
    decreases depth, 1u8,
{
    let (sport, dport, seq, wnd, peer_mss) = (hdr.sport, hdr.dport, hdr.seq, hdr.wnd, hdr.peer_mss);
    let (accept_q_full, syn_full, defer_sec, cong_algo, lopts) = {
        let mut lt = l.t.lock_irqsave_inv();
        let ltref = lt.borrow_mut();
        let (aq, sq) = tcp_syn_queue_admit(ltref.core.max_backlog, ltref.backlog.len(), ltref.core.syn_backlog_cnt);
        let defer = get_opt_i32(&ltref.opts, 9, 0);
        let algo = ltref.core.cong_algo();
        let lo = ltref.opts.clone();
        if !aq && !sq {
            ltref.core.inc_syn_backlog();
        }
        lt.unlock();
        (aq, sq, defer, algo, lo)
    };
    if accept_q_full || syn_full {
        net.snmp.tcp_listen_drops.fetch_add(1);
        if accept_q_full {
            net.snmp.tcp_listen_overflows.fetch_add(1);
        }
        return;
    }
    let lfam = l.family.load();
    let c = new_sock(net.clone(), lfam);
    c.common.rcvbuf.store(l.common.rcvbuf.load());
    c.common.sndbuf.store(l.common.sndbuf.load());
    c.common.userlocks.store(l.common.userlocks.load());
    c.ip.ttl.store(l.ip.ttl.load());
    c.ip6.hops.store(l.ip6.hops.load());
    c.ip6.v6only.store(l.ip6.v6only.load());
    let bound_dev = l.common.bound_dev.load();
    c.common.bound_dev.store(bound_dev);
    let ttl = if inet::is_v4(src) { c.ip.ttl.load() as u8 } else { c.ip6.hop_limit() };
    let mut tx = Vec::new();
    {
        let mut t = c.t.lock_irqsave_inv();
        let tref = t.borrow_mut();
        tref.core.set_cong_algo(cong_algo);
        let (iss, ts_off) = isn_pair();
        let pmtu_opt = ip::route_mtu(net, src);
        let pmtu = match pmtu_opt {
            Some(v) => v,
            None => 1500,
        };
        let my_mss = match pmtu_opt {
            Some(m) => tcp_mss_for_mtu(m, inet::is_v4(src)),
            None => if inet::is_v4(src) { 1460 } else { 1440 },
        };
        let opts = TcpPeerOpts {
            wscale: hdr.peer_wscale,
            sackok: hdr.peer_sackok,
            ts: hdr.peer_ts,
            allow_ws: net.sysctl.tcp_window_scaling.load() != 0,
            allow_sack: net.sysctl.tcp_sack.load() != 0,
            allow_ts: net.sysctl.tcp_timestamps.load() != 0,
        };
        tref.core.on_passive_syn(
            dst, dport, src, sport, iss, seq, wnd, peer_mss, my_mss,
            pmtu, bound_dev, defer_sec > 0, now, ts_off, opts,
        );
        tref.core.sync_cubic_cfg(live_cubic_cfg());
        tcp_init_metrics(tref);
        tref.parent = Shared::downgrade(l);
        tref.syn_counted = true;
        tref.opts = lopts;
        if get_opt_i32(&tref.opts, 27, 0) > 0 {
            let syn_hdr = &d[..min_usize(hdr.doff, d.len())];
            let mut saved = if inet::is_v4(src) {
                let mut b = vfs::vops::vec_from_slice(&[0x45u8, 0, 0, 0, 0, 0, 0, 0, 64, 6, 0, 0]);
                vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u32_to_be(inet::v4_of(src)));
                vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u32_to_be(inet::v4_of(dst)));
                b
            } else {
                let mut b = vfs::vops::vec_from_slice(&[0x60u8, 0, 0, 0, 0, 0, 6, 64]);
                vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u128_to_be(src));
                vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u128_to_be(dst));
                b
            };
            proof {
                assert(saved@.len() == 20 || saved@.len() == 40);
            }
            let tot = (saved.len() + syn_hdr.len()) as u16;
            if inet::is_v4(src) {
                vfs::vops::slice_copy(&mut saved.as_mut_slice()[2..4], &vfs::vops::u16_to_be(tot));
            } else {
                vfs::vops::slice_copy(&mut saved.as_mut_slice()[4..6], &vfs::vops::u16_to_be(syn_hdr.len() as u16));
            }
            vfs::vops::vec_extend_from_slice(&mut saved, syn_hdr);
            tref.saved_syn = Some(saved);
        }
        let cap = c.common.rcvbuf.load() as usize;
        let srv_tfo = (net.sysctl.tcp_fastopen.load() & 2) != 0 && get_opt_i32(&tref.opts, 23, 0) > 0;
        if srv_tfo {
            if let Some((ck, clen)) = parse_tcp_tfo_opt(d, hdr.doff) {
                let is_v4 = inet::is_v4(src);
                let (key, backup) = *net.sysctl.tcp_fastopen_key.lock_irqsave();
                let expect = tfo_cookie_digest(key, is_v4, src);
                let match_primary = clen >= 8 && vfs::vops::bytes_eq(&ck[..8], &expect);
                let match_backup = !match_primary && clen >= 8 && match backup {
                    Some(bk) => vfs::vops::bytes_eq(&ck[..8], &tfo_cookie_digest(bk, is_v4, src)),
                    None => false,
                };
                if clen == 0 {
                    let mut opt = vfs::vops::vec_from_slice(&[34u8, 10]);
                    vfs::vops::vec_extend_from_slice(&mut opt, &expect);
                    tref.tfo_opt = Some(opt);
                } else if match_primary && !data.is_empty() {
                    let _ = tref.core.on_recv_data_prefix(seq.wrapping_add(1), data, cap, now);
                } else if match_backup {
                    if !data.is_empty() {
                        let _ = tref.core.on_recv_data_prefix(seq.wrapping_add(1), data, cap, now);
                    }
                    let mut opt = vfs::vops::vec_from_slice(&[34u8, 10]);
                    vfs::vops::vec_extend_from_slice(&mut opt, &expect);
                    tref.tfo_opt = Some(opt);
                } else {
                    let mut opt = vfs::vops::vec_from_slice(&[34u8, 10]);
                    vfs::vops::vec_extend_from_slice(&mut opt, &expect);
                    tref.tfo_opt = Some(opt);
                }
            }
        }
        tref.seg(iss, SYN | ACK, &[], cap, ttl, &mut tx);
        tref.core.arm(now);
        t.unlock();
    }
    conns_insert((net.id, dst, dport, src, sport), c);
    flush_tx_depth(&mut tx, depth);
}

#[verifier::rlimit(50)]
#[verifier::exec_allows_no_decreases_clause]
fn rcv_inner(net: &Shared<NetNs>, src: Addr, dst: Addr, d: &[u8], verify_csum: bool, depth: u8)
    decreases depth, 2u8,
{
    if d.len() < 20 {
        net.snmp.tcp_in_errs.fetch_add(1);
        return;
    }
    net.snmp.tcp_in_segs.fetch_add(1);
    if verify_csum && ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, ip::PROTO_TCP, d.len()), d)) != 0 {
        net.snmp.tcp_in_csum_errors.fetch_add(1);
        net.snmp.tcp_in_errs.fetch_add(1);
        return;
    }
    let Some(hdr) = parse_tcp_hdr(d) else { return; };
    let (sport, dport, seq, ack, flags, wnd, peer_mss) = (hdr.sport, hdr.dport, hdr.seq, hdr.ack, hdr.flags, hdr.wnd, hdr.peer_mss);
    let data = &d[hdr.doff..];
    let now = crate::time::now_ns();

    let conn = conns_get(&(net.id, dst, dport, src, sport));
    let Some(s) = conn else {
        let l_opt = pick_listener_for_syn(net.id, src, dst, sport, dport);
        match l_opt {
            Some(l) if (flags & (SYN | ACK | RST)) == SYN => rcv_passive_syn(net, &l, src, dst, &hdr, d, data, now, depth),
            _ => send_rst_depth(net, src, dst, sport, dport, seq, ack, flags, data.len() as u32, depth),
        }
        return;
    };

    let cap = s.common.rcvbuf.load() as usize;
    let ttl = if inet::is_v4(src) { s.ip.ttl.load() as u8 } else { s.ip6.hop_limit() };
    let mut wake_parent: Option<Shared<Tcp>> = None;
    let mut dec_syn_parent: Option<Shared<Tcp>> = None;
    let mut error: Option<i32> = None;
    let mut remove = false;
    let mut check_tw_over = false;
    let mut wake = false;
    let mut send_rst_now = false;
    let mut tx = Vec::new();
    let need_link_peer = {
        let mut t = s.t.lock_irqsave_inv();
        let tref = t.borrow_mut();
        match tref.core.st() {
            St::SynSent => {
                let opts = TcpPeerOpts {
                    wscale: hdr.peer_wscale,
                    sackok: hdr.peer_sackok,
                    ts: hdr.peer_ts,
                    allow_ws: net.sysctl.tcp_window_scaling.load() != 0,
                    allow_sack: net.sysctl.tcp_sack.load() != 0,
                    allow_ts: net.sysctl.tcp_timestamps.load() != 0,
                };
                let pmtu = match ip::route_mtu(net, src) {
                    Some(v) => v,
                    None => 1500,
                };
                let ts_now_ns = crate::time::now_ns();
                match tref.core.on_syn_sent_step(seq, ack, flags, wnd, peer_mss, pmtu, now, ts_now_ns, opts) {
                    SynSentStep::SendRst => send_rst_now = true,
                    SynSentStep::AttemptFail => {
                        net.snmp.tcp_attempt_fails.fetch_add(1);
                        error = Some(ECONNREFUSED);
                        remove = true;
                    }
                    SynSentStep::Established => {
                        if let Some((ck, clen)) = parse_tcp_tfo_opt(d, hdr.doff) {
                            if clen >= 4 {
                                tcp_update_metrics(tref, Some((peer_mss as u16, &ck[..clen])));
                            }
                        }
                        wake = true;
                        let sn = tref.core.snd_nxt();
                        tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                        tref.output(now, cap, ttl, &mut tx);
                    }
                    SynSentStep::Ignore => {}
                }
            }
            St::Closed | St::Listen => {
                t.unlock();
                return;
            }
            _ => {
                let rcv_ws = if tref.core.rcv_wscale <= 14 { tref.core.rcv_wscale } else { 14 };
                let cur_wnd = compute_scaled_window(cap, tref.core.rcvbuf_len(), tref.core.use_wscale, rcv_ws);
                let rcv_wnd = max_u32(tref.core.adv_wnd, cur_wnd);
                let seg_len = (data.len() as u32).saturating_add(if (flags & FIN) != 0 { 1 } else { 0 });
                if (flags & RST) != 0 {
                    match tcp_rst_action(tref.core.rcv_nxt, rcv_wnd, seq) {
                        RstAction::Reset => {
                            let st_cur = tref.core.st();
                            if st_cur == St::SynRcvd {
                                dec_syn_parent = tref.take_syn_parent();
                                net.snmp.tcp_attempt_fails.fetch_add(1);
                            } else if st_cur == St::Established || st_cur == St::CloseWait {
                                net.snmp.tcp_estab_resets.fetch_add(1);
                            }
                            error = Some(rst_error_for_state(st_cur));
                            remove = true;
                        }
                        RstAction::ChallengeAck => {
                            let sn = tref.core.snd_nxt();
                            tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                        }
                        RstAction::Drop => {}
                    }
                } else if tref.core.st() != St::SynRcvd && !tcp_seg_acceptable(tref.core.rcv_nxt, rcv_wnd, seq, seg_len) {
                    let sn = tref.core.snd_nxt();
                    tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                } else if (flags & SYN) != 0 && tref.core.st() != St::SynRcvd {
                    let sn = tref.core.snd_nxt();
                    tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                } else if tref.core.paws_failed(hdr.peer_ts) {
                    net.snmp.tcp_paws_estab.fetch_add(1);
                    let sn = tref.core.snd_nxt();
                    tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                } else {
                    let eff_wnd = tref.core.scale_peer_wnd(wnd);
                    tref.core.on_valid_seg_preamble(hdr.peer_ts);
                    let eff_mss = tref.core.eff_mss();
                    let mut ack_challenge = false;
                    if (flags & ACK) != 0 {
                        let una = tref.core.snd_una;
                        let nxt = tref.core.snd_nxt();
                        if tref.core.st() != St::SynRcvd
                            && matches!(tcp_check_ack(una, nxt, max_u32(eff_wnd, 65535), ack), AckValidity::ChallengeAck)
                        {
                            tref.seg(nxt, ACK, &[], cap, ttl, &mut tx);
                            ack_challenge = true;
                        } else {
                            tref.core.mark_ack_recv(now);
                            if tref.core.use_sack {
                                let (sblks, scnt) = parse_tcp_sack_opts(d, hdr.doff);
                                tref.core.set_peer_sacks(sblks, scnt);
                            }
                            if tref.core.st() == St::SynRcvd {
                                let defer_sec = get_opt_i32(&tref.opts, 9, 1);
                                match tref.core.on_syn_rcvd_ack(ack, eff_wnd, !data.is_empty(), defer_sec, now) {
                                    0 => send_rst_now = true,
                                    1 => {
                                        net.snmp.tcp_passive_opens.fetch_add(1);
                                        dec_syn_parent = tref.take_syn_parent();
                                        wake_parent = dec_syn_parent.clone();
                                    }
                                    _ => {}
                                }
                            } else if tref.core.is_dup_ack(ack, data.len(), flags, eff_wnd) {
                                match tref.core.on_dup_ack(eff_mss, now) {
                                    DupAckAction::FastRetrans(off, rlen) => {
                                        net.snmp.tcp_fast_retrans.fetch_add(1);
                                        tref.rexmit_one(off, rlen, cap, ttl, &mut tx);
                                        tref.core.set_rto_deadline(now);
                                    }
                                    DupAckAction::None => {}
                                }
                            } else {
                                let l2 = get_opt_i32(&tref.opts, 8, 0);
                                let fin_tmo = net.sysctl.tcp_fin_timeout.load();
                                let ts_now_ns = crate::time::now_ns();
                                if let Some((fin_acked, rem, partial_hole)) = tref.core.on_ack_accepted(
                                    ack, nxt, eff_mss, now, ts_now_ns, hdr.peer_ts, l2, fin_tmo,
                                ) {
                                    if fin_acked {
                                        tcp_update_metrics(tref, None);
                                    }
                                    if rem {
                                        remove = true;
                                    }
                                    if tref.core.st() == St::TimeWait {
                                        check_tw_over = true;
                                        let twd = match tref.core.deadline { Some(d) => d, None => 0 };
                                        s.tw_deadline_ns.store_relaxed(twd);
                                        if tref.released {
                                            tref.ooo.clear();
                                            tref.opts.clear();
                                            tref.zc_errq.clear();
                                            tref.loop_peer = None;
                                        }
                                    }
                                    if let Some((off, rlen)) = partial_hole {
                                        tref.rexmit_one(off, rlen, cap, ttl, &mut tx);
                                    }
                                    wake = true;
                                }
                            }
                            if !send_rst_now && seq_le(una, ack) {
                                tref.core.repair_set_snd_wnd(eff_wnd);
                                s.peer_adv_wnd.store_relaxed(0);
                            }
                        }
                    }
                    if !send_rst_now && !ack_challenge {
                        if !data.is_empty() && tref.released && tref.core.can_accept_data() {
                            // RFC 1122 §4.2.2.13: data arriving for a closed (SOCK_DEAD) socket triggers RST.
                            let sn = tref.core.snd_nxt();
                            tref.seg(sn, RST | ACK, &[], cap, ttl, &mut tx);
                            error = Some(0);
                        } else {
                        let mut ack_needed = false;
                        if !data.is_empty() && tref.core.can_accept_data() {
                            if let Some(keep) = s.common.run_filter(data, 6, 0) {
                                let sock_keep = if super::BPF_SOCKMAP_ACTIVE.load() {
                                    let hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
                                    match hook {
                                        Some(h) => match h.on_rx(s.common.cookie, true, &data[..keep]) {
                                            Some(b) => b,
                                            None => true,
                                        },
                                        None => true,
                                    }
                                } else {
                                    true
                                };
                                let fdata = &data[..keep];
                                if sock_keep && !vfs::vops::vecdeque_is_empty(&tref.fast_chunks) {
                                    tref.drain_fast_chunks();
                                }
                                if sock_keep && tref.core.on_recv_data_prefix(seq, fdata, cap, now) {
                                    loop
                                        invariant
                                            tref.core.inv(),
                                    {
                                        let nxt = tref.core.rcv_nxt;
                                        let Some(k) = ooo_max_key_le(&tref.ooo, nxt) else { break; };
                                        let Some(v) = tref.ooo.remove(&k) else { break; };
                                        match tref.core.push_ooo_segment(k, &v, cap) {
                                            None => continue,
                                            Some(true) => break,
                                            Some(false) => {}
                                        }
                                    }
                                    wake = true;
                                    let qack = get_opt_i32(&tref.opts, 12, 0) != 0;
                                    let ooo_nonempty = !tref.ooo.is_empty();
                                    if tref.core.on_in_order_delack(qack, ooo_nonempty, now) {
                                        ack_needed = true;
                                    }
                                } else if seq_lt(tref.core.rcv_nxt, seq) && tref.ooo.len() < 256 {
                                    let wnd_lim = min_u32(max_u32(rcv_wnd, 1), 0x3fff_ffffu32);
                                    let wnd_end = tref.core.rcv_nxt.wrapping_add(wnd_lim);
                                    if seq_lt(seq, wnd_end) {
                                        let max_take = wnd_end.wrapping_sub(seq) as usize;
                                        let keep_n = min_usize(fdata.len(), max_take);
                                        if keep_n > 0 {
                                            tref.ooo.insert(seq, vfs::vops::vec_from_slice(&fdata[..keep_n]));
                                        }
                                    }
                                    ack_needed = true;
                                } else if seq_lt(seq, tref.core.rcv_nxt) {
                                    ack_needed = true;
                                }
                            }
                        }
                        if tref.core.try_accept_peer_fin(flags, seq, data.len(), now) {
                            ack_needed = true;
                            wake = true;
                            if tref.core.st() == St::TimeWait {
                                check_tw_over = true;
                                let twd = match tref.core.deadline { Some(d) => d, None => 0 };
                                s.tw_deadline_ns.store_relaxed(twd);
                                if tref.released {
                                    tref.ooo.clear();
                                    tref.opts.clear();
                                    tref.zc_errq.clear();
                                    tref.loop_peer = None;
                                }
                            }
                        } else if (flags & FIN) != 0 && tref.core.st() == St::TimeWait {
                            let twd = match tref.core.deadline { Some(d) => d, None => 0 };
                            s.tw_deadline_ns.store_relaxed(twd);
                            ack_needed = true;
                        }
                        if ack_needed {
                            let sn = tref.core.snd_nxt();
                            tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                        }
                        tref.output(now, cap, ttl, &mut tx);
                        }
                    }
                }
            }
        }
        let need_link_peer = !verify_csum
            && !remove
            && error.is_none()
            && !send_rst_now
            && tref.core.st() == St::Established
            && tref.loop_peer.is_none();
        s.post_tx(tref.core.rip, &mut tx);
        t.unlock();
        need_link_peer
    };
    if check_tw_over {
        s.mark_in_tw();
    }
    s.send_tx(&mut tx, depth);
    if need_link_peer {
        if let Some(peer) = conns_get(&(net.id, src, sport, dst, dport)) {
            let mut t = s.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            if tref.loop_peer.is_none() && tref.core.st() == St::Established {
                tref.loop_peer = Some(Shared::downgrade(&peer));
            }
            t.unlock();
        }
    }
    if check_tw_over && !remove {
        let max_tw = net.sysctl.tcp_max_tw_buckets.load_relaxed();
        if max_tw == 0 || net.tw_count.load_relaxed() > max_tw {
            remove = true;
        }
    }
    if let Some(p) = dec_syn_parent {
        let mut pt = p.t.lock_irqsave_inv();
        pt.borrow_mut().core.dec_syn_backlog();
        pt.unlock();
    }
    if send_rst_now {
        send_rst_depth(net, src, dst, sport, dport, seq, ack, flags, 0, depth);
        return;
    }
    if let Some(e) = error {
        s.abort(e);
    } else if remove {
        s.unhash();
        s.common.wake();
    } else if wake {
        s.common.wake();
    }
    if let Some(p) = wake_parent {
        let mut pt = p.t.lock_irqsave_inv();
        let ptref = pt.borrow_mut();
        if ptref.core.st() == St::Listen && ptref.backlog.len() <= ptref.core.max_backlog {
            ptref.backlog.push_back(s.clone());
            pt.unlock();
            p.common.wake();
        } else {
            pt.unlock();
            {
                let mut t = s.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                let sn = tref.core.snd_nxt();
                tref.seg(sn, RST | ACK, &[], cap, ttl, &mut tx);
                t.unlock();
            }
            flush_tx_depth(&mut tx, depth);
            s.abort(0);
        }
    }
}

/// An ICMP port unreachable for a SYN we sent.
pub fn refused(net: &NetNs, sport: u16, dst: Addr, dport: u16) {
    let mut hit: Vec<Shared<Tcp>> = Vec::new();
    let mut bi: usize = 0;
    while bi < CONNS_BUCKETS
        invariant 0 <= bi <= CONNS_BUCKETS,
        decreases CONNS_BUCKETS - bi,
    {
        if CONNS_LEN[bi].load() != 0 {
            let conns = CONNS[bi].lock_irqsave();
            #[cfg(not(verus_keep_ghost))]
            {
                for (k, v) in conns.iter() {
                    if k.0 == net.id && k.2 == sport && k.3 == dst && k.4 == dport {
                        hit.push(v.clone());
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let ckeys = vfs::vops::btree_keys(&*conns);
                let mut cki: usize = 0;
                while cki < ckeys.len()
                    invariant cki <= ckeys@.len(),
                    decreases ckeys@.len() - cki,
                {
                    let k = ckeys[cki];
                    if k.0 == net.id && k.2 == sport && k.3 == dst && k.4 == dport {
                        if let Some(v) = conns.get(&k) {
                            hit.push(v.clone());
                        }
                    }
                    cki += 1;
                }
            }
        }
        bi += 1;
    }
    let mut k = 0usize;
    while k < hit.len()
        invariant
            k <= hit@.len(),
        decreases hit@.len() - k,
    {
        let s = &hit[k];
        let t = s.t.lock_irqsave_inv();
        let is_ss = t.borrow().core.st() == St::SynSent;
        t.unlock();
        if is_ss {
            s.abort(ECONNREFUSED);
        }
        k += 1;
    }
}

/// The retransmission, persist, delayed-ACK, keepalive, user-timeout, FIN_WAIT2 and TIME_WAIT timers.
pub fn tick(now: u64) {
    let all = collect_tickable_conns(now);
    let mut k = 0usize;
    while k < all.len()
        invariant
            k <= all@.len(),
        decreases all@.len() - k,
    {
        let s = &all[k];
        k += 1;
        let cap = s.common.rcvbuf.load() as usize;
        let mut fail: Option<i32> = None;
        let mut gone = false;
        let mut wake_parent: Option<Shared<Tcp>> = None;
        let mut dec_syn_parent: Option<Shared<Tcp>> = None;
        let mut tx = Vec::new();
        {
            let mut t = s.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            if tref.core.st() == St::TimeWait {
                if tref.core.take_expired_deadline(now) {
                    tref.core.on_timewait_timeout();
                    s.tw_deadline_ns.store_relaxed(0);
                    gone = true;
                }
                t.unlock();
                if gone {
                    s.unhash();
                }
                continue;
            }
            let rip = tref.core.rip;
            let ttl = if inet::is_v4(rip) { s.ip.ttl.load() as u8 } else { s.ip6.hop_limit() };
            if tref.core.delack_due(now) {
                s.common.ns.snmp.tcp_delayed_acks.fetch_add(1);
                let sn = tref.core.snd_nxt();
                tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
            }
            let utime = get_opt_i32(&tref.opts, 18, 0);
            if tref.core.user_timeout_expired(utime, now) {
                fail = Some(ETIMEDOUT);
            }
            if fail.is_none() {
                let keepidle = get_opt_i32(&tref.opts, 4, 7200);
                let keepintvl = get_opt_i32(&tref.opts, 5, 75);
                let keepcnt = get_opt_i32(&tref.opts, 6, 9);
                match tref.core.keepalive_tick(now, s.common.keepalive.load(), keepidle, keepintvl, keepcnt) {
                    KeepaliveAction::Timeout => fail = Some(ETIMEDOUT),
                    KeepaliveAction::Probe(seq) => tref.seg(seq, ACK, &[0], cap, ttl, &mut tx),
                    KeepaliveAction::None => {}
                }
            }
            if fail.is_none() && tref.core.take_expired_deadline(now) {
                match tref.core.st() {
                    St::TimeWait => {
                        tref.core.on_timewait_timeout();
                        s.tw_deadline_ns.store_relaxed(0);
                        gone = true;
                    }
                    St::SynSent => {
                        let max_syn = match tref.opts.get(&7) {
                            Some(&v) => v,
                            None => s.common.ns.sysctl.tcp_syn_retries.load(),
                        };
                        match tref.core.on_syn_sent_timeout(max_syn) {
                            None => fail = Some(ETIMEDOUT),
                            Some(iss) => {
                                tref.seg(iss, SYN, &[], cap, ttl, &mut tx);
                                tref.core.arm(now);
                            }
                        }
                    }
                    St::SynRcvd => {
                        match tref.core.on_syn_rcvd_timeout() {
                            SynRcvdTimeout::DeferEstablished => {
                                dec_syn_parent = tref.take_syn_parent();
                                wake_parent = dec_syn_parent.clone();
                            }
                            SynRcvdTimeout::Drop => {
                                dec_syn_parent = tref.take_syn_parent();
                                gone = true;
                            }
                            SynRcvdTimeout::Retry(iss) => {
                                tref.seg(iss, SYN | ACK, &[], cap, ttl, &mut tx);
                                tref.core.arm(now);
                            }
                        }
                    }
                    St::Established | St::CloseWait | St::FinWait1 | St::Closing | St::LastAck => {
                        match tref.core.on_data_timeout() {
                            DataTimeout::ZeroWndProbe(b0, seq) => {
                                tref.seg(seq, ACK, &[b0], cap, ttl, &mut tx);
                                tref.core.arm(now);
                            }
                            DataTimeout::SnmpTimeoutFail => {
                                s.common.ns.snmp.tcp_timeouts.fetch_add(1);
                                fail = Some(ETIMEDOUT);
                            }
                            DataTimeout::RetransData(take) => {
                                s.common.ns.snmp.tcp_timeouts.fetch_add(1);
                                tref.rexmit_one(0, take, cap, ttl, &mut tx);
                                tref.core.arm(now);
                            }
                            DataTimeout::RetransFin(seq) => {
                                s.common.ns.snmp.tcp_timeouts.fetch_add(1);
                                tref.seg(seq, FIN | ACK, &[], cap, ttl, &mut tx);
                                tref.core.arm(now);
                            }
                            DataTimeout::None => {}
                        }
                    }
                    St::FinWait2 => {
                        gone = true;
                    }
                    _ => {}
                }
            }
            s.post_tx(t.borrow().core.rip, &mut tx);
            t.unlock();
        }
        s.send_tx(&mut tx, 4u8);
        if let Some(p) = dec_syn_parent {
            let mut pt = p.t.lock_irqsave_inv();
            pt.borrow_mut().core.dec_syn_backlog();
            pt.unlock();
        }
        if let Some(p) = wake_parent {
            let mut pt = p.t.lock_irqsave_inv();
            let ptref = pt.borrow_mut();
            if ptref.core.st() == St::Listen && ptref.backlog.len() < ptref.core.max_backlog {
                ptref.backlog.push_back(s.clone());
                pt.unlock();
                p.common.wake();
            } else {
                pt.unlock();
                fail = Some(0);
            }
        }
        if let Some(e) = fail {
            s.abort(e);
        } else if gone {
            s.unhash();
            s.common.wake();
        }
    }
}

fn snapshot_bound_ports(self_id: u64, ns: u32) -> Vec<(u16, Addr, u16, bool, bool, bool, bool, u32)> {
    let bound = upgrade_live_weaks(&BOUND);
    let mut out: Vec<(u16, Addr, u16, bool, bool, bool, bool, u32)> = Vec::with_capacity(bound.len());
    let mut k = 0usize;
    while k < bound.len()
        invariant
            k <= bound@.len(),
        decreases bound@.len() - k,
    {
        let s = &bound[k];
        if s.id != self_id && s.common.ns.id == ns {
            let sfam = s.family.load();
            let sv6 = sfam == AF_INET6 && s.ip6.v6only.load();
            let t = s.t.lock_irqsave_inv();
            let tref = t.borrow();
            let lport = tref.core.lport;
            let lip = tref.core.lip;
            let is_listen = tref.core.st() == St::Listen;
            t.unlock();
            out.push((lport, lip, sfam, sv6, s.common.reuseaddr.load(), s.common.reuseport.load(), is_listen, s.common.uid.load()));
        }
        k += 1;
    }
    out
}

fn snapshot_conn_ports(ns: u32) -> Vec<(u16, Addr)> {
    let mut out: Vec<(u16, Addr)> = Vec::with_capacity(64);
    let mut bi: usize = 0;
    while bi < CONNS_BUCKETS
        invariant 0 <= bi <= CONNS_BUCKETS,
        decreases CONNS_BUCKETS - bi,
    {
        if CONNS_LEN[bi].load() != 0 {
            let conns = CONNS[bi].lock_irqsave();
            #[cfg(not(verus_keep_ghost))]
            {
                for ck in conns.keys() {
                    if ck.0 == ns {
                        out.push((ck.2, ck.1));
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let ckeys = vfs::vops::btree_keys(&*conns);
                let mut cki: usize = 0;
                while cki < ckeys.len()
                    invariant cki <= ckeys@.len(),
                    decreases ckeys@.len() - cki,
                {
                    let ck = &ckeys[cki];
                    if ck.0 == ns {
                        out.push((ck.2, ck.1));
                    }
                    cki += 1;
                }
            }
        }
        bi += 1;
    }
    out
}

fn port_used_snapped(
    port: u16,
    lip: Addr,
    fam: u16,
    v6: bool,
    reuse: bool,
    my_rp: bool,
    my_uid: u32,
    bound_snap: &Vec<(u16, Addr, u16, bool, bool, bool, bool, u32)>,
    conn_snap: Option<&Vec<(u16, Addr)>>,
) -> bool {
    let me = (lip, fam, v6);
    let mut k = 0usize;
    while k < bound_snap.len()
        invariant
            k <= bound_snap@.len(),
        decreases bound_snap@.len() - k,
    {
        let &(bport, blip, sfam, sv6, sreuseaddr, sreuseport, is_listen, suid) = &bound_snap[k];
        if bport == port && inet::overlap((blip, sfam, sv6), me) {
            if !(my_rp && sreuseport && my_uid == suid) {
                let ok_reuse = reuse && sreuseaddr && !is_listen;
                if !ok_reuse {
                    return true;
                }
            }
        }
        k += 1;
    }
    if let Some(cs) = conn_snap {
        let mut ci = 0usize;
        while ci < cs.len()
            invariant
                ci <= cs@.len(),
            decreases cs@.len() - ci,
        {
            let &(cport, clip) = &cs[ci];
            if cport == port && (clip == lip || inet::is_any(lip)) {
                return true;
            }
            ci += 1;
        }
    }
    false
}

fn conn_port_busy(
    net_id: u32,
    p: u16,
    lip: Addr,
    ip: Addr,
    port: u16,
    tw_reuse: i32,
    is_lo: bool,
) -> bool {
    let Some(o) = conns_get(&(net_id, lip, p, ip, port)) else {
        return false;
    };
    let ot = o.t.lock_irqsave_inv();
    let is_tw = ot.borrow().core.st() == St::TimeWait;
    ot.unlock();
    if !is_tw {
        return true;
    }
    !(tw_reuse == 1 || (tw_reuse == 2 && is_lo))
}

fn connect_port_busy(
    net_id: u32,
    p: u16,
    any_lip: Addr,
    sfam: u16,
    sv6: bool,
    lip: Addr,
    ip: Addr,
    port: u16,
    tw_reuse: i32,
    is_lo: bool,
    bound_snap: &Vec<(u16, Addr, u16, bool, bool, bool, bool, u32)>,
) -> bool {
    let mut k = 0usize;
    while k < bound_snap.len()
        invariant
            k <= bound_snap@.len(),
        decreases bound_snap@.len() - k,
    {
        let &(bport, blip, tf, tv, _, _, _, _) = &bound_snap[k];
        if bport == p && inet::overlap((blip, tf, tv), (any_lip, sfam, sv6)) {
            return true;
        }
        k += 1;
    }
    conn_port_busy(net_id, p, lip, ip, port, tw_reuse, is_lo)
}

fn is_simple_int_tcp_opt(name: u32) -> bool {
    (1 <= name && name <= 10)
        || name == 12
        || (16 <= name && name <= 18)
        || name == 23
        || name == 25
        || name == 27
        || name == 30
        || name == 34
        || name == 36
        || name == 37
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn is_loopback_direct_env_ok(net: &NetNs, lip: Addr, rip: Addr, oif: u32) -> bool {
    if !net.lo.up()
        || (oif != 0 && oif != net.lo.index)
        || super::xfrm::XFRM_ACTIVE.load_relaxed()
        || super::xtables::XTABLES_ACTIVE.load_relaxed()
        || super::BPF_SOCKMAP_ACTIVE.load_relaxed()
        || net.lo_route_custom.load_relaxed()
        || net.pmtu4_nonempty.load_relaxed()
        || net.pmtu6_nonempty.load_relaxed()
        || net.has_custom_rules.load_relaxed()
    {
        return false;
    }
    if inet::is_v4(rip) {
        let d4 = inet::v4_of(rip);
        let s4 = if inet::is_any(lip) { 0 } else { inet::v4_of(lip) };
        (d4 >> 24) == 127
            && (s4 >> 28) != 0xe
            && !super::packet::PKT_LO_IPV4.load_relaxed()
            && super::raw::RAW4_TCP_ACTIVE.load_relaxed() == 0
    } else {
        rip == 1u128
            && (lip >> 120) != 0xff
            && !super::packet::PKT_LO_IPV6.load_relaxed()
            && super::raw::RAW6_TCP_ACTIVE.load_relaxed() == 0
    }
}

impl Tcp {
    /// Zero-scratch-copy send directly from user memory into `sndbuf` pages.
    /// Returns `None` when rare flags/repair/BPF hooks require the generic `send()` path.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn send_from_user(&self, ubuf: u64, len: usize, flags: u32, nb: bool) -> Option<Result<usize, i32>> {
        if len == 0
            || (flags & (MSG_OOB | 0x2000_0000 | 0x0400_0000)) != 0
            || super::BPF_SOCKMAP_ACTIVE.load_relaxed()
        {
            return None;
        }
        let limit = self.common.sndbuf.load() as usize;
        if limit < 4096usize {
            return None;
        }
        let total_len = min_usize(len, 1 << 20);
        if !crate::uaccess::access_ok(ubuf, total_len) {
            return Some(Err(EFAULT));
        }
        let mut done: usize = 0;
        let mut pgs: Vec<Vec<u8>> = Vec::new();
        let mut pg_idx: usize = 0;
        loop {
            if pg_idx >= pgs.len() {
                pgs.clear();
                pg_idx = 0;
                let rem = total_len.saturating_sub(done);
                if rem == 0 {
                    super::ip::drain_rx_now();
                    return Some(Ok(done));
                }
                let batch = min_usize(rem, 65536usize);
                let mut used_64k = false;
                if batch >= 16384 && (flags & MSG_MORE) == 0 && limit >= batch {
                    used_64k = true;
                    let mut bulk_buf = {
                        let pcp = {
                            let mut g = TCP_64K_POOL.this().lock_irqsave();
                            g.pop()
                        };
                        match pcp {
                            Some(v) if v.len() == 65536usize => v,
                            _ => {
                                let sh = {
                                    let mut sg = TCP_64K_SHARED.lock_irqsave();
                                    sg.pop()
                                };
                                match sh {
                                    Some(v) if v.len() == 65536usize => v,
                                    _ => vfs::vops::vec_zeroed(65536usize),
                                }
                            }
                        }
                    };
                    if crate::uaccess::copy_from_user(&mut bulk_buf[..batch], ubuf.wrapping_add(done as u64)).is_err() {
                        if bulk_buf.len() == 65536usize {
                            let mut rem = Some(bulk_buf);
                            {
                                let mut g = TCP_64K_POOL.this().lock_irqsave();
                                if g.len() < 8 {
                                    if let Some(v) = rem.take() { g.push(v); }
                                }
                            }
                            if let Some(v) = rem {
                                let mut sg = TCP_64K_SHARED.lock_irqsave();
                                if sg.len() < 16 { sg.push(v); }
                            }
                        }
                        return Some(if done > 0 { Ok(done) } else { Err(EFAULT) });
                    }
                    let mut bulk_opt: Option<Vec<u8>> = Some(bulk_buf);
                    let mut fast_ok = false;
                    {
                        let _txg = self.tx_mu.lock();
                        let fast_prep: Option<(Shared<Tcp>, Shared<NetNs>, u32, bool, u32, Option<u64>)> = if self.common.err.load() == 0 {
                            let mut t = self.t.lock_irqsave_inv();
                            let tref = t.borrow_mut();
                            let pw = if self.peer_adv_wnd.load_relaxed() != 0 {
                                self.peer_adv_wnd.swap(0)
                            } else {
                                0
                            };
                            if pw != 0 {
                                tref.core.sync_fast_wnd(pw);
                            }
                            let res = if tref.repair == 0 && tref.core.can_fast_loopback_send(batch) {
                                match &tref.loop_peer {
                                    Some(wp) => match wp.upgrade() {
                                        Some(peer) => {
                                            if !peer.common.has_filter.load_relaxed()
                                                && is_loopback_direct_env_ok(&tref.net, tref.core.lip, tref.core.rip, tref.core.oif)
                                            {
                                                let sn = tref.core.snd_nxt();
                                                let is4 = inet::is_v4(tref.core.rip);
                                                let netc = tref.net.clone();
                                                let (old_una, old_first) = tref.core.begin_fast_loopback_send(batch);
                                                Some((peer, netc, sn, is4, old_una, old_first))
                                            } else {
                                                None
                                            }
                                        }
                                        None => None,
                                    },
                                    None => None,
                                }
                            } else {
                                None
                            };
                            t.unlock();
                            res
                        } else {
                            None
                        };
                        if let Some((peer, net, seq, is_v4, old_una, old_first)) = fast_prep {
                            let peer_cap = peer.common.rcvbuf.load() as usize;
                            let peer_adv = {
                                let mut pt = peer.t.lock_irqsave_inv();
                                let ptref = pt.borrow_mut();
                                let adv = if !ptref.released && ptref.fast_chunks.len() < 8 && ptref.ooo.is_empty() && ptref.core.rcv_nxt == seq {
                                    if let Some(adv_w) = ptref.core.advance_rcv_direct_len(batch, ptref.fast_chunks_bytes, peer_cap) {
                                        if let Some(bb) = vfs::vops::mem_replace(&mut bulk_opt, None) {
                                            ptref.fast_chunks.push_back((bb, 0, batch));
                                            ptref.fast_chunks_bytes = ptref.fast_chunks_bytes.saturating_add(batch);
                                            Some(adv_w)
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                };
                                pt.unlock();
                                adv
                            };
                            if let Some(new_adv) = peer_adv {
                                if new_adv != self.peer_adv_wnd.load_relaxed() {
                                    self.peer_adv_wnd.store_relaxed(new_adv);
                                }
                                vfs::vops::drop_val(_txg);
                                let n_segs: u64 = if batch > 65496usize { 2u64 } else { 1u64 };
                                let hdr_len: usize = if is_v4 { 20usize } else { 40usize };
                                let tot_b = (batch as u64).saturating_add(n_segs.saturating_mul(hdr_len as u64));
                                net.snmp.tcp_out_segs.fetch_add_relaxed(n_segs);
                                net.snmp.tcp_in_segs.fetch_add_relaxed(n_segs);
                                if is_v4 {
                                    net.snmp.ip_out_requests.fetch_add_relaxed(n_segs);
                                    net.snmp.ip_in_receives.fetch_add_relaxed(n_segs);
                                    net.snmp.ip_in_delivers.fetch_add_relaxed(n_segs);
                                } else {
                                    net.snmp.ip6_out_requests.fetch_add_relaxed(n_segs);
                                    net.snmp.ip6_in_receives.fetch_add_relaxed(n_segs);
                                    net.snmp.ip6_in_delivers.fetch_add_relaxed(n_segs);
                                }
                                net.lo.stats.tx_packets.fetch_add_relaxed(n_segs);
                                net.lo.stats.tx_bytes.fetch_add_relaxed(tot_b);
                                net.lo.stats.rx_packets.fetch_add_relaxed(n_segs);
                                net.lo.stats.rx_bytes.fetch_add_relaxed(tot_b);
                                peer.common.wake();
                                done = done.saturating_add(batch);
                                fast_ok = true;
                            } else {
                                let mut t = self.t.lock_irqsave_inv();
                                t.borrow_mut().core.rollback_fast_loopback_send(batch, old_una, old_first);
                                t.unlock();
                                vfs::vops::drop_val(_txg);
                            }
                        } else {
                            vfs::vops::drop_val(_txg);
                        }
                    }
                    if fast_ok {
                        pg_idx = pgs.len();
                        if done >= total_len {
                            return Some(Ok(done));
                        }
                        continue;
                    }
                    if let Some(bb) = vfs::vops::mem_replace(&mut bulk_opt, None) {
                        let n_full = batch >> 12usize;
                        let tail_rem = batch & 4095usize;
                        if n_full > 0 {
                            take_tcp_pages_batch(n_full, &mut pgs);
                        }
                        if tail_rem > 0 {
                            pgs.push(vfs::vops::vec_zeroed(tail_rem));
                        }
                        let mut boff: usize = 0;
                        let mut pgi: usize = 0;
                        while pgi < pgs.len()
                            invariant
                                0 <= pgi <= pgs@.len(),
                                boff <= batch,
                            decreases pgs@.len() - pgi,
                        {
                            let plen = pgs[pgi].len();
                            if plen <= batch - boff && batch <= bb.len() {
                                vfs::vops::slice_copy(pgs[pgi].as_mut_slice(), &bb[boff..boff + plen]);
                                boff += plen;
                            }
                            pgi += 1;
                        }
                        if bb.len() == 65536usize {
                            let mut rem = Some(bb);
                            {
                                let mut g = TCP_64K_POOL.this().lock_irqsave();
                                if g.len() < 8 {
                                    if let Some(v) = rem.take() { g.push(v); }
                                }
                            }
                            if let Some(v) = rem {
                                let mut sg = TCP_64K_SHARED.lock_irqsave();
                                if sg.len() < 16 { sg.push(v); }
                            }
                        }
                    }
                }
                let tail_rem = batch & 4095usize;
                if !used_64k {
                    let n_full = batch >> 12usize;
                    if n_full > 0 {
                        take_tcp_pages_batch(n_full, &mut pgs);
                    }
                    if tail_rem > 0 {
                        pgs.push(vfs::vops::vec_zeroed(tail_rem));
                    }
                    if crate::uaccess::copy_from_user_vecs(&mut pgs, ubuf.wrapping_add(done as u64), batch).is_err() {
                        put_tcp_pages_batch(&mut pgs);
                        return Some(if done > 0 { Ok(done) } else { Err(EFAULT) });
                    }
                }
                if tail_rem == 0 && (flags & MSG_MORE) == 0 && !pgs.is_empty() {
                    let _txg = self.tx_mu.lock();
                    let fast_prep: Option<(Shared<Tcp>, Shared<NetNs>, u32, bool, u32, Option<u64>)> = if self.common.err.load() == 0 {
                        let mut t = self.t.lock_irqsave_inv();
                        let tref = t.borrow_mut();
                        let pw = if self.peer_adv_wnd.load_relaxed() != 0 {
                            self.peer_adv_wnd.swap(0)
                        } else {
                            0
                        };
                        if pw != 0 {
                            tref.core.sync_fast_wnd(pw);
                        }
                        let res = if tref.repair == 0 && tref.core.can_fast_loopback_send(batch) {
                            match &tref.loop_peer {
                                Some(wp) => match wp.upgrade() {
                                    Some(peer) => {
                                        if !peer.common.has_filter.load_relaxed()
                                            && is_loopback_direct_env_ok(&tref.net, tref.core.lip, tref.core.rip, tref.core.oif)
                                        {
                                            let sn = tref.core.snd_nxt();
                                            let is4 = inet::is_v4(tref.core.rip);
                                            let netc = tref.net.clone();
                                            let (old_una, old_first) = tref.core.begin_fast_loopback_send(batch);
                                            Some((peer, netc, sn, is4, old_una, old_first))
                                        } else {
                                            None
                                        }
                                    }
                                    None => None,
                                },
                                None => None,
                            }
                        } else {
                            None
                        };
                        t.unlock();
                        res
                    } else {
                        None
                    };
                    if let Some((peer, net, seq, is_v4, old_una, old_first)) = fast_prep {
                        let peer_cap = peer.common.rcvbuf.load() as usize;
                        let peer_adv = {
                            let mut pt = peer.t.lock_irqsave_inv();
                            let ptref = pt.borrow_mut();
                            if !vfs::vops::vecdeque_is_empty(&ptref.fast_chunks) {
                                ptref.drain_fast_chunks();
                            }
                            let adv = if !ptref.released && ptref.ooo.is_empty() && ptref.core.rcv_nxt == seq {
                                ptref.core.push_recv_direct_pages(&mut pgs, batch, peer_cap)
                            } else {
                                None
                            };
                            pt.unlock();
                            adv
                        };
                        if let Some(new_adv) = peer_adv {
                            if new_adv != self.peer_adv_wnd.load_relaxed() {
                                self.peer_adv_wnd.store_relaxed(new_adv);
                            }
                            vfs::vops::drop_val(_txg);
                            let n_segs: u64 = if batch > 65496usize { 2u64 } else { 1u64 };
                            let hdr_len: usize = if is_v4 { 20usize } else { 40usize };
                            let tot_b = (batch as u64).saturating_add(n_segs.saturating_mul(hdr_len as u64));
                            net.snmp.tcp_out_segs.fetch_add_relaxed(n_segs);
                            net.snmp.tcp_in_segs.fetch_add_relaxed(n_segs);
                            if is_v4 {
                                net.snmp.ip_out_requests.fetch_add_relaxed(n_segs);
                                net.snmp.ip_in_receives.fetch_add_relaxed(n_segs);
                                net.snmp.ip_in_delivers.fetch_add_relaxed(n_segs);
                            } else {
                                net.snmp.ip6_out_requests.fetch_add_relaxed(n_segs);
                                net.snmp.ip6_in_receives.fetch_add_relaxed(n_segs);
                                net.snmp.ip6_in_delivers.fetch_add_relaxed(n_segs);
                            }
                            net.lo.stats.tx_packets.fetch_add_relaxed(n_segs);
                            net.lo.stats.tx_bytes.fetch_add_relaxed(tot_b);
                            net.lo.stats.rx_packets.fetch_add_relaxed(n_segs);
                            net.lo.stats.rx_bytes.fetch_add_relaxed(tot_b);
                            peer.common.wake();
                            done = done.saturating_add(batch);
                            pg_idx = pgs.len();
                            if done >= total_len {
                                return Some(Ok(done));
                            }
                            continue;
                        } else {
                            let mut t = self.t.lock_irqsave_inv();
                            t.borrow_mut().core.rollback_fast_loopback_send(batch, old_una, old_first);
                            t.unlock();
                        }
                    }
                    vfs::vops::drop_val(_txg);
                }
            }
            let mut tx = Vec::new();
            let mut need_connect_wait = false;
            let mut fall_back = false;
            let mut early: Option<Result<usize, i32>> = None;
            {
                let _txg = self.tx_mu.lock();
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                let pw = self.peer_adv_wnd.swap(0);
                if pw != 0 {
                    tref.core.sync_fast_wnd(pw);
                }
                if done == 0 && tref.repair > 0 {
                    fall_back = true;
                } else {
                    let st = tref.core.st();
                    if st == St::SynSent || st == St::SynRcvd {
                        need_connect_wait = true;
                    } else {
                        let e = self.common.err.load();
                        if e != 0 {
                            self.common.err.store(0);
                            early = Some(if done > 0 { Ok(done) } else { Err(if e == ECONNRESET { EPIPE } else { e }) });
                        } else if !((st == St::Established || st == St::CloseWait) && !tref.core.shut_wr) {
                            early = Some(if done > 0 { Ok(done) } else { Err(EPIPE) });
                        } else {
                            let more = (flags & MSG_MORE) != 0;
                            let cur_idx = min_usize(pg_idx, pgs.len());
                            let (mut pushed, new_idx) = tref.core.push_send_pages(&mut pgs, cur_idx, limit, more);
                            pg_idx = new_idx;
                            if pushed == 0 && pg_idx < pgs.len() {
                                let p2 = tref.core.push_send_data(pgs[pg_idx].as_slice(), limit, more);
                                if p2 > 0 {
                                    let plen = pgs[pg_idx].len();
                                    if p2 >= plen {
                                        let _ = vfs::vops::mem_replace(&mut pgs[pg_idx], Vec::new());
                                        pg_idx += 1;
                                    } else {
                                        let tail = vfs::vops::vec_from_slice(&pgs[pg_idx].as_slice()[p2..plen]);
                                        let _ = vfs::vops::mem_replace(&mut pgs[pg_idx], tail);
                                    }
                                    pushed = p2;
                                }
                            }
                            if pushed > 0 {
                                done = done.saturating_add(pushed);
                                let now = crate::time::now_ns();
                                let cap = self.common.rcvbuf.load() as usize;
                                let rip = tref.core.rip;
                                let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
                                tref.output(now, cap, ttl, &mut tx);
                            }
                        }
                    }
                }
                self.post_tx(t.borrow().core.rip, &mut tx);
                t.unlock();
            }
            if fall_back {
                put_tcp_pages_batch(&mut pgs);
                return None;
            }
            if need_connect_wait {
                if let Err(e) = self.common.wait(nb, true, || {
                    let t = self.t.lock_irqsave_inv();
                    let st = t.borrow().core.st();
                    t.unlock();
                    st != St::SynSent && st != St::SynRcvd
                }) {
                    put_tcp_pages_batch(&mut pgs);
                    return Some(Err(e));
                }
                continue;
            }
            if let Some(r) = early {
                put_tcp_pages_batch(&mut pgs);
                return Some(r);
            }
            self.send_tx(&mut tx, 4u8);
            if done >= total_len {
                super::ip::drain_rx_now();
                return Some(Ok(done));
            }
            if pg_idx >= pgs.len() {
                continue;
            }
            if let Err(e) = self.common.wait(nb, true, || {
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let st = tref.core.st();
                let ready = tref.core.sndbuf_len() < limit || !(st == St::Established || st == St::CloseWait) || self.common.err.load() != 0;
                t.unlock();
                ready
            }) {
                put_tcp_pages_batch(&mut pgs);
                return Some(if done > 0 { Ok(done) } else { Err(e) });
            }
        }
    }

    /// Zero-scratch-copy receive directly from `rcvbuf` pages into user memory.
    /// Returns `None` when rare flags/peek/repair/BPF hooks require the generic `recv()` path.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn recv_to_user(&self, ubuf: u64, len: usize, flags: u32, nb: bool) -> Option<Result<usize, i32>> {
        if len == 0
            || (flags & (MSG_OOB | MSG_PEEK | MSG_ERRQUEUE)) != 0
            || super::BPF_SOCKMAP_ACTIVE.load_relaxed()
            || self.common.peek_off.load() > 0
            // An ingress cgroup program must decide before any byte reaches
            // user memory; the callers' kernel-buffer path filters first.
            || super::cgroup_skb_ingress_may_apply(self.family.load())
        {
            return None;
        }
        let total_len = min_usize(len, 1 << 20);
        if !crate::uaccess::access_ok(ubuf, total_len) {
            return Some(Err(EFAULT));
        }
        let cap = self.common.rcvbuf.load() as usize;
        let lowat = min_usize(max_usize(self.common.rcvlowat.load() as usize, 1), max_usize(cap, 1));
        let want = if (flags & MSG_WAITALL) != 0 {
            total_len
        } else {
            min_usize(total_len, lowat)
        };
        let mut n: usize = 0;
        let mut checked_init = false;
        loop {
            let mut tx = Vec::new();
            let mut fall_back = false;
            let mut ret: Option<Result<usize, i32>> = None;
            let mut chunks: Vec<(Vec<u8>, usize, usize)> = Vec::new();
            let mut direct_fc: Option<(Vec<u8>, usize, usize)> = None;
            let mut k: usize = 0;
            {
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                if !checked_init {
                    checked_init = true;
                    if tref.repair > 0 && tref.repair_queue == 2 {
                        fall_back = true;
                    } else if tref.core.st() == St::Listen {
                        ret = Some(Err(ENOTCONN));
                    } else if tref.core.st() == St::Closed && !tref.core.was_connected && tref.core.rcvbuf_is_empty() && vfs::vops::vecdeque_is_empty(&tref.fast_chunks) && self.common.err.load() == 0 {
                        ret = Some(Err(ENOTCONN));
                    }
                }
                if !fall_back && ret.is_none() {
                    let mut fc_handled = false;
                    if !vfs::vops::vecdeque_is_empty(&tref.fast_chunks) {
                        let front_avail = match vfs::vops::vecdeque_front(&tref.fast_chunks) {
                            Some((_, o_fc, e_fc)) => if *e_fc > *o_fc { *e_fc - *o_fc } else { 0usize },
                            None => 0usize,
                        };
                        if front_avail > 0 && front_avail <= total_len.saturating_sub(n) {
                            if let Some((buf_fc, o_fc, e_fc)) = tref.fast_chunks.pop_front() {
                                if o_fc < e_fc && e_fc <= buf_fc.len() {
                                    fc_handled = true;
                                    k = e_fc - o_fc;
                                    tref.fast_chunks_bytes = tref.fast_chunks_bytes.saturating_sub(k);
                                    direct_fc = Some((buf_fc, o_fc, e_fc));
                                    let reopen = tref.core.reopen_rcv_direct(tref.fast_chunks_bytes, cap);
                                    let poff = self.common.peek_off.load();
                                    if poff >= 0 {
                                        self.common.peek_off.store((poff as usize).saturating_sub(k) as i32);
                                    }
                                    if reopen {
                                        let rip = tref.core.rip;
                                        let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
                                        let sn = tref.core.snd_nxt();
                                        tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                                    }
                                } else {
                                    tref.drain_fast_chunks();
                                }
                            }
                        } else {
                            tref.drain_fast_chunks();
                        }
                    }
                    if !fc_handled {
                        let (ch, got, reopen) = tref.core.recv_take_chunks(total_len.saturating_sub(n), cap);
                        chunks = ch;
                        k = got;
                        if k > 0 {
                            let poff = self.common.peek_off.load();
                            if poff >= 0 {
                                self.common.peek_off.store((poff as usize).saturating_sub(k) as i32);
                            }
                        }
                        if reopen {
                            let rip = tref.core.rip;
                            let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
                            let sn = tref.core.snd_nxt();
                            tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                        }
                    }
                    let next_n = n.saturating_add(k);
                    if next_n >= want {
                        ret = Some(Ok(next_n));
                    } else {
                        let e = self.common.err.load();
                        if e != 0 && tref.core.rcvbuf_is_empty() && vfs::vops::vecdeque_is_empty(&tref.fast_chunks) {
                            ret = Some(if next_n > 0 {
                                Ok(next_n)
                            } else {
                                self.common.err.store(0);
                                Err(e)
                            });
                        } else if tref.core.peer_fin || tref.core.shut_rd || (tref.core.st() == St::Closed && tref.core.was_connected) {
                            ret = Some(Ok(next_n));
                        }
                    }
                }
                self.post_tx(t.borrow().core.rip, &mut tx);
                t.unlock();
            }
            if fall_back {
                return None;
            }
            self.send_tx(&mut tx, 4u8);
            if k > 0 {
                if let Some((buf_fc, o_fc, e_fc)) = direct_fc {
                    let faulted = crate::uaccess::copy_to_user(ubuf.wrapping_add(n as u64), &buf_fc[o_fc..e_fc]).is_err();
                    if !faulted {
                        n = n.saturating_add(k);
                    }
                    if buf_fc.len() == 65536usize {
                        let mut rem = Some(buf_fc);
                        {
                            let mut g = TCP_64K_POOL.this().lock_irqsave();
                            if g.len() < 8 {
                                if let Some(v) = rem.take() { g.push(v); }
                            }
                        }
                        if let Some(v) = rem {
                            let mut sg = TCP_64K_SHARED.lock_irqsave();
                            if sg.len() < 16 { sg.push(v); }
                        }
                    }
                    if faulted {
                        return Some(if n > 0 { Ok(n) } else { Err(EFAULT) });
                    }
                } else {
                    let faulted = crate::uaccess::copy_to_user_vec_slices(ubuf.wrapping_add(n as u64), &chunks, k).is_err();
                    if !faulted {
                        n = n.saturating_add(k);
                    }
                    put_tcp_chunks_batch(&mut chunks);
                    if faulted {
                        return Some(if n > 0 { Ok(n) } else { Err(EFAULT) });
                    }
                }
            }
            if let Some(r) = ret {
                return Some(r);
            }
            if let Err(e) = self.common.wait(nb, false, || {
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let ready = !tref.core.rcvbuf_is_empty() || !vfs::vops::vecdeque_is_empty(&tref.fast_chunks) || tref.core.peer_fin || tref.core.shut_rd || tref.core.st() == St::Closed || self.common.err.load() != 0;
                t.unlock();
                ready
            }) {
                return Some(if n > 0 { Ok(n) } else { Err(e) });
            }
        }
    }
}

impl Socket for Tcp {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { self.family.load() }
    fn sock_type(&self) -> u32 { SOCK_STREAM }
    fn protocol(&self) -> u32 { inet::IPPROTO_TCP }
    fn is_tcp(&self) -> bool { true }

    fn bind(&self, a: &[u8]) -> Result<(), i32> {
        let fam = self.family.load();
        let v6only = fam == AF_INET6 && self.ip6.v6only.load();
        let unspec_any = if fam == AF_INET && inet::family_of(a) == 0 && a.len() >= 16 {
            match inet::parse(a) {
                Ok(x) => x.0 == 0,
                Err(_) => false,
            }
        } else {
            false
        };
        let (ip, port) = if unspec_any {
            (inet::v4(0), ip::read_u16_be(a, 2))
        } else {
            tcp_parse_sockaddr(a, fam, v6only, false)?
        };
        {
            let t = self.t.lock_irqsave_inv();
            let tref = t.borrow();
            if tref.core.lport != 0 || (tref.core.addr_locked && self.ip.bind_no_port.load()) || tref.core.st() != St::Closed {
                return Err(EINVAL);
            }
            t.unlock();
        }
        let net = self.common.ns.clone();
        inet::check_local(&net, ip)?;
        inet::check_port(&net, port)?;
        if port == 0 && self.ip.bind_no_port.load() {
            let mut t = self.t.lock_irqsave_inv();
            t.borrow_mut().core.set_bind_no_port(ip, inet::is_any(ip));
            t.unlock();
            return Ok(());
        }
        let reuse = self.common.reuseaddr.load();
        let srng = self.ip.local_port_range.load();
        let chosen = if port == 0 {
            let my_rp = self.common.reuseport.load();
            let my_uid = self.common.uid.load();
            let bound_snap = snapshot_bound_ports(self.id, net.id);
            let conn_snap = if !my_rp { Some(snapshot_conn_ports(net.id)) } else { None };
            match inet::pick_port_ns(&net, srng, |p| port_used_snapped(p, ip, fam, v6only, false, my_rp, my_uid, &bound_snap, conn_snap.as_ref())) {
                Some(p) => p,
                None => return Err(EADDRINUSE),
            }
        } else {
            if self.port_used(port, ip, reuse) {
                return Err(EADDRINUSE);
            }
            port
        };
        {
            let mut t = self.t.lock_irqsave_inv();
            t.borrow_mut().core.set_bound(ip, chosen, port != 0, inet::is_any(ip));
            t.unlock();
        }
        BOUND.lock_irqsave().push(self.me.clone());
        self.in_bound.store(true);
        Ok(())
    }

    fn listen(&self, backlog: i32) -> Result<(), i32> {
        let fam = self.family.load();
        let (need_port, lip) = {
            let t = self.t.lock_irqsave_inv();
            let tref = t.borrow();
            let res = (tref.core.lport == 0, tref.core.lip);
            t.unlock();
            res
        };
        if need_port {
            let bind_ip = if inet::is_any(lip) { inet::any_for(fam) } else { lip };
            let srng = self.ip.local_port_range.load();
            let v6 = fam == AF_INET6 && self.ip6.v6only.load();
            let my_rp = self.common.reuseport.load();
            let my_uid = self.common.uid.load();
            let bound_snap = snapshot_bound_ports(self.id, self.common.ns.id);
            let conn_snap = if !my_rp { Some(snapshot_conn_ports(self.common.ns.id)) } else { None };
            let chosen = match inet::pick_port_ns(&self.common.ns, srng, |p| {
                port_used_snapped(p, bind_ip, fam, v6, false, my_rp, my_uid, &bound_snap, conn_snap.as_ref())
            }) {
                Some(p) => p,
                None => return Err(EADDRINUSE),
            };
            {
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                if tref.core.st() != St::Closed && tref.core.st() != St::Listen {
                    return Err(EINVAL);
                }
                tref.core.set_listen_bound(bind_ip, chosen);
                t.unlock();
            }
            BOUND.lock_irqsave().push(self.me.clone());
            self.in_bound.store(true);
        }
        let mut t = self.t.lock_irqsave_inv();
        let push_listener = t.borrow_mut().core.on_listen(backlog)?;
        t.unlock();
        if push_listener {
            LISTENERS.lock_irqsave().push(self.me.clone());
            self.in_listeners.store(true);
        }
        Ok(())
    }

    fn accept(&self, nb: bool) -> Result<(super::SocketHandle, Vec<u8>), i32> {
        {
            let t = self.t.lock_irqsave_inv();
            if t.borrow().core.st() != St::Listen {
                return Err(EINVAL);
            }
            t.unlock();
        }
        self.common.wait(nb, false, || {
            let t = self.t.lock_irqsave_inv();
            let tref = t.borrow();
            let ready = (tref.backlog.len() != 0) || tref.core.st() != St::Listen;
            t.unlock();
            ready
        })?;
        let mut t = self.t.lock_irqsave_inv();
        let tref = t.borrow_mut();
        if tref.core.st() != St::Listen {
            return Err(EINVAL);
        }
        let Some(c) = tref.backlog.pop_front() else { return Err(EAGAIN); };
        t.unlock();
        let (rip, rport) = {
            let ct = c.t.lock_irqsave_inv();
            let ctref = ct.borrow();
            let res = (ctref.core.rip, ctref.core.rport);
            ct.unlock();
            res
        };
        let fam = c.family.load();
        Ok((super::SocketHandle::Tcp(c), inet::sockaddr_for(fam, rip, rport)))
    }

    fn connect(&self, a: &[u8], nb: bool) -> Result<(), i32> {
        // inet_stream_connect(): AF_UNSPEC is disconnect
        if a.len() < 2 {
            return Err(EINVAL);
        }
        if inet::family_of(a) == 0 {
            self.disconnect();
            return Ok(());
        }
        let fam = self.family.load();
        let v6only = fam == AF_INET6 && self.ip6.v6only.load();
        let (ip, port) = tcp_parse_sockaddr(a, fam, v6only, true)?;
        let is_repair = {
            let t = self.t.lock_irqsave_inv();
            let tref = t.borrow();
            if tref.core.st() == St::Closed && tref.core.was_connected {
                let e = self.common.err.swap(0);
                return Err(if e != 0 { e } else { EISCONN });
            }
            tref.core.connect_precheck()?;
            let rep = tref.repair > 0;
            t.unlock();
            rep
        };
        if port == 0 {
            return Err(ECONNREFUSED);
        }
        if inet::is_multicast(ip) || (inet::is_v4(ip) && inet::v4_of(ip) == 0xffff_ffff) {
            return Err(ENETUNREACH);
        }
        let net = self.common.ns.clone();
        let oif = self.common.bound_dev.load();
        let eff_oif = if !inet::is_v4(ip) && super::iface::is_link_local6(ip) {
            let scope_id = if a.len() >= 28 { vfs::vops::u32_from_le([a[24], a[25], a[26], a[27]]) } else { 0 };
            if scope_id == 0 {
                return Err(EINVAL);
            }
            if net.by_index(scope_id).is_none() {
                return Err(ENETUNREACH);
            }
            if oif != 0 { oif } else { scope_id }
        } else {
            oif
        };
        let fwmark = self.common.mark.load();
        let uid = crate::perm::current().uid;
        let routed_src = if inet::is_v4(ip) {
            if eff_oif != 0 {
                match net.lookup_oif_mark(inet::v4_of(ip), eff_oif, fwmark, uid) {
                    Some(r) => Some(inet::v4(r.2)),
                    None => None,
                }
            } else {
                ip::route_src_mark(&net, ip, fwmark, uid)
            }
        } else if eff_oif != 0 {
            match net.lookup6_mark(ip, eff_oif, fwmark, uid) {
                Some(r) => Some(r.2),
                None => None,
            }
        } else {
            ip::route_src_mark(&net, ip, fwmark, uid)
        };
        let src = match routed_src {
            Some(s) => s,
            None => if is_repair {
                if inet::is_v4(ip) { inet::v4(0x7f00_0001) } else { 1 }
            } else {
                return Err(ENETUNREACH);
            },
        };
        let now = crate::time::now_ns();
        let (lip, lport) = {
            let t = self.t.lock_irqsave_inv();
            let tref = t.borrow();
            let res = (if !inet::is_any(tref.core.lip) { tref.core.lip } else { src }, tref.core.lport);
            t.unlock();
            res
        };
        let tw_reuse = net.sysctl.tcp_tw_reuse.load();
        let srng = self.ip.local_port_range.load();
        let is_lo = ip == 1 || (inet::is_v4(ip) && (inet::v4_of(ip) >> 24) == 127);
        let mut lport = lport;
        if lport == 0 {
            let any_lip = inet::any_for(fam);
            let sfam = fam;
            let sv6 = sfam == AF_INET6 && self.ip6.v6only.load();
            let bound_snap = snapshot_bound_ports(self.id, net.id);
            let nid = net.id;
            let mut attempt: usize = 0;
            loop
                invariant
                    0 <= attempt <= 8usize,
                decreases 8usize - attempt,
            {
                let picked = match inet::pick_port_ns(&net, srng, |p| {
                    connect_port_busy(nid, p, any_lip, sfam, sv6, lip, ip, port, tw_reuse, is_lo, &bound_snap)
                }) {
                    Some(p) => p,
                    None => return Err(EADDRNOTAVAIL),
                };
                if let Some(old_s) = conns_get(&(net.id, lip, picked, ip, port)) {
                    let ot = old_s.t.lock_irqsave_inv();
                    let is_tw = ot.borrow().core.st() == St::TimeWait;
                    ot.unlock();
                    if (tw_reuse == 1 || (tw_reuse == 2 && is_lo)) && is_tw {
                        old_s.abort(0);
                        lport = picked;
                        break;
                    }
                    attempt += 1;
                    if attempt >= 8usize {
                        return Err(EADDRINUSE);
                    }
                    continue;
                }
                lport = picked;
                break;
            }
        } else {
            let existing = conns_get(&(net.id, lip, lport, ip, port));
            if let Some(old_s) = existing {
                let ot = old_s.t.lock_irqsave_inv();
                let is_tw = ot.borrow().core.st() == St::TimeWait;
                ot.unlock();
                if (tw_reuse == 1 || (tw_reuse == 2 && is_lo)) && is_tw {
                    old_s.abort(0);
                } else {
                    return Err(EADDRINUSE);
                }
            }
        }
        let Some(me_shared) = self.me.upgrade() else { return Err(EINVAL); };
        if is_repair {
            let my_mss = match ip::route_mtu(&net, ip) {
                Some(m) => tcp_mss_for_mtu(m, inet::is_v4(ip)),
                None => if inet::is_v4(ip) { 1460 } else { 1440 },
            };
            {
                let mut t = self.t.lock_irqsave_inv();
                t.borrow_mut().core.repair_connect(lip, lport, ip, port, eff_oif, my_mss);
                t.unlock();
            }
            conns_insert((net.id, lip, lport, ip, port), me_shared);
            return Ok(());
        }
        {
            let mut t = self.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            let (iss, ts_off) = isn_pair();
            let pmtu_opt = ip::route_mtu(&net, ip);
            let my_mss = match pmtu_opt {
                Some(m) => tcp_mss_for_mtu(m, inet::is_v4(ip)),
                None => if inet::is_v4(ip) { 1460 } else { 1440 },
            };
            let pmtu = match pmtu_opt {
                Some(v) => v,
                None => 1500,
            };
            let allow_ws = tref.net.sysctl.tcp_window_scaling.load() != 0;
            let allow_sack = tref.net.sysctl.tcp_sack.load() != 0;
            let allow_ts = tref.net.sysctl.tcp_timestamps.load() != 0;
            tref.fwmark = fwmark;
            tref.uid = uid;
            tref.core.on_connect(lip, lport, ip, port, eff_oif, iss, my_mss, pmtu, allow_ws, allow_sack, allow_ts, ts_off);
            tref.core.sync_cubic_cfg(live_cubic_cfg());
            tcp_init_metrics(tref);
            let want_tfo = (net.sysctl.tcp_fastopen.load() & 1) != 0 && get_opt_i32(&tref.opts, 30, 0) != 0;
            if want_tfo {
                let is_v4 = inet::is_v4(ip);
                let (da, sa) = if is_v4 { (inet::v4_of(ip) as u128, inet::v4_of(lip) as u128) } else { (ip, lip) };
                if let Ok(rows) = metrics_query(net.id, false, Some((is_v4, da)), Some((is_v4, sa))) {
                    if !rows.is_empty() && !rows[0].fo_cookie.is_empty() && rows[0].fo_cookie.len() <= 16 {
                        let mut opt = vfs::vops::vec_from_slice(&[34u8, (2 + rows[0].fo_cookie.len()) as u8]);
                        vfs::vops::vec_extend_from_slice(&mut opt, &rows[0].fo_cookie);
                        tref.tfo_opt = Some(opt);
                    } else {
                        tref.tfo_opt = Some(vfs::vops::vec_from_slice(&[34u8, 2]));
                    }
                } else {
                    tref.tfo_opt = Some(vfs::vops::vec_from_slice(&[34u8, 2]));
                }
            }
            t.unlock();
        }
        conns_insert((net.id, lip, lport, ip, port), me_shared);
        let cap = self.common.rcvbuf.load() as usize;
        let ttl = if inet::is_v4(ip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
        let mut tx = Vec::new();
        {
            let mut t = self.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            let iss = tref.core.iss;
            tref.seg(iss, SYN, &[], cap, ttl, &mut tx);
            tref.core.arm(now);
            self.post_tx(t.borrow().core.rip, &mut tx);
            t.unlock();
        }
        net.snmp.tcp_active_opens.fetch_add(1);
        self.send_tx(&mut tx, 4u8);
        let st_after = {
            let t = self.t.lock_irqsave_inv();
            let st = t.borrow().core.st();
            t.unlock();
            st
        };
        if st_after == St::SynSent {
            super::ip::drain_rx_now();
        }
        if nb {
            return Err(EINPROGRESS);
        }
        if st_after == St::Established {
            return Ok(());
        }
        let r = self.common.wait(false, true, || {
            let t = self.t.lock_irqsave_inv();
            let done = t.borrow().core.st() != St::SynSent;
            t.unlock();
            done
        });
        if let Err(e) = r {
            return Err(if e == EAGAIN { EINPROGRESS } else { e });
        }
        let st_closed = {
            let t = self.t.lock_irqsave_inv();
            let closed = t.borrow().core.st() == St::Closed;
            t.unlock();
            closed
        };
        if !st_closed {
            return Ok(());
        }
        let e = self.common.err.swap(0);
        Err(if e != 0 { e } else { ECONNABORTED })
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nb: bool, _r: Vec<Shared<crate::process::File>>) -> Result<usize, i32> {
        if (flags & MSG_OOB) != 0 {
            return Err(EOPNOTSUPP);
        }
        if (flags & 0x2000_0000) != 0 {
            let need_tfo = {
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let r = tref.repair == 0 && tref.core.st() == St::Closed;
                t.unlock();
                r
            };
            if need_tfo {
                if let Some(addr) = to {
                    {
                        let mut t = self.t.lock_irqsave_inv();
                        t.borrow_mut().opts.insert(30, 1);
                        t.unlock();
                    }
                    self.connect(addr, nb)?;
                }
            }
        }
        if super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
            let sockmap_hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
            if let Some(h) = sockmap_hook {
                if let Some(consumed) = h.on_tx(self.common.cookie, true, data)? {
                    return Ok(consumed);
                }
            }
        }
        let limit = self.common.sndbuf.load() as usize;
        if (flags & (MSG_MORE | 0x2000_0000 | 0x0400_0000)) == 0 && !data.is_empty() && data.len() <= limit {
            let _txg = self.tx_mu.lock();
            let fast_prep: Option<(Shared<Tcp>, Shared<NetNs>, u32, bool, u32, Option<u64>)> = if self.common.err.load() == 0 {
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                let pw = self.peer_adv_wnd.swap(0);
                if pw != 0 {
                    tref.core.sync_fast_wnd(pw);
                }
                let res = if tref.repair == 0 && tref.core.can_fast_loopback_send(data.len()) {
                    match &tref.loop_peer {
                        Some(wp) => match wp.upgrade() {
                            Some(peer) => {
                                if !peer.common.has_filter.load_relaxed()
                                    && is_loopback_direct_env_ok(&tref.net, tref.core.lip, tref.core.rip, tref.core.oif)
                                {
                                    let sn = tref.core.snd_nxt();
                                    let is4 = inet::is_v4(tref.core.rip);
                                    let netc = tref.net.clone();
                                    let (old_una, old_first) = tref.core.begin_fast_loopback_send(data.len());
                                    Some((peer, netc, sn, is4, old_una, old_first))
                                } else {
                                    None
                                }
                            }
                            None => None,
                        },
                        None => None,
                    }
                } else {
                    None
                };
                t.unlock();
                res
            } else {
                None
            };
            if let Some((peer, net, seq, is_v4, old_una, old_first)) = fast_prep {
                let peer_cap = peer.common.rcvbuf.load() as usize;
                let peer_adv = {
                    let mut pt = peer.t.lock_irqsave_inv();
                    let ptref = pt.borrow_mut();
                    if !vfs::vops::vecdeque_is_empty(&ptref.fast_chunks) {
                        ptref.drain_fast_chunks();
                    }
                    let adv = if !ptref.released && ptref.ooo.is_empty() && ptref.core.rcv_nxt == seq {
                        ptref.core.push_recv_direct_slice(data, peer_cap)
                    } else {
                        None
                    };
                    pt.unlock();
                    adv
                };
                if let Some(new_adv) = peer_adv {
                    self.peer_adv_wnd.store_relaxed(new_adv);
                    vfs::vops::drop_val(_txg);
                    let hdr_len: usize = if is_v4 { 20usize } else { 40usize };
                    let tot_b = (data.len() as u64).saturating_add(hdr_len as u64);
                    net.snmp.tcp_out_segs.fetch_add(1);
                    net.snmp.tcp_in_segs.fetch_add(1);
                    if is_v4 {
                        net.snmp.ip_out_requests.fetch_add(1);
                        net.snmp.ip_in_receives.fetch_add(1);
                        net.snmp.ip_in_delivers.fetch_add(1);
                    } else {
                        net.snmp.ip6_out_requests.fetch_add(1);
                        net.snmp.ip6_in_receives.fetch_add(1);
                        net.snmp.ip6_in_delivers.fetch_add(1);
                    }
                    net.lo.stats.tx_packets.fetch_add(1);
                    net.lo.stats.tx_bytes.fetch_add(tot_b);
                    net.lo.stats.rx_packets.fetch_add(1);
                    net.lo.stats.rx_bytes.fetch_add(tot_b);
                    peer.common.wake();
                    return Ok(data.len());
                } else {
                    let mut t = self.t.lock_irqsave_inv();
                    t.borrow_mut().core.rollback_fast_loopback_send(data.len(), old_una, old_first);
                    t.unlock();
                }
            }
            vfs::vops::drop_val(_txg);
        }
        let mut done = 0usize;
        let res: Result<usize, i32>;
        loop
            invariant
                done <= data@.len(),
        {
            let mut tx = Vec::new();
            let mut finished = false;
            let mut need_connect_wait = false;
            let mut early: Option<Result<usize, i32>> = None;
            {
                let _txg = self.tx_mu.lock();
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                let pw = self.peer_adv_wnd.swap(0);
                if pw != 0 {
                    tref.core.sync_fast_wnd(pw);
                }
                if done == 0 && tref.repair > 0 {
                    let out = match tref.repair_queue {
                        0 => Err(EINVAL),
                        2 => Ok(tref.core.push_send_data(data, max_usize(limit, data.len()), false)),
                        1 => Ok(tref.core.repair_inject_rx(data)),
                        _ => Err(EINVAL),
                    };
                    t.unlock();
                    return out;
                }
                let st = tref.core.st();
                if st == St::SynSent || st == St::SynRcvd {
                    need_connect_wait = true;
                } else {
                    let e = self.common.err.load();
                    if e != 0 {
                        self.common.err.store(0);
                        early = Some(if done > 0 { Ok(done) } else { Err(if e == ECONNRESET { EPIPE } else { e }) });
                    } else if !((st == St::Established || st == St::CloseWait) && !tref.core.shut_wr) {
                        early = Some(if done > 0 { Ok(done) } else { Err(EPIPE) });
                    } else {
                        let _rem_len = data.len() - done;
                        let slice_rem = &data[done..];
                        let n = tref.core.push_send_data(slice_rem, limit, (flags & MSG_MORE) != 0);
                        proof {
                            assert(slice_rem@.len() == _rem_len);
                            assert(n <= _rem_len);
                        }
                        if n > 0 {
                            done += n;
                            let now = crate::time::now_ns();
                            let cap = self.common.rcvbuf.load() as usize;
                            let rip = tref.core.rip;
                            let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
                            tref.output(now, cap, ttl, &mut tx);
                        }
                        if done == data.len() {
                            finished = true;
                        }
                    }
                }
                self.post_tx(t.borrow().core.rip, &mut tx);
                t.unlock();
            }
            if need_connect_wait {
                self.common.wait(nb, true, || {
                    let t = self.t.lock_irqsave_inv();
                    let st = t.borrow().core.st();
                    t.unlock();
                    st != St::SynSent && st != St::SynRcvd
                })?;
                continue;
            }
            if let Some(r) = early {
                res = r;
                break;
            }
            self.send_tx(&mut tx, 4u8);
            if finished {
                super::ip::drain_rx_now();
                res = Ok(done);
                break;
            }
            if let Err(e) = self.common.wait(nb, true, || {
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let st = tref.core.st();
                let ready = tref.core.sndbuf_len() < limit || !(st == St::Established || st == St::CloseWait) || self.common.err.load() != 0;
                t.unlock();
                ready
            }) {
                res = if done > 0 { Ok(done) } else { Err(e) };
                break;
            }
        }
        if let Ok(sent_n) = res {
            if sent_n > 0 && (flags & 0x0400_0000) != 0 && self.common.zerocopy.load() {
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                let seq = tref.zc_seq;
                tref.zc_seq = seq.wrapping_add(1);
                if let Some(mut last) = tref.zc_errq.pop_back() {
                    if tcp_zc_merges(last.1, seq) {
                        last.1 = seq;
                        tref.zc_errq.push_back(last);
                    } else {
                        tref.zc_errq.push_back(last);
                        tref.zc_errq.push_back((seq, seq));
                    }
                } else {
                    tref.zc_errq.push_back((seq, seq));
                }
                t.unlock();
                self.common.wake();
            }
        }
        res
    }

    fn recv_with_meta(
        &self,
        buf: &mut [u8],
        flags: u32,
        nb: bool,
    ) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>, Option<(u32, u32, u32)>, Vec<(u32, u32, Vec<u8>)>), i32> {
        if (flags & 0x2000) != 0 {
            let (lo, hi) = {
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                let Some(pair) = tref.zc_errq.pop_front() else { return Err(EAGAIN); };
                if (flags & MSG_PEEK) != 0 {
                    tref.zc_errq.push_front(pair);
                }
                t.unlock();
                pair
            };
            let mut ext = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(0));
            vfs::vops::vec_extend_from_slice(&mut ext, &[5u8, 0, 1, 0]);
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(lo));
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(hi));
            let (lvl, cty) = if self.family.load() == AF_INET6 { (inet::SOL_IPV6, 25) } else { (inet::SOL_IP, 11) };
            let mut cmsgs = Vec::new();
            cmsgs.push((lvl, cty, ext));
            return Ok((0, 0, None, Vec::new(), None, cmsgs));
        }
        let (n, full, from, rights) = self.recv(buf, flags, nb)?;
        let mut cmsgs = Vec::new();
        {
            let t = self.t.lock_irqsave_inv();
            let tref = t.borrow();
            if get_opt_i32(&tref.opts, 36, 0) != 0 {
                let bytes = vfs::vops::i32_to_le(tref.core.rcvbuf_len() as i32);
                cmsgs.push((6, 36, vfs::vops::vec_from_slice(&bytes)));
            }
            t.unlock();
        }
        Ok((n, full, from, rights, None, cmsgs))
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn recv(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>), i32> {
        if (flags & MSG_OOB) != 0 {
            return Err(EINVAL);
        }
        let cap = self.common.rcvbuf.load() as usize;
        let lowat = min_usize(max_usize(self.common.rcvlowat.load() as usize, 1), max_usize(cap, 1));
        let want = if (flags & MSG_WAITALL) != 0 && (flags & MSG_PEEK) == 0 {
            buf.len()
        } else {
            min_usize(buf.len(), lowat)
        };
        let mut n = 0usize;
        let mut checked_init = false;
        loop
            invariant
                n <= buf@.len(),
        {
            if n == 0 && super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
                let sockmap_hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
                if let Some(h) = sockmap_hook {
                    if let Some(k) = h.take_ingress(self.common.cookie, buf, (flags & MSG_PEEK) != 0) {
                        if k > 0 {
                            return Ok((k, k, None, Vec::new()));
                        }
                    }
                }
            }
            let mut tx = Vec::new();
            let mut ret: Option<Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>), i32>> = None;
            {
                let mut t = self.t.lock_irqsave_inv();
                let tref = t.borrow_mut();
                if !checked_init {
                    checked_init = true;
                    if tref.repair > 0 && tref.repair_queue == 2 {
                        let take = min_usize(tref.core.sndbuf_len(), buf.len());
                        if take > 0 && tref.core.copy_sndbuf_slice(0, &mut buf[..take]) {
                            t.unlock();
                            return Ok((take, take, None, Vec::new()));
                        }
                        t.unlock();
                        return Err(EAGAIN);
                    }
                    if tref.core.st() == St::Listen {
                        t.unlock();
                        return Err(ENOTCONN);
                    }
                    if tref.core.st() == St::Closed && !tref.core.was_connected && tref.core.rcvbuf_is_empty() && vfs::vops::vecdeque_is_empty(&tref.fast_chunks) && self.common.err.load() == 0 {
                        t.unlock();
                        return Err(ENOTCONN);
                    }
                }
                if !vfs::vops::vecdeque_is_empty(&tref.fast_chunks) {
                    tref.drain_fast_chunks();
                }
                let poff = self.common.peek_off.load();
                let peek = (flags & MSG_PEEK) != 0;
                let _rem_len = buf.len() - n;
                let (k, reopen) = {
                    let dst = &mut buf[n..];
                    proof {
                        assert(dst@.len() == _rem_len);
                    }
                    if poff <= 0 {
                        tref.core.recv_take(dst, peek, cap)
                    } else {
                        tref.core.recv_take_at(dst, peek, poff as usize, cap)
                    }
                };
                proof {
                    assert(k <= _rem_len);
                }
                if k > 0 && poff >= 0 {
                    let po_u = poff as usize;
                    if peek {
                        self.common.peek_off.store((po_u.wrapping_add(k)) as i32);
                    } else {
                        self.common.peek_off.store(po_u.saturating_sub(k) as i32);
                    }
                }
                if reopen {
                    let rip = tref.core.rip;
                    let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
                    let sn = tref.core.snd_nxt();
                    tref.seg(sn, ACK, &[], cap, ttl, &mut tx);
                }
                n += k;
                if n >= want {
                    ret = Some(Ok((n, n, None, Vec::new())));
                } else {
                    let e = self.common.err.load();
                    if e != 0 && tref.core.rcvbuf_is_empty() {
                        ret = Some(if n > 0 {
                            Ok((n, n, None, Vec::new()))
                        } else {
                            self.common.err.store(0);
                            Err(e)
                        });
                    } else if tref.core.peer_fin || tref.core.shut_rd || (tref.core.st() == St::Closed && tref.core.was_connected) {
                        ret = Some(Ok((n, n, None, Vec::new())));
                    }
                }
                self.post_tx(t.borrow().core.rip, &mut tx);
                t.unlock();
            }
            self.send_tx(&mut tx, 4u8);
            if let Some(r) = ret {
                return r;
            }
            if let Err(e) = self.common.wait(nb, false, || {
                let ing = if super::BPF_SOCKMAP_ACTIVE.load() {
                    let hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
                    match hook {
                        Some(h) => h.ingress_avail(self.common.cookie),
                        None => 0,
                    }
                } else {
                    0
                };
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let ready = ing > 0 || !tref.core.rcvbuf_is_empty() || !vfs::vops::vecdeque_is_empty(&tref.fast_chunks) || tref.core.peer_fin || tref.core.shut_rd || tref.core.st() == St::Closed || self.common.err.load() != 0;
                t.unlock();
                ready
            }) {
                return if n > 0 { Ok((n, n, None, Vec::new())) } else { Err(e) };
            }
        }
    }

    fn shutdown(&self, how: u32) -> Result<(), i32> {
        let now = crate::time::now_ns();
        let cap = self.common.rcvbuf.load() as usize;
        let _txg = self.tx_mu.lock();
        let rip = self.t.lock_irqsave_inv().borrow().core.rip;
        let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
        let mut tx = Vec::new();
        {
            let mut t = self.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            let pw = self.peer_adv_wnd.swap(0);
            if pw != 0 {
                tref.core.sync_fast_wnd(pw);
            }
            if tref.core.was_connected && !inet::is_any(tref.core.rip) {
                tcp_update_metrics(tref, None);
            }
            match tref.core.on_shutdown(how)? {
                ShutdownOutcome::ListenHandled => {
                    t.unlock();
                    vfs::vops::drop_val(_txg);
                    self.common.wake();
                    return Ok(());
                }
                ShutdownOutcome::NeedOutput => tref.output(now, cap, ttl, &mut tx),
                ShutdownOutcome::NoOutput => {}
            }
            self.post_tx(t.borrow().core.rip, &mut tx);
            t.unlock();
        }
        vfs::vops::drop_val(_txg);
        self.send_tx(&mut tx, 4u8);
        self.common.wake();
        Ok(())
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let t = self.t.lock_irqsave_inv();
        let tref = t.borrow();
        let res = inet::sockaddr_for(self.family.load(), tref.core.lip, tref.core.lport);
        t.unlock();
        Ok(res)
    }

    fn peername(&self) -> Result<Vec<u8>, i32> {
        let t = self.t.lock_irqsave_inv();
        let tref = t.borrow();
        let st = tref.core.st();
        if st == St::Closed || st == St::Listen || st == St::SynSent {
            return Err(ENOTCONN);
        }
        let res = inet::sockaddr_for(self.family.load(), tref.core.rip, tref.core.rport);
        t.unlock();
        Ok(res)
    }

    fn setopt(&self, level: u32, name: u32, v: &[u8]) -> Result<(), i32> {
        let fam = self.family.load();
        match level {
            inet::SOL_IP => {
                if name == 9 || name == 23 {
                    return Err(ENOPROTOOPT);
                }
                if name == 4 {
                    let rip = self.t.lock_irqsave_inv().borrow().core.rip;
                    if fam == AF_INET6 && !inet::is_v4(rip) && !inet::is_any(rip) {
                        return Err(ENOPROTOOPT);
                    }
                }
                if name == 50 && v.len() >= 4 {
                    let idx = ip::read_u32_be(v, 0);
                    let bdev = self.common.bound_dev.load();
                    if bdev != 0 && idx != 0 && idx != bdev {
                        return Err(EINVAL);
                    }
                }
                self.ip.set(name, v, &self.common.ns)
            }
            inet::SOL_IPV6 => {
                if fam != AF_INET6 {
                    return Err(ENOPROTOOPT);
                }
                if name == 1 {
                    return self.addrform(v);
                }
                let bound = self.t.lock_irqsave_inv().borrow().core.lport != 0;
                self.ip6.set(name, v, bound, &self.common.ns)
            }
            6 => {
                if name == 13 {
                    let Some(algo) = cong_algo_from_bytes(v) else { return Err(ENOENT); };
                    let mut t = self.t.lock_irqsave_inv();
                    let tref = t.borrow_mut();
                    if tref.ca_locked {
                        return Err(EPERM);
                    }
                    let bit = if algo == CongAlgo::Cubic { 1u8 } else { 2u8 };
                    let disallowed = (super::iface::init_ns().tcp_allowed_cc.load() & bit) == 0
                        || (algo == CongAlgo::Cubic && !CUBIC_NON_RESTRICTED.load());
                    if disallowed && !crate::nsproxy::ns_capable(&self.common.ns.owner, crate::perm::CAP_NET_ADMIN) {
                        return Err(EPERM);
                    }
                    tref.core.set_cong_algo(algo);
                    t.unlock();
                    return Ok(());
                }
                if name == 31 {
                    return Err(ENOENT);
                }
                if name == 22 {
                    if v.len() % 8 != 0 {
                        return Err(EINVAL);
                    }
                    let mut t = self.t.lock_irqsave_inv();
                    let tref = t.borrow_mut();
                    if tref.repair <= 0 {
                        return Err(EPERM);
                    }
                    let mut off = 0usize;
                    while off <= v.len() && v.len() - off >= 8
                        invariant
                            off <= v@.len(),
                            tref.core.inv(),
                        decreases v@.len() - off,
                    {
                        let code = vfs::vops::u32_from_le([v[off], v[off + 1], v[off + 2], v[off + 3]]);
                        let val = vfs::vops::u32_from_le([v[off + 4], v[off + 5], v[off + 6], v[off + 7]]);
                        tref.core.repair_set_opt(code, val)?;
                        off += 8;
                    }
                    t.unlock();
                    return Ok(());
                }
                if name == 29 {
                    if v.len() < 20 {
                        return Err(EINVAL);
                    }
                    let mut t = self.t.lock_irqsave_inv();
                    let tref = t.borrow_mut();
                    if tref.repair <= 0 {
                        return Err(EPERM);
                    }
                    let wl1 = vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]);
                    let swnd = vfs::vops::u32_from_le([v[4], v[5], v[6], v[7]]);
                    let maxw = vfs::vops::u32_from_le([v[8], v[9], v[10], v[11]]);
                    let rwup = vfs::vops::u32_from_le([v[16], v[17], v[18], v[19]]);
                    tref.repair_win = [wl1, maxw, rwup];
                    tref.core.repair_set_snd_wnd(swnd);
                    t.unlock();
                    return Ok(());
                }
                if v.len() < 4 {
                    return Err(EINVAL);
                }
                let x = vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]]);
                match name {
                    19 => {
                        if !crate::nsproxy::ns_capable(&self.common.ns.owner, crate::perm::CAP_NET_ADMIN) {
                            return Err(EPERM);
                        }
                        let mut t = self.t.lock_irqsave_inv();
                        let tref = t.borrow_mut();
                        match x {
                            1 => {
                                tref.repair = 1;
                                t.unlock();
                                return Ok(());
                            }
                            0 | -1 => {
                                tref.repair = 0;
                                tref.repair_queue = 0;
                                t.unlock();
                                return Ok(());
                            }
                            _ => return Err(EINVAL),
                        }
                    }
                    20 => {
                        let mut t = self.t.lock_irqsave_inv();
                        let tref = t.borrow_mut();
                        if tref.repair <= 0 {
                            return Err(EPERM);
                        }
                        if x < 0 || x > 2 {
                            return Err(EINVAL);
                        }
                        tref.repair_queue = x as u8;
                        t.unlock();
                        return Ok(());
                    }
                    21 => {
                        let mut t = self.t.lock_irqsave_inv();
                        let tref = t.borrow_mut();
                        if tref.repair <= 0 {
                            return Err(EPERM);
                        }
                        let rq = tref.repair_queue;
                        tref.core.repair_queue_seq(rq, Some(x as u32))?;
                        t.unlock();
                        return Ok(());
                    }
                    24 => {
                        let mut t = self.t.lock_irqsave_inv();
                        let tref = t.borrow_mut();
                        if tref.repair <= 0 {
                            return Err(EPERM);
                        }
                        let now_ms = tcp_ts_ms(crate::time::now_ns(), 0);
                        tref.core.repair_set_ts_offset(now_ms.wrapping_sub(x as u32) | 1);
                        t.unlock();
                        return Ok(());
                    }
                    _ => {}
                }
                if !validate_tcp_sockopt(name, x)? {
                    return Ok(());
                }
                {
                    let mut t = self.t.lock_irqsave_inv();
                    let tref = t.borrow_mut();
                    let stored = if name == 8 && x < 0 { -1 } else if name == 9 && x < 0 { 0 } else { x };
                    tref.opts.insert(name, stored);
                    if name == 2 {
                        tref.core.clamp_user_mss(x);
                    }
                    t.unlock();
                }
                // uncorking (TCP_CORK back to 0) sends what was held
                if name == 3 && x == 0 {
                    let c = self.common.rcvbuf.load() as usize;
                    let rip = self.t.lock_irqsave_inv().borrow().core.rip;
                    let tt = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
                    let now = crate::time::now_ns();
                    let mut tx = Vec::new();
                    {
                        let mut t = self.t.lock_irqsave_inv();
                        t.borrow_mut().output(now, c, tt, &mut tx);
                        self.post_tx(t.borrow().core.rip, &mut tx);
                        t.unlock();
                    }
                    self.send_tx(&mut tx, 4u8);
                }
                Ok(())
            }
            _ => Err(ENOPROTOOPT), // ip_setsockopt(); the get side is EOPNOTSUPP
        }
    }

    fn getopt(&self, level: u32, name: u32) -> Result<Vec<u8>, i32> {
        let fam = self.family.load();
        match level {
            inet::SOL_IP => {
                if name == 52 {
                    return Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(6)));
                }
                if name == 9 {
                    return Ok(Vec::new());
                }
                let mtu = if name == 14 {
                    let t = self.t.lock_irqsave_inv();
                    let tref = t.borrow();
                    let st = tref.core.st();
                    let connected = st != St::Closed && st != St::Listen;
                    let (net, rip) = (tref.net.clone(), tref.core.rip);
                    t.unlock();
                    if connected {
                        match ip::route_mtu(&net, rip) {
                            Some(v) => v,
                            None => 0,
                        }
                    } else {
                        0
                    }
                } else {
                    1500
                };
                self.ip.get_with_mtu(name, mtu)
            }
            inet::SOL_IPV6 => {
                if fam != AF_INET6 {
                    return Err(EOPNOTSUPP);
                }
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let st = tref.core.st();
                let connected = st != St::Closed && st != St::Listen;
                let (net, rip) = (tref.net.clone(), tref.core.rip);
                t.unlock();
                let mtu = if connected {
                    match ip::route_mtu(&net, rip) {
                        Some(v) => v,
                        None => 0,
                    }
                } else {
                    0
                };
                self.ip6.get(name, mtu)
            }
            6 => {
                let cap = self.common.rcvbuf.load() as usize;
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let dflt = match name {
                    2 => tref.core.mss() as i32,
                    4 => 7200,
                    5 => 75,
                    6 => 9,
                    7 => 6,
                    8 => 60,
                    _ => 0,
                };
                match name {
                    11 => Ok(tref.core.build_tcp_info(crate::time::now_ns(), cap)),
                    13 => Ok(vfs::vops::vec_from_slice(if tref.core.cong_algo() == CongAlgo::Cubic { b"cubic\0" } else { b"reno\0" })),
                    19 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(tref.repair))),
                    20 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(tref.repair_queue as i32))),
                    21 => {
                        if tref.repair <= 0 {
                            return Err(EPERM);
                        }
                        let v = match tref.repair_queue {
                            2 => tref.core.snd_nxt(),
                            1 => tref.core.rcv_nxt,
                            _ => return Err(EINVAL),
                        };
                        Ok(vfs::vops::vec_from_slice(&vfs::vops::u32_to_le(v)))
                    }
                    24 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(tcp_ts_ms(crate::time::now_ns(), tref.core.ts_offset) as i32))),
                    28 => Ok(match tref.saved_syn {
                        Some(ref v) => vfs::vops::vec_from_slice(v),
                        None => Vec::new(),
                    }),
                    29 => {
                        if tref.repair <= 0 {
                            return Err(EPERM);
                        }
                        let mut b = Vec::new();
                        vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u32_to_le(tref.repair_win[0]));
                        vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u32_to_le(tref.core.snd_wnd));
                        vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u32_to_le(tref.repair_win[1]));
                        vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u32_to_le(tref.core.window(cap)));
                        vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u32_to_le(tref.repair_win[2]));
                        Ok(b)
                    }
                    31 => Ok(Vec::new()),
                    43 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(0))),
                    _ => {
                        if is_simple_int_tcp_opt(name) {
                            Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(get_opt_i32(&tref.opts, name, dflt))))
                        } else {
                            Err(ENOPROTOOPT)
                        }
                    }
                }
            }
            _ => Err(EOPNOTSUPP),
        }
    }

    fn poll(&self) -> u16 {
        let r = self.poll_mask_cur();
        if (r & (POLLIN | POLLERR | POLLHUP)) == 0 {
            let _ = self.common.busy_poll_for(true, || (self.poll_mask_cur() & (POLLIN | POLLERR | POLLHUP)) != 0);
            return self.poll_mask_cur();
        }
        r
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        let fam = self.family.load();
        let t = self.t.lock_irqsave_inv();
        let tref = t.borrow();
        match cmd {
            0x8905 => {
                t.unlock();
                if write_val(arg, &0i32).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            0x541b => {
                if tref.core.st() == St::Listen {
                    return Err(EINVAL);
                }
                let hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
                let ing = match hook {
                    Some(h) => h.ingress_avail(self.common.cookie),
                    None => 0,
                };
                let fc_len = tref.fast_chunks_bytes;
                let n = tref.core.rcvbuf_len().saturating_add(fc_len).saturating_add(ing) as i32;
                t.unlock();
                if write_val(arg, &n).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            0x5411 => {
                let n = tref.core.sndbuf_len() as i32;
                t.unlock();
                if write_val(arg, &n).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            _ => {
                t.unlock();
                super::dev_ioctl_fam(&self.common.ns, fam, cmd, arg)
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn release(&self) {
        let now = crate::time::now_ns();
        let cap = self.common.rcvbuf.load() as usize;
        let linger_raw = self.common.linger.load();
        let linger_on = (linger_raw >> 32) != 0;
        let linger_secs = (linger_raw & 0xffff_ffff) as i32;
        let linger0 = linger_on && linger_secs == 0;
        let linger_pos = linger_on && linger_secs > 0;
        let mut children: Vec<Shared<Tcp>> = Vec::new();
        let mut dec_syn_parent: Option<Shared<Tcp>> = None;
        let mut unhash = false;
        let mut tx = Vec::new();
        {
            let _txg = self.tx_mu.lock();
            let mut t = self.t.lock_irqsave_inv();
            let tref = t.borrow_mut();
            let pw = self.peer_adv_wnd.swap(0);
            if pw != 0 {
                tref.core.sync_fast_wnd(pw);
            }
            let rip = tref.core.rip;
            let ttl = if inet::is_v4(rip) { self.ip.ttl.load() as u8 } else { self.ip6.hop_limit() };
            tref.released = true;
            tref.fast_chunks.clear();
            tref.fast_chunks_bytes = 0;
            if tref.core.was_connected && !inet::is_any(tref.core.rip) {
                tcp_update_metrics(tref, None);
            }
            if tref.repair > 0 {
                dec_syn_parent = tref.take_syn_parent();
                unhash = true;
            } else {
                match tref.core.on_release_step(linger0) {
                    ReleaseAction::CloseListener => {
                        while !vfs::vops::vecdeque_is_empty(&tref.backlog) {
                            if let Some(c) = tref.backlog.pop_front() {
                                children.push(c);
                            }
                        }
                    }
                    ReleaseAction::CloseUnhash => {
                        dec_syn_parent = tref.take_syn_parent();
                        unhash = true;
                    }
                    ReleaseAction::ResetAndClose { snd_nxt, was_syn_rcvd } => {
                        if was_syn_rcvd {
                            dec_syn_parent = tref.take_syn_parent();
                        }
                        tref.seg(snd_nxt, RST | ACK, &[], cap, ttl, &mut tx);
                        unhash = true;
                    }
                    ReleaseAction::QueueFinOutput { was_syn_rcvd } => {
                        if was_syn_rcvd {
                            dec_syn_parent = tref.take_syn_parent();
                        }
                        tref.output(now, cap, ttl, &mut tx);
                        if tref.core.st() == St::SynRcvd {
                            tref.core.on_release_close();
                            unhash = true;
                        }
                    }
                    ReleaseAction::Noop => {}
                }
            }
            let cur_st = tref.core.st();
            if cur_st == St::Closed || cur_st == St::TimeWait {
                tref.core.release_closed_bufs();
                tref.ooo.clear();
                tref.opts.clear();
                tref.zc_errq.clear();
                tref.loop_peer = None;
            }
            self.post_tx(t.borrow().core.rip, &mut tx);
            t.unlock();
        }
        self.send_tx(&mut tx, 4u8);
        if let Some(p) = dec_syn_parent {
            let mut pt = p.t.lock_irqsave_inv();
            pt.borrow_mut().core.dec_syn_backlog();
            pt.unlock();
        }
        if linger_pos {
            let dl = now.saturating_add((linger_secs as u64) * 1_000_000_000);
            let _ = self.common.wq.wait_until_deadline(|| {
                let t = self.t.lock_irqsave_inv();
                let tref = t.borrow();
                let st = tref.core.st();
                let done = tref.core.sndbuf_is_empty() && (st == St::Closed || st == St::TimeWait || st == St::FinWait2);
                t.unlock();
                done
            }, Some(dl), true);
        }
        if self.in_listeners.swap(false) {
            remove_weak_by_id(&LISTENERS, self.id);
        }
        if self.in_bound.swap(false) {
            remove_weak_by_id(&BOUND, self.id);
        }
        let mut ci = 0usize;
        while ci < children.len()
            invariant
                ci <= children@.len(),
        {
            children[ci].release();
            ci += 1;
        }
        if unhash {
            self.unhash();
        }
        self.common.wake();
    }
}

pub fn diag(net: &NetNs) -> Vec<super::DiagSock> {
    let now = crate::time::now_ns();
    let mut v = Vec::new();
    let ls = upgrade_live_weaks(&LISTENERS);
    let mut li = 0usize;
    while li < ls.len()
        invariant
            li <= ls@.len(),
        decreases ls@.len() - li,
    {
        let s = &ls[li];
        li += 1;
        if s.common.ns.id != net.id {
            continue;
        }
        let sfam = s.family.load();
        let t = s.t.lock_irqsave_inv();
        let tref = t.borrow();
        if tref.core.st() != St::Listen {
            continue;
        }
        v.push(super::DiagSock {
            family: sfam,
            proto: inet::IPPROTO_TCP as u8,
            state: 10,
            lip: tref.core.lip,
            lport: tref.core.lport,
            rip: inet::any_for(sfam),
            rport: 0,
            rxq: tref.backlog.len(),
            txq: 0,
            uid: s.common.uid.load(),
            inode: super::socket_inode(s.common.cookie) as u32,
            cookie: s.common.cookie,
            timer: 0,
            expires_ms: 0,
        });
        t.unlock();
    }
    let cs = collect_all_conns();
    let mut ci = 0usize;
    while ci < cs.len()
        invariant
            ci <= cs@.len(),
        decreases cs@.len() - ci,
    {
        let s = &cs[ci];
        ci += 1;
        if s.common.ns.id != net.id {
            continue;
        }
        let sfam = s.family.load();
        let t = s.t.lock_irqsave_inv();
        let tref = t.borrow();
        let st = tcp_state_num(tref.core.st());
        let (timer, expires_ms) = if tref.core.st() == St::TimeWait {
            (3u8, tref.core.timewait_expires_ms(now))
        } else {
            (0u8, 0u32)
        };
        v.push(super::DiagSock {
            family: sfam,
            proto: inet::IPPROTO_TCP as u8,
            state: st,
            lip: tref.core.lip,
            lport: tref.core.lport,
            rip: tref.core.rip,
            rport: tref.core.rport,
            rxq: tref.core.rcvbuf_len(),
            txq: tref.core.sndbuf_len(),
            uid: s.common.uid.load(),
            inode: super::socket_inode(s.common.cookie) as u32,
            cookie: s.common.cookie,
            timer,
            expires_ms,
        });
        t.unlock();
    }
    v
}

fn tcp_diag_info_for(s: &Tcp) -> (Vec<u8>, &'static str, u32) {
    let cap = s.common.rcvbuf.load() as usize;
    let t = s.t.lock_irqsave_inv();
    let tref = t.borrow();
    let cong = if tref.core.cong_algo() == CongAlgo::Cubic { "cubic" } else { "reno" };
    let info = tref.core.build_tcp_info(crate::time::now_ns(), cap);
    t.unlock();
    (info, cong, s.common.mark.load())
}

pub fn diag_extra(net: &NetNs, cookie: u64) -> Option<(Vec<u8>, &'static str, u32)> {
    let cs = collect_all_conns();
    let mut ci = 0usize;
    while ci < cs.len()
        invariant
            ci <= cs@.len(),
        decreases cs@.len() - ci,
    {
        let s = &cs[ci];
        if s.common.ns.id == net.id && s.common.cookie == cookie {
            return Some(tcp_diag_info_for(s));
        }
        ci += 1;
    }
    let ls = upgrade_live_weaks(&LISTENERS);
    let mut li = 0usize;
    while li < ls.len()
        invariant
            li <= ls@.len(),
        decreases ls@.len() - li,
    {
        let s = &ls[li];
        if s.common.ns.id == net.id && s.common.cookie == cookie {
            return Some(tcp_diag_info_for(s));
        }
        li += 1;
    }
    None
}

pub fn wake_cookie(cookie: u64) -> bool {
    let cs = collect_all_conns();
    let mut ci = 0usize;
    while ci < cs.len()
        invariant
            ci <= cs@.len(),
        decreases cs@.len() - ci,
    {
        if cs[ci].common.cookie == cookie {
            cs[ci].common.wake();
            return true;
        }
        ci += 1;
    }
    let bs = upgrade_live_weaks(&BOUND);
    let mut bi = 0usize;
    while bi < bs.len()
        invariant
            bi <= bs@.len(),
        decreases bs@.len() - bi,
    {
        if bs[bi].common.cookie == cookie {
            bs[bi].common.wake();
            return true;
        }
        bi += 1;
    }
    false
}

} // verus!
