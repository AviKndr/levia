// SPDX-License-Identifier: Apache-2.0
//! AF_NETLINK, NETLINK_ROUTE: net/core/rtnetlink.c and the ipv4 parts of
//! devinet.c and fib_frontend.c. Enough for iproute2 and busybox ip: link,
//! address and route dumps, link up/down and MTU, address and route
//! add/delete. Every reply is its own datagram; a dump ends in NLMSG_DONE.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use super::iface::{self, AddrLabelEntry, IfAddr4, LinkKind, Neigh4, Neigh6, Route, Route6};
use super::ip;
use super::ns::NetNs;
use super::*;
use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::vec::Vec;
use sync::hooks::AtomicU32Cell;
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;

pub use image_net::netlink::*;

verus! {

#[derive(Clone)]
struct NlMsg {
    data: Vec<u8>,
    src_pid: u32,
    src_groups: u32,
    dst_group: u32,
    cred_pid: u32,
    cred_uid: u32,
    cred_gid: u32,
}

pub struct Netlink {
    common: Common,
    proto: u32,
    rx: SpinLock<VecDeque<NlMsg>>,
    pid: SpinLock<u32>,
    groups: AtomicU32Cell,
    nl_opts: AtomicU32Cell,
    #[allow(dead_code)]
    me: WeakShared<Netlink>,
    id: u64,
}

exec static NL_RX_CLASS: LockClass = LockClass::new("netlink_rx");
exec static NL_PID_CLASS: LockClass = LockClass::new("netlink_pid");
exec static ROUTE_CLASS: LockClass = LockClass::new("nl_route");
exec static ROUTE_SOCKS: SpinLock<Vec<WeakShared<Netlink>>> = SpinLock::new(&ROUTE_CLASS, Vec::new());
exec static UEVENT_CLASS: LockClass = LockClass::new("nl_uevent");
exec static UEVENT_SOCKS: SpinLock<Vec<WeakShared<Netlink>>> = SpinLock::new(&UEVENT_CLASS, Vec::new());
exec static NEXT_AUTOBIND: AtomicU32Cell = AtomicU32Cell::new(0x1000_0000);

pub trait NetlinkCryptoHook: Send + Sync {
    fn call(&self, req: &[u8], seq: u32, pid: u32) -> Result<Vec<Vec<u8>>, i32>;
}

exec static NETLINK_CRYPTO_HOOK: SpinLock<Option<&'static dyn NetlinkCryptoHook>> =
    SpinLock::new(&NL_PID_CLASS, None);

pub fn set_netlink_crypto_hook(f: &'static dyn NetlinkCryptoHook) {
    *NETLINK_CRYPTO_HOOK.lock_irqsave() = Some(f);
}

fn prune_dead_nl_weaks(lock: &SpinLock<Vec<WeakShared<Netlink>>>) {
    let mut list = lock.lock_irqsave();
    let old = vfs::vops::mem_replace(&mut *list, Vec::new());
    let mut k = 0usize;
    while k < old.len()
        decreases old@.len() - k,
    {
        if old[k].strong_count() > 0 {
            list.push(old[k].clone());
        }
        k += 1;
    }
}

fn upgrade_live_nl_weaks(lock: &SpinLock<Vec<WeakShared<Netlink>>>) -> Vec<Shared<Netlink>> {
    let mut list = lock.lock_irqsave();
    let old = vfs::vops::mem_replace(&mut *list, Vec::new());
    let mut out = Vec::new();
    let mut k = 0usize;
    while k < old.len()
        decreases old@.len() - k,
    {
        if old[k].strong_count() > 0 {
            if let Some(s) = old[k].upgrade() {
                out.push(s);
                list.push(old[k].clone());
            }
        }
        k += 1;
    }
    out
}

pub fn create(ty: u32, proto: u32) -> Result<super::SocketHandle, i32> {
    if ty != SOCK_RAW && ty != SOCK_DGRAM {
        return Err(ESOCKTNOSUPPORT);
    }
    // ROUTE (0), SOCK_DIAG (4), NFLOG (5), XFRM (6), FIB_LOOKUP (10), NETFILTER (12), KOBJECT_UEVENT (15), GENERIC (16), CRYPTO (21).
    if proto != 0 && proto != 4 && proto != 5 && proto != 6 && proto != 10 && proto != 12 && proto != 15 && proto != 16 && proto != 21 {
        return Err(EPROTONOSUPPORT);
    }
    let s = Shared::new_cyclic(|me| {
        let id = me.id();
        Netlink {
            common: Common::new(),
            proto,
            rx: SpinLock::new(&NL_RX_CLASS, VecDeque::new()),
            pid: SpinLock::new(&NL_PID_CLASS, 0),
            groups: AtomicU32Cell::new(0),
            nl_opts: AtomicU32Cell::new(0),
            me,
            id,
        }
    });
    if proto == 0 {
        prune_dead_nl_weaks(&ROUTE_SOCKS);
        ROUTE_SOCKS.lock_irqsave().push(Shared::downgrade(&s));
    } else if proto == 15 {
        prune_dead_nl_weaks(&UEVENT_SOCKS);
        UEVENT_SOCKS.lock_irqsave().push(Shared::downgrade(&s));
    }
    Ok(super::SocketHandle::Netlink(s))
}

const MAX_NL_RX_MSGS: usize = 512;
const MAX_NL_RX_BYTES: usize = 4 * 1024 * 1024;

fn nl_rx_push_bounded(q: &mut VecDeque<NlMsg>, msg: NlMsg) -> bool {
    if q.len() >= MAX_NL_RX_MSGS {
        return false;
    }
    let mut total: usize = msg.data.len();
    let mut i: usize = 0;
    while i < q.len()
        invariant 0 <= i <= q@.len(),
        decreases q@.len() - i,
    {
        total = total.saturating_add(q[i].data.len());
        if total > MAX_NL_RX_BYTES {
            return false;
        }
        i += 1;
    }
    q.push_back(msg);
    true
}

fn broadcast_rtnl(ns_id: u32, group: u32, payload: &[u8]) {
    let Some(bit) = nl_group_bit(group) else { return; };
    let live = upgrade_live_nl_weaks(&ROUTE_SOCKS);
    let mut k = 0usize;
    while k < live.len()
        decreases live@.len() - k,
    {
        let s = &live[k];
        if s.common.ns.id == ns_id && (s.groups.load() & bit) != 0 {
            if let Some(data) = vfs::vops::try_vec_from_slice(payload) {
                if nl_rx_push_bounded(&mut *s.rx.lock_irqsave(), NlMsg {
                    data,
                    src_pid: 0,
                    src_groups: bit,
                    dst_group: group,
                    cred_pid: 0,
                    cred_uid: 0,
                    cred_gid: 0,
                }) {
                    s.common.wake();
                }
            }
        }
        k += 1;
    }
}

/// Broadcast a kernel kobject uevent to all subscribed `NETLINK_KOBJECT_UEVENT` listeners (group 1).
pub fn broadcast_uevent(payload: &[u8]) {
    let live = upgrade_live_nl_weaks(&UEVENT_SOCKS);
    let mut k = 0usize;
    while k < live.len()
        decreases live@.len() - k,
    {
        let s = &live[k];
        if (s.groups.load() & 1) != 0 {
            if let Some(data) = vfs::vops::try_vec_from_slice(payload) {
                if nl_rx_push_bounded(&mut *s.rx.lock_irqsave(), NlMsg {
                    data,
                    src_pid: 0,
                    src_groups: 1,
                    dst_group: 1,
                    cred_pid: 0,
                    cred_uid: 0,
                    cred_gid: 0,
                }) {
                    s.common.wake();
                }
            }
        }
        k += 1;
    }
}

fn attrs(b: &[u8]) -> Vec<(u16, &[u8])> {
    let mut v = Vec::new();
    let mut o = 0usize;
    loop
        invariant
            0 <= o <= b@.len(),
        decreases b@.len() - o,
    {
        let Some((t, val_start, val_end, next_o)) = parse_nlattr_step(b, o) else { break; };
        v.push((t, &b[val_start..val_end]));
        o = next_o;
    }
    v
}

fn find_attr<'a>(at: &[(u16, &'a [u8])], tag: u16) -> Option<&'a [u8]> {
    let mut k = 0usize;
    while k < at.len()
        invariant 0 <= k <= at@.len(),
        decreases at@.len() - k,
    {
        if at[k].0 == tag {
            return Some(at[k].1);
        }
        k += 1;
    }
    None
}

fn read_u16_le(b: &[u8]) -> u16
    requires
        b@.len() >= 2,
{
    vfs::vops::u16_from_le([b[0], b[1]])
}

fn read_u32_le(b: &[u8]) -> u32
    requires
        b@.len() >= 4,
{
    vfs::vops::u32_from_le([b[0], b[1], b[2], b[3]])
}

fn read_i32_le(b: &[u8]) -> i32
    requires
        b@.len() >= 4,
{
    vfs::vops::i32_from_le([b[0], b[1], b[2], b[3]])
}

fn read_u64_le(b: &[u8]) -> u64
    requires
        b@.len() >= 8,
{
    vfs::vops::u64_from_le([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

fn find_attr_u16_le(at: &[(u16, &[u8])], tag: u16) -> Option<u16> {
    let b = find_attr(at, tag)?;
    if b.len() < 2 { return None; }
    Some(read_u16_le(b))
}

fn find_attr_u16_be(at: &[(u16, &[u8])], tag: u16) -> Option<u16> {
    let b = find_attr(at, tag)?;
    if b.len() < 2 { return None; }
    Some(ip::read_u16_be(b, 0))
}

fn find_attr_u32_le(at: &[(u16, &[u8])], tag: u16) -> Option<u32> {
    let b = find_attr(at, tag)?;
    if b.len() < 4 { return None; }
    Some(read_u32_le(b))
}

fn find_attr_i32_le(at: &[(u16, &[u8])], tag: u16) -> Option<i32> {
    let b = find_attr(at, tag)?;
    if b.len() < 4 { return None; }
    Some(read_i32_le(b))
}

fn find_attr_u64_le(at: &[(u16, &[u8])], tag: u16) -> Option<u64> {
    let b = find_attr(at, tag)?;
    if b.len() < 8 { return None; }
    Some(read_u64_le(b))
}

fn find_attr_u32_be(at: &[(u16, &[u8])], tag: u16) -> Option<u32> {
    let b = find_attr(at, tag)?;
    if b.len() < 4 { return None; }
    Some(ip::read_u32_be(b, 0))
}

fn find_attr_u128_be(at: &[(u16, &[u8])], tag: u16) -> Option<u128> {
    let b = find_attr(at, tag)?;
    if b.len() < 16 { return None; }
    Some(ip::read_u128_be(b, 0))
}

fn find_attr_mac6(at: &[(u16, &[u8])], tag: u16) -> Option<[u8; 6]> {
    let b = find_attr(at, tag)?;
    if b.len() < 6 { return None; }
    Some(ip::read_mac6(b, 0))
}

fn find_attr_u8(at: &[(u16, &[u8])], tag: u16) -> Option<u8> {
    let b = find_attr(at, tag)?;
    if b.is_empty() { return None; }
    Some(b[0])
}

fn cstr_bytes(b: &[u8]) -> &[u8] {
    let n = cstr_slice_end(b);
    &b[..n]
}

fn cstr_string(b: &[u8]) -> String {
    let n = cstr_slice_end(b);
    match vfs::vops::bytes_slice_to_utf8_string(&b[..n]) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

fn is_tunnel_kind(k: &LinkKind) -> bool {
    match *k {
        LinkKind::Sit { .. } | LinkKind::Ipip { .. } | LinkKind::Gre { .. } => true,
        _ => false,
    }
}

fn tunnel_tuple_exists(
    underlay_ns_id: u32,
    link_idx: u32,
    local: u32,
    remote: u32,
    ignore_idx: u32,
) -> bool {
    let nss = iface::all_netns();
    let mut ni: usize = 0;
    while ni < nss.len()
        invariant ni <= nss.len(),
        decreases nss.len() - ni,
    {
        let devs = nss[ni].all();
        let mut di: usize = 0;
        while di < devs.len()
            invariant di <= devs.len(),
            decreases devs.len() - di,
        {
            let x = &devs[di];
            di += 1;
            if x.index == ignore_idx {
                continue;
            }
            let is_sit = match x.link_kind {
                LinkKind::Sit { .. } => true,
                _ => false,
            };
            if !is_sit {
                continue;
            }
            let c = *x.tun_cfg.lock_irqsave();
            if c.underlay_net_id == underlay_ns_id
                && c.link_idx == link_idx
                && c.local == local
                && c.remote == remote
            {
                return true;
            }
        }
        ni += 1;
    }
    false
}

fn parse_rtnexthops_v6(mp: &[u8]) -> Vec<(u32, u128)> {
    let mut out: Vec<(u32, u128)> = Vec::new();
    let mut off: usize = 0;
    while off <= mp.len() && mp.len() - off >= 8
        invariant off <= mp.len(),
        decreases mp.len() - off,
    {
        let rtnh_len = read_u16_le(&mp[off..off + 2]);
        let rtnh_ifindex = read_i32_le(&mp[off + 4..off + 8]);
        let alen = rtnh_len as usize;
        if alen < 8 || alen > mp.len() - off {
            break;
        }
        let nh_at = attrs(&mp[off + 8..off + alen]);
        let oif = if rtnh_ifindex > 0 { rtnh_ifindex as u32 } else { 0 };
        let gw = match find_attr_u128_be(&nh_at, 5) {
            Some(v) => v,
            None => 0,
        };
        out.push((oif, gw));
        let rem = alen % 4;
        let step = if rem == 0 {
            alen
        } else {
            let pad = 4 - rem;
            if pad > mp.len() - off - alen {
                break;
            }
            alen + pad
        };
        off += step;
    }
    out
}

fn mac_is_zero(m: [u8; 6]) -> bool {
    m[0] == 0 && m[1] == 0 && m[2] == 0 && m[3] == 0 && m[4] == 0 && m[5] == 0
}

fn auto_name(net: &NetNs, prefix: &str) -> String {
    let mut k = 0u32;
    loop
        invariant k <= u32::MAX,
        decreases u32::MAX - k,
    {
        let mut cand = String::from(prefix);
        vfs::vops::push_dec_u64(&mut cand, k as u64);
        if net.by_exact_name(cand.as_str()).is_none() || k == u32::MAX {
            return cand;
        }
        k += 1;
    }
}

fn first_set_bit_1based(mut v: u32) -> u32 {
    if v == 0 {
        return 0;
    }
    let mut b = 1u32;
    while (v & 1) == 0 && b < 32
        invariant 1 <= b <= 32,
        decreases 32 - b,
    {
        v >>= 1;
        b += 1;
    }
    b
}

fn u32_vec_contains(v: &Vec<u32>, x: u32) -> bool {
    let mut k = 0usize;
    while k < v.len()
        decreases v@.len() - k,
    {
        if v[k] == x {
            return true;
        }
        k += 1;
    }
    false
}

fn push_nl_stats32_and_64(st: &mut Vec<u8>, st64: &mut Vec<u8>, s: &iface::Stats) {
    let vals = [
        s.rx_packets.load(),
        s.tx_packets.load(),
        s.rx_bytes.load(),
        s.tx_bytes.load(),
        s.rx_errors.load(),
        s.tx_errors.load(),
        s.rx_dropped.load(),
        s.tx_dropped.load(),
    ];
    let mut k = 0usize;
    while k < 8
        invariant 0 <= k <= 8,
        decreases 8 - k,
    {
        let x = vals[k];
        vfs::vops::vec_extend_from_slice(st, &vfs::vops::u32_to_le(x as u32));
        vfs::vops::vec_extend_from_slice(st64, &vfs::vops::u64_to_le(x));
        k += 1;
    }
}

fn link_msg(viewer_net: Option<&NetNs>, i: &iface::Iface, ty: u16, flags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    let mut h = vfs::vops::vec_zeroed(16);
    let hwtype = if i.is_loopback() {
        772u16
    } else {
        match i.link_kind {
            LinkKind::Sit { .. } => 776,
            LinkKind::Ipip { .. } => 768,
            LinkKind::Gre { .. } => 778,
            _ => 1,
        }
    };
    vfs::vops::slice_copy(&mut h.as_mut_slice()[2..4], &vfs::vops::u16_to_le(hwtype));
    vfs::vops::slice_copy(&mut h.as_mut_slice()[4..8], &vfs::vops::i32_to_le(i.index as i32));
    vfs::vops::slice_copy(&mut h.as_mut_slice()[8..12], &vfs::vops::u32_to_le(i.flags()));
    m.put(&h);
    let iname = i.name();
    let mut name = vfs::vops::vec_from_slice(iname.as_str().as_bytes());
    name.push(0);
    m.attr(3, &name);                                                    // IFLA_IFNAME
    m.attr(13, &vfs::vops::u32_to_le(i.tx_queue_len.load()));            // IFLA_TXQLEN
    let oper = nl_operstate(i.up(), i.is_loopback(), i.has_carrier());
    m.attr(16, &[oper]);                                                 // IFLA_OPERSTATE
    m.attr(17, &[0]);                                                    // IFLA_LINKMODE
    m.attr(4, &vfs::vops::u32_to_le(i.mtu.load()));                      // IFLA_MTU
    let (min_mtu, max_mtu) = match i.link_kind {
        LinkKind::Sit { .. } => (1280u32, 65555u32),
        _ => (68u32, 65535u32),
    };
    m.attr(50, &vfs::vops::u32_to_le(min_mtu));                          // IFLA_MIN_MTU
    m.attr(51, &vfs::vops::u32_to_le(max_mtu));                          // IFLA_MAX_MTU
    m.attr(27, &vfs::vops::u32_to_le(0));                                // IFLA_GROUP
    m.attr(30, &vfs::vops::u32_to_le(i.promisc.load()));                 // IFLA_PROMISCUITY
    let nq = match i.dev {
        Some(ref d) => d.queue_pairs as u32,
        None => 1,
    };
    m.attr(31, &vfs::vops::u32_to_le(nq));                               // IFLA_NUM_TX_QUEUES
    m.attr(32, &vfs::vops::u32_to_le(nq));                               // IFLA_NUM_RX_QUEUES
    let mut qd = vfs::vops::vec_from_slice(i.qdisc_st.lock_irqsave().kind.kind_name().as_bytes());
    qd.push(0);
    m.attr(6, &qd);                                                      // IFLA_QDISC
    if is_tunnel_kind(&i.link_kind) {
        let tc = *i.tun_cfg.lock_irqsave();
        m.attr(1, &vfs::vops::u32_to_be(tc.local));
        m.attr(2, &vfs::vops::u32_to_be(tc.remote));
    } else {
        let mac = i.mac();
        m.attr(1, &mac);                                                 // IFLA_ADDRESS
        let bcast: [u8; 6] = if i.is_loopback() || (i.flags.load() & iface::IFF_BROADCAST) == 0 { [0u8; 6] } else { [0xff; 6] };
        m.attr(2, &bcast);                                               // IFLA_BROADCAST
    }
    if let Some(mst) = i.master() {
        m.attr(10, &vfs::vops::i32_to_le(mst.index as i32));             // IFLA_MASTER
    }

    let viewer_id = match viewer_net {
        Some(n) => n.id,
        None => i.ns_id.load(),
    };
    let linked: Option<Shared<iface::Iface>> = match i.link_kind {
        LinkKind::Veth => match *i.peer.lock_irqsave() {
            Some(ref w) => w.upgrade(),
            None => None,
        },
        LinkKind::Vlan { .. } | LinkKind::Macvlan { .. } => match *i.parent.lock_irqsave() {
            Some(ref w) => w.upgrade(),
            None => None,
        },
        LinkKind::Sit { .. } | LinkKind::Ipip { .. } | LinkKind::Gre { .. } => {
            let lidx = i.tun_cfg.lock_irqsave().link_idx;
            if lidx != 0 {
                match viewer_net {
                    Some(vn) => vn.by_index(lidx),
                    None => None,
                }
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some(target) = linked {
        m.attr(5, &vfs::vops::i32_to_le(target.index as i32));          // IFLA_LINK
        let t_ns = target.ns_id.load();
        if t_ns != viewer_id {
            if let Some(vn) = viewer_net {
                let nsid = vn.nsid_for(t_ns, true);
                if nsid >= 0 {
                    m.attr(37, &vfs::vops::i32_to_le(nsid));             // IFLA_LINK_NETNSID
                }
            }
        }
    }

    if let Some(kind) = i.link_kind.kind_name() {
        let mut li = NlPkt(Vec::new());
        let mut kb = vfs::vops::vec_from_slice(kind.as_bytes());
        kb.push(0);
        li.attr(1, &kb);                                                 // IFLA_INFO_KIND
        match i.link_kind {
            LinkKind::Vlan { proto, vid, flags: vflags, .. } => {
                let mut idata = NlPkt(Vec::new());
                idata.attr(1, &vfs::vops::u16_to_le(vid));               // IFLA_VLAN_ID
                idata.attr(5, &vfs::vops::u16_to_be(proto));             // IFLA_VLAN_PROTOCOL (__be16)
                let mut vf = [0u8; 8];
                vfs::vops::slice_copy(&mut vf[0..4], &vfs::vops::u32_to_le(vflags));
                vfs::vops::slice_copy(&mut vf[4..8], &vfs::vops::u32_to_le(vflags));
                idata.attr(2, &vf);                                      // IFLA_VLAN_FLAGS
                li.attr(2, &idata.0);                                    // IFLA_INFO_DATA
            }
            LinkKind::Macvlan { mode, .. } => {
                let mut idata = NlPkt(Vec::new());
                idata.attr(1, &vfs::vops::u32_to_le(mode));              // IFLA_MACVLAN_MODE
                li.attr(2, &idata.0);                                    // IFLA_INFO_DATA
            }
            LinkKind::Bridge { .. } => {
                let (stp, ageing, vf) = *i.bridge_cfg.lock_irqsave();
                let mut idata = NlPkt(Vec::new());
                idata.attr(4, &vfs::vops::u32_to_le(ageing));            // IFLA_BR_AGEING_TIME
                idata.attr(5, &vfs::vops::u32_to_le(stp));               // IFLA_BR_STP_STATE
                idata.attr(7, &[vf]);                                    // IFLA_BR_VLAN_FILTERING
                let mrouter = i.br_mcast_router.load();
                let msnoop = i.br_mcast_snoop.load();
                let mquerier = i.br_mcast_querier.load();
                let mldver = i.br_mcast_mld_ver.load();
                idata.attr(22, &[mrouter]);                              // IFLA_BR_MCAST_ROUTER
                idata.attr(23, &[msnoop]);                               // IFLA_BR_MCAST_SNOOPING
                idata.attr(25, &[mquerier]);                             // IFLA_BR_MCAST_QUERIER
                idata.attr(44, &[mldver]);                               // IFLA_BR_MCAST_MLD_VERSION
                if msnoop != 0 {
                    let (q6_addr, q6_port, q6_exp) = *i.br_mcast_q6.lock_irqsave();
                    let now = crate::time::now_ns();
                    if q6_addr != 0 && q6_exp > now {
                        let mut qs = NlPkt(Vec::new());
                        qs.attr(5, &vfs::vops::u128_to_be(q6_addr));     // BRIDGE_QUERIER_IPV6_ADDRESS
                        if q6_port != 0 {
                            qs.attr(6, &vfs::vops::u32_to_le(q6_port));  // BRIDGE_QUERIER_IPV6_PORT
                        }
                        let rem_ticks = (q6_exp - now) / 10_000_000;
                        qs.attr(7, &vfs::vops::u64_to_le(rem_ticks));    // BRIDGE_QUERIER_IPV6_OTHER_TIMER
                        idata.attr(47, &qs.0);                           // IFLA_BR_MCAST_QUERIER_STATE
                    }
                }
                li.attr(2, &idata.0);                                    // IFLA_INFO_DATA
            }
            LinkKind::Sit { .. } | LinkKind::Ipip { .. } => {
                let tc = *i.tun_cfg.lock_irqsave();
                let mut idata = NlPkt(Vec::new());
                idata.attr(1, &vfs::vops::u32_to_le(tc.link_idx));       // IFLA_IPTUN_LINK
                idata.attr(2, &vfs::vops::u32_to_be(tc.local));          // IFLA_IPTUN_LOCAL
                idata.attr(3, &vfs::vops::u32_to_be(tc.remote));         // IFLA_IPTUN_REMOTE
                idata.attr(4, &[tc.ttl]);                                // IFLA_IPTUN_TTL
                idata.attr(5, &[tc.tos]);                                // IFLA_IPTUN_TOS
                idata.attr(8, &vfs::vops::u16_to_le(tc.flags));          // IFLA_IPTUN_FLAGS
                idata.attr(9, &[tc.proto]);                              // IFLA_IPTUN_PROTO
                idata.attr(10, &[tc.pmtudisc]);                          // IFLA_IPTUN_PMTUDISC
                idata.attr(15, &vfs::vops::u16_to_le(0));                // IFLA_IPTUN_ENCAP_TYPE
                idata.attr(20, &vfs::vops::u32_to_le(tc.fwmark));        // IFLA_IPTUN_FWMARK
                li.attr(2, &idata.0);                                    // IFLA_INFO_DATA
            }
            LinkKind::Gre { .. } => {
                let tc = *i.tun_cfg.lock_irqsave();
                let mut idata = NlPkt(Vec::new());
                idata.attr(1, &vfs::vops::u32_to_le(tc.link_idx));
                idata.attr(2, &vfs::vops::u16_to_be(tc.flags));
                idata.attr(3, &vfs::vops::u16_to_be(tc.flags));
                idata.attr(4, &vfs::vops::u32_to_be(tc.ikey));
                idata.attr(5, &vfs::vops::u32_to_be(tc.okey));
                idata.attr(6, &vfs::vops::u32_to_be(tc.local));
                idata.attr(7, &vfs::vops::u32_to_be(tc.remote));
                idata.attr(8, &[tc.ttl]);
                idata.attr(9, &[tc.tos]);
                li.attr(2, &idata.0);
            }
            _ => {}
        }
        m.attr(18, &li.0);                                               // IFLA_LINKINFO
    }

    let mut st = Vec::new();
    let mut st64 = Vec::new();
    push_nl_stats32_and_64(&mut st, &mut st64, &i.stats);
    vfs::vops::vec_resize(&mut st, 96, 0);
    m.attr(7, &st);                                                      // IFLA_STATS
    vfs::vops::vec_resize(&mut st64, 192, 0);
    m.attr(23, &st64);                                                   // IFLA_STATS64
    m.done()
}

fn addr_msg_one(i: &iface::Iface, a: &IfAddr4, ty: u16, flags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    let scope = if (a.addr >> 24) == 127 && a.scope == 0 { 254 } else { a.scope };
    let mut h = vfs::vops::vec_from_slice(&[AF_INET as u8, a.prefix, 0x80, scope]);
    vfs::vops::vec_extend_from_slice(&mut h, &vfs::vops::u32_to_le(i.index));
    m.put(&h);
    m.attr(1, &vfs::vops::u32_to_be(a.addr));                            // IFA_ADDRESS
    m.attr(2, &vfs::vops::u32_to_be(a.addr));                            // IFA_LOCAL
    if a.prefix < 31 && !i.is_loopback() {
        m.attr(4, &vfs::vops::u32_to_be(a.addr | !iface::mask(a.prefix))); // IFA_BROADCAST
    }
    let lbl = if a.label.is_empty() { i.name() } else { a.label.clone() };
    let mut name = vfs::vops::vec_from_slice(lbl.as_str().as_bytes());
    name.push(0);
    m.attr(3, &name);                                                    // IFA_LABEL
    m.attr(8, &vfs::vops::u32_to_le(0x80));                              // IFA_FLAGS: permanent
    m.done()
}

fn emit_route_metrics(rm: &iface::RouteMetrics, m: &mut NlPkt) {
    let mut met = NlPkt(Vec::new());
    if rm.locks != 0 { met.attr(1, &vfs::vops::u32_to_le(rm.locks)); }
    if rm.mtu != 0 { met.attr(2, &vfs::vops::u32_to_le(rm.mtu)); }
    if rm.window != 0 { met.attr(3, &vfs::vops::u32_to_le(rm.window)); }
    if rm.rtt != 0 { met.attr(4, &vfs::vops::u32_to_le(rm.rtt)); }
    if rm.rttvar != 0 { met.attr(5, &vfs::vops::u32_to_le(rm.rttvar)); }
    if rm.ssthresh != 0 { met.attr(6, &vfs::vops::u32_to_le(rm.ssthresh)); }
    if rm.cwnd != 0 { met.attr(7, &vfs::vops::u32_to_le(rm.cwnd)); }
    if rm.advmss != 0 { met.attr(8, &vfs::vops::u32_to_le(rm.advmss)); }
    if rm.reordering != 0 { met.attr(9, &vfs::vops::u32_to_le(rm.reordering)); }
    if rm.hoplimit != 0 { met.attr(10, &vfs::vops::u32_to_le(rm.hoplimit)); }
    if rm.initcwnd != 0 { met.attr(11, &vfs::vops::u32_to_le(rm.initcwnd)); }
    if rm.features != 0 { met.attr(12, &vfs::vops::u32_to_le(rm.features)); }
    if rm.rto_min != 0 { met.attr(13, &vfs::vops::u32_to_le(rm.rto_min)); }
    if rm.initrwnd != 0 { met.attr(14, &vfs::vops::u32_to_le(rm.initrwnd)); }
    if rm.quickack != 0 { met.attr(15, &vfs::vops::u32_to_le(rm.quickack)); }
    if let Some((_, algo)) = rm.cc_algo {
        let s = if algo == super::tcp::CongAlgo::Reno { &b"reno\0"[..] } else { &b"cubic\0"[..] };
        met.attr(16, s);
    }
    if !met.0.is_empty() {
        m.attr(8, &met.0);
    }
}

fn parse_route_metrics(mb: &[u8]) -> Result<iface::RouteMetrics, i32> {
    let mut rm = iface::RouteMetrics::default();
    let list = attrs(mb);
    let mut k = 0usize;
    while k < list.len()
        decreases list@.len() - k,
    {
        let (t, b) = list[k];
        k += 1;
        if t == 0 {
            continue;
        }
        if t > 17 {
            return Err(EINVAL);
        }
        if t == 16 {
            let Some(algo) = super::tcp::cong_algo_from_bytes(b) else { return Err(EINVAL); };
            let locked = (rm.locks & (1 << 16)) != 0;
            rm.cc_algo = Some((locked, algo));
            continue;
        }
        if b.len() != 4 {
            return Err(EINVAL);
        }
        let mut v = read_u32_le(b);
        match t {
            1 => {
                rm.locks = v;
                if let Some((_, algo)) = rm.cc_algo {
                    rm.cc_algo = Some(((v & (1 << 16)) != 0, algo));
                }
            }
            2 => {
                if v > 65520 { v = 65520; }
                rm.mtu = v;
            }
            3 => rm.window = v,
            4 => rm.rtt = v,
            5 => rm.rttvar = v,
            6 => rm.ssthresh = v,
            7 => rm.cwnd = v,
            8 => {
                if v > 65495 { v = 65495; }
                rm.advmss = v;
            }
            9 => rm.reordering = v,
            10 => {
                if v > 255 { v = 255; }
                rm.hoplimit = v;
            }
            11 => rm.initcwnd = v,
            12 => {
                if (v & !0x0f) != 0 { return Err(EINVAL); }
                rm.features = v;
            }
            13 => rm.rto_min = v,
            14 => rm.initrwnd = v,
            15 => rm.quickack = v,
            _ => {}
        }
    }
    Ok(rm)
}

fn route_msg_ty(net: &NetNs, r: &Route, ty: u16, flags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    let connected = r.gw == 0;
    let proto = if r.proto != 0 { r.proto } else if connected { 2 } else { 4 };
    let scope = if r.proto != 0 { r.scope } else if connected { 253 } else { 0 };
    let rtype = if r.rtype != 0 { r.rtype } else { 1 };
    let tbl = if r.table != 0 { r.table } else { iface::RT_TABLE_MAIN };
    let t8 = if tbl < 256 { tbl as u8 } else { 252 };
    m.put(&[AF_INET as u8, r.prefix, 0, 0, t8, proto, scope, rtype, 0, 0, 0, 0]);
    m.attr(15, &vfs::vops::u32_to_le(tbl));                                // RTA_TABLE
    if r.prefix > 0 { m.attr(1, &vfs::vops::u32_to_be(r.dst)); }           // RTA_DST
    if r.gw != 0 { m.attr(5, &vfs::vops::u32_to_be(r.gw)); }               // RTA_GATEWAY
    if r.metric != 0 { m.attr(6, &vfs::vops::u32_to_le(r.metric)); }       // RTA_PRIORITY
    if r.ifindex != 0 { m.attr(4, &vfs::vops::u32_to_le(r.ifindex)); }     // RTA_OIF
    if let Some(&nid) = net.route_nhids.lock_irqsave().get(&(false, r.dst as u128, r.prefix, r.metric)) {
        m.attr(30, &vfs::vops::u32_to_le(nid));                            // RTA_NH_ID
    }
    if r.prefsrc != 0 {
        m.attr(7, &vfs::vops::u32_to_be(r.prefsrc));                       // RTA_PREFSRC
    } else if connected {
        if let Some(i) = net.by_index(r.ifindex) {
            let addrs_g = i.addrs.lock_irqsave();
            let addrs = addrs_g.borrow();
            let alen = addrs.len();
            let mut k = 0usize;
            while k < alen
                invariant
                    0 <= k <= alen,
                    alen == addrs@.len(),
                decreases alen - k,
            {
                if (addrs[k].addr & iface::mask(addrs[k].prefix)) == r.dst {
                    m.attr(7, &vfs::vops::u32_to_be(addrs[k].addr));
                    break;
                }
                k += 1;
            }
        }
    }
    let mut rm = match net.route_metrics.lock_irqsave().get(&(false, r.dst as u128, r.prefix, r.metric)) {
        Some(&v) => v,
        None => iface::RouteMetrics::default(),
    };
    if r.mtu != 0 && rm.mtu == 0 {
        rm.mtu = r.mtu;
    }
    emit_route_metrics(&rm, &mut m);
    m.done()
}

fn addr6_msg_one(i: &iface::Iface, a: u128, p: u8, ty: u16, flags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    // scope: host for ::1, link for fe80::/10, universe otherwise
    let scope = if a == iface::LOOP6 { 254 } else if (a >> 118) == 0x3fa { 253 } else { 0 };
    let mut fl: u32 = 0x80;
    {
        let meta_g = i.addrs6_meta.lock_irqsave();
        let meta = meta_g.borrow();
        let mlen = meta.len();
        let mut k = 0usize;
        while k < mlen
            invariant
                0 <= k <= mlen,
                mlen == meta@.len(),
            decreases mlen - k,
        {
            if meta[k].addr == a && meta[k].prefix == p {
                fl = meta[k].flags;
                break;
            }
            k += 1;
        }
    }
    let mut h = vfs::vops::vec_from_slice(&[AF_INET6 as u8, p, fl as u8, scope]);
    vfs::vops::vec_extend_from_slice(&mut h, &vfs::vops::u32_to_le(i.index));
    m.put(&h);
    m.attr(1, &vfs::vops::u128_to_be(a));                                  // IFA_ADDRESS
    m.attr(8, &vfs::vops::u32_to_le(fl));                                  // IFA_FLAGS
    m.done()
}

fn route6_msg_ty(net: Option<&NetNs>, r: &Route6, ty: u16, flags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    let connected = r.gw == 0;
    let proto = if r.proto != 0 { r.proto } else if r.metric == 1024 { 9 } else if connected { 2 } else { 4 };
    let rtype = if r.rtype != 0 { r.rtype } else { 1 };
    let tbl = if r.table != 0 { r.table } else { iface::RT_TABLE_MAIN };
    let t8 = if tbl < 256 { tbl as u8 } else { 252 };
    m.put(&[AF_INET6 as u8, r.prefix, 0, 0, t8, proto, 0, rtype, 0, 0, 0, 0]);
    m.attr(15, &vfs::vops::u32_to_le(tbl));                                // RTA_TABLE
    if r.prefix > 0 { m.attr(1, &vfs::vops::u128_to_be(r.dst)); }          // RTA_DST
    if r.gw != 0 { m.attr(5, &vfs::vops::u128_to_be(r.gw)); }              // RTA_GATEWAY
    m.attr(6, &vfs::vops::u32_to_le(r.metric));                            // RTA_PRIORITY
    if r.ifindex != 0 { m.attr(4, &vfs::vops::u32_to_le(r.ifindex)); }     // RTA_OIF
    if let Some(n) = net {
        if let Some(&nid) = n.route_nhids.lock_irqsave().get(&(true, r.dst, r.prefix, r.metric)) {
            m.attr(30, &vfs::vops::u32_to_le(nid));                        // RTA_NH_ID
        }
    }
    let mut rm = match net {
        Some(n) => match n.route_metrics.lock_irqsave().get(&(true, r.dst, r.prefix, r.metric)) {
            Some(&v) => v,
            None => iface::RouteMetrics::default(),
        },
        None => iface::RouteMetrics::default(),
    };
    if r.mtu != 0 && rm.mtu == 0 {
        rm.mtu = r.mtu;
    }
    emit_route_metrics(&rm, &mut m);
    m.done()
}

fn rule_msg_ty(net: &NetNs, r: &iface::FibRule, ty: u16, flags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    let t8 = if r.table < 256 { r.table as u8 } else { 252 };
    let mut rflags = if r.permanent { iface::FIB_RULE_PERMANENT } else { 0 };
    if r.invert { rflags |= iface::FIB_RULE_INVERT; }
    let mut h = [0u8; 12];
    h[0] = r.family;
    h[1] = r.dst_prefix;
    h[2] = r.src_prefix;
    h[4] = t8;
    h[7] = r.action;
    vfs::vops::slice_copy(&mut h[8..12], &vfs::vops::u32_to_le(rflags));
    m.put(&h);
    m.attr(15, &vfs::vops::u32_to_le(r.table)); // FRA_TABLE
    if r.priority != 0 {
        m.attr(6, &vfs::vops::u32_to_le(r.priority)); // FRA_PRIORITY
    }
    if r.fwmark != 0 || r.fwmask != 0 {
        m.attr(10, &vfs::vops::u32_to_le(r.fwmark)); // FRA_FWMARK
        m.attr(16, &vfs::vops::u32_to_le(r.fwmask)); // FRA_FWMASK
    }
    if r.suppress_prefixlen >= 0 {
        m.attr(14, &vfs::vops::i32_to_le(r.suppress_prefixlen)); // FRA_SUPPRESS_PREFIXLEN
    }
    if r.dst_prefix > 0 {
        if r.family == AF_INET as u8 {
            m.attr(1, &vfs::vops::u32_to_be(r.dst4));
        } else {
            m.attr(1, &vfs::vops::u128_to_be(r.dst6));
        }
    }
    if r.oif_idx != 0 {
        if let Some(dev) = net.by_index(r.oif_idx) {
            let nm = dev.name();
            let mut nb = vfs::vops::vec_from_slice(nm.as_str().as_bytes());
            nb.push(0);
            m.attr(17, &nb); // FRA_OIFNAME
        }
    }
    if r.has_uid_range {
        let mut ub = [0u8; 8];
        vfs::vops::slice_copy(&mut ub[0..4], &vfs::vops::u32_to_le(r.uid_start));
        vfs::vops::slice_copy(&mut ub[4..8], &vfs::vops::u32_to_le(r.uid_end));
        m.attr(20, &ub); // FRA_UID_RANGE
    }
    m.done()
}

fn neigh_msg(fam: u16, ifindex: u32, state: u16, dst: &[u8], mac: Option<[u8; 6]>, ty: u16, flags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    let mut h = [0u8; 12];
    h[0] = fam as u8;
    vfs::vops::slice_copy(&mut h[4..8], &vfs::vops::i32_to_le(ifindex as i32));
    vfs::vops::slice_copy(&mut h[8..10], &vfs::vops::u16_to_le(state));
    h[11] = 1; // RTN_UNICAST
    m.put(&h);
    m.attr(1, dst);                                                        // NDA_DST
    if let Some(ll) = mac { m.attr(2, &ll); }                              // NDA_LLADDR
    m.done()
}

pub fn notify_link(ns_id: u32, i: &iface::Iface) {
    let vn = iface::net_by_id(ns_id);
    let vref = match vn { Some(ref n) => Some(&**n), None => None };
    broadcast_rtnl(ns_id, RTNLGRP_LINK, &link_msg(vref, i, RTM_NEWLINK, 0, 0, 0));
}

pub fn notify_link_del(ns_id: u32, i: &iface::Iface) {
    let vn = iface::net_by_id(ns_id);
    let vref = match vn { Some(ref n) => Some(&**n), None => None };
    broadcast_rtnl(ns_id, RTNLGRP_LINK, &link_msg(vref, i, RTM_DELLINK, 0, 0, 0));
}

pub fn notify_addr6(ns_id: u32, i: &iface::Iface, ip: u128, prefix: u8, add: bool) {
    broadcast_rtnl(ns_id, RTNLGRP_IPV6_IFADDR, &addr6_msg_one(i, ip, prefix, if add { RTM_NEWADDR } else { RTM_DELADDR }, 0, 0, 0));
}

pub fn notify_route4(net: &NetNs, r: &Route, add: bool) {
    broadcast_rtnl(net.id, RTNLGRP_IPV4_ROUTE, &route_msg_ty(net, r, if add { RTM_NEWROUTE } else { RTM_DELROUTE }, 0, 0, 0));
}

pub fn notify_route6(ns_id: u32, r: &Route6, add: bool) {
    let vn = iface::net_by_id(ns_id);
    let vref = match vn { Some(ref n) => Some(&**n), None => None };
    broadcast_rtnl(ns_id, RTNLGRP_IPV6_ROUTE, &route6_msg_ty(vref, r, if add { RTM_NEWROUTE } else { RTM_DELROUTE }, 0, 0, 0));
}

fn resolve_ns_attrs(at: &[(u16, &[u8])]) -> Result<Option<Shared<NetNs>>, i32> {
    if let Some(fd) = find_attr_i32_le(at, 28) { // IFLA_NET_NS_FD
        return match crate::nsproxy::net_by_fd(fd) {
            Ok(n) => Ok(Some(n)),
            Err(e) => Err(e),
        };
    }
    if let Some(pid) = find_attr_u32_le(at, 19) { // IFLA_NET_NS_PID
        return match crate::nsproxy::net_by_pid(pid) {
            Ok(n) => Ok(Some(n)),
            Err(e) => Err(e),
        };
    }
    Ok(None)
}

fn prune_nexthops(net: &NetNs, dead_oif: Option<u32>, req_id: Option<u32>) -> bool {
    let mut dead: Vec<u32> = Vec::new();
    let mut removed_req = false;
    {
        let mut nhs = net.nexthops.lock_irqsave();
        let old_nhs = vfs::vops::mem_replace(&mut *nhs, Vec::new());
        let mut kept: Vec<iface::NexthopObj> = Vec::new();
        let mut k = 0usize;
        while k < old_nhs.len()
            invariant k <= old_nhs@.len(),
            decreases old_nhs@.len() - k,
        {
            let nh = &old_nhs[k];
            let match_oif = match dead_oif {
                Some(oif) => nh.oif == oif,
                None => false,
            };
            let match_req = match req_id {
                Some(rid) => nh.id == rid,
                None => false,
            };
            if match_oif || match_req {
                if match_req {
                    removed_req = true;
                }
                dead.push(nh.id);
            } else {
                kept.push(nh.clone());
            }
            k += 1;
        }
        if req_id.is_some() && !removed_req {
            *nhs = kept;
            return false;
        }
        let mut ki = 0usize;
        while ki < kept.len()
            invariant ki <= kept@.len(),
            decreases kept@.len() - ki,
        {
            let mut nh = kept[ki].clone();
            if !nh.group.is_empty() {
                let mut new_grp: Vec<(u32, u8)> = Vec::new();
                let mut gi = 0usize;
                while gi < nh.group.len()
                    invariant gi <= nh.group@.len(),
                    decreases nh.group@.len() - gi,
                {
                    if !u32_vec_contains(&dead, nh.group[gi].0) {
                        new_grp.push(nh.group[gi]);
                    }
                    gi += 1;
                }
                nh.group = new_grp;
            }
            if nh.oif == 0 && nh.gw4 == 0 && nh.gw6 == 0 && nh.group.is_empty() {
                dead.push(nh.id);
            } else {
                nhs.push(nh);
            }
            ki += 1;
        }
        let final_nhs = vfs::vops::mem_replace(&mut *nhs, Vec::new());
        let mut fi = 0usize;
        while fi < final_nhs.len()
            invariant fi <= final_nhs@.len(),
            decreases final_nhs@.len() - fi,
        {
            if !u32_vec_contains(&dead, final_nhs[fi].id) {
                nhs.push(final_nhs[fi].clone());
            }
            fi += 1;
        }
    }
    if !dead.is_empty() {
        let mut rm_routes: Vec<(bool, u128, u8, u32)> = Vec::new();
        {
            let mut rnhs = net.route_nhids.lock_irqsave();
            let rkeys = vfs::vops::btree_keys(&*rnhs);
            let mut rki = 0usize;
            while rki < rkeys.len()
                invariant rki <= rkeys@.len(),
                decreases rkeys@.len() - rki,
            {
                let k = rkeys[rki];
                if let Some(&nid) = rnhs.get(&k) {
                    if u32_vec_contains(&dead, nid) {
                        rm_routes.push(k);
                    }
                }
                rki += 1;
            }
            let mut rk = 0usize;
            while rk < rm_routes.len()
                invariant rk <= rm_routes@.len(),
                decreases rm_routes@.len() - rk,
            {
                rnhs.remove(&rm_routes[rk]);
                rk += 1;
            }
        }
        let mut rk = 0usize;
        while rk < rm_routes.len()
            invariant rk <= rm_routes@.len(),
            decreases rm_routes@.len() - rk,
        {
            let (v6, d, p, _m) = rm_routes[rk];
            if v6 {
                let _ = net.del_route6_match(d, p, 0, 0);
            } else {
                let _ = net.del_route_match(d as u32, p, 0, 0);
            }
            rk += 1;
        }
    }
    if req_id.is_some() { removed_req } else { true }
}

fn remove_route_aux_entries(net: &NetNs, is_v6: bool, dst: u128, prefix: u8) {
    {
        let mut rm = net.route_metrics.lock_irqsave();
        let all_keys = vfs::vops::btree_keys(&*rm);
        let mut k = 0usize;
        while k < all_keys.len()
            invariant k <= all_keys@.len(),
            decreases all_keys@.len() - k,
        {
            let key = all_keys[k];
            if key.0 == is_v6 && key.1 == dst && key.2 == prefix {
                rm.remove(&key);
            }
            k += 1;
        }
    }
    {
        let mut rnh = net.route_nhids.lock_irqsave();
        let all_keys = vfs::vops::btree_keys(&*rnh);
        let mut k = 0usize;
        while k < all_keys.len()
            invariant k <= all_keys@.len(),
            decreases all_keys@.len() - k,
        {
            let key = all_keys[k];
            if key.0 == is_v6 && key.1 == dst && key.2 == prefix {
                rnh.remove(&key);
            }
            k += 1;
        }
    }
}

fn find_nexthop_by_id<'a>(nhs: &'a [iface::NexthopObj], id: u32) -> Option<&'a iface::NexthopObj> {
    let mut k = 0usize;
    while k < nhs.len()
        invariant 0 <= k <= nhs.len(),
        decreases nhs.len() - k,
    {
        if nhs[k].id == id {
            return Some(&nhs[k]);
        }
        k += 1;
    }
    None
}

fn build_netconf_for(net: &NetNs, f: u16, idx: i32, dname: &str, mfl: u16, seq: u32, pid: u32) -> Vec<u8> {
    if f == AF_INET {
        build_netconf_msg(
            AF_INET as u8, idx,
            net.conf(dname, "forwarding"),
            net.conf(dname, "rp_filter"),
            net.conf(dname, "mc_forwarding"),
            net.conf(dname, "proxy_arp"),
            net.conf(dname, "ignore_routes_with_linkdown"),
            1, 80, mfl, seq, pid,
        )
    } else {
        let dis = net.conf6(dname, "disable_ipv6") != 0;
        build_netconf_msg(
            AF_INET6 as u8, idx,
            net.conf6(dname, "forwarding"),
            0,
            net.conf6(dname, "mc_forwarding"),
            net.conf6(dname, "proxy_ndp"),
            net.conf6(dname, "ignore_routes_with_linkdown"),
            if dis { 0 } else { 1 }, 80, mfl, seq, pid,
        )
    }
}

fn neightbl_rd(net: &NetNs, f: u8, dname: &str, k: &'static str, def: i32) -> i32 {
    let m = if f == AF_INET as u8 { net.neigh4.lock_irqsave() } else { net.neigh6.lock_irqsave() };
    if let Some(&v) = m.get(&(String::from(dname), k)) {
        return v;
    }
    if !vfs::vops::str_eq(dname, "default") {
        if let Some(&v) = m.get(&(String::from("default"), k)) {
            return v;
        }
    }
    def
}

fn clamp_i32_pos_u64(v: i32) -> (res: u64)
    ensures
        res <= (i32::MAX as u64),
{
    if v > 0 { v as u64 } else { 0u64 }
}

fn build_neightbl_for(net: &NetNs, f: u8, tname: &[u8], idx: u32, dname: &str, dump: bool, seq: u32, pid: u32) -> Vec<u8> {
    build_neightbl_msg(
        f, tname, idx,
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "retrans_time_ms", 1000)),
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "base_reachable_time_ms", 30000)),
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "gc_staletime", 60)) * 1000,
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "delay_first_probe_time", 5)) * 1000,
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "ucast_solicit", 3)) as u32,
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "mcast_solicit", 3)) as u32,
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "app_solicit", 0)) as u32,
        clamp_i32_pos_u64(neightbl_rd(net, f, dname, "proxy_delay", 80)),
        if dump { F_MULTI } else { 0 }, seq, pid,
    )
}

fn pack_br_mcast_xstats(st: &iface::BrMcastStats) -> Vec<u8> {
    let vals = [
        st.igmp_v1_rx, st.igmp_v2_rx, st.igmp_v3_rx,
        st.igmp_v1_tx, st.igmp_v2_tx, st.igmp_v3_tx,
        st.mld_v1_rx, st.mld_v2_rx, st.mld_v1_tx, st.mld_v2_tx,
        0, 0, 0,
    ];
    let mut b = Vec::new();
    let mut k = 0usize;
    while k < 13
        invariant 0 <= k <= 13,
        decreases 13 - k,
    {
        vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(vals[k]));
        k += 1;
    }
    let mut br_n = NlPkt(Vec::new());
    br_n.attr(2, &b);                                                    // BRIDGE_XSTATS_MCAST
    let mut top = NlPkt(Vec::new());
    top.attr(1, &br_n.0);                                                // LINK_XSTATS_TYPE_BRIDGE
    top.0
}

fn emit_ctrl_family_pkt(id: u16, fname: &[u8], ver: u32, mflags: u16, seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(GENL_ID_CTRL, mflags, seq, pid);
    m.put(&[CTRL_CMD_NEWFAMILY, 2, 0, 0]);
    m.attr(1, &vfs::vops::u16_to_le(id));                                // CTRL_ATTR_FAMILY_ID
    m.attr(2, fname);                                                    // CTRL_ATTR_FAMILY_NAME
    m.attr(3, &vfs::vops::u32_to_le(ver));                               // CTRL_ATTR_VERSION
    m.attr(4, &vfs::vops::u32_to_le(0));                                 // CTRL_ATTR_HDRSIZE
    m.attr(5, &vfs::vops::u32_to_le(16));                                // CTRL_ATTR_MAXATTR
    m.done()
}

fn check_net_admin(net: &NetNs) -> Result<(), i32> {
    if crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN) {
        Ok(())
    } else {
        Err(EPERM)
    }
}

impl Netlink {
    fn push(&self, m: Vec<u8>) {
        let _ = nl_rx_push_bounded(&mut *self.rx.lock_irqsave(), NlMsg { data: m, src_pid: 0, src_groups: 0, dst_group: 0, cred_pid: 0, cred_uid: 0, cred_gid: 0 });
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn delete_iface_cascade(&self, net: &Shared<NetNs>, i: &Shared<iface::Iface>) {
        let children = super::ip::active_children(i);
        let mut k = 0usize;
        while k < children.len() {
            let ch = &children[k];
            if let Some(cnet) = ch.net() {
                self.delete_iface_cascade(&cnet, ch);
            }
            k += 1;
        }
        let peer = if i.link_kind == LinkKind::Veth {
            match i.peer.lock_irqsave().take() {
                Some(w) => w.upgrade(),
                None => None,
            }
        } else {
            None
        };
        notify_link_del(net.id, i);
        let _ = net.remove_iface(i.index);
        let _ = prune_nexthops(net, Some(i.index), None);
        if let Some(p) = peer {
            *p.peer.lock_irqsave() = None;
            if let Some(pnet) = p.net() {
                self.delete_iface_cascade(&pnet, &p);
            }
        }
    }

    fn handle_newlink_create(&self, net: &Shared<NetNs>, flags_hdr: u16, fl: u32, at: &[(u16, &[u8])]) -> Result<(), i32> {
        let Some(li_raw) = find_attr(at, 18) else { return Err(EOPNOTSUPP); };
        let li = attrs(li_raw);
        let Some(kind_raw) = find_attr(&li, 1) else { return Err(EOPNOTSUPP); };
        let kind = cstr_bytes(kind_raw);
        let idata = match find_attr(&li, 2) {
            Some(b) => attrs(b),
            None => Vec::new(),
        };

        let req_name = match find_attr(at, 3) {
            Some(b) => {
                let s = cstr_string(b);
                valid_ifname_bytes(s.as_str().as_bytes())?;
                Some(s)
            }
            None => None,
        };
        let req_mtu = find_attr_u32_le(at, 4);
        if let Some(m) = req_mtu {
            if m < 68 {
                return Err(EINVAL);
            }
        }
        let req_mac = find_attr_mac6(at, 1);
        let req_txq = find_attr_u32_le(at, 13);
        let target_net1 = match resolve_ns_attrs(at)? {
            Some(n) => n,
            None => net.clone(),
        };
        check_net_admin(&target_net1)?;

        if vfs::vops::bytes_eq(kind, b"veth") {
            let mut peer_name: Option<String> = None;
            let mut peer_mac: Option<[u8; 6]> = None;
            let mut peer_mtu: Option<u32> = None;
            let mut peer_net: Option<Shared<NetNs>> = None;
            let mut peer_fl: u32 = 0;
            if let Some(pa) = find_attr(&idata, 1) { // VETH_INFO_PEER
                if pa.len() >= 16 {
                    peer_fl = read_u32_le(&pa[8..12]);
                    let pat = attrs(&pa[16..]);
                    if let Some(pn) = find_attr(&pat, 3) {
                        let s = cstr_string(pn);
                        valid_ifname_bytes(s.as_str().as_bytes())?;
                        peer_name = Some(s);
                    }
                    peer_mac = find_attr_mac6(&pat, 1);
                    peer_mtu = find_attr_u32_le(&pat, 4);
                    peer_net = resolve_ns_attrs(&pat)?;
                }
            }
            let tnet2 = match peer_net {
                Some(n) => n,
                None => net.clone(),
            };
            check_net_admin(&tnet2)?;

            let name1 = match req_name {
                Some(nm) => {
                    if target_net1.by_exact_name(nm.as_str()).is_some() {
                        return Err(EEXIST);
                    }
                    nm
                }
                None => auto_name(&target_net1, "veth"),
            };
            let idx1 = iface::alloc_ifindex();
            let idx2 = iface::alloc_ifindex();
            let same_ns = Shared::ptr_eq(&target_net1, &tnet2);
            let name2 = match peer_name {
                Some(nm) => {
                    if tnet2.by_exact_name(nm.as_str()).is_some()
                        || (same_ns && vfs::vops::str_eq(nm.as_str(), name1.as_str()))
                    {
                        return Err(EEXIST);
                    }
                    nm
                }
                None => {
                    let mut k = 0u32;
                    let chosen: String;
                    loop
                        invariant
                            k <= u32::MAX,
                        decreases u32::MAX - k,
                    {
                        let mut cand = String::from("veth");
                        vfs::vops::push_dec_u64(&mut cand, k as u64);
                        if tnet2.by_exact_name(cand.as_str()).is_none()
                            && !(same_ns && vfs::vops::str_eq(cand.as_str(), name1.as_str()))
                        {
                            chosen = cand;
                            break;
                        }
                        if k == u32::MAX {
                            return Err(EEXIST);
                        }
                        k += 1;
                    }
                    chosen
                }
            };
            let mtu1 = match req_mtu { Some(m) => m, None => 1500 };
            let mtu2 = match peer_mtu { Some(m) => m, None => mtu1 };
            if mtu2 < 68 {
                return Err(EINVAL);
            }
            let now = crate::time::now_ns();
            let mac1 = match req_mac { Some(m) => m, None => gen_mac_seed(idx1, now) };
            let mac2 = match peer_mac { Some(m) => m, None => gen_mac_seed(idx2, now) };
            if (mac1[0] & 1) != 0 || mac_is_zero(mac1) || (mac2[0] & 1) != 0 || mac_is_zero(mac2) {
                return Err(EADDRNOTAVAIL);
            }

            let i1 = iface::make_iface(
                idx1, target_net1.id, Shared::downgrade(&target_net1), name1, mac1, mtu1,
                iface::IFF_BROADCAST | iface::IFF_MULTICAST, LinkKind::Veth, "noqueue", None,
            );
            let i2 = iface::make_iface(
                idx2, tnet2.id, Shared::downgrade(&tnet2), name2, mac2, mtu2,
                iface::IFF_BROADCAST | iface::IFF_MULTICAST, LinkKind::Veth, "noqueue", None,
            );
            if let Some(q) = req_txq {
                i1.tx_queue_len.store(q);
                i2.tx_queue_len.store(q);
            }
            *i1.peer.lock_irqsave() = Some(Shared::downgrade(&i2));
            *i2.peer.lock_irqsave() = Some(Shared::downgrade(&i1));
            target_net1.add_iface(i1.clone());
            tnet2.add_iface(i2.clone());
            if (fl & iface::IFF_UP) != 0 { i1.set_up(true); }
            if (peer_fl & iface::IFF_UP) != 0 { i2.set_up(true); }
            notify_link(target_net1.id, &i1);
            notify_link(tnet2.id, &i2);
            let _ = flags_hdr;
            return Ok(());
        }
        if vfs::vops::bytes_eq(kind, b"dummy") {
            let name = match req_name {
                Some(nm) => {
                    if target_net1.by_exact_name(nm.as_str()).is_some() { return Err(EEXIST); }
                    nm
                }
                None => auto_name(&target_net1, "dummy"),
            };
            let idx = iface::alloc_ifindex();
            let mac = match req_mac { Some(m) => m, None => gen_mac_seed(idx, crate::time::now_ns()) };
            let mtu = match req_mtu { Some(m) => m, None => 1500 };
            let dev = iface::make_iface(
                idx, target_net1.id, Shared::downgrade(&target_net1), name, mac, mtu,
                iface::IFF_BROADCAST | iface::IFF_NOARP, LinkKind::Dummy, "noqueue", None,
            );
            if let Some(q) = req_txq { dev.tx_queue_len.store(q); }
            target_net1.add_iface(dev.clone());
            if (fl & iface::IFF_UP) != 0 { dev.set_up(true); }
            notify_link(target_net1.id, &dev);
            return Ok(());
        }
        if vfs::vops::bytes_eq(kind, b"vlan") {
            let Some(p_idx) = find_attr_u32_le(at, 5) else { return Err(EINVAL); };
            let Some(parent) = net.by_index(p_idx) else { return Err(ENODEV); };
            let Some(vid) = find_attr_u16_le(&idata, 1) else { return Err(EINVAL); };
            if vid >= 4095 {
                return Err(EINVAL);
            }
            let proto = match find_attr_u16_be(&idata, 5) { Some(v) => v, None => 0x8100 };
            if proto != 0x8100 && proto != 0x88a8 {
                return Err(EPROTONOSUPPORT);
            }
            let vflags = match find_attr_u32_le(&idata, 2) { Some(v) => v, None => 1 };
            let children = super::ip::active_children(&parent);
            let mut ci = 0usize;
            while ci < children.len()
                invariant
                    0 <= ci <= children@.len(),
                decreases children@.len() - ci,
            {
                if let LinkKind::Vlan { proto: cp, vid: cv, .. } = children[ci].link_kind {
                    if cp == proto && cv == vid {
                        return Err(EEXIST);
                    }
                }
                ci += 1;
            }
            let pname = parent.name();
            let name = match req_name {
                Some(nm) => {
                    if target_net1.by_exact_name(nm.as_str()).is_some() { return Err(EEXIST); }
                    nm
                }
                None => {
                    let mut cand = pname;
                    cand.push('.');
                    vfs::vops::push_dec_u64(&mut cand, vid as u64);
                    if cand.as_str().len() <= 15 && target_net1.by_exact_name(cand.as_str()).is_none() {
                        cand
                    } else {
                        auto_name(&target_net1, "vlan")
                    }
                }
            };
            let idx = iface::alloc_ifindex();
            let mac = match req_mac { Some(m) => m, None => parent.mac() };
            let mtu = match req_mtu { Some(m) => m, None => parent.mtu.load() };
            let dev = iface::make_iface(
                idx, target_net1.id, Shared::downgrade(&target_net1), name, mac, mtu,
                iface::IFF_BROADCAST | iface::IFF_MULTICAST,
                LinkKind::Vlan { parent_idx: parent.index, proto, vid, flags: vflags },
                "noqueue", None,
            );
            if let Some(q) = req_txq { dev.tx_queue_len.store(q); }
            *dev.parent.lock_irqsave() = Some(Shared::downgrade(&parent));
            parent.children.lock_irqsave().push(Shared::downgrade(&dev));
            target_net1.add_iface(dev.clone());
            if (fl & iface::IFF_UP) != 0 { dev.set_up(true); }
            notify_link(target_net1.id, &dev);
            return Ok(());
        }
        if vfs::vops::bytes_eq(kind, b"macvlan") {
            let Some(p_idx) = find_attr_u32_le(at, 5) else { return Err(EINVAL); };
            let Some(parent) = net.by_index(p_idx) else { return Err(ENODEV); };
            let mode = match find_attr_u32_le(&idata, 1) { Some(v) => v, None => 2 };
            if mode != 1 && mode != 2 && mode != 4 && mode != 8 && mode != 16 {
                return Err(EINVAL);
            }
            let name = match req_name {
                Some(nm) => {
                    if target_net1.by_exact_name(nm.as_str()).is_some() { return Err(EEXIST); }
                    nm
                }
                None => auto_name(&target_net1, "macvlan"),
            };
            let idx = iface::alloc_ifindex();
            let mac = match req_mac { Some(m) => m, None => gen_mac_seed(idx, crate::time::now_ns()) };
            if (mac[0] & 1) != 0 || mac_is_zero(mac) {
                return Err(EADDRNOTAVAIL);
            }
            let mtu = match req_mtu { Some(m) => m, None => parent.mtu.load() };
            let dev = iface::make_iface(
                idx, target_net1.id, Shared::downgrade(&target_net1), name, mac, mtu,
                iface::IFF_BROADCAST | iface::IFF_MULTICAST,
                LinkKind::Macvlan { parent_idx: parent.index, mode },
                "noqueue", None,
            );
            if let Some(q) = req_txq { dev.tx_queue_len.store(q); }
            *dev.parent.lock_irqsave() = Some(Shared::downgrade(&parent));
            parent.children.lock_irqsave().push(Shared::downgrade(&dev));
            target_net1.add_iface(dev.clone());
            if (fl & iface::IFF_UP) != 0 { dev.set_up(true); }
            notify_link(target_net1.id, &dev);
            return Ok(());
        }
        if vfs::vops::bytes_eq(kind, b"bridge") {
            let name = match req_name {
                Some(nm) => {
                    if target_net1.by_exact_name(nm.as_str()).is_some() { return Err(EEXIST); }
                    nm
                }
                None => auto_name(&target_net1, "br"),
            };
            let stp = match find_attr_u32_le(&idata, 5) { Some(v) => v, None => 0 };
            let ageing = match find_attr_u32_le(&idata, 4) { Some(v) => v, None => 30000 };
            let vf = match find_attr_u8(&idata, 7) { Some(v) => v, None => 0 };
            let mrouter = match find_attr_u8(&idata, 22) { Some(v) => v, None => 1 };
            let msnoop = match find_attr_u8(&idata, 23) {
                Some(v) => v,
                None => match find_attr_u8(&idata, 17) { Some(v) => v, None => 1 },
            };
            let mquerier = match find_attr_u8(&idata, 25) { Some(v) => v, None => 0 };
            let mldver = match find_attr_u8(&idata, 44) { Some(v) => v, None => 1 };
            let idx = iface::alloc_ifindex();
            let mac = match req_mac { Some(m) => m, None => gen_mac_seed(idx, crate::time::now_ns()) };
            let mtu = match req_mtu { Some(m) => m, None => 1500 };
            let dev = iface::make_iface(
                idx, target_net1.id, Shared::downgrade(&target_net1), name, mac, mtu,
                iface::IFF_BROADCAST | iface::IFF_MULTICAST,
                LinkKind::Bridge { stp, ageing_time: ageing, vlan_filtering: vf },
                "noqueue", None,
            );
            dev.br_mcast_router.store(mrouter);
            dev.br_mcast_snoop.store(msnoop);
            dev.br_mcast_querier.store(mquerier);
            dev.br_mcast_mld_ver.store(mldver);
            if let Some(q) = req_txq { dev.tx_queue_len.store(q); }
            target_net1.add_iface(dev.clone());
            if (fl & iface::IFF_UP) != 0 { dev.set_up(true); }
            notify_link(target_net1.id, &dev);
            return Ok(());
        }
        let is_sit = vfs::vops::bytes_eq(kind, b"sit");
        let is_ipip = vfs::vops::bytes_eq(kind, b"ipip");
        let is_gre = vfs::vops::bytes_eq(kind, b"gre");
        if is_sit || is_ipip || is_gre {
            if is_sit && !super::ip::sit_active() { return Err(EOPNOTSUPP); }
            if is_ipip && !super::ip::tunnel4_active() { return Err(EOPNOTSUPP); }
            let name = match req_name {
                Some(nm) => {
                    if target_net1.by_exact_name(nm.as_str()).is_some() { return Err(EEXIST); }
                    nm
                }
                None => auto_name(&target_net1, if is_sit { "sit" } else if is_ipip { "tunl" } else { "gre" }),
            };
            let (link_idx, local, remote, ttl, tos, tflags, ikey, okey, tproto, pmtudisc, fwmark) = if is_gre {
                let li = match find_attr(&idata, 1) { Some(b) if b.len() >= 4 => attr_u32_le_or(b, 0), _ => 0 };
                let ifl = match find_attr_u16_be(&idata, 2) { Some(v) => v, None => 0 };
                let ofl = match find_attr_u16_be(&idata, 3) { Some(v) => v, None => 0 };
                let ik = match find_attr(&idata, 4) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                let ok = match find_attr(&idata, 5) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                let l = match find_attr(&idata, 6) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                let r = match find_attr(&idata, 7) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                let t = match find_attr_u8(&idata, 8) { Some(v) => v, None => 64 };
                let ts = match find_attr_u8(&idata, 9) { Some(v) => v, None => 0 };
                (li, l, r, t, ts, ifl | ofl, ik, ok, 47u8, 1u8, 0u32)
            } else {
                if let Some(et) = find_attr_u16_le(&idata, 15) {
                    if et != 0 { return Err(EINVAL); }
                }
                let li = match find_attr(&idata, 1) { Some(b) if b.len() >= 4 => attr_u32_le_or(b, 0), _ => 0 };
                let l = match find_attr(&idata, 2) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                let r = match find_attr(&idata, 3) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                let t = match find_attr_u8(&idata, 4) { Some(v) => v, None => 64 };
                let ts = match find_attr_u8(&idata, 5) { Some(v) => v, None => 0 };
                let tfl = match find_attr_u16_le(&idata, 8) { Some(v) => v, None => 0 };
                let pr = match find_attr_u8(&idata, 9) {
                    Some(v) => v,
                    None => if is_sit { 41 } else { 4 },
                };
                if is_sit && pr != 0 && pr != 4 && pr != 41 {
                    return Err(EINVAL);
                }
                if is_ipip && pr != 0 && pr != 4 {
                    return Err(EINVAL);
                }
                let pd = match find_attr_u8(&idata, 10) {
                    Some(v) => if v != 0 { 1 } else { 0 },
                    None => if t != 0 { 1 } else { 0 },
                };
                let fw = match find_attr_u32_le(&idata, 20) { Some(v) => v, None => 0 };
                (li, l, r, t, ts, tfl, 0, 0, pr, pd, fw)
            };
            if is_sit {
                if let Some(m) = req_mtu {
                    if m < 1280 || m > 65555 {
                        return Err(EINVAL);
                    }
                }
                if tunnel_tuple_exists(net.id, link_idx, local, remote, 0) {
                    return Err(EEXIST);
                }
            }
            let lk = if is_sit {
                LinkKind::Sit { local, remote, ttl, tos, flags: tflags, link_idx }
            } else if is_ipip {
                LinkKind::Ipip { local, remote, ttl, tos, flags: tflags, link_idx }
            } else {
                LinkKind::Gre { local, remote, ttl, tos, flags: tflags, ikey, okey, link_idx }
            };
            let idx = iface::alloc_ifindex();
            let mut dev_fl = iface::IFF_NOARP;
            if remote != 0 { dev_fl |= 0x10; } // IFF_POINTOPOINT
            let def_mtu = if is_gre { 1476 } else { 1480 };
            let mtu = match req_mtu { Some(m) => m, None => def_mtu };
            let dev = iface::make_iface(
                idx, net.id, Shared::downgrade(net), name, [0; 6], mtu,
                dev_fl, lk, "noqueue", None,
            );
            {
                let mut tc = dev.tun_cfg.lock_irqsave();
                tc.pmtudisc = pmtudisc;
                tc.proto = tproto;
                tc.fwmark = fwmark;
                tc.underlay_net_id = net.id;
                tc.is_fallback = false;
            }
            if let Some(q) = req_txq { dev.tx_queue_len.store(q); }
            net.add_iface(dev.clone());
            if !Shared::ptr_eq(net, &target_net1) {
                let moved = net.move_iface(dev.index, &target_net1, None)?;
                if (fl & iface::IFF_UP) != 0 { moved.set_up(true); }
                notify_link(target_net1.id, &moved);
                return Ok(());
            }
            if (fl & iface::IFF_UP) != 0 { dev.set_up(true); }
            notify_link(target_net1.id, &dev);
            return Ok(());
        }
        Err(EOPNOTSUPP)
    }

    fn handle_diag(&self, req: &[u8], out: &mut Vec<Vec<u8>>) -> Result<(), i32> {
        if req.len() < 16 { return Err(EINVAL); }
        let ty = read_u16_le(&req[4..6]);
        let flags = read_u16_le(&req[6..8]);
        let seq = read_u32_le(&req[8..12]);
        let pid = *self.pid.lock_irqsave();
        let body = &req[16..];
        let dump = (flags & F_DUMP) == F_DUMP;
        let net = &self.common.ns;

        let (req_fam, req_proto, states) = if let Some(parsed) = parse_sock_diag_req(ty, body) {
            parsed
        } else if dump {
            let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
            d.put(&vfs::vops::i32_to_le(0));
            out.push(d.done());
            return Ok(());
        } else {
            return Err(EINVAL);
        };

        if req_fam != AF_INET && req_fam != AF_INET6 && req_fam != 0 {
            if dump {
                let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
                d.put(&vfs::vops::i32_to_le(0));
                out.push(d.done());
                return Ok(());
            }
            return Err(ENOENT);
        }

        let mut list = Vec::new();
        if req_proto == 0 || req_proto == ip::PROTO_TCP {
            let tlist = tcp::diag(net);
            let mut k = 0usize;
            while k < tlist.len()
                decreases tlist@.len() - k,
            {
                list.push(tlist[k]);
                k += 1;
            }
        }
        if req_proto == 0 || req_proto == ip::PROTO_UDP || req_proto == ip::PROTO_UDPLITE {
            let ulist = udp::diag(net, req_proto);
            let mut k = 0usize;
            while k < ulist.len()
                decreases ulist@.len() - k,
            {
                list.push(ulist[k]);
                k += 1;
            }
        }

        let exact = if !dump && ty == SOCK_DIAG_BY_FAMILY && body.len() >= 44 {
            let sp = ip::read_u16_be(body, 8);
            let dp = ip::read_u16_be(body, 10);
            let (q_src, q_dst) = if req_fam == AF_INET {
                (inet::v4(ip::read_u32_be(body, 12)), inet::v4(ip::read_u32_be(body, 28)))
            } else {
                (ip::read_u128_be(body, 12), ip::read_u128_be(body, 28))
            };
            Some((sp, dp, q_src, q_dst))
        } else {
            None
        };

        let mut si = 0usize;
        while si < list.len()
            decreases list@.len() - si,
        {
            let s = &list[si];
            si += 1;
            if req_fam != 0 && s.family != req_fam { continue; }
            if req_proto != 0 && s.proto != req_proto { continue; }
            if (dump || states != 0) && !diag_state_matches(states, s.state) { continue; }
            if let Some((qs, qd, ql, qr)) = exact {
                if s.lport != qs || s.rport != qd || s.lip != ql || s.rip != qr { continue; }
            }
            let mut m = NlPkt::new(SOCK_DIAG_BY_FAMILY, if dump { F_MULTI } else { 0 }, seq, pid);
            let mut b = [0u8; 72];
            b[0] = s.family as u8;
            b[1] = s.state;
            b[2] = s.timer;
            vfs::vops::slice_copy(&mut b[4..6], &vfs::vops::u16_to_be(s.lport));
            vfs::vops::slice_copy(&mut b[6..8], &vfs::vops::u16_to_be(s.rport));
            if s.family == AF_INET {
                vfs::vops::slice_copy(&mut b[8..12], &vfs::vops::u32_to_be(inet::v4_of(s.lip)));
                vfs::vops::slice_copy(&mut b[24..28], &vfs::vops::u32_to_be(inet::v4_of(s.rip)));
            } else {
                vfs::vops::slice_copy(&mut b[8..24], &vfs::vops::u128_to_be(s.lip));
                vfs::vops::slice_copy(&mut b[24..40], &vfs::vops::u128_to_be(s.rip));
            }
            vfs::vops::slice_copy(&mut b[44..52], &vfs::vops::u64_to_le(s.cookie));
            vfs::vops::slice_copy(&mut b[52..56], &vfs::vops::u32_to_le(s.expires_ms));
            vfs::vops::slice_copy(&mut b[56..60], &vfs::vops::u32_to_le(s.rxq as u32));
            vfs::vops::slice_copy(&mut b[60..64], &vfs::vops::u32_to_le(s.txq as u32));
            vfs::vops::slice_copy(&mut b[64..68], &vfs::vops::u32_to_le(s.uid));
            vfs::vops::slice_copy(&mut b[68..72], &vfs::vops::u32_to_le(s.inode));
            m.put(&b);
            let mut mem = [0u8; 16];
            vfs::vops::slice_copy(&mut mem[0..4], &vfs::vops::u32_to_le(s.rxq as u32));
            vfs::vops::slice_copy(&mut mem[4..8], &vfs::vops::u32_to_le(s.txq as u32));
            vfs::vops::slice_copy(&mut mem[12..16], &vfs::vops::u32_to_le(s.txq as u32));
            m.attr(1, &mem);                                             // INET_DIAG_MEMINFO
            if let Some((tinfo, cong, mark)) = super::tcp::diag_extra(net, s.cookie) {
                m.attr(2, &tinfo);                                       // INET_DIAG_INFO
                let mut cb = vfs::vops::vec_from_slice(cong.as_bytes());
                cb.push(0);
                m.attr(4, &cb);                                          // INET_DIAG_CONG
                let mut skm = [0u8; 36];
                vfs::vops::slice_copy(&mut skm[0..4], &vfs::vops::u32_to_le(s.rxq as u32));
                vfs::vops::slice_copy(&mut skm[4..8], &vfs::vops::u32_to_le(212992));
                vfs::vops::slice_copy(&mut skm[8..12], &vfs::vops::u32_to_le(s.txq as u32));
                vfs::vops::slice_copy(&mut skm[12..16], &vfs::vops::u32_to_le(212992));
                vfs::vops::slice_copy(&mut skm[24..28], &vfs::vops::u32_to_le(s.txq as u32));
                m.attr(7, &skm);                                         // INET_DIAG_SKMEMINFO
                if mark != 0 { m.attr(15, &vfs::vops::u32_to_le(mark)); } // INET_DIAG_MARK
            }
            out.push(m.done());
            if !dump { break; }
        }

        if dump {
            let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
            d.put(&vfs::vops::i32_to_le(0));
            out.push(d.done());
        } else if out.is_empty() {
            return Err(ENOENT);
        }
        Ok(())
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn handle(&self, req: &[u8], out: &mut Vec<Vec<u8>>) -> Result<(), i32> {
        if req.len() < 16 { return Err(EINVAL); }
        let ty = read_u16_le(&req[4..6]);
        let flags = read_u16_le(&req[6..8]);
        let seq = read_u32_le(&req[8..12]);
        let pid = *self.pid.lock_irqsave();
        let body = &req[16..];
        let dump = (flags & F_DUMP) == F_DUMP;
        let net = self.common.ns.clone();
        match ty {
            RTM_GETLINK => {
                if dump {
                    let all = net.all();
                    let mut k = 0usize;
                    while k < all.len() {
                        out.push(link_msg(Some(&net), &all[k], RTM_NEWLINK, F_MULTI, seq, pid));
                        k += 1;
                    }
                } else {
                    let idx = if body.len() >= 8 { read_i32_le(&body[4..8]) } else { 0 };
                    let at = attrs(if body.len() > 16 { &body[16..] } else { &[] });
                    let i_opt = if idx > 0 {
                        net.by_index(idx as u32)
                    } else {
                        match find_attr(&at, 3) {
                            Some(b) => net.by_exact_name(cstr_string(b).as_str()),
                            None => None,
                        }
                    };
                    let Some(i) = i_opt else { return Err(ENODEV); };
                    out.push(link_msg(Some(&net), &i, RTM_NEWLINK, 0, seq, pid));
                    return Ok(());
                }
            }
            RTM_NEWLINK | RTM_SETLINK => {
                check_net_admin(&net)?;
                let (idx, fl, change) = parse_ifinfomsg_hdr(body)?;
                let at = attrs(&body[16..]);
                let req_name = match find_attr(&at, 3) {
                    Some(b) => Some(cstr_string(b)),
                    None => None,
                };
                let existing = if idx > 0 {
                    net.by_index(idx as u32)
                } else {
                    match req_name {
                        Some(ref n) => net.by_exact_name(n.as_str()),
                        None => None,
                    }
                };
                if let Some(i) = existing {
                    if ty == RTM_NEWLINK && (flags & (F_CREATE | F_EXCL)) == (F_CREATE | F_EXCL) {
                        return Err(EEXIST);
                    }
                    let was_up = i.up();
                    if let Some(v) = find_attr_u32_le(&at, 4) {
                        let mtu_ok = match i.link_kind {
                            LinkKind::Sit { .. } => v >= 1280 && v <= 65555,
                            _ => super::iface::valid_mtu(v),
                        };
                        if !mtu_ok {
                            return Err(EINVAL);
                        }
                        i.mtu.store(v);
                    }
                    if let Some(af_raw) = find_attr(&at, 26) {
                        let af_at = attrs(af_raw);
                        if let Some(in6_raw) = find_attr(&af_at, AF_INET6) {
                            let in6_at = attrs(in6_raw);
                            if let Some(tok_b) = find_attr(&in6_at, 7) {
                                if tok_b.len() < 16 { return Err(EINVAL); }
                                let inm = i.name();
                                if i.is_loopback()
                                    || (i.flags.load() & iface::IFF_NOARP) != 0
                                    || net.conf6(inm.as_str(), "accept_ra") == 0
                                    || net.conf6(inm.as_str(), "router_solicitations") == 0
                                {
                                    return Err(EINVAL);
                                }
                                *i.inet6_token.lock_irqsave() = ip::read_u128_be(tok_b, 0);
                            }
                        }
                    }
                    if let Some(m) = find_attr_mac6(&at, 1) {
                        if (m[0] & 1) != 0 || mac_is_zero(m) {
                            return Err(EADDRNOTAVAIL);
                        }
                        *i.mac.lock_irqsave() = m;
                    }
                    if let Some(q) = find_attr_u32_le(&at, 13) {
                        i.tx_queue_len.store(q);
                    }
                    if let Some(midx) = find_attr_i32_le(&at, 10) {
                        if midx <= 0 {
                            i.set_master(None, &i)?;
                        } else {
                            let Some(br) = net.by_index(midx as u32) else { return Err(ENODEV); };
                            let is_br = match br.link_kind { LinkKind::Bridge { .. } => true, _ => false };
                            if !is_br {
                                return Err(EINVAL);
                            }
                            i.set_master(Some(&br), &i)?;
                        }
                    }
                    if (change & iface::IFF_PROMISC) != 0 {
                        if (fl & iface::IFF_PROMISC) != 0 {
                            i.flags.fetch_or(iface::IFF_PROMISC);
                        } else {
                            i.flags.fetch_and(!iface::IFF_PROMISC);
                        }
                    }
                    if let Some(li_raw) = find_attr(&at, 18) {
                        let li_at = attrs(li_raw);
                        match i.link_kind {
                            LinkKind::Bridge { .. } => {
                                if let Some(id_raw) = find_attr(&li_at, 2) {
                                    let id_at = attrs(id_raw);
                                    if let Some(mr) = find_attr_u8(&id_at, 22) {
                                        i.br_mcast_router.store(mr);
                                    }
                                    if let Some(ms) = find_attr_u8(&id_at, 23) {
                                        i.br_mcast_snoop.store(ms);
                                    } else if let Some(ms) = find_attr_u8(&id_at, 17) {
                                        i.br_mcast_snoop.store(ms);
                                    }
                                    if let Some(mq) = find_attr_u8(&id_at, 25) {
                                        i.br_mcast_querier.store(mq);
                                    }
                                    if let Some(mv) = find_attr_u8(&id_at, 44) {
                                        if mv != 1 && mv != 2 { return Err(EINVAL); }
                                        i.br_mcast_mld_ver.store(mv);
                                    }
                                }
                            }
                            LinkKind::Sit { .. } => {
                                let cur_tc = *i.tun_cfg.lock_irqsave();
                                if cur_tc.is_fallback {
                                    return Err(EINVAL);
                                }
                                if let Some(id_raw) = find_attr(&li_at, 2) {
                                    let id_at = attrs(id_raw);
                                    if let Some(et) = find_attr_u16_le(&id_at, 15) {
                                        if et != 0 { return Err(EINVAL); }
                                    }
                                    let new_li = match find_attr(&id_at, 1) { Some(b) if b.len() >= 4 => attr_u32_le_or(b, 0), _ => 0 };
                                    let new_l = match find_attr(&id_at, 2) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                                    let new_r = match find_attr(&id_at, 3) { Some(b) if b.len() >= 4 => attr_u32_be_or(b, 0), _ => 0 };
                                    let new_ttl = match find_attr_u8(&id_at, 4) { Some(v) => v, None => 64 };
                                    let new_tos = match find_attr_u8(&id_at, 5) { Some(v) => v, None => 0 };
                                    let new_fl = match find_attr_u16_le(&id_at, 8) { Some(v) => v, None => 0 };
                                    let new_pr = match find_attr_u8(&id_at, 9) { Some(v) => v, None => 41 };
                                    if new_pr != 0 && new_pr != 4 && new_pr != 41 {
                                        return Err(EINVAL);
                                    }
                                    let new_pd = match find_attr_u8(&id_at, 10) {
                                        Some(v) => if v != 0 { 1 } else { 0 },
                                        None => if new_ttl != 0 { 1 } else { 0 },
                                    };
                                    let new_fw = match find_attr_u32_le(&id_at, 20) { Some(v) => v, None => cur_tc.fwmark };
                                    let was_p2p = (i.flags.load() & 0x10) != 0;
                                    if (was_p2p && new_r == 0) || (!was_p2p && new_r != 0) {
                                        return Err(EINVAL);
                                    }
                                    if tunnel_tuple_exists(cur_tc.underlay_net_id, new_li, new_l, new_r, i.index) {
                                        return Err(EEXIST);
                                    }
                                    let mut tc = i.tun_cfg.lock_irqsave();
                                    tc.link_idx = new_li;
                                    tc.local = new_l;
                                    tc.remote = new_r;
                                    tc.ttl = new_ttl;
                                    tc.tos = new_tos;
                                    tc.flags = new_fl;
                                    tc.proto = new_pr;
                                    tc.pmtudisc = new_pd;
                                    tc.fwmark = new_fw;
                                }
                            }
                            _ => {}
                        }
                    }
                    if (change & iface::IFF_UP) != 0 || (change == 0 && fl != 0) || change == u32::MAX {
                        i.set_up((fl & iface::IFF_UP) != 0);
                    }
                    if was_up && !i.up() {
                        let mut targets: Vec<(Shared<NetNs>, u32)> = Vec::new();
                        targets.push((net.clone(), i.index));
                        if i.link_kind == LinkKind::Veth {
                            let peer = match *i.peer.lock_irqsave() {
                                Some(ref w) => w.upgrade(),
                                None => None,
                            };
                            if let Some(p) = peer {
                                if !p.has_carrier() {
                                    if let Some(pnet) = p.net() {
                                        targets.push((pnet, p.index));
                                    }
                                }
                            }
                        }
                        let mut ti = 0usize;
                        while ti < targets.len() {
                            let _ = prune_nexthops(&targets[ti].0, Some(targets[ti].1), None);
                            ti += 1;
                        }
                    }
                    if let Some(dst_net) = resolve_ns_attrs(&at)? {
                        check_net_admin(&dst_net)?;
                        if !Shared::ptr_eq(&net, &dst_net) {
                            if i.tun_cfg.lock_irqsave().is_fallback {
                                return Err(EINVAL);
                            }
                            notify_link_del(net.id, &i);
                            let rn = match req_name { Some(ref s) => Some(s.as_str()), None => None };
                            let moved = net.move_iface(i.index, &dst_net, rn)?;
                            notify_link(dst_net.id, &moved);
                            return Ok(());
                        }
                    }
                    if let Some(ref nn) = req_name {
                        if !vfs::vops::str_eq(nn.as_str(), i.name().as_str()) {
                            net.rename_iface(i.index, nn.as_str())?;
                        }
                    }
                    notify_link(net.id, &i);
                    if !was_up && i.up() {
                        let addrs4 = i.addrs.lock_irqsave().clone();
                        let mut ak = 0usize;
                        while ak < addrs4.len() {
                            broadcast_rtnl(net.id, RTNLGRP_IPV4_IFADDR, &addr_msg_one(&i, &addrs4[ak], RTM_NEWADDR, 0, 0, 0));
                            ak += 1;
                        }
                        let addrs6 = i.addrs6.lock_irqsave().clone();
                        let mut a6k = 0usize;
                        while a6k < addrs6.len() {
                            notify_addr6(net.id, &i, addrs6[a6k].0, addrs6[a6k].1, true);
                            a6k += 1;
                        }
                    }
                    return Ok(());
                }
                if ty == RTM_NEWLINK && (flags & F_CREATE) != 0 {
                    return self.handle_newlink_create(&net, flags, fl, &at);
                }
                return Err(ENODEV);
            }
            RTM_DELLINK => {
                check_net_admin(&net)?;
                if body.len() < 16 {
                    return Err(EINVAL);
                }
                let idx = read_i32_le(&body[4..8]);
                let at = attrs(&body[16..]);
                let i_opt = if idx > 0 {
                    net.by_index(idx as u32)
                } else {
                    match find_attr(&at, 3) {
                        Some(b) => net.by_exact_name(cstr_string(b).as_str()),
                        None => None,
                    }
                };
                let Some(i) = i_opt else { return Err(ENODEV); };
                if i.tun_cfg.lock_irqsave().is_fallback {
                    return Ok(());
                }
                match i.link_kind {
                    LinkKind::Loopback | LinkKind::Virtio => return Err(EOPNOTSUPP),
                    _ => {}
                }
                self.delete_iface_cascade(&net, &i);
                return Ok(());
            }
            RTM_GETNSID => {
                if body.len() < 4 {
                    return Err(EINVAL);
                }
                let at = attrs(&body[4..]);
                let target = if let Some(fd) = find_attr_i32_le(&at, 3) {
                    crate::nsproxy::net_by_fd(fd)?
                } else if let Some(pid_v) = find_attr_u32_le(&at, 2) {
                    crate::nsproxy::net_by_pid(pid_v)?
                } else {
                    return Err(EINVAL);
                };
                let nsid = net.nsid_for(target.id, false);
                let mut m = NlPkt::new(RTM_NEWNSID, 0, seq, pid);
                m.put(&[0u8; 4]);
                m.attr(1, &vfs::vops::i32_to_le(nsid));                        // NETNSA_NSID
                out.push(m.done());
                return Ok(());
            }
            RTM_NEWNSID => {
                check_net_admin(&net)?;
                if body.len() < 4 {
                    return Err(EINVAL);
                }
                let at = attrs(&body[4..]);
                let target = if let Some(fd) = find_attr_i32_le(&at, 3) {
                    crate::nsproxy::net_by_fd(fd)?
                } else if let Some(pid_v) = find_attr_u32_le(&at, 2) {
                    crate::nsproxy::net_by_pid(pid_v)?
                } else {
                    return Err(EINVAL);
                };
                let req_id = find_attr_i32_le(&at, 1);
                let _id = net.set_nsid(target.id, req_id)?;
                return Ok(());
            }
            RTM_GETADDR => {
                let fam = if !body.is_empty() { body[0] as u16 } else { 0 };
                if !dump && fam != 0 && fam != AF_INET && fam != AF_INET6 {
                    return Err(EAFNOSUPPORT_);
                }
                let all = net.all();
                let mut k = 0usize;
                while k < all.len()
                    invariant 0 <= k <= all@.len(),
                    decreases all@.len() - k,
                {
                    let i = &all[k];
                    if fam != AF_INET6 {
                        let a4_g = i.addrs.lock_irqsave();
                        let a4 = a4_g.borrow();
                        let a4_len = a4.len();
                        let mut ak = 0usize;
                        while ak < a4_len
                            invariant 0 <= ak <= a4_len, a4_len == a4@.len(),
                            decreases a4_len - ak,
                        {
                            out.push(addr_msg_one(i, &a4[ak], RTM_NEWADDR, F_MULTI, seq, pid));
                            ak += 1;
                        }
                    }
                    if fam != AF_INET {
                        let a6 = i.addrs6.lock_irqsave().clone();
                        let mut a6k = 0usize;
                        while a6k < a6.len()
                            invariant 0 <= a6k <= a6@.len(),
                            decreases a6@.len() - a6k,
                        {
                            out.push(addr6_msg_one(i, a6[a6k].0, a6[a6k].1, RTM_NEWADDR, F_MULTI, seq, pid));
                            a6k += 1;
                        }
                    }
                    k += 1;
                }
            }
            RTM_NEWADDR | RTM_DELADDR => {
                check_net_admin(&net)?;
                let (fam, prefix, idx) = validate_ifaddr_hdr(body)?;
                let Some(i) = net.by_index(idx) else { return Err(ENODEV); };
                let at = attrs(&body[8..]);
                let replace = (flags & F_REPLACE) != 0;
                let ab = match find_attr(&at, 2) {
                    Some(b) => b,
                    None => match find_attr(&at, 1) {
                        Some(b) => b,
                        None => return Err(EINVAL),
                    },
                };
                if fam == AF_INET6 {
                    if ab.len() < 16 {
                        return Err(EINVAL);
                    }
                    let ip = ip::read_u128_be(ab, 0);
                    let req_flags = match find_attr_u32_le(&at, 8) { Some(v) => v, None => body[2] as u32 };
                    {
                        let mut g_lock = i.addrs6.lock_irqsave();
                        let g = g_lock.borrow_mut();
                        if ty == RTM_NEWADDR {
                            let mut found = false;
                            let mut k = 0usize;
                            while k < g.len()
                                invariant 0 <= k <= g@.len(),
                                decreases g@.len() - k,
                            {
                                if g[k].0 == ip {
                                    if replace {
                                        vfs::vops::vec_set(g, k, (ip, prefix));
                                        found = true;
                                        break;
                                    } else {
                                        return Err(EEXIST);
                                    }
                                }
                                k += 1;
                            }
                            if !found {
                                g.push((ip, prefix));
                            }
                        } else {
                            let old = vfs::vops::mem_replace(g, Vec::new());
                            let mut removed = false;
                            let mut k = 0usize;
                            while k < old.len()
                                invariant 0 <= k <= old@.len(),
                                decreases old@.len() - k,
                            {
                                if old[k].0 == ip {
                                    removed = true;
                                } else {
                                    g.push(old[k]);
                                }
                                k += 1;
                            }
                            if !removed {
                                return Err(EADDRNOTAVAIL);
                            }
                        }
                    }
                    if ty == RTM_NEWADDR {
                        super::ipv6::start_dad6(&net, &i, ip, prefix, (req_flags & 0x02) != 0);
                    } else {
                        let mut meta = i.addrs6_meta.lock_irqsave();
                        let old = vfs::vops::mem_replace(&mut *meta, Vec::new());
                        let mut k = 0usize;
                        while k < old.len() {
                            if old[k].addr != ip {
                                meta.push(old[k]);
                            }
                            k += 1;
                        }
                    }
                    notify_addr6(net.id, &i, ip, prefix, ty == RTM_NEWADDR);
                    return Ok(());
                }
                if ab.len() < 4 {
                    return Err(EINVAL);
                }
                let ip = ip::read_u32_be(ab, 0);
                let lbl = match find_attr(&at, 3) { Some(b) => cstr_string(b), None => String::new() };
                let req_scope = body[3];
                let req_flags = match find_attr_u32_le(&at, 8) { Some(v) => v, None => body[2] as u32 };
                {
                    let mut g_lock = i.addrs.lock_irqsave();
                    let g = g_lock.borrow_mut();
                    if ty == RTM_NEWADDR {
                        let mut sub_scopes: Vec<u8> = Vec::new();
                        let mut k = 0usize;
                        while k < g.len()
                            invariant 0 <= k <= g@.len(),
                            decreases g@.len() - k,
                        {
                            let x = &g[k];
                            if x.prefix == prefix && (x.addr & iface::mask(prefix)) == (ip & iface::mask(prefix)) {
                                sub_scopes.push(x.scope);
                            }
                            k += 1;
                        }
                        iface::validate_ifaddr4_scope(&sub_scopes, req_scope)?;
                        let mut found = false;
                        let mut exists_err = false;
                        let old = vfs::vops::mem_replace(g, Vec::new());
                        let mut rev: Vec<IfAddr4> = Vec::new();
                        let mut o = old;
                        while !o.is_empty() {
                            if let Some(item) = o.pop() { rev.push(item); }
                        }
                        while !rev.is_empty() {
                            let Some(mut item) = rev.pop() else { break; };
                            if item.addr == ip {
                                if replace {
                                    item.prefix = prefix;
                                    item.scope = req_scope;
                                    if !lbl.is_empty() { item.label = lbl.clone(); }
                                    found = true;
                                } else {
                                    exists_err = true;
                                }
                            }
                            g.push(item);
                        }
                        if exists_err {
                            return Err(EEXIST);
                        }
                        if !found {
                            g.push(IfAddr4 { addr: ip, prefix, label: lbl.clone(), scope: req_scope });
                        }
                    } else {
                        let old = vfs::vops::mem_replace(g, Vec::new());
                        let mut removed = false;
                        let mut rev: Vec<IfAddr4> = Vec::new();
                        let mut o = old;
                        while !o.is_empty() {
                            if let Some(item) = o.pop() { rev.push(item); }
                        }
                        while !rev.is_empty() {
                            let Some(item) = rev.pop() else { break; };
                            if item.addr == ip && (prefix == 0 || item.prefix == prefix) {
                                removed = true;
                            } else {
                                g.push(item);
                            }
                        }
                        if !removed {
                            return Err(EADDRNOTAVAIL);
                        }
                    }
                    i.sync_addr4_hints(g.as_slice());
                }
                let a4 = IfAddr4 { addr: ip, prefix, label: lbl, scope: req_scope };
                broadcast_rtnl(net.id, RTNLGRP_IPV4_IFADDR, &addr_msg_one(&i, &a4, if ty == RTM_NEWADDR { RTM_NEWADDR } else { RTM_DELADDR }, 0, 0, 0));
                if ty == RTM_NEWADDR && !i.is_loopback() && i.up() && prefix > 0 && prefix < 32 && (req_flags & 0x200) == 0 {
                    let nr = Route { dst: ip & iface::mask(prefix), prefix, gw: 0, ifindex: i.index, metric: 0, proto: 2, scope: 253, prefsrc: ip, mtu: 0, rtype: 1, table: iface::RT_TABLE_MAIN };
                    broadcast_rtnl(net.id, RTNLGRP_IPV4_ROUTE, &route_msg_ty(&net, &nr, RTM_NEWROUTE, 0, 0, 0));
                }
                return Ok(());
            }
            RTM_GETROUTE => {
                let fam = if !body.is_empty() { body[0] as u16 } else { 0 };
                if dump {
                    if fam != AF_INET6 {
                        let rts = net.routes();
                        let mut k = 0usize;
                        while k < rts.len() {
                            out.push(route_msg_ty(&net, &rts[k], RTM_NEWROUTE, F_MULTI, seq, pid));
                            k += 1;
                        }
                    }
                    if fam != AF_INET {
                        let rts6 = net.routes6();
                        let mut k = 0usize;
                        while k < rts6.len() {
                            out.push(route6_msg_ty(Some(&net), &rts6[k], RTM_NEWROUTE, F_MULTI, seq, pid));
                            k += 1;
                        }
                    }
                } else {
                    let at = attrs(if body.len() > 12 { &body[12..] } else { &[] });
                    if let Some(ipp) = find_attr_u8(&at, 27) {
                        let proto_ok = if fam == AF_INET6 {
                            ipp == 6 || ipp == 17 || ipp == 58
                        } else {
                            ipp == 6 || ipp == 17 || ipp == 1
                        };
                        if !proto_ok {
                            return Err(EOPNOTSUPP);
                        }
                    }
                    if fam == AF_INET6 {
                        let dst = match find_attr_u128_be(&at, 1) { Some(v) => v, None => 0 };
                        let oif = match find_attr_u32_le(&at, 4) { Some(v) => v, None => 0 };
                        let rmark = match find_attr_u32_le(&at, 16) { Some(v) => v, None => 0 };
                        let ruid = match find_attr_u32_le(&at, 25) { Some(v) => v, None => 0 };
                        let Some((i, nh, _src)) = net.lookup6_mark(dst, oif, rmark, ruid) else { return Err(ENETUNREACH); };
                        let rm = net.best_route_metrics(dst, false);
                        let br6 = iface::select_best_route6(&net.routes6(), dst, oif);
                        let nhid = match br6 {
                            Some(ref br) => net.route_nhids.lock_irqsave().get(&(true, br.dst, br.prefix, br.metric)).copied(),
                            None => None,
                        };
                        let dev_mtu = i.mtu.load();
                        let rmtu = match rm {
                            Some(m) => m.mtu,
                            None => if dev_mtu != 1500 { dev_mtu } else { 0 },
                        };
                        let r6 = Route6 { dst, prefix: 128, gw: if nh != dst { nh } else { 0 }, ifindex: i.index, metric: 0, proto: 4, mtu: rmtu, rtype: 1, table: iface::RT_TABLE_MAIN };
                        let mut pkt = route6_msg_ty(Some(&net), &r6, RTM_NEWROUTE, 0, seq, pid);
                        if let Some(nid) = nhid {
                            let mut extra = NlPkt(Vec::new());
                            extra.attr(30, &vfs::vops::u32_to_le(nid));
                            vfs::vops::vec_extend_from_slice(&mut pkt, &extra.0);
                            let nlen = pkt.len() as u32;
                            if pkt.len() >= 4 {
                                vfs::vops::slice_copy(&mut pkt.as_mut_slice()[0..4], &vfs::vops::u32_to_le(nlen));
                            }
                        }
                        out.push(pkt);
                        return Ok(());
                    }
                    let dst = match find_attr_u32_be(&at, 1) { Some(v) => v, None => 0 };
                    let oif = match find_attr_u32_le(&at, 4) { Some(v) => v, None => 0 };
                    let rmark = match find_attr_u32_le(&at, 16) { Some(v) => v, None => 0 };
                    let ruid = match find_attr_u32_le(&at, 25) { Some(v) => v, None => 0 };
                    if (dst >> 28) == 0xe && oif == 0 && iface::select_best_route4(&net.routes(), dst, 0).is_none() {
                        return Err(ENETUNREACH);
                    }
                    let Some((i, nh, src)) = net.lookup_oif_mark(dst, oif, rmark, ruid) else { return Err(ENETUNREACH); };
                    let rm = net.best_route_metrics(dst as u128, true);
                    let br4 = iface::select_best_route4(&net.routes(), dst, oif);
                    let nhid = match br4 {
                        Some(ref br) => net.route_nhids.lock_irqsave().get(&(false, br.dst as u128, br.prefix, br.metric)).copied(),
                        None => None,
                    };
                    let dev_mtu = i.mtu.load();
                    let rmtu = if nhid.is_some() || dev_mtu != 1500 {
                        match net.route_mtu(dst) { Some(v) => v, None => dev_mtu }
                    } else {
                        match rm { Some(m) => m.mtu, None => 0 }
                    };
                    let r = Route { dst, prefix: 32, gw: if nh != dst { nh } else { 0 }, ifindex: i.index, metric: 0, proto: 4, scope: if nh != dst { 0 } else { 253 }, prefsrc: src, mtu: rmtu, rtype: 1, table: iface::RT_TABLE_MAIN };
                    let mut pkt = route_msg_ty(&net, &r, RTM_NEWROUTE, 0, seq, pid);
                    if let Some(nid) = nhid {
                        let mut extra = NlPkt(Vec::new());
                        extra.attr(30, &vfs::vops::u32_to_le(nid));
                        vfs::vops::vec_extend_from_slice(&mut pkt, &extra.0);
                        let nlen = pkt.len() as u32;
                        if pkt.len() >= 4 {
                            vfs::vops::slice_copy(&mut pkt.as_mut_slice()[0..4], &vfs::vops::u32_to_le(nlen));
                        }
                    }
                    out.push(pkt);
                    return Ok(());
                }
            }
            RTM_NEWROUTE | RTM_DELROUTE => {
                check_net_admin(&net)?;
                let (fam, prefix, rtm_proto, rtm_scope) = validate_rtmsg_route(body)?;
                let rtm_type = if body[7] != 0 { body[7] } else { 1 };
                let special = rtm_type == 6 || rtm_type == 7 || rtm_type == 8 || rtm_type == 9;
                let replace = (flags & F_REPLACE) != 0;
                let append = (flags & F_APPEND) != 0;
                let at = attrs(&body[12..]);
                let raw_tbl = match find_attr_u32_le(&at, 15) {
                    Some(t) => t,
                    None => body[4] as u32,
                };
                let rtm_table = if raw_tbl != 0 { raw_tbl } else { iface::RT_TABLE_MAIN };
                let nh_id = match find_attr(&at, 30) {
                    Some(b) => {
                        let v = attr_u32_le_or(b, 0);
                        if v != 0 { Some(v) } else { None }
                    }
                    None => None,
                };
                let rmetrics = if ty == RTM_NEWROUTE {
                    match find_attr(&at, 8) {
                        Some(mb) => parse_route_metrics(mb)?,
                        None => iface::RouteMetrics::default(),
                    }
                } else {
                    iface::RouteMetrics::default()
                };
                let rtax_mtu = rmetrics.mtu;
                if fam == AF_INET6 {
                    let dst = (match find_attr(&at, 1) { Some(b) => attr_u128_be_or(b, 0), None => 0 }) & iface::mask6(prefix);
                    let mut gw = match find_attr(&at, 5) { Some(b) => attr_u128_be_or(b, 0), None => 0 };
                    let mut oif_opt = match find_attr(&at, 4) { Some(b) => Some(attr_u32_le_or(b, 0)), None => None };
                    let metric = match find_attr(&at, 6) { Some(b) => attr_u32_le_or(b, 0), None => 0 };
                    if ty == RTM_DELROUTE {
                        if let Some(mp) = find_attr(&at, 9) {
                            let nhs = parse_rtnexthops_v6(mp);
                            if nhs.is_empty() { return Err(EINVAL); }
                            let mut any_ok = false;
                            let mut last_e = ESRCH;
                            let mut hi = 0usize;
                            while hi < nhs.len() {
                                let (hoif, hgw) = nhs[hi];
                                let hoif_eff = if hoif != 0 { hoif } else { match oif_opt { Some(v) => v, None => 0 } };
                                match net.del_route6_match_metric_table(dst, prefix, hgw, hoif_eff, metric, rtm_table) {
                                    Ok(()) => any_ok = true,
                                    Err(e) => last_e = e,
                                }
                                hi += 1;
                            }
                            if !any_ok { return Err(last_e); }
                            remove_route_aux_entries(&net, true, dst, prefix);
                            let r6 = Route6 { dst, prefix, gw, ifindex: match oif_opt { Some(v) => v, None => 0 }, metric, proto: rtm_proto, mtu: 0, rtype: rtm_type, table: rtm_table };
                            broadcast_rtnl(net.id, RTNLGRP_IPV6_ROUTE, &route6_msg_ty(Some(&net), &r6, RTM_DELROUTE, 0, 0, 0));
                            return Ok(());
                        }
                        let oif_val = match oif_opt { Some(v) => v, None => 0 };
                        net.del_route6_match_metric_table(dst, prefix, gw, oif_val, metric, rtm_table)?;
                        remove_route_aux_entries(&net, true, dst, prefix);
                        let r6 = Route6 { dst, prefix, gw, ifindex: oif_val, metric: 0, proto: rtm_proto, mtu: 0, rtype: rtm_type, table: rtm_table };
                        broadcast_rtnl(net.id, RTNLGRP_IPV6_ROUTE, &route6_msg_ty(Some(&net), &r6, RTM_DELROUTE, 0, 0, 0));
                        return Ok(());
                    }
                    let metric = if metric != 0 { metric } else { 1024 };
                    if let Some(mp) = find_attr(&at, 9) {
                        let nhs = parse_rtnexthops_v6(mp);
                        if nhs.is_empty() { return Err(EINVAL); }
                        let mut hi = 0usize;
                        while hi < nhs.len() {
                            let (hoif, hgw) = nhs[hi];
                            let oif = if hoif != 0 {
                                hoif
                            } else {
                                match net.lookup6(hgw, 0) {
                                    Some(x) => x.0.index,
                                    None => return Err(ENETUNREACH),
                                }
                            };
                            if net.by_index(oif).is_none() { return Err(ENODEV); }
                            hi += 1;
                        }
                        let mut hi = 0usize;
                        while hi < nhs.len() {
                            let (hoif, hgw) = nhs[hi];
                            let oif = if hoif != 0 {
                                hoif
                            } else {
                                match net.lookup6(hgw, 0) {
                                    Some(x) => x.0.index,
                                    None => return Err(ENETUNREACH),
                                }
                            };
                            let r6 = Route6 { dst, prefix, gw: hgw, ifindex: oif, metric, proto: if rtm_proto != 0 { rtm_proto } else { 4 }, mtu: rtax_mtu, rtype: rtm_type, table: rtm_table };
                            if hi == 0 {
                                net.add_route6_opts(r6, replace, append)?;
                            } else {
                                net.add_route6_opts(r6, false, true)?;
                            }
                            hi += 1;
                        }
                        if rmetrics != iface::RouteMetrics::default() {
                            net.route_metrics.lock_irqsave().insert((true, dst, prefix, metric), rmetrics);
                            net.route_metrics_nonempty.store(true);
                            if dst == 1u128 {
                                net.lo_route_custom.store(true);
                            }
                        }
                        let (hoif0, hgw0) = nhs[0];
                        let r6 = Route6 { dst, prefix, gw: hgw0, ifindex: hoif0, metric, proto: if rtm_proto != 0 { rtm_proto } else { 4 }, mtu: rtax_mtu, rtype: rtm_type, table: rtm_table };
                        broadcast_rtnl(net.id, RTNLGRP_IPV6_ROUTE, &route6_msg_ty(Some(&net), &r6, RTM_NEWROUTE, 0, 0, 0));
                        return Ok(());
                    }
                    if let Some(nid) = nh_id {
                        let nhs = net.nexthops.lock_irqsave();
                        let Some(nh) = find_nexthop_by_id(&nhs, nid) else { return Err(ENOENT); };
                        let eff = if !nh.group.is_empty() {
                            let Some(e) = find_nexthop_by_id(&nhs, nh.group[0].0) else { return Err(ENOENT); };
                            e
                        } else {
                            nh
                        };
                        if eff.family == (AF_INET as u8) { return Err(EINVAL); }
                        if oif_opt.is_none() && eff.oif != 0 { oif_opt = Some(eff.oif); }
                        if gw == 0 && eff.gw6 != 0 { gw = eff.gw6; }
                    }
                    let oif = if special {
                        match oif_opt { Some(v) => v, None => 0 }
                    } else {
                        match oif_opt {
                            Some(o) => o,
                            None => match net.lookup6(gw, 0) {
                                Some(x) => x.0.index,
                                None => return Err(ENETUNREACH),
                            },
                        }
                    };
                    if !special || oif != 0 {
                        if net.by_index(oif).is_none() { return Err(ENODEV); }
                    }
                    let r6 = Route6 { dst, prefix, gw, ifindex: oif, metric, proto: if rtm_proto != 0 { rtm_proto } else { 4 }, mtu: rtax_mtu, rtype: rtm_type, table: rtm_table };
                    net.add_route6_opts(r6, replace, append)?;
                    if let Some(nid) = nh_id {
                        net.route_nhids.lock_irqsave().insert((true, dst, prefix, metric), nid);
                    }
                    if rmetrics != iface::RouteMetrics::default() {
                        net.route_metrics.lock_irqsave().insert((true, dst, prefix, metric), rmetrics);
                        net.route_metrics_nonempty.store(true);
                        if oif == net.lo.index || dst == 1u128 {
                            net.lo_route_custom.store(true);
                        }
                    }
                    broadcast_rtnl(net.id, RTNLGRP_IPV6_ROUTE, &route6_msg_ty(Some(&net), &r6, RTM_NEWROUTE, 0, 0, 0));
                    return Ok(());
                }
                if ty == RTM_NEWROUTE && find_attr(&at, 9).is_some() {
                    return Err(EINVAL);
                }
                let dst = match find_attr(&at, 1) { Some(b) => attr_u32_be_or(b, 0), None => 0 };
                let mut gw = match find_attr(&at, 5) { Some(b) => attr_u32_be_or(b, 0), None => 0 };
                let mut oif_opt = match find_attr(&at, 4) { Some(b) => Some(attr_u32_le_or(b, 0)), None => None };
                if ty == RTM_DELROUTE {
                    let mdst = dst & iface::mask(prefix);
                    let oif_val = match oif_opt { Some(v) => v, None => 0 };
                    net.del_route_match_table(mdst, prefix, gw, oif_val, rtm_table)?;
                    remove_route_aux_entries(&net, false, mdst as u128, prefix);
                    let r = Route { dst: mdst, prefix, gw, ifindex: oif_val, metric: 0, proto: rtm_proto, scope: rtm_scope, prefsrc: 0, mtu: 0, rtype: rtm_type, table: rtm_table };
                    broadcast_rtnl(net.id, RTNLGRP_IPV4_ROUTE, &route_msg_ty(&net, &r, RTM_DELROUTE, 0, 0, 0));
                    return Ok(());
                }
                let metric = match find_attr(&at, 6) { Some(b) => attr_u32_le_or(b, 0), None => 0 };
                let prefsrc = match find_attr(&at, 7) { Some(b) => attr_u32_be_or(b, 0), None => 0 };
                if let Some(nid) = nh_id {
                    let nhs = net.nexthops.lock_irqsave();
                    let Some(nh) = find_nexthop_by_id(&nhs, nid) else { return Err(ENOENT); };
                    let eff = if !nh.group.is_empty() {
                        let Some(e) = find_nexthop_by_id(&nhs, nh.group[0].0) else { return Err(ENOENT); };
                        e
                    } else {
                        nh
                    };
                    if oif_opt.is_none() && eff.oif != 0 { oif_opt = Some(eff.oif); }
                    if gw == 0 && eff.gw4 != 0 { gw = eff.gw4; }
                }
                let oif = if special {
                    match oif_opt { Some(v) => v, None => 0 }
                } else {
                    match oif_opt {
                        Some(o) => o,
                        None => match net.lookup_oif(gw, 0) {
                            Some(x) => x.0.index,
                            None => return Err(ENETUNREACH),
                        },
                    }
                };
                if !special || oif != 0 {
                    if net.by_index(oif).is_none() { return Err(ENODEV); }
                }
                let mdst = dst & iface::mask(prefix);
                let r = Route {
                    dst: mdst, prefix, gw, ifindex: oif, metric,
                    proto: if rtm_proto != 0 { rtm_proto } else if gw == 0 { 2 } else { 4 },
                    scope: if rtm_scope != 0 || gw != 0 { rtm_scope } else { 253 },
                    prefsrc, mtu: rtax_mtu, rtype: rtm_type, table: rtm_table,
                };
                net.add_route_opts(r, replace, append)?;
                if let Some(nid) = nh_id {
                    net.route_nhids.lock_irqsave().insert((false, mdst as u128, prefix, metric), nid);
                }
                if rmetrics != iface::RouteMetrics::default() {
                    net.route_metrics.lock_irqsave().insert((false, mdst as u128, prefix, metric), rmetrics);
                    net.route_metrics_nonempty.store(true);
                    if oif == net.lo.index || (mdst >> 24) == 127 {
                        net.lo_route_custom.store(true);
                    }
                }
                broadcast_rtnl(net.id, RTNLGRP_IPV4_ROUTE, &route_msg_ty(&net, &r, RTM_NEWROUTE, 0, 0, 0));
                return Ok(());
            }
            RTM_GETRULE => {
                let fam = if !body.is_empty() { body[0] } else { 0 };
                let rules = net.fib_rules_snapshot();
                let mut k = 0usize;
                while k < rules.len() {
                    if fam == 0 || rules[k].family == fam {
                        out.push(rule_msg_ty(&net, &rules[k], RTM_NEWRULE, if dump { F_MULTI } else { 0 }, seq, pid));
                    }
                    k += 1;
                }
            }
            RTM_NEWRULE | RTM_DELRULE => {
                check_net_admin(&net)?;
                if body.len() < 12 {
                    return Err(EINVAL);
                }
                let fam = body[0];
                if fam != AF_INET as u8 && fam != AF_INET6 as u8 {
                    return Err(EAFNOSUPPORT_);
                }
                let dst_prefix = body[1];
                let src_prefix = body[2];
                let hdr_table = body[4] as u32;
                let hdr_action = body[7];
                let hdr_flags = read_u32_le(&body[8..12]);
                let at = attrs(&body[12..]);
                let prio_opt = find_attr_u32_le(&at, 6);
                let table = match find_attr_u32_le(&at, 15) {
                    Some(t) => t,
                    None => hdr_table,
                };
                let fwmark = match find_attr_u32_le(&at, 10) { Some(v) => v, None => 0 };
                let fwmask = match find_attr_u32_le(&at, 16) {
                    Some(v) => v,
                    None => if fwmark != 0 { 0xffff_ffff } else { 0 },
                };
                let suppress_prefixlen = match find_attr_i32_le(&at, 14) { Some(v) => v, None => -1 };
                let (uid_start, uid_end, has_uid_range) = match find_attr(&at, 20) {
                    Some(ub) if ub.len() >= 8 => {
                        let s = read_u32_le(&ub[0..4]);
                        let e = read_u32_le(&ub[4..8]);
                        if s > e { return Err(EINVAL); }
                        (s, e, true)
                    }
                    Some(_) => return Err(EINVAL),
                    None => (0, 0, false),
                };
                let oif_idx = match find_attr(&at, 17) {
                    Some(ob) => {
                        let oname = cstr_string(ob);
                        match net.by_exact_name(oname.as_str()) {
                            Some(d) => d.index,
                            None => u32::MAX,
                        }
                    }
                    None => 0,
                };
                let (dst4, dst6) = if dst_prefix > 0 {
                    if fam == AF_INET as u8 {
                        (match find_attr_u32_be(&at, 1) { Some(v) => v, None => 0 }, 0u128)
                    } else {
                        (0u32, match find_attr_u128_be(&at, 1) { Some(v) => v, None => 0 })
                    }
                } else {
                    (0u32, 0u128)
                };
                let rule = iface::FibRule {
                    family: fam,
                    priority: match prio_opt { Some(p) => p, None => 0 },
                    table: if table != 0 { table } else { iface::RT_TABLE_MAIN },
                    action: if hdr_action != 0 { hdr_action } else if ty == RTM_NEWRULE { iface::FR_ACT_TO_TBL } else { 0 },
                    fwmark,
                    fwmask,
                    dst_prefix,
                    src_prefix,
                    dst4,
                    src4: 0,
                    dst6,
                    src6: 0,
                    uid_start,
                    uid_end,
                    has_uid_range,
                    invert: (hdr_flags & iface::FIB_RULE_INVERT) != 0,
                    oif_idx,
                    suppress_prefixlen,
                    permanent: false,
                };
                let grp = if fam == AF_INET6 as u8 { RTNLGRP_IPV6_RULE } else { RTNLGRP_IPV4_RULE };
                if ty == RTM_DELRULE {
                    let removed = net.del_fib_rule(&rule, prio_opt.is_some(), table != 0)?;
                    broadcast_rtnl(net.id, grp, &rule_msg_ty(&net, &removed, RTM_DELRULE, 0, 0, 0));
                    return Ok(());
                }
                net.add_fib_rule(rule)?;
                broadcast_rtnl(net.id, grp, &rule_msg_ty(&net, &rule, RTM_NEWRULE, 0, 0, 0));
                return Ok(());
            }
            RTM_GETNEIGH => {
                let fam = if !body.is_empty() { body[0] as u16 } else { 0 };
                if fam != AF_INET6 {
                    let arps = super::ip::arp_entries_ns(&net);
                    let mut k = 0usize;
                    while k < arps.len() {
                        let (ip, mac, idx, st) = arps[k];
                        out.push(neigh_msg(AF_INET, idx, st, &vfs::vops::u32_to_be(ip), Some(mac), RTM_NEWNEIGH, F_MULTI, seq, pid));
                        k += 1;
                    }
                }
                if fam != AF_INET {
                    let nds = super::ipv6::neighbours_ns(&net);
                    let mut k = 0usize;
                    while k < nds.len() {
                        let (ip6, mac, idx, st) = nds[k];
                        out.push(neigh_msg(AF_INET6, idx, st, &vfs::vops::u128_to_be(ip6), Some(mac), RTM_NEWNEIGH, F_MULTI, seq, pid));
                        k += 1;
                    }
                }
            }
            RTM_NEWNEIGH | RTM_DELNEIGH => {
                check_net_admin(&net)?;
                if body.len() < 12 {
                    return Err(EINVAL);
                }
                let fam = body[0] as u16;
                let idx = read_i32_le(&body[4..8]);
                let st = read_u16_le(&body[8..10]);
                let at = attrs(&body[12..]);
                let Some(dst_b) = find_attr(&at, 1) else { return Err(EINVAL); };
                let ll = find_attr_mac6(&at, 2);
                let state = if st != 0 { st } else { 0x80 };
                let idx_u = if idx > 0 { idx as u32 } else { 0 };
                if fam == AF_INET {
                    if dst_b.len() < 4 { return Err(EINVAL); }
                    let ip = ip::read_u32_be(dst_b, 0);
                    if ty == RTM_DELNEIGH {
                        if net.arp.lock_irqsave().remove(&ip).is_none() { return Err(ENOENT); }
                        broadcast_rtnl(net.id, RTNLGRP_NEIGH, &neigh_msg(AF_INET, idx_u, 0, dst_b, ll, RTM_DELNEIGH, 0, 0, 0));
                        return Ok(());
                    }
                    if idx <= 0 || net.by_index(idx_u).is_none() { return Err(ENODEV); }
                    let mut t = net.arp.lock_irqsave();
                    if (flags & F_EXCL) != 0 && t.contains_key(&ip) { return Err(EEXIST); }
                    let old_pending = match t.get_mut(&ip) {
                        Some(n) => vfs::vops::mem_replace(&mut n.pending, Vec::new()),
                        None => Vec::new(),
                    };
                    t.insert(ip, Neigh4 { mac: ll, pending: Vec::new(), tries: 0, next: 0, ifindex: idx_u, state });
                    vfs::vops::drop_val(t);
                    if let (Some(mac), Some(i)) = (ll, net.by_index(idx_u)) {
                        let mut k = 0usize;
                        while k < old_pending.len() {
                            super::ip::eth_send(&i, mac, 0x0800, &old_pending[k]);
                            k += 1;
                        }
                    }
                    broadcast_rtnl(net.id, RTNLGRP_NEIGH, &neigh_msg(AF_INET, idx_u, state, dst_b, ll, RTM_NEWNEIGH, 0, 0, 0));
                    return Ok(());
                }
                if fam == AF_INET6 {
                    if dst_b.len() < 16 { return Err(EINVAL); }
                    let ip6 = ip::read_u128_be(dst_b, 0);
                    if ty == RTM_DELNEIGH {
                        if net.nd.lock_irqsave().remove(&ip6).is_none() { return Err(ENOENT); }
                        broadcast_rtnl(net.id, RTNLGRP_NEIGH, &neigh_msg(AF_INET6, idx_u, 0, dst_b, ll, RTM_DELNEIGH, 0, 0, 0));
                        return Ok(());
                    }
                    if idx <= 0 { return Err(ENODEV); }
                    let Some(dev) = net.by_index(idx_u) else { return Err(ENODEV); };
                    if net.conf6(dev.name().as_str(), "disable_ipv6") != 0 { return Err(EINVAL); }
                    let mut t = net.nd.lock_irqsave();
                    if (flags & F_EXCL) != 0 && t.contains_key(&ip6) { return Err(EEXIST); }
                    let old_pending = match t.get_mut(&ip6) {
                        Some(n) => vfs::vops::mem_replace(&mut n.pending, Vec::new()),
                        None => Vec::new(),
                    };
                    t.insert(ip6, Neigh6 { mac: ll, pending: Vec::new(), tries: 0, next: 0, ifindex: idx_u, state });
                    vfs::vops::drop_val(t);
                    if let (Some(mac), Some(i)) = (ll, net.by_index(idx_u)) {
                        let mut k = 0usize;
                        while k < old_pending.len() {
                            super::ip::eth_send(&i, mac, 0x86dd, &old_pending[k]);
                            k += 1;
                        }
                    }
                    broadcast_rtnl(net.id, RTNLGRP_NEIGH, &neigh_msg(AF_INET6, idx_u, state, dst_b, ll, RTM_NEWNEIGH, 0, 0, 0));
                    return Ok(());
                }
                return Err(EAFNOSUPPORT_);
            }
            RTM_GETQDISC => {
                let req_idx = if body.len() >= 8 { read_i32_le(&body[4..8]) } else { 0 };
                let devs: Vec<Shared<iface::Iface>> = if dump || req_idx <= 0 {
                    net.all()
                } else {
                    match net.by_index(req_idx as u32) {
                        Some(d) => {
                            let mut v = Vec::new();
                            v.push(d);
                            v
                        }
                        None => Vec::new(),
                    }
                };
                let mut di = 0usize;
                while di < devs.len()
                    invariant 0 <= di <= devs@.len(),
                    decreases devs@.len() - di,
                {
                    let i = &devs[di];
                    di += 1;
                    let qd_g = i.qdisc_st.lock_irqsave();
                    let qd = qd_g.borrow();
                    let mut m = NlPkt::new(RTM_NEWQDISC, if dump { F_MULTI } else { 0 }, seq, pid);
                    let mut th = [0u8; 20];
                    th[0] = 0; // AF_UNSPEC
                    vfs::vops::slice_copy(&mut th[4..8], &vfs::vops::i32_to_le(i.index as i32));
                    vfs::vops::slice_copy(&mut th[8..12], &vfs::vops::u32_to_le(qd.handle));
                    vfs::vops::slice_copy(&mut th[12..16], &vfs::vops::u32_to_le(qd.parent));
                    m.put(&th);
                    let mut kn = vfs::vops::vec_from_slice(qd.kind.kind_name().as_bytes());
                    kn.push(0);
                    m.attr(1, &kn);                                       // TCA_KIND
                    let mut st2 = NlPkt(Vec::new());
                    let mut basic = [0u8; 16];
                    vfs::vops::slice_copy(&mut basic[0..8], &vfs::vops::u64_to_le(qd.sent_bytes));
                    vfs::vops::slice_copy(&mut basic[8..16], &vfs::vops::u64_to_le(qd.sent_packets));
                    st2.attr(1, &basic);                                  // TCA_STATS_BASIC
                    let mut qlen = qd.bands[0].len().saturating_add(qd.bands[1].len()).saturating_add(qd.bands[2].len());
                    let mut fbi = 0usize;
                    while fbi < qd.fq_bins.len()
                        invariant 0 <= fbi <= qd.fq_bins@.len(),
                        decreases qd.fq_bins@.len() - fbi,
                    {
                        qlen = qlen.saturating_add(qd.fq_bins[fbi].len());
                        fbi += 1;
                    }
                    let mut qst = [0u8; 20];
                    vfs::vops::slice_copy(&mut qst[0..4], &vfs::vops::u32_to_le(qlen as u32));
                    vfs::vops::slice_copy(&mut qst[8..12], &vfs::vops::u32_to_le(qd.drops));
                    vfs::vops::slice_copy(&mut qst[12..16], &vfs::vops::u32_to_le(qd.requeues));
                    vfs::vops::slice_copy(&mut qst[16..20], &vfs::vops::u32_to_le(qd.overlimits));
                    st2.attr(2, &qst);                                    // TCA_STATS_QUEUE
                    m.attr(7, &st2.0);                                    // TCA_STATS2
                    out.push(m.done());
                }
                if !dump {
                    return Ok(());
                }
            }
            RTM_NEWQDISC | RTM_DELQDISC => {
                check_net_admin(&net)?;
                if body.len() < 20 { return Err(EINVAL); }
                let ifidx = read_i32_le(&body[4..8]);
                if ifidx <= 0 { return Err(ENODEV); }
                let Some(i) = net.by_index(ifidx as u32) else { return Err(ENODEV); };
                let handle = read_u32_le(&body[8..12]);
                let parent = read_u32_le(&body[12..16]);
                let at = attrs(&body[20..]);
                if ty == RTM_DELQDISC {
                    let is_noqueue = i.is_loopback() || match i.link_kind {
                        LinkKind::Veth | LinkKind::Dummy | LinkKind::Bridge { .. } => true,
                        _ => false,
                    };
                    let def = if is_noqueue { iface::QdiscKind::Noqueue } else { iface::QdiscKind::PfifoFast };
                    *i.qdisc_st.lock_irqsave() = iface::NetQdisc::new(def);
                    return Ok(());
                }
                let kind_b = match find_attr(&at, 1) {
                    Some(b) => cstr_bytes(b),
                    None => b"pfifo_fast",
                };
                let kind = if vfs::vops::bytes_eq(kind_b, b"pfifo_fast") || vfs::vops::bytes_eq(kind_b, b"pfifo") || vfs::vops::bytes_eq(kind_b, b"bfifo") {
                    iface::QdiscKind::PfifoFast
                } else if vfs::vops::bytes_eq(kind_b, b"fq_codel") {
                    iface::QdiscKind::FqCodel
                } else if vfs::vops::bytes_eq(kind_b, b"tbf") {
                    iface::QdiscKind::Tbf
                } else if vfs::vops::bytes_eq(kind_b, b"noqueue") {
                    iface::QdiscKind::Noqueue
                } else {
                    return Err(ENOENT);
                };
                let mut nq = iface::NetQdisc::new(kind);
                nq.handle = if handle != 0 { handle } else { 0x0001_0000 };
                nq.parent = if parent != 0 { parent } else { iface::TC_H_ROOT };
                if let Some(opts_raw) = find_attr(&at, 2) {
                    let oat = attrs(opts_raw);
                    if kind == iface::QdiscKind::FqCodel {
                        if let Some(b) = find_attr(&oat, 1) { if b.len() >= 4 { nq.target_us = attr_u32_le_or(b, 5000); } }
                        if let Some(b) = find_attr(&oat, 2) { if b.len() >= 4 { nq.limit = max_u32(attr_u32_le_or(b, 1024), 1); } }
                        if let Some(b) = find_attr(&oat, 3) { if b.len() >= 4 { nq.interval_us = max_u32(attr_u32_le_or(b, 100_000), 1000); } }
                        if let Some(b) = find_attr(&oat, 5) { if b.len() >= 4 { nq.quantum = max_u32(attr_u32_le_or(b, 1514), 256); } }
                    } else if kind == iface::QdiscKind::PfifoFast && opts_raw.len() >= 4 && oat.is_empty() {
                        nq.limit = max_u32(attr_u32_le_or(opts_raw, 1000), 1);
                    }
                }
                *i.qdisc_st.lock_irqsave() = nq;
                return Ok(());
            }
            RTM_GETNEXTHOP => {
                let at = if body.len() > 8 { attrs(&body[8..]) } else { Vec::new() };
                let filter_id = match find_attr(&at, 1) {
                    Some(b) if b.len() >= 4 => Some(attr_u32_le_or(b, 0)),
                    _ => None,
                };
                let list = net.nexthops.lock_irqsave().clone();
                let mut k = 0usize;
                while k < list.len() {
                    let nh = &list[k];
                    k += 1;
                    if let Some(fid) = filter_id {
                        if nh.id != fid { continue; }
                    }
                    let mut m = NlPkt::new(RTM_NEWNEXTHOP, if dump { F_MULTI } else { 0 }, seq, pid);
                    m.put(&[nh.family, 0, 4, 0, 0, 0, 0, 0]);
                    m.attr(1, &vfs::vops::u32_to_le(nh.id));                    // NHA_ID
                    if !nh.group.is_empty() {
                        let mut gb = Vec::new();
                        let mut gi = 0usize;
                        while gi < nh.group.len() {
                            let (gid, w) = nh.group[gi];
                            vfs::vops::vec_extend_from_slice(&mut gb, &vfs::vops::u32_to_le(gid));
                            gb.push(w);
                            vfs::vops::vec_extend_from_slice(&mut gb, &[0u8; 3]);
                            gi += 1;
                        }
                        m.attr(2, &gb);                                       // NHA_GROUP
                    } else {
                        if nh.oif != 0 { m.attr(5, &vfs::vops::u32_to_le(nh.oif)); }
                        if nh.family == (AF_INET as u8) && nh.gw4 != 0 {
                            m.attr(6, &vfs::vops::u32_to_be(nh.gw4));
                        } else if nh.family == (AF_INET6 as u8) && nh.gw6 != 0 {
                            m.attr(6, &vfs::vops::u128_to_be(nh.gw6));
                        }
                    }
                    out.push(m.done());
                }
                if !dump {
                    return if filter_id.is_some() && out.is_empty() { Err(ENOENT) } else { Ok(()) };
                }
            }
            RTM_NEWNEXTHOP | RTM_DELNEXTHOP => {
                check_net_admin(&net)?;
                if body.len() < 8 { return Err(EINVAL); }
                let nh_fam = body[0];
                let at = attrs(&body[8..]);
                let req_id = match find_attr(&at, 1) {
                    Some(b) if b.len() >= 4 => attr_u32_le_or(b, 0),
                    _ => 0,
                };
                if ty == RTM_DELNEXTHOP {
                    if req_id == 0 { return Err(EINVAL); }
                    if !prune_nexthops(&net, None, Some(req_id)) {
                        return Err(ENOENT);
                    }
                    return Ok(());
                }
                let oif = match find_attr(&at, 5) { Some(b) if b.len() >= 4 => attr_u32_le_or(b, 0), _ => 0 };
                let mut gw4 = 0u32;
                let mut gw6 = 0u128;
                if let Some(ga) = find_attr(&at, 6) {
                    if ga.len() == 4 { gw4 = attr_u32_be_or(ga, 0); }
                    else if ga.len() >= 16 { gw6 = attr_u128_be_or(ga, 0); }
                }
                let mut grp = Vec::new();
                if let Some(ga) = find_attr(&at, 2) {
                    let mut k = 0usize;
                    while k <= ga.len() && ga.len() - k >= 8
                        invariant 0 <= k <= ga@.len(),
                        decreases ga@.len() - k,
                    {
                        let gid = read_u32_le(&ga[k..k + 4]);
                        let w = ga[k + 4];
                        grp.push((gid, w));
                        k += 8;
                    }
                }
                let mut nhs_lock = net.nexthops.lock_irqsave();
                let nhs = nhs_lock.borrow_mut();
                let mut max_id = 0u32;
                let mut k = 0usize;
                while k < nhs.len()
                    invariant 0 <= k <= nhs@.len(),
                    decreases nhs@.len() - k,
                {
                    if nhs[k].id > max_id { max_id = nhs[k].id; }
                    k += 1;
                }
                let id = if req_id != 0 { req_id } else { max_id.saturating_add(1) };
                if (flags & F_EXCL) != 0 && find_nexthop_by_id(&*nhs, id).is_some() {
                    return Err(EEXIST);
                }
                let old_nhs = vfs::vops::mem_replace(nhs, Vec::new());
                let mut nk = 0usize;
                while nk < old_nhs.len()
                    invariant 0 <= nk <= old_nhs@.len(),
                    decreases old_nhs@.len() - nk,
                {
                    if old_nhs[nk].id != id {
                        nhs.push(old_nhs[nk].clone());
                    }
                    nk += 1;
                }
                nhs.push(iface::NexthopObj { id, family: nh_fam, oif, gw4, gw6, group: grp });
                return Ok(());
            }
            RTM_GETSTATS => {
                if body.len() < 12 { return Err(EINVAL); }
                let idx = read_i32_le(&body[4..8]);
                let filter_mask = read_u32_le(&body[8..12]);
                let devs: Vec<Shared<iface::Iface>> = if dump || idx <= 0 {
                    net.all()
                } else {
                    match net.by_index(idx as u32) {
                        Some(d) => {
                            let mut v = Vec::new();
                            v.push(d);
                            v
                        }
                        None => Vec::new(),
                    }
                };
                if !dump && idx > 0 && devs.is_empty() {
                    return Err(ENODEV);
                }
                let mut di = 0usize;
                while di < devs.len() {
                    let i = &devs[di];
                    di += 1;
                    let mut rep_mask = 0u32;
                    let has_l64 = (filter_mask & 1) != 0;
                    let mstat = net.br_mcast_stats.lock_irqsave().get(&i.index).copied();
                    let has_xslave = (filter_mask & (1 << 4)) != 0 && mstat.is_some();
                    let is_br = match i.link_kind { LinkKind::Bridge { .. } => true, _ => false };
                    let has_xbr = (filter_mask & (1 << 3)) != 0 && is_br;
                    if has_l64 || filter_mask == 0 { rep_mask |= 1; }
                    if has_xbr { rep_mask |= 1 << 3; }
                    if has_xslave { rep_mask |= 1 << 4; }
                    let mut m = NlPkt::new(RTM_NEWSTATS, if dump { F_MULTI } else { 0 }, seq, pid);
                    let mut h = [0u8; 12];
                    h[0] = 0;
                    vfs::vops::slice_copy(&mut h[4..8], &vfs::vops::i32_to_le(i.index as i32));
                    vfs::vops::slice_copy(&mut h[8..12], &vfs::vops::u32_to_le(rep_mask));
                    m.put(&h);
                    if (rep_mask & 1) != 0 {
                        let s = &i.stats;
                        let vals = [
                            s.rx_packets.load(), s.tx_packets.load(),
                            s.rx_bytes.load(), s.tx_bytes.load(),
                            s.rx_errors.load(), s.tx_errors.load(),
                            s.rx_dropped.load(), s.tx_dropped.load(),
                        ];
                        let mut st64 = Vec::new();
                        let mut vk = 0usize;
                        while vk < 8 {
                            vfs::vops::vec_extend_from_slice(&mut st64, &vfs::vops::u64_to_le(vals[vk]));
                            vk += 1;
                        }
                        vfs::vops::vec_resize(&mut st64, 192, 0);
                        m.attr(1, &st64);                                 // IFLA_STATS_LINK_64
                    }
                    if has_xbr {
                        let tot_st = match net.br_mcast_stats.lock_irqsave().get(&i.index) {
                            Some(&v) => v,
                            None => iface::BrMcastStats::default(),
                        };
                        m.attr(4, &pack_br_mcast_xstats(&tot_st));
                    }
                    if has_xslave {
                        if let Some(st) = mstat {
                            m.attr(5, &pack_br_mcast_xstats(&st));         // IFLA_STATS_LINK_XSTATS_SLAVE
                        }
                    }
                    out.push(m.done());
                }
                if !dump {
                    return Ok(());
                }
            }
            82 /* RTM_GETNETCONF */ => {
                let fam = if !body.is_empty() { body[0] as u16 } else { 0 };
                if dump {
                    let fams = [AF_INET, AF_INET6];
                    let mut fi = 0usize;
                    while fi < 2 {
                        let f = fams[fi];
                        fi += 1;
                        if fam != 0 && fam != f { continue; }
                        out.push(build_netconf_for(&net, f, -1, "all", F_MULTI, seq, pid));
                        out.push(build_netconf_for(&net, f, -2, "default", F_MULTI, seq, pid));
                        let all = net.all();
                        let mut k = 0usize;
                        while k < all.len() {
                            out.push(build_netconf_for(&net, f, all[k].index as i32, all[k].name().as_str(), F_MULTI, seq, pid));
                            k += 1;
                        }
                    }
                } else {
                    if fam != AF_INET && fam != AF_INET6 { return Err(EAFNOSUPPORT_); }
                    let at = attrs(if body.len() > 4 { &body[4..] } else { &[] });
                    let Some(idx) = find_attr_i32_le(&at, 1) else { return Err(EINVAL); };
                    let dname = if idx == -1 {
                        String::from("all")
                    } else if idx == -2 {
                        String::from("default")
                    } else if idx > 0 {
                        let Some(d) = net.by_index(idx as u32) else { return Err(ENODEV); };
                        d.name()
                    } else {
                        return Err(EINVAL);
                    };
                    out.push(build_netconf_for(&net, fam, idx, dname.as_str(), 0, seq, pid));
                    return Ok(());
                }
            }
            64 | 66 | 67 /* RTM_NEW/GET/SETNEIGHTBL */ => {
                let fam = if !body.is_empty() { body[0] as u16 } else { 0 };
                if ty == 66 {
                    if fam != AF_INET6 {
                        out.push(build_neightbl_for(&net, AF_INET as u8, b"arp_cache", 0, "default", dump, seq, pid));
                        let all = net.all();
                        let mut k = 0usize;
                        while k < all.len() {
                            out.push(build_neightbl_for(&net, AF_INET as u8, b"arp_cache", all[k].index, all[k].name().as_str(), dump, seq, pid));
                            k += 1;
                        }
                    }
                    if fam != AF_INET {
                        out.push(build_neightbl_for(&net, AF_INET6 as u8, b"ndisc_cache", 0, "default", dump, seq, pid));
                        let all = net.all();
                        let mut k = 0usize;
                        while k < all.len() {
                            out.push(build_neightbl_for(&net, AF_INET6 as u8, b"ndisc_cache", all[k].index, all[k].name().as_str(), dump, seq, pid));
                            k += 1;
                        }
                    }
                    if !dump {
                        return Ok(());
                    }
                } else {
                    check_net_admin(&net)?;
                    let at = attrs(if body.len() > 4 { &body[4..] } else { &[] });
                    let Some(tb_raw) = find_attr(&at, 1) else { return Err(EINVAL); };
                    let tname = cstr_bytes(tb_raw);
                    let is_v4 = if vfs::vops::bytes_eq(tname, b"arp_cache") && (fam == 0 || fam == AF_INET) {
                        true
                    } else if vfs::vops::bytes_eq(tname, b"ndisc_cache") && (fam == 0 || fam == AF_INET6) {
                        false
                    } else {
                        return Err(ENOENT);
                    };
                    if let Some(pa) = find_attr(&at, 6) {
                        let pat = attrs(pa);
                        let dname = match find_attr(&pat, 1) {
                            Some(ib) if ib.len() >= 4 => {
                                let idx = attr_u32_le_or(ib, 0);
                                if idx == 0 {
                                    String::from("default")
                                } else {
                                    let Some(d) = net.by_index(idx) else { return Err(ENODEV); };
                                    d.name()
                                }
                            }
                            _ => String::from("default"),
                        };
                        let mut map = if is_v4 { net.neigh4.lock_irqsave() } else { net.neigh6.lock_irqsave() };
                        let mut pk = 0usize;
                        while pk < pat.len() {
                            let (pt, pv) = pat[pk];
                            pk += 1;
                            let val_u64 = if pv.len() >= 8 {
                                Some(read_u64_le(pv))
                            } else if pv.len() >= 4 {
                                Some(read_u32_le(pv) as u64)
                            } else {
                                None
                            };
                            let Some(v) = val_u64 else { continue; };
                            match pt {
                                4 => { map.insert((dname.clone(), "gc_staletime"), (v / 1000) as i32); }
                                5 => { map.insert((dname.clone(), "base_reachable_time_ms"), v as i32); }
                                6 => { map.insert((dname.clone(), "retrans_time_ms"), v as i32); }
                                8 => { map.insert((dname.clone(), "delay_first_probe_time"), (v / 1000) as i32); }
                                10 => { map.insert((dname.clone(), "ucast_solicit"), v as i32); }
                                11 => { map.insert((dname.clone(), "mcast_solicit"), v as i32); }
                                12 => { map.insert((dname.clone(), "app_solicit"), v as i32); }
                                14 => { map.insert((dname.clone(), "proxy_delay"), v as i32); }
                                16 => { map.insert((dname.clone(), "locktime"), v as i32); }
                                _ => {}
                            }
                        }
                    }
                    return Ok(());
                }
            }
            72 | 73 | 74 /* RTM_NEW/DEL/GETADDRLABEL */ => {
                if ty == 74 {
                    let lbls = net.addr_labels.lock_irqsave().clone();
                    let mut k = 0usize;
                    while k < lbls.len() {
                        let e = &lbls[k];
                        out.push(build_addrlabel_msg(e.prefix, e.prefixlen, e.ifindex, e.label, 72, if dump { F_MULTI } else { 0 }, seq, pid));
                        k += 1;
                    }
                    if !dump {
                        return Ok(());
                    }
                } else {
                    check_net_admin(&net)?;
                    if body.len() < 12 { return Err(EINVAL); }
                    let plen = body[2];
                    if plen > 128 { return Err(EINVAL); }
                    let ifidx = read_u32_le(&body[4..8]);
                    let at = attrs(&body[12..]);
                    let Some(raw_pfx_b) = find_attr(&at, 1) else { return Err(EINVAL); };
                    if raw_pfx_b.len() < 16 { return Err(EINVAL); }
                    let raw_pfx = attr_u128_be_or(raw_pfx_b, 0);
                    if ty == 73 {
                        let prefix = if plen == 0 { 0 } else { raw_pfx & iface::mask6(plen) };
                        let mut lbls = net.addr_labels.lock_irqsave();
                        let old = vfs::vops::mem_replace(&mut *lbls, Vec::new());
                        let mut removed = false;
                        let mut k = 0usize;
                        while k < old.len() {
                            let e = old[k].clone();
                            if !removed && e.prefix == prefix && e.prefixlen == plen && e.ifindex == ifidx {
                                removed = true;
                            } else {
                                lbls.push(e);
                            }
                            k += 1;
                        }
                        return if removed { Ok(()) } else { Err(ESRCH) };
                    }
                    let Some(lbl_b) = find_attr(&at, 2) else { return Err(EINVAL); };
                    if lbl_b.len() < 4 { return Err(EINVAL); }
                    let label = attr_u32_le_or(lbl_b, 0);
                    if label == u32::MAX { return Err(EINVAL); }
                    if (raw_pfx >> 32) == 0xffff && plen > 96 { return Err(EINVAL); }
                    let prefix = if plen == 0 { 0 } else { raw_pfx & iface::mask6(plen) };
                    let mut lbls = net.addr_labels.lock_irqsave();
                    let old = vfs::vops::mem_replace(&mut *lbls, Vec::new());
                    let mut ins_pos = old.len();
                    let mut replaced = false;
                    let mut replace_err = false;
                    let mut k = 0usize;
                    while k < old.len() {
                        let mut e = old[k].clone();
                        if !replaced && !replace_err && ins_pos == old.len() && e.prefixlen == plen && e.ifindex == ifidx && e.prefix == prefix {
                            if (flags & F_REPLACE) == 0 {
                                replace_err = true;
                            } else {
                                e.label = label;
                                replaced = true;
                            }
                        } else if !replaced && !replace_err && ins_pos == old.len() && ((e.prefixlen == plen && e.ifindex == 0) || e.prefixlen < plen) {
                            ins_pos = k;
                        }
                        lbls.push(e);
                        k += 1;
                    }
                    if replace_err {
                        return Err(EEXIST);
                    }
                    if !replaced {
                        let cur = vfs::vops::mem_replace(&mut *lbls, Vec::new());
                        let new_e = AddrLabelEntry { prefix, prefixlen: plen, ifindex: ifidx, label };
                        let mut idx = 0usize;
                        let mut inserted = false;
                        while idx < cur.len() {
                            if !inserted && idx == ins_pos {
                                lbls.push(new_e.clone());
                                inserted = true;
                            }
                            lbls.push(cur[idx].clone());
                            idx += 1;
                        }
                        if !inserted {
                            lbls.push(new_e);
                        }
                    }
                    return Ok(());
                }
            }
            _ => {
                if !dump {
                    return Err(EOPNOTSUPP);
                }
            }
        }
        let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
        d.put(&vfs::vops::i32_to_le(0));
        out.push(d.done());
        Ok(())
    }
}

impl Netlink {
    pub fn deliver_raw(&self, data: Vec<u8>) {
        if nl_rx_push_bounded(&mut *self.rx.lock_irqsave(), NlMsg {
            data,
            src_pid: 0,
            src_groups: 0,
            dst_group: 0,
            cred_pid: 0,
            cred_uid: 0,
            cred_gid: 0,
        }) {
            self.common.wake();
        }
    }

    fn drop_inner(&mut self) {
        if self.proto == 0 {
            prune_dead_nl_weaks(&ROUTE_SOCKS);
        } else if self.proto == 15 {
            prune_dead_nl_weaks(&UEVENT_SOCKS);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Netlink {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl Socket for Netlink {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { AF_NETLINK }
    fn sock_type(&self) -> u32 { SOCK_RAW }
    fn protocol(&self) -> u32 { self.proto }
    fn bind(&self, a: &[u8]) -> Result<(), i32> {
        if a.len() < 12 || read_u16_le(a) != AF_NETLINK {
            return Err(EINVAL);
        }
        let req_pid = read_u32_le(&a[4..8]);
        let groups = read_u32_le(&a[8..12]);
        self.groups.store(groups);
        let assigned = if req_pid != 0 {
            req_pid
        } else {
            let base = match crate::process::current_process() {
                Some(x) => x.pid,
                None => 1,
            };
            if self.proto == 0 || self.proto == 15 {
                let peers = if self.proto == 0 {
                    upgrade_live_nl_weaks(&ROUTE_SOCKS)
                } else {
                    upgrade_live_nl_weaks(&UEVENT_SOCKS)
                };
                let mut taken = false;
                let mut k = 0usize;
                while k < peers.len()
                    decreases peers@.len() - k,
                {
                    let s = &peers[k];
                    if s.id != self.id && *s.pid.lock_irqsave() == base {
                        taken = true;
                        break;
                    }
                    k += 1;
                }
                if taken { NEXT_AUTOBIND.fetch_add(1) } else { base }
            } else {
                base
            }
        };
        *self.pid.lock_irqsave() = assigned;
        Ok(())
    }

    fn connect(&self, _a: &[u8], _nb: bool) -> Result<(), i32> { Ok(()) }

    #[verifier::exec_allows_no_decreases_clause]
    fn send(&self, data: &[u8], to: Option<&[u8]>, _f: u32, _nb: bool, _r: Vec<Shared<crate::process::File>>) -> Result<usize, i32> {
        let src_pid = {
            let mut p = self.pid.lock_irqsave();
            if *p == 0 {
                *p = match crate::process::current_process() {
                    Some(x) => x.pid,
                    None => 1,
                };
            }
            *p
        };
        if self.proto == 15 {
            let (dst_pid, dst_groups) = match to {
                Some(a) => {
                    if a.len() >= 12 && read_u16_le(a) == AF_NETLINK {
                        (read_u32_le(&a[4..8]), read_u32_le(&a[8..12]))
                    } else {
                        return Err(EINVAL);
                    }
                }
                None => (0, 0),
            };
            let scred = super::cred();
            let targets = upgrade_live_nl_weaks(&UEVENT_SOCKS);
            let mut k = 0usize;
            while k < targets.len() {
                let s = &targets[k];
                k += 1;
                let gmatch = dst_groups != 0 && (s.groups.load() & dst_groups) != 0;
                let pmatch = dst_groups == 0 && dst_pid != 0 && *s.pid.lock_irqsave() == dst_pid;
                if gmatch || pmatch {
                    let Some(buf) = vfs::vops::try_vec_from_slice(data) else { return Err(ENOMEM); };
                    if !nl_rx_push_bounded(&mut *s.rx.lock_irqsave(), NlMsg {
                        data: buf,
                        src_pid,
                        src_groups: dst_groups,
                        dst_group: first_set_bit_1based(dst_groups),
                        cred_pid: scred.0,
                        cred_uid: scred.1,
                        cred_gid: scred.2,
                    }) {
                        return Err(super::ENOBUFS);
                    }
                    s.common.wake();
                }
            }
            return Ok(data.len());
        }
        if self.proto == 16 {
            let mut o = 0usize;
            loop
                invariant 0 <= o <= data@.len(),
            {
                let Some((ty, flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                let req = &data[start..end];
                let pid = *self.pid.lock_irqsave();
                let dump = (flags & F_DUMP) == F_DUMP;
                let net = &self.common.ns;
                let Some((gcmd, _gver)) = genl_parse_hdr(&req[16..]) else {
                    self.push(nl_err_msg(EINVAL, req, seq, pid));
                    o = next_o;
                    continue;
                };
                let gat = attrs(if req.len() > 20 { &req[20..] } else { &[] });
                let mut handled_err: Option<i32> = None;
                if ty == GENL_ID_CTRL {
                    if gcmd == CTRL_CMD_GETFAMILY {
                        if dump {
                            self.push(emit_ctrl_family_pkt(GENL_ID_CTRL, b"nlctrl\0", 2, F_MULTI, seq, pid));
                            self.push(emit_ctrl_family_pkt(GENL_ID_TCP_METRICS, b"tcp_metrics\0", 1, F_MULTI, seq, pid));
                            self.push(emit_ctrl_family_pkt(GENL_ID_IOAM6, b"IOAM6\0", 1, F_MULTI, seq, pid));
                            self.push(emit_ctrl_family_pkt(GENL_ID_SEG6, b"SEG6\0", 1, F_MULTI, seq, pid));
                            let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
                            d.put(&vfs::vops::i32_to_le(0));
                            self.push(d.done());
                        } else {
                            let by_id = find_attr_u16_le(&gat, 1);
                            let by_name = match find_attr(&gat, 2) {
                                Some(b) => genl_family_id_by_name(cstr_bytes(b)),
                                None => None,
                            };
                            let fam_opt = match by_id {
                                Some(v) => Some(v),
                                None => by_name,
                            };
                            match fam_opt {
                                Some(GENL_ID_CTRL) => self.push(emit_ctrl_family_pkt(GENL_ID_CTRL, b"nlctrl\0", 2, 0, seq, pid)),
                                Some(GENL_ID_TCP_METRICS) => self.push(emit_ctrl_family_pkt(GENL_ID_TCP_METRICS, b"tcp_metrics\0", 1, 0, seq, pid)),
                                Some(GENL_ID_IOAM6) => self.push(emit_ctrl_family_pkt(GENL_ID_IOAM6, b"IOAM6\0", 1, 0, seq, pid)),
                                Some(GENL_ID_SEG6) => self.push(emit_ctrl_family_pkt(GENL_ID_SEG6, b"SEG6\0", 1, 0, seq, pid)),
                                _ => handled_err = Some(ENOENT),
                            }
                        }
                    } else {
                        handled_err = Some(EOPNOTSUPP);
                    }
                } else if ty == GENL_ID_ETHTOOL {
                    if gcmd != 1 && gcmd != 3 && gcmd != 5 {
                        handled_err = Some(EOPNOTSUPP);
                    } else {
                        let hdr_at = match find_attr(&gat, 1) { Some(b) => attrs(b), None => Vec::new() };
                        let didx = match find_attr(&hdr_at, 1) {
                            Some(b) if b.len() >= 4 => Some(attr_u32_le_or(b, 0)),
                            _ => None,
                        };
                        let dname = match find_attr(&hdr_at, 2) {
                            Some(b) => Some(cstr_string(b)),
                            None => None,
                        };
                        let dev = if let Some(idx) = didx {
                            net.by_index(idx)
                        } else if let Some(ref nm) = dname {
                            net.by_exact_name(nm.as_str())
                        } else {
                            None
                        };
                        let devs: Vec<Shared<iface::Iface>> = if dump && dev.is_none() {
                            net.all()
                        } else {
                            match dev {
                                Some(d) => {
                                    let mut v = Vec::new();
                                    v.push(d);
                                    v
                                }
                                None => Vec::new(),
                            }
                        };
                        if devs.is_empty() && !dump {
                            handled_err = Some(ENODEV);
                        } else {
                            let mflags = if dump { F_MULTI } else { 0 };
                            let mut di = 0usize;
                            while di < devs.len() {
                                let i = &devs[di];
                                di += 1;
                                let reply_cmd = gcmd.saturating_add(1);
                                let mut m = NlPkt::new(GENL_ID_ETHTOOL, mflags, seq, pid);
                                m.put(&[reply_cmd, 1, 0, 0]);
                                let mut h = NlPkt(Vec::new());
                                h.attr(1, &vfs::vops::u32_to_le(i.index));
                                let iname = i.name();
                                let mut nb = vfs::vops::vec_from_slice(iname.as_str().as_bytes());
                                nb.push(0);
                                h.attr(2, &nb);
                                m.attr(1, &h.0);
                                match gcmd {
                                    1 => { m.attr(2, &[1u8]); m.attr(3, &[0u8]); }
                                    3 => { m.attr(1, &[1u8]); m.attr(2, &vfs::vops::u32_to_le(10_000)); m.attr(3, &[1u8]); }
                                    5 => { m.attr(2, &[if i.up() { 1 } else { 0 }]); }
                                    _ => {}
                                }
                                self.push(m.done());
                            }
                            if dump {
                                let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
                                d.put(&vfs::vops::i32_to_le(0));
                                self.push(d.done());
                            }
                        }
                    }
                } else if ty == GENL_ID_TCP_METRICS {
                    let f_ip4 = match find_attr(&gat, 1) {
                        Some(b) if b.len() >= 4 => Some((true, attr_u32_be_or(b, 0) as u128)),
                        _ => None,
                    };
                    let f_ip6 = match find_attr(&gat, 2) {
                        Some(b) if b.len() >= 16 => Some((false, attr_u128_be_or(b, 0))),
                        _ => None,
                    };
                    let daddr = match f_ip4 { Some(v) => Some(v), None => f_ip6 };
                    let s_ip4 = match find_attr(&gat, 11) {
                        Some(b) if b.len() >= 4 => Some((true, attr_u32_be_or(b, 0) as u128)),
                        _ => None,
                    };
                    let s_ip6 = match find_attr(&gat, 12) {
                        Some(b) if b.len() >= 16 => Some((false, attr_u128_be_or(b, 0))),
                        _ => None,
                    };
                    let saddr = match s_ip4 { Some(v) => Some(v), None => s_ip6 };
                    if gcmd == 2 {
                        if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN) {
                            handled_err = Some(EPERM);
                        } else if let Err(e) = super::tcp::metrics_query(net.id, true, daddr, saddr) {
                            handled_err = Some(e);
                        }
                    } else if gcmd == 1 {
                        if !dump && daddr.is_none() {
                            handled_err = Some(EAFNOSUPPORT_);
                        } else {
                            match super::tcp::metrics_query(net.id, false, if dump { None } else { daddr }, if dump { None } else { saddr }) {
                                Err(e) => handled_err = Some(e),
                                Ok(rows) => {
                                    let now = crate::time::now_ns();
                                    let mflags = if dump { F_MULTI } else { 0 };
                                    let mut rk = 0usize;
                                    while rk < rows.len() {
                                        let b = &rows[rk];
                                        rk += 1;
                                        if let Some((dv4, da)) = daddr {
                                            if b.is_v4 != dv4 || b.daddr != da { continue; }
                                        }
                                        let mut m = NlPkt::new(GENL_ID_TCP_METRICS, mflags, seq, pid);
                                        m.put(&[1u8, 1, 0, 0]);
                                        if b.is_v4 {
                                            m.attr(1, &vfs::vops::u32_to_be(b.daddr as u32));
                                            m.attr(11, &vfs::vops::u32_to_be(b.saddr as u32));
                                        } else {
                                            m.attr(2, &vfs::vops::u128_to_be(b.daddr));
                                            m.attr(12, &vfs::vops::u128_to_be(b.saddr));
                                        }
                                        let age_ms = now.saturating_sub(b.stamp_ns) / 1_000_000;
                                        m.attr(3, &vfs::vops::u64_to_le(age_ms));
                                        let mut vals = NlPkt(Vec::new());
                                        if b.vals[0] != 0 {
                                            vals.attr(6, &vfs::vops::u32_to_le(b.vals[0]));
                                            vals.attr(1, &vfs::vops::u32_to_le(max_u32(b.vals[0] / 1000, 1)));
                                        }
                                        if b.vals[1] != 0 {
                                            vals.attr(7, &vfs::vops::u32_to_le(b.vals[1]));
                                            vals.attr(2, &vfs::vops::u32_to_le(max_u32(b.vals[1] / 1000, 1)));
                                        }
                                        if b.vals[2] != 0 { vals.attr(3, &vfs::vops::u32_to_le(b.vals[2])); }
                                        if b.vals[3] != 0 { vals.attr(4, &vfs::vops::u32_to_le(b.vals[3])); }
                                        if b.vals[4] != 0 { vals.attr(5, &vfs::vops::u32_to_le(b.vals[4])); }
                                        if !vals.0.is_empty() { m.attr(0x8000 | 6, &vals.0); }
                                        if b.fo_mss != 0 { m.attr(7, &vfs::vops::u16_to_le(b.fo_mss)); }
                                        if b.fo_syn_drops != 0 {
                                            m.attr(8, &vfs::vops::u16_to_le(b.fo_syn_drops));
                                            let dm = now.saturating_sub(b.fo_syn_drop_ns) / 1_000_000;
                                            m.attr(9, &vfs::vops::u64_to_le(dm));
                                        }
                                        if !b.fo_cookie.is_empty() { m.attr(10, &b.fo_cookie); }
                                        self.push(m.done());
                                    }
                                    if dump {
                                        let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
                                        d.put(&vfs::vops::i32_to_le(0));
                                        self.push(d.done());
                                    }
                                }
                            }
                        }
                    } else {
                        handled_err = Some(EOPNOTSUPP);
                    }
                } else if ty == GENL_ID_IOAM6 {
                    let is_adm = crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN);
                    match gcmd {
                        1 => {
                            if !is_adm {
                                handled_err = Some(EPERM);
                            } else if let Some(id) = find_attr_u16_le(&gat, 1) {
                                let data_v = match find_attr(&gat, 2) { Some(b) if b.len() >= 4 => attr_u32_le_or(b, 0), _ => 0 };
                                let data64 = match find_attr_u64_le(&gat, 3) { Some(v) => v, None => 0 };
                                let mut nss_lock = net.ioam_namespaces.lock_irqsave();
                                let nss = nss_lock.borrow_mut();
                                let mut dup = false;
                                let mut k = 0usize;
                                while k < nss.len()
                                    invariant 0 <= k <= nss@.len(),
                                    decreases nss@.len() - k,
                                {
                                    if nss[k].id == id { dup = true; break; }
                                    k += 1;
                                }
                                if dup {
                                    handled_err = Some(EEXIST);
                                } else {
                                    nss.push(iface::IoamNsEntry { id, data: data_v, data64, schema_id: u32::MAX });
                                }
                            } else {
                                handled_err = Some(EINVAL);
                            }
                        }
                        2 => {
                            if !is_adm {
                                handled_err = Some(EPERM);
                            } else if let Some(id) = find_attr_u16_le(&gat, 1) {
                                let mut nss_lock = net.ioam_namespaces.lock_irqsave();
                                let nss = nss_lock.borrow_mut();
                                let old = vfs::vops::mem_replace(nss, Vec::new());
                                let mut removed = false;
                                let mut k = 0usize;
                                while k < old.len()
                                    invariant 0 <= k <= old@.len(),
                                    decreases old@.len() - k,
                                {
                                    if old[k].id == id {
                                        removed = true;
                                    } else {
                                        nss.push(old[k].clone());
                                    }
                                    k += 1;
                                }
                                if !removed { handled_err = Some(ENOENT); }
                            } else {
                                handled_err = Some(EINVAL);
                            }
                        }
                        3 => {
                            let nss = net.ioam_namespaces.lock_irqsave().clone();
                            let mflags = if dump { F_MULTI } else { 0 };
                            let mut k = 0usize;
                            while k < nss.len()
                                invariant 0 <= k <= nss@.len(),
                                decreases nss@.len() - k,
                            {
                                let ns_e = &nss[k];
                                let mut m = NlPkt::new(GENL_ID_IOAM6, mflags, seq, pid);
                                m.put(&[3, 1, 0, 0]);
                                m.attr(1, &vfs::vops::u16_to_le(ns_e.id));
                                m.attr(2, &vfs::vops::u32_to_le(ns_e.data));
                                m.attr(3, &vfs::vops::u64_to_le(ns_e.data64));
                                if ns_e.schema_id != u32::MAX { m.attr(4, &vfs::vops::u32_to_le(ns_e.schema_id)); }
                                self.push(m.done());
                                k += 1;
                            }
                            if dump {
                                let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
                                d.put(&vfs::vops::i32_to_le(0));
                                self.push(d.done());
                            }
                        }
                        4 => {
                            if !is_adm {
                                handled_err = Some(EPERM);
                            } else if let Some(idb) = find_attr(&gat, 4) {
                                if idb.len() >= 4 {
                                    let id = attr_u32_le_or(idb, 0);
                                    let sdata = match find_attr(&gat, 5) { Some(b) => vfs::vops::vec_from_slice(b), None => Vec::new() };
                                    let mut scs_lock = net.ioam_schemas.lock_irqsave();
                                    let scs = scs_lock.borrow_mut();
                                    let mut dup = false;
                                    let mut k = 0usize;
                                    while k < scs.len()
                                        invariant 0 <= k <= scs@.len(),
                                        decreases scs@.len() - k,
                                    {
                                        if scs[k].id == id { dup = true; break; }
                                        k += 1;
                                    }
                                    if dup {
                                        handled_err = Some(EEXIST);
                                    } else {
                                        scs.push(iface::IoamScEntry { id, data: sdata });
                                    }
                                } else {
                                    handled_err = Some(EINVAL);
                                }
                            } else {
                                handled_err = Some(EINVAL);
                            }
                        }
                        5 => {
                            if !is_adm {
                                handled_err = Some(EPERM);
                            } else if let Some(idb) = find_attr(&gat, 4) {
                                if idb.len() >= 4 {
                                    let id = attr_u32_le_or(idb, 0);
                                    let removed = {
                                        let mut scs = net.ioam_schemas.lock_irqsave();
                                        let old = vfs::vops::mem_replace(&mut *scs, Vec::new());
                                        let mut rem = false;
                                        let mut k = 0usize;
                                        while k < old.len() {
                                            if old[k].id == id {
                                                rem = true;
                                            } else {
                                                scs.push(old[k].clone());
                                            }
                                            k += 1;
                                        }
                                        rem
                                    };
                                    if !removed {
                                        handled_err = Some(ENOENT);
                                    } else {
                                        let mut nss = net.ioam_namespaces.lock_irqsave();
                                        let old = vfs::vops::mem_replace(&mut *nss, Vec::new());
                                        let mut k = 0usize;
                                        while k < old.len() {
                                            let mut ns_e = old[k].clone();
                                            if ns_e.schema_id == id { ns_e.schema_id = u32::MAX; }
                                            nss.push(ns_e);
                                            k += 1;
                                        }
                                    }
                                } else {
                                    handled_err = Some(EINVAL);
                                }
                            } else {
                                handled_err = Some(EINVAL);
                            }
                        }
                        6 => {
                            let scs = net.ioam_schemas.lock_irqsave().clone();
                            let mflags = if dump { F_MULTI } else { 0 };
                            let mut k = 0usize;
                            while k < scs.len() {
                                let sc = &scs[k];
                                let mut m = NlPkt::new(GENL_ID_IOAM6, mflags, seq, pid);
                                m.put(&[6, 1, 0, 0]);
                                m.attr(4, &vfs::vops::u32_to_le(sc.id));
                                m.attr(5, &sc.data);
                                self.push(m.done());
                                k += 1;
                            }
                            if dump {
                                let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
                                d.put(&vfs::vops::i32_to_le(0));
                                self.push(d.done());
                            }
                        }
                        7 => {
                            if !is_adm {
                                handled_err = Some(EPERM);
                            } else if let Some(nid) = find_attr_u16_le(&gat, 1) {
                                let none = find_attr(&gat, 6).is_some();
                                let scid = if none {
                                    u32::MAX
                                } else {
                                    match find_attr(&gat, 4) {
                                        Some(b) if b.len() >= 4 => attr_u32_le_or(b, u32::MAX),
                                        _ => u32::MAX,
                                    }
                                };
                                let schema_ok = if scid == u32::MAX {
                                    true
                                } else {
                                    let scs_g = net.ioam_schemas.lock_irqsave();
                                    let scs = scs_g.borrow();
                                    let scs_len = scs.len();
                                    let mut ok = false;
                                    let mut k = 0usize;
                                    while k < scs_len
                                        invariant 0 <= k <= scs_len, scs_len == scs@.len(),
                                        decreases scs_len - k,
                                    {
                                        if scs[k].id == scid { ok = true; break; }
                                        k += 1;
                                    }
                                    ok
                                };
                                if !schema_ok {
                                    handled_err = Some(ENOENT);
                                } else {
                                    let mut nss_lock = net.ioam_namespaces.lock_irqsave();
                                    let nss = nss_lock.borrow_mut();
                                    let old = vfs::vops::mem_replace(nss, Vec::new());
                                    let mut found = false;
                                    let mut k = 0usize;
                                    while k < old.len()
                                        invariant 0 <= k <= old@.len(),
                                        decreases old@.len() - k,
                                    {
                                        let mut ns_e = old[k].clone();
                                        if ns_e.id == nid {
                                            ns_e.schema_id = scid;
                                            found = true;
                                        }
                                        nss.push(ns_e);
                                        k += 1;
                                    }
                                    if !found { handled_err = Some(ENOENT); }
                                }
                            } else {
                                handled_err = Some(EINVAL);
                            }
                        }
                        _ => handled_err = Some(EOPNOTSUPP),
                    }
                } else if ty == GENL_ID_SEG6 {
                    let is_adm = crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN);
                    match gcmd {
                        3 => {
                            if !is_adm {
                                handled_err = Some(EPERM);
                            } else if let Some(da) = find_attr(&gat, 1) {
                                if da.len() >= 16 {
                                    *net.seg6_tunsrc6.lock_irqsave() = attr_u128_be_or(da, 0);
                                } else {
                                    handled_err = Some(EINVAL);
                                }
                            } else {
                                handled_err = Some(EINVAL);
                            }
                        }
                        4 => {
                            let mut m = NlPkt::new(GENL_ID_SEG6, 0, seq, pid);
                            m.put(&[4, 1, 0, 0]);
                            let a = *net.seg6_tunsrc6.lock_irqsave();
                            m.attr(1, &vfs::vops::u128_to_be(a));
                            self.push(m.done());
                        }
                        2 => handled_err = Some(EOPNOTSUPP),
                        _ => handled_err = Some(EOPNOTSUPP),
                    }
                } else {
                    handled_err = Some(ENOENT);
                }
                if let Some(e) = handled_err {
                    self.push(nl_err_msg(e, req, seq, pid));
                } else if (flags & F_ACK) != 0 && !dump {
                    self.push(nl_err_msg(0, req, seq, pid));
                }
                o = next_o;
            }
            self.common.wake();
            return Ok(data.len());
        }
        if self.proto == 4 {
            let mut o = 0usize;
            loop
                invariant 0 <= o <= data@.len(),
            {
                let Some((_ty, flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                let req = &data[start..end];
                let pid = *self.pid.lock_irqsave();
                let mut out = Vec::new();
                match self.handle_diag(req, &mut out) {
                    Ok(()) => {
                        let mut k = 0usize;
                        while k < out.len()
                            invariant 0 <= k <= out@.len(),
                            decreases out@.len() - k,
                        {
                            self.push(vfs::vops::vec_from_slice(&out[k]));
                            k += 1;
                        }
                        if (flags & F_ACK) != 0 && (flags & F_DUMP) != F_DUMP {
                            self.push(nl_err_msg(0, req, seq, pid));
                        }
                    }
                    Err(e) => self.push(nl_err_msg(e, req, seq, pid)),
                }
                o = next_o;
            }
            self.common.wake();
            return Ok(data.len());
        }
        if self.proto == 10 {
            let mut o = 0usize;
            loop
                invariant 0 <= o <= data@.len(),
            {
                let Some((_ty, flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                let req = &data[start..end];
                let pid = *self.pid.lock_irqsave();
                if let Some((fl_addr, fl_fwmark, fl_tos, fl_scope, tb_id_in)) = parse_fib_lookup_req(&req[16..]) {
                    let net = &self.common.ns;
                    let eff_tbl = if tb_id_in != 0 { tb_id_in } else { iface::RT_TABLE_MAIN };
                    let (tb_out, err, plen, rtype, sc_out) = if net.is_local(fl_addr) && tb_id_in == 0 {
                        (255u32, 0i32, 32u8, 2u8, 254u8)
                    } else if let Some(r) = iface::select_best_route4_table(&net.routes(), fl_addr, 0, eff_tbl) {
                        let er = match r.rtype {
                            6 => -ENETUNREACH,
                            7 => -EINVAL,
                            8 => -EACCES,
                            _ => 0,
                        };
                        (eff_tbl, er, r.prefix, if r.rtype != 0 { r.rtype } else { 1 }, r.scope)
                    } else {
                        (0u32, -ENETUNREACH, 0u8, 0u8, 0u8)
                    };
                    self.push(build_fib_lookup_rep(seq, pid, fl_addr, fl_fwmark, fl_tos, fl_scope, tb_id_in, tb_out, err, plen, 0, rtype, sc_out));
                    if (flags & F_ACK) != 0 { self.push(nl_err_msg(0, req, seq, pid)); }
                } else {
                    self.push(nl_err_msg(EINVAL, req, seq, pid));
                }
                o = next_o;
            }
            self.common.wake();
            return Ok(data.len());
        }
        if self.proto == 21 {
            let pid = *self.pid.lock_irqsave();
            let hook = *NETLINK_CRYPTO_HOOK.lock_irqsave();
            if let Some(f) = hook {
                let mut o = 0usize;
                loop
                    invariant 0 <= o <= data@.len(),
                {
                    let Some((_ty, flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                    let req = &data[start..end];
                    match f.call(req, seq, pid) {
                        Ok(msgs) => {
                            let mut k = 0usize;
                            while k < msgs.len()
                                invariant 0 <= k <= msgs@.len(),
                                decreases msgs@.len() - k,
                            {
                                self.push(vfs::vops::vec_from_slice(&msgs[k]));
                                k += 1;
                            }
                            if (flags & F_ACK) != 0 && (flags & F_DUMP) != F_DUMP {
                                self.push(nl_err_msg(0, req, seq, pid));
                            }
                        }
                        Err(e) => self.push(nl_err_msg(e, req, seq, pid)),
                    }
                    o = next_o;
                }
            } else {
                let mut o = 0usize;
                loop
                    invariant 0 <= o <= data@.len(),
                {
                    let Some((_ty, _flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                    self.push(nl_err_msg(EOPNOTSUPP, &data[start..end], seq, pid));
                    o = next_o;
                }
            }
            self.common.wake();
            return Ok(data.len());
        }
        if self.proto == 6 {
            let pid = *self.pid.lock_irqsave();
            if !crate::perm::has(crate::perm::CAP_NET_ADMIN) {
                let mut o = 0usize;
                loop
                    invariant 0 <= o <= data@.len(),
                {
                    let Some((_ty, _flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                    self.push(nl_err_msg(EPERM, &data[start..end], seq, pid));
                    o = next_o;
                }
                self.common.wake();
                return Ok(data.len());
            }
            let mut o = 0usize;
            loop
                invariant 0 <= o <= data@.len(),
            {
                let Some((ty, flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                let req = &data[start..end];
                let payload = if req.len() >= 16 { &req[16..] } else { &[] };
                let (msgs, rc) = super::xfrm::handle_netlink_xfrm_msg(ty, flags, seq, pid, payload);
                if rc < 0 {
                    let err_pos = if rc == i32::MIN { EINVAL } else { -rc };
                    self.push(nl_err_msg(err_pos, req, seq, pid));
                } else {
                    let empty_msgs = msgs.is_empty();
                    let mut k = 0usize;
                    while k < msgs.len()
                        invariant 0 <= k <= msgs@.len(),
                        decreases msgs@.len() - k,
                    {
                        self.push(vfs::vops::vec_from_slice(&msgs[k]));
                        k += 1;
                    }
                    if empty_msgs && (flags & F_ACK) != 0 {
                        self.push(nl_err_msg(0, req, seq, pid));
                    }
                }
                o = next_o;
            }
            self.common.wake();
            return Ok(data.len());
        }
        if self.proto == 5 || self.proto == 12 {
            let pid = *self.pid.lock_irqsave();
            let mut o = 0usize;
            loop
                invariant 0 <= o <= data@.len(),
            {
                let Some((_ty, flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
                let req = &data[start..end];
                if (flags & F_DUMP) == F_DUMP {
                    let mut d = NlPkt::new(NLMSG_DONE, F_MULTI, seq, pid);
                    d.put(&[0u8; 4]);
                    self.push(d.done());
                } else if (flags & F_ACK) != 0 {
                    self.push(nl_err_msg(0, req, seq, pid));
                }
                o = next_o;
            }
            self.common.wake();
            return Ok(data.len());
        }
        if self.proto != 0 {
            return Ok(data.len());
        }
        let mut o = 0usize;
        loop
            invariant 0 <= o <= data@.len(),
        {
            let Some((_ty, flags, seq, start, end, next_o)) = parse_nlmsg_hdr(data, o) else { break; };
            let req = &data[start..end];
            let pid = *self.pid.lock_irqsave();
            let mut out = Vec::new();
            match self.handle(req, &mut out) {
                Ok(()) => {
                    let mut k = 0usize;
                    while k < out.len()
                        invariant 0 <= k <= out@.len(),
                        decreases out@.len() - k,
                    {
                        self.push(vfs::vops::vec_from_slice(&out[k]));
                        k += 1;
                    }
                    if (flags & F_ACK) != 0 && (flags & F_DUMP) != F_DUMP {
                        self.push(nl_err_msg(0, req, seq, pid));
                    }
                }
                Err(e) => self.push(nl_err_msg(e, req, seq, pid)),
            }
            let _ = F_REQUEST;
            o = next_o;
        }
        self.common.wake();
        Ok(data.len())
    }

    fn recv_with_meta(
        &self,
        buf: &mut [u8],
        flags: u32,
        nb: bool,
    ) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>, Option<(u32, u32, u32)>, Vec<(u32, u32, Vec<u8>)>), i32> {
        self.common.wait(nb, false, || self.rx.lock_irqsave().len() != 0)?;
        let mut q = self.rx.lock_irqsave();
        let Some(m) = q.pop_front() else {
            return Ok((0, 0, None, Vec::new(), None, Vec::new()));
        };
        if (flags & MSG_PEEK) != 0 {
            q.push_front(m.clone());
        }
        vfs::vops::drop_val(q);
        let n = min_usize(buf.len(), m.data.len());
        vfs::vops::slice_copy(&mut buf[..n], &m.data[..n]);
        let mut from = vfs::vops::vec_zeroed(12);
        vfs::vops::slice_copy(&mut from.as_mut_slice()[0..2], &vfs::vops::u16_to_le(AF_NETLINK));
        vfs::vops::slice_copy(&mut from.as_mut_slice()[4..8], &vfs::vops::u32_to_le(m.src_pid));
        vfs::vops::slice_copy(&mut from.as_mut_slice()[8..12], &vfs::vops::u32_to_le(m.src_groups));
        let mut cmsgs = Vec::new();
        if (self.nl_opts.load() & (1u32 << 3)) != 0 {
            cmsgs.push((270u32, 3u32, vfs::vops::vec_from_slice(&vfs::vops::u32_to_le(m.dst_group))));
        }
        Ok((n, m.data.len(), Some(from), Vec::new(), Some((m.cred_pid, m.cred_uid, m.cred_gid)), cmsgs))
    }

    fn recv_with_cred(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>, Option<(u32, u32, u32)>), i32> {
        let (n, full, from, rights, cred, _) = self.recv_with_meta(buf, flags, nb)?;
        Ok((n, full, from, rights, cred))
    }

    fn recv(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>), i32> {
        let (n, full, from, rights, _) = self.recv_with_cred(buf, flags, nb)?;
        Ok((n, full, from, rights))
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let mut a = vfs::vops::vec_zeroed(12);
        vfs::vops::slice_copy(&mut a.as_mut_slice()[0..2], &vfs::vops::u16_to_le(AF_NETLINK));
        vfs::vops::slice_copy(&mut a.as_mut_slice()[4..8], &vfs::vops::u32_to_le(*self.pid.lock_irqsave()));
        vfs::vops::slice_copy(&mut a.as_mut_slice()[8..12], &vfs::vops::u32_to_le(self.groups.load()));
        Ok(a)
    }

    fn setopt(&self, level: u32, name: u32, v: &[u8]) -> Result<(), i32> {
        const SOL_NETLINK: u32 = 270;
        const NETLINK_ADD_MEMBERSHIP: u32 = 1;
        const NETLINK_DROP_MEMBERSHIP: u32 = 2;
        const NETLINK_PKTINFO: u32 = 3;
        const NETLINK_BROADCAST_ERROR: u32 = 4;
        const NETLINK_NO_ENOBUFS: u32 = 5;
        const NETLINK_CAP_ACK: u32 = 10;
        const NETLINK_EXT_ACK: u32 = 11;
        const NETLINK_GET_STRICT_CHK: u32 = 12;
        if level == SOL_NETLINK {
            match name {
                NETLINK_ADD_MEMBERSHIP => {
                    if v.len() < 4 { return Err(EINVAL); }
                    let g = read_u32_le(v);
                    if g >= 1 && g <= 32 {
                        self.groups.fetch_or(1u32 << (g - 1));
                    }
                }
                NETLINK_DROP_MEMBERSHIP => {
                    if v.len() < 4 { return Err(EINVAL); }
                    let g = read_u32_le(v);
                    if g >= 1 && g <= 32 {
                        self.groups.fetch_and(!(1u32 << (g - 1)));
                    }
                }
                NETLINK_PKTINFO | NETLINK_BROADCAST_ERROR | NETLINK_NO_ENOBUFS
                | NETLINK_CAP_ACK | NETLINK_EXT_ACK | NETLINK_GET_STRICT_CHK => {
                    if v.len() < 4 { return Err(EINVAL); }
                    let on = read_i32_le(v) != 0;
                    if on {
                        self.nl_opts.fetch_or(1u32 << name);
                    } else {
                        self.nl_opts.fetch_and(!(1u32 << name));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn getopt(&self, level: u32, name: u32) -> Result<Vec<u8>, i32> {
        const SOL_NETLINK: u32 = 270;
        const NETLINK_PKTINFO: u32 = 3;
        const NETLINK_BROADCAST_ERROR: u32 = 4;
        const NETLINK_NO_ENOBUFS: u32 = 5;
        const NETLINK_LIST_MEMBERSHIPS: u32 = 9;
        const NETLINK_CAP_ACK: u32 = 10;
        const NETLINK_EXT_ACK: u32 = 11;
        const NETLINK_GET_STRICT_CHK: u32 = 12;
        if level != SOL_NETLINK {
            return Err(ENOPROTOOPT);
        }
        match name {
            NETLINK_LIST_MEMBERSHIPS => Ok(vfs::vops::vec_from_slice(&vfs::vops::u32_to_le(self.groups.load()))),
            NETLINK_PKTINFO | NETLINK_BROADCAST_ERROR | NETLINK_NO_ENOBUFS
            | NETLINK_CAP_ACK | NETLINK_EXT_ACK | NETLINK_GET_STRICT_CHK => {
                let on = ((self.nl_opts.load() >> name) & 1) as i32;
                Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(on)))
            }
            _ => Err(ENOPROTOOPT),
        }
    }

    fn poll(&self) -> u16 {
        if self.rx.lock_irqsave().len() == 0 { POLLOUT } else { POLLIN | POLLOUT }
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        super::dev_ioctl_fam(&self.common.ns, super::AF_INET, cmd, arg)
    }
}

} // verus!
