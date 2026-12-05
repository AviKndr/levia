// SPDX-License-Identifier: Apache-2.0
//! Verified Sans-IO iface protocol core extracted from `image/src/net/iface.rs`.
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const IFF_UP: u32 = 0x1;
pub const IFF_BROADCAST: u32 = 0x2;
pub const IFF_LOOPBACK: u32 = 0x8;
pub const IFF_RUNNING: u32 = 0x40;
pub const IFF_NOARP: u32 = 0x80;
pub const IFF_PROMISC: u32 = 0x100;
pub const IFF_ALLMULTI: u32 = 0x200;
pub const IFF_MULTICAST: u32 = 0x1000;
pub const IFF_LOWER_UP: u32 = 0x10000;

pub const LOOP4: u32 = 0x7f00_0001;
pub const LOOP6: u128 = 1;

pub const MIN_MTU: u32 = 68;
pub const MIN_MTU6: u32 = 1280;
pub const MAX_MTU: u32 = 65535;
pub const IFNAME_MAX: usize = 15;

pub const RT_TABLE_UNSPEC: u32 = 0;
pub const RT_TABLE_DEFAULT: u32 = 253;
pub const RT_TABLE_MAIN: u32 = 254;
pub const RT_TABLE_LOCAL: u32 = 255;

pub const FR_ACT_UNSPEC: u8 = 0;
pub const FR_ACT_TO_TBL: u8 = 1;
pub const FR_ACT_BLACKHOLE: u8 = 6;
pub const FR_ACT_UNREACHABLE: u8 = 7;
pub const FR_ACT_PROHIBIT: u8 = 8;

pub const FIB_RULE_PERMANENT: u32 = 1;
pub const FIB_RULE_INVERT: u32 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkKind {
    Loopback,
    Virtio,
    Veth,
    Vlan { parent_idx: u32, proto: u16, vid: u16, flags: u32 },
    Macvlan { parent_idx: u32, mode: u32 },
    Dummy,
    Tun,
    Bridge { stp: u32, ageing_time: u32, vlan_filtering: u8 },
    Sit { local: u32, remote: u32, ttl: u8, tos: u8, flags: u16, link_idx: u32 },
    Ipip { local: u32, remote: u32, ttl: u8, tos: u8, flags: u16, link_idx: u32 },
    Gre { local: u32, remote: u32, ttl: u8, tos: u8, flags: u16, ikey: u32, okey: u32, link_idx: u32 },
}

impl LinkKind {
    pub fn kind_name(&self) -> Option<&'static str> {
        match self {
            LinkKind::Veth => Some("veth"),
            LinkKind::Vlan { .. } => Some("vlan"),
            LinkKind::Macvlan { .. } => Some("macvlan"),
            LinkKind::Dummy => Some("dummy"),
            LinkKind::Tun => Some("tun"),
            LinkKind::Bridge { .. } => Some("bridge"),
            LinkKind::Sit { .. } => Some("sit"),
            LinkKind::Ipip { .. } => Some("ipip"),
            LinkKind::Gre { .. } => Some("gre"),
            _ => None,
        }
    }
}

pub fn link_kind_is_tunnel(k: LinkKind) -> bool {
    match k {
        LinkKind::Sit { .. } | LinkKind::Ipip { .. } | LinkKind::Gre { .. } => true,
        _ => false,
    }
}

#[derive(Clone, Copy)]
pub struct Route {
    pub dst: u32,
    pub prefix: u8,
    pub gw: u32,
    pub ifindex: u32,
    pub metric: u32,
    pub proto: u8,
    pub scope: u8,
    pub prefsrc: u32,
    pub mtu: u32,
    pub rtype: u8,
    pub table: u32,
}

#[derive(Clone, Copy)]
pub struct Route6 {
    pub dst: u128,
    pub prefix: u8,
    pub gw: u128,
    pub ifindex: u32,
    pub metric: u32,
    pub proto: u8,
    pub mtu: u32,
    pub rtype: u8,
    pub table: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FibRule {
    pub family: u8,
    pub priority: u32,
    pub table: u32,
    pub action: u8,
    pub fwmark: u32,
    pub fwmask: u32,
    pub dst_prefix: u8,
    pub src_prefix: u8,
    pub dst4: u32,
    pub src4: u32,
    pub dst6: u128,
    pub src6: u128,
    pub uid_start: u32,
    pub uid_end: u32,
    pub has_uid_range: bool,
    pub invert: bool,
    pub oif_idx: u32,
    pub suppress_prefixlen: i32,
    pub permanent: bool,
}

pub open spec fn spec_mask(prefix: u8) -> u32 {
    if prefix == 0u8 {
        0u32
    } else if prefix >= 32u8 {
        !0u32
    } else {
        !0u32 << ((32u32 - prefix as u32) as u32)
    }
}

pub open spec fn spec_mask6(prefix: u8) -> u128 {
    if prefix == 0u8 {
        0u128
    } else if prefix >= 128u8 {
        !0u128
    } else {
        !0u128 << ((128u32 - prefix as u32) as u128)
    }
}

pub open spec fn spec_link_local(mac: [u8; 6]) -> u128 {
    ((0xfeu128) << 120u128)
        | ((0x80u128) << 112u128)
        | (((mac[0] ^ 2u8) as u128) << 56u128)
        | ((mac[1] as u128) << 48u128)
        | ((mac[2] as u128) << 40u128)
        | ((0xffu128) << 32u128)
        | ((0xfeu128) << 24u128)
        | ((mac[3] as u128) << 16u128)
        | ((mac[4] as u128) << 8u128)
        | (mac[5] as u128)
}

pub open spec fn spec_mcast4_mac(a: u32) -> [u8; 6] {
    [0x01u8, 0x00u8, 0x5eu8, ((a >> 16u32) & 0x7fu32) as u8, ((a >> 8u32) & 0xffu32) as u8, (a & 0xffu32) as u8]
}

pub open spec fn spec_mcast6_mac(a: u128) -> [u8; 6] {
    [0x33u8, 0x33u8, ((a >> 24u128) & 0xffu128) as u8, ((a >> 16u128) & 0xffu128) as u8, ((a >> 8u128) & 0xffu128) as u8, (a & 0xffu128) as u8]
}

pub open spec fn spec_route4_matches(r: Route, dst: u32, oif: u32) -> bool {
    (oif == 0u32 || r.ifindex == oif) && ((dst & spec_mask(r.prefix)) == r.dst)
}

pub open spec fn spec_route4_matches_table(r: Route, dst: u32, oif: u32, table: u32) -> bool {
    r.table == table && spec_route4_matches(r, dst, oif)
}

pub open spec fn spec_route6_matches_table(r: Route6, dst: u128, oif: u32, table: u32) -> bool {
    r.table == table && spec_route6_matches(r, dst, oif)
}

pub open spec fn spec_route4_score(r: Route) -> (u8, u32) {
    (r.prefix, (u32::MAX - r.metric) as u32)
}

pub open spec fn spec_route4_ge(a: Route, b: Route) -> bool {
    a.prefix > b.prefix || (a.prefix == b.prefix && a.metric <= b.metric)
}

pub open spec fn spec_route6_matches(r: Route6, dst: u128, oif: u32) -> bool {
    (oif == 0u32 || r.ifindex == oif) && ((dst & spec_mask6(r.prefix)) == r.dst)
}

pub open spec fn spec_route6_score(r: Route6) -> (u8, u32) {
    (r.prefix, (u32::MAX - r.metric) as u32)
}

pub open spec fn spec_route6_ge(a: Route6, b: Route6) -> bool {
    a.prefix > b.prefix || (a.prefix == b.prefix && a.metric <= b.metric)
}

pub open spec fn spec_compute_flags(base_flags: u32, has_carrier: bool, promisc_cnt: u32) -> u32 {
    let f1 = if has_carrier { base_flags | (IFF_RUNNING | IFF_LOWER_UP) } else { base_flags };
    if promisc_cnt > 0u32 { f1 | IFF_PROMISC } else { f1 }
}

pub open spec fn spec_set_up_flags(flags: u32, up: bool) -> u32 {
    if up { flags | IFF_UP } else { flags & !IFF_UP }
}

pub open spec fn spec_valid_ifname_bytes(b: Seq<u8>) -> bool {
    1 <= b.len() && b.len() <= IFNAME_MAX
        && (forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]) != b'/' && b[i] != 0u8)
}

pub proof fn lemma_mask_bits(p: u8)
    requires
        p <= 32u8,
    ensures
        p == 0u8 ==> spec_mask(p) == 0u32,
        p == 32u8 ==> spec_mask(p) == 0xffff_ffffu32,
        0u8 < p && p < 32u8 ==> (spec_mask(p) & sub(1u32 << ((32u32 - p as u32) as u32), 1u32)) == 0u32,
        0u8 < p && p < 32u8 ==> (spec_mask(p) >> ((32u32 - p as u32) as u32)) == (!0u32 >> ((32u32 - p as u32) as u32)),
{
    if p == 32u8 {
        assert(!0u32 == 0xffff_ffffu32) by (bit_vector);
    } else if 0u8 < p && p < 32u8 {
        let sh = (32u32 - p as u32) as u32;
        let m = !0u32 << sh;
        assert((m & sub(1u32 << sh, 1u32)) == 0u32) by (bit_vector)
            requires
                1u32 <= sh && sh < 32u32,
                m == (!0u32 << sh);
        assert((m >> sh) == (!0u32 >> sh)) by (bit_vector)
            requires
                1u32 <= sh && sh < 32u32,
                m == (!0u32 << sh);
    }
}

pub proof fn lemma_mask_monotone(p1: u8, p2: u8)
    requires
        p1 <= p2,
        p2 <= 32u8,
    ensures
        (spec_mask(p1) & spec_mask(p2)) == spec_mask(p1),
        spec_mask(p1) <= spec_mask(p2),
{
    if p1 == 0u8 {
        assert((0u32 & spec_mask(p2)) == 0u32) by (bit_vector);
    } else if p2 == 32u8 {
        assert(!0u32 == 0xffff_ffffu32) by (bit_vector);
        assert((spec_mask(p1) & !0u32) == spec_mask(p1)) by (bit_vector);
    } else {
        let s1 = (32u32 - p1 as u32) as u32;
        let s2 = (32u32 - p2 as u32) as u32;
        let m1 = !0u32 << s1;
        let m2 = !0u32 << s2;
        assert((m1 & m2) == m1 && m1 <= m2) by (bit_vector)
            requires
                1u32 <= s2 && s2 <= s1 && s1 < 32u32,
                m1 == (!0u32 << s1),
                m2 == (!0u32 << s2);
    }
}

pub proof fn lemma_mask6_bits(p: u8)
    requires
        p <= 128u8,
    ensures
        p == 0u8 ==> spec_mask6(p) == 0u128,
        p == 128u8 ==> spec_mask6(p) == 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128,
        0u8 < p && p < 128u8 ==> (spec_mask6(p) & sub(1u128 << ((128u32 - p as u32) as u128), 1u128)) == 0u128,
        0u8 < p && p < 128u8 ==> (spec_mask6(p) >> ((128u32 - p as u32) as u128)) == (!0u128 >> ((128u32 - p as u32) as u128)),
{
    if p == 128u8 {
        assert(!0u128 == 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (bit_vector);
    } else if 0u8 < p && p < 128u8 {
        let sh = (128u32 - p as u32) as u128;
        let m = !0u128 << sh;
        assert((m & sub(1u128 << sh, 1u128)) == 0u128) by (bit_vector)
            requires
                1u128 <= sh && sh < 128u128,
                m == (!0u128 << sh);
        assert((m >> sh) == (!0u128 >> sh)) by (bit_vector)
            requires
                1u128 <= sh && sh < 128u128,
                m == (!0u128 << sh);
    }
}

pub proof fn lemma_mask6_monotone(p1: u8, p2: u8)
    requires
        p1 <= p2,
        p2 <= 128u8,
    ensures
        (spec_mask6(p1) & spec_mask6(p2)) == spec_mask6(p1),
        spec_mask6(p1) <= spec_mask6(p2),
{
    if p1 == 0u8 {
        assert((0u128 & spec_mask6(p2)) == 0u128) by (bit_vector);
    } else if p2 == 128u8 {
        assert(!0u128 == 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (bit_vector);
        assert((spec_mask6(p1) & !0u128) == spec_mask6(p1)) by (bit_vector);
    } else {
        let s1 = (128u32 - p1 as u32) as u128;
        let s2 = (128u32 - p2 as u32) as u128;
        let m1 = !0u128 << s1;
        let m2 = !0u128 << s2;
        assert((m1 & m2) == m1 && m1 <= m2) by (bit_vector)
            requires
                1u128 <= s2 && s2 <= s1 && s1 < 128u128,
                m1 == (!0u128 << s1),
                m2 == (!0u128 << s2);
    }
}

pub fn mask(prefix: u8) -> (res: u32)
    ensures
        res == spec_mask(prefix),
        prefix == 0u8 ==> res == 0u32,
        prefix >= 32u8 ==> res == 0xffff_ffffu32,
        0u8 < prefix && prefix < 32u8 ==> (res & sub(1u32 << ((32u32 - prefix as u32) as u32), 1u32)) == 0u32,
{
    if prefix == 0 {
        0
    } else if prefix >= 32 {
        proof {
            assert(!0u32 == 0xffff_ffffu32) by (bit_vector);
        }
        !0u32
    } else {
        let sh = 32u32 - prefix as u32;
        let m = !0u32 << sh;
        proof {
            lemma_mask_bits(prefix);
        }
        m
    }
}

pub fn mask6(prefix: u8) -> (res: u128)
    ensures
        res == spec_mask6(prefix),
        prefix == 0u8 ==> res == 0u128,
        prefix >= 128u8 ==> res == 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128,
        0u8 < prefix && prefix < 128u8 ==> (res & sub(1u128 << ((128u32 - prefix as u32) as u128), 1u128)) == 0u128,
{
    if prefix == 0 {
        0
    } else if prefix >= 128 {
        proof {
            assert(!0u128 == 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (bit_vector);
        }
        !0u128
    } else {
        let sh = (128u32 - prefix as u32) as u128;
        let m = !0u128 << sh;
        proof {
            lemma_mask6_bits(prefix);
        }
        m
    }
}

/// The EUI-64 link-local address of a MAC (addrconf_ifid_eui48()).
pub fn link_local(mac: [u8; 6]) -> (res: u128)
    ensures
        res == spec_link_local(mac),
        (res >> 64u128) == 0xfe80_0000_0000_0000u128,
        (res >> 118u128) == 0x3fau128,
        ((res >> 56u128) & 0xffu128) == ((mac[0] ^ 2u8) as u128),
        ((res >> 48u128) & 0xffu128) == (mac[1] as u128),
        ((res >> 40u128) & 0xffu128) == (mac[2] as u128),
        ((res >> 32u128) & 0xffu128) == 0xffu128,
        ((res >> 24u128) & 0xffu128) == 0xfeu128,
        ((res >> 16u128) & 0xffu128) == (mac[3] as u128),
        ((res >> 8u128) & 0xffu128) == (mac[4] as u128),
        (res & 0xffu128) == (mac[5] as u128),
{
    let b0 = mac[0] ^ 2u8;
    let res = ((0xfeu128) << 120u128)
        | ((0x80u128) << 112u128)
        | ((b0 as u128) << 56u128)
        | ((mac[1] as u128) << 48u128)
        | ((mac[2] as u128) << 40u128)
        | ((0xffu128) << 32u128)
        | ((0xfeu128) << 24u128)
        | ((mac[3] as u128) << 16u128)
        | ((mac[4] as u128) << 8u128)
        | (mac[5] as u128);
    proof {
        let m0 = b0 as u128;
        let m1 = mac[1] as u128;
        let m2 = mac[2] as u128;
        let m3 = mac[3] as u128;
        let m4 = mac[4] as u128;
        let m5 = mac[5] as u128;
        assert(
            (res >> 64u128) == 0xfe80_0000_0000_0000u128
                && (res >> 118u128) == 0x3fau128
                && ((res >> 56u128) & 0xffu128) == m0
                && ((res >> 48u128) & 0xffu128) == m1
                && ((res >> 40u128) & 0xffu128) == m2
                && ((res >> 32u128) & 0xffu128) == 0xffu128
                && ((res >> 24u128) & 0xffu128) == 0xfeu128
                && ((res >> 16u128) & 0xffu128) == m3
                && ((res >> 8u128) & 0xffu128) == m4
                && (res & 0xffu128) == m5
        ) by (bit_vector)
            requires
                m0 <= 0xffu128,
                m1 <= 0xffu128,
                m2 <= 0xffu128,
                m3 <= 0xffu128,
                m4 <= 0xffu128,
                m5 <= 0xffu128,
                res == (((0xfeu128) << 120u128)
                    | ((0x80u128) << 112u128)
                    | (m0 << 56u128)
                    | (m1 << 48u128)
                    | (m2 << 40u128)
                    | ((0xffu128) << 32u128)
                    | ((0xfeu128) << 24u128)
                    | (m3 << 16u128)
                    | (m4 << 8u128)
                    | m5);
    }
    res
}

pub fn mcast4_mac(a: u32) -> (res: [u8; 6])
    ensures
        res[0] == 0x01u8 && res[1] == 0x00u8 && res[2] == 0x5eu8,
        (res[0] & 1u8) == 1u8,
        res[3] <= 0x7fu8,
        res[3] == ((a >> 16u32) & 0x7fu32) as u8,
        res[4] == ((a >> 8u32) & 0xffu32) as u8,
        res[5] == (a & 0xffu32) as u8,
{
    let b3 = ((a >> 16) & 0x7f) as u8;
    let b4 = ((a >> 8) & 0xff) as u8;
    let b5 = (a & 0xff) as u8;
    proof {
        assert(((a >> 16u32) & 0x7fu32) <= 0x7fu32) by (bit_vector);
        assert((0x01u8 & 1u8) == 1u8) by (bit_vector);
    }
    [0x01, 0x00, 0x5e, b3, b4, b5]
}

pub fn mcast6_mac(a: u128) -> (res: [u8; 6])
    ensures
        res[0] == 0x33u8 && res[1] == 0x33u8,
        (res[0] & 1u8) == 1u8,
        res[2] == ((a >> 24u128) & 0xffu128) as u8,
        res[3] == ((a >> 16u128) & 0xffu128) as u8,
        res[4] == ((a >> 8u128) & 0xffu128) as u8,
        res[5] == (a & 0xffu128) as u8,
{
    let b2 = ((a >> 24) & 0xff) as u8;
    let b3 = ((a >> 16) & 0xff) as u8;
    let b4 = ((a >> 8) & 0xff) as u8;
    let b5 = (a & 0xff) as u8;
    proof {
        assert((0x33u8 & 1u8) == 1u8) by (bit_vector);
    }
    [0x33, 0x33, b2, b3, b4, b5]
}

pub fn is_link_local6(a: u128) -> (ok: bool)
    ensures
        ok <==> (a >> 118u128) == 0x3fau128,
{
    (a >> 118) == 0x3fa
}

pub fn is_multicast6(a: u128) -> (ok: bool)
    ensures
        ok <==> (a >> 120u128) == 0xffu128,
{
    (a >> 120) == 0xff
}

pub fn valid_mtu(mtu: u32) -> (ok: bool)
    ensures
        ok <==> mtu >= MIN_MTU,
{
    mtu >= MIN_MTU
}

pub fn valid_mtu6(mtu: u32) -> (ok: bool)
    ensures
        ok <==> mtu >= MIN_MTU6,
{
    mtu >= MIN_MTU6
}

pub fn clamp_mtu(mtu: u32) -> (res: u32)
    ensures
        res >= MIN_MTU,
        mtu >= MIN_MTU ==> res == mtu,
        mtu < MIN_MTU ==> res == MIN_MTU,
{
    if mtu < MIN_MTU { MIN_MTU } else { mtu }
}

pub fn effective_mtu(dev_mtu: u32, route_mtu: u32) -> (res: u32)
    ensures
        res >= MIN_MTU,
        (route_mtu == 0u32 || dev_mtu <= route_mtu) && dev_mtu >= MIN_MTU ==> res == dev_mtu,
        route_mtu != 0u32 && route_mtu < dev_mtu && route_mtu >= MIN_MTU ==> res == route_mtu,
{
    let m = if route_mtu != 0 && route_mtu < dev_mtu { route_mtu } else { dev_mtu };
    if m < MIN_MTU { MIN_MTU } else { m }
}

pub fn effective_mtu6(sock_mtu: u32, link_mtu: u32, route_mtu: u32) -> (res: u32)
    ensures
        res >= MIN_MTU6,
{
    let m1 = if link_mtu < route_mtu { link_mtu } else { route_mtu };
    let m2 = if sock_mtu != 0 && sock_mtu < m1 { sock_mtu } else { m1 };
    if m2 < MIN_MTU6 { MIN_MTU6 } else { m2 }
}

pub fn route4_matches(r: &Route, dst: u32, oif: u32) -> (ok: bool)
    ensures
        ok == spec_route4_matches(*r, dst, oif),
{
    (oif == 0 || r.ifindex == oif) && ((dst & mask(r.prefix)) == r.dst)
}

pub fn route4_ge(a: &Route, b: &Route) -> (ok: bool)
    ensures
        ok == spec_route4_ge(*a, *b),
        ok <==> (a.prefix > b.prefix || (a.prefix == b.prefix && (u32::MAX - a.metric) >= (u32::MAX - b.metric))),
{
    a.prefix > b.prefix || (a.prefix == b.prefix && a.metric <= b.metric)
}

pub fn select_best_route4(routes: &[Route], dst: u32, oif: u32) -> (res: Option<Route>)
    ensures
        res.is_some() ==> spec_route4_matches(res.unwrap(), dst, oif),
        res.is_some() ==> forall|k: int| 0 <= k < routes@.len() && spec_route4_matches(#[trigger] routes@[k], dst, oif)
            ==> spec_route4_ge(res.unwrap(), routes@[k]),
        res.is_none() ==> forall|k: int| 0 <= k < routes@.len() ==> !spec_route4_matches(#[trigger] routes@[k], dst, oif),
{
    let mut best: Option<Route> = None;
    let mut i: usize = 0;
    while i < routes.len()
        invariant
            0 <= i <= routes@.len(),
            best.is_some() ==> spec_route4_matches(best.unwrap(), dst, oif),
            best.is_some() ==> forall|k: int| 0 <= k < i && spec_route4_matches(#[trigger] routes@[k], dst, oif)
                ==> spec_route4_ge(best.unwrap(), routes@[k]),
            best.is_none() ==> forall|k: int| 0 <= k < i ==> !spec_route4_matches(#[trigger] routes@[k], dst, oif),
        decreases routes@.len() - i,
    {
        let r = routes[i];
        if route4_matches(&r, dst, oif) {
            match best {
                None => {
                    best = Some(r);
                }
                Some(b) => {
                    if route4_ge(&r, &b) {
                        best = Some(r);
                    }
                }
            }
        }
        i += 1;
    }
    best
}

pub fn select_best_route4_table(routes: &[Route], dst: u32, oif: u32, table: u32) -> (res: Option<Route>)
    ensures
        res.is_some() ==> spec_route4_matches_table(res.unwrap(), dst, oif, table),
        res.is_some() ==> forall|k: int| 0 <= k < routes@.len() && spec_route4_matches_table(#[trigger] routes@[k], dst, oif, table)
            ==> spec_route4_ge(res.unwrap(), routes@[k]),
        res.is_none() ==> forall|k: int| 0 <= k < routes@.len() ==> !spec_route4_matches_table(#[trigger] routes@[k], dst, oif, table),
{
    let mut best: Option<Route> = None;
    let mut i: usize = 0;
    while i < routes.len()
        invariant
            0 <= i <= routes@.len(),
            best.is_some() ==> spec_route4_matches_table(best.unwrap(), dst, oif, table),
            best.is_some() ==> forall|k: int| 0 <= k < i && spec_route4_matches_table(#[trigger] routes@[k], dst, oif, table)
                ==> spec_route4_ge(best.unwrap(), routes@[k]),
            best.is_none() ==> forall|k: int| 0 <= k < i ==> !spec_route4_matches_table(#[trigger] routes@[k], dst, oif, table),
        decreases routes@.len() - i,
    {
        let r = routes[i];
        if r.table == table && route4_matches(&r, dst, oif) {
            match best {
                None => best = Some(r),
                Some(b) => {
                    if route4_ge(&r, &b) {
                        best = Some(r);
                    }
                }
            }
        }
        i += 1;
    }
    best
}

pub fn route6_matches(r: &Route6, dst: u128, oif: u32) -> (ok: bool)
    ensures
        ok == spec_route6_matches(*r, dst, oif),
{
    (oif == 0 || r.ifindex == oif) && ((dst & mask6(r.prefix)) == r.dst)
}

pub fn route6_ge(a: &Route6, b: &Route6) -> (ok: bool)
    ensures
        ok == spec_route6_ge(*a, *b),
        ok <==> (a.prefix > b.prefix || (a.prefix == b.prefix && (u32::MAX - a.metric) >= (u32::MAX - b.metric))),
{
    a.prefix > b.prefix || (a.prefix == b.prefix && a.metric <= b.metric)
}

pub fn select_best_route6(routes: &[Route6], dst: u128, oif: u32) -> (res: Option<Route6>)
    ensures
        res.is_some() ==> spec_route6_matches(res.unwrap(), dst, oif),
        res.is_some() ==> forall|k: int| 0 <= k < routes@.len() && spec_route6_matches(#[trigger] routes@[k], dst, oif)
            ==> spec_route6_ge(res.unwrap(), routes@[k]),
        res.is_none() ==> forall|k: int| 0 <= k < routes@.len() ==> !spec_route6_matches(#[trigger] routes@[k], dst, oif),
{
    let mut best: Option<Route6> = None;
    let mut i: usize = 0;
    while i < routes.len()
        invariant
            0 <= i <= routes@.len(),
            best.is_some() ==> spec_route6_matches(best.unwrap(), dst, oif),
            best.is_some() ==> forall|k: int| 0 <= k < i && spec_route6_matches(#[trigger] routes@[k], dst, oif)
                ==> spec_route6_ge(best.unwrap(), routes@[k]),
            best.is_none() ==> forall|k: int| 0 <= k < i ==> !spec_route6_matches(#[trigger] routes@[k], dst, oif),
        decreases routes@.len() - i,
    {
        let r = routes[i];
        if route6_matches(&r, dst, oif) {
            match best {
                None => {
                    best = Some(r);
                }
                Some(b) => {
                    if route6_ge(&r, &b) {
                        best = Some(r);
                    }
                }
            }
        }
        i += 1;
    }
    best
}

pub fn select_best_route6_table(routes: &[Route6], dst: u128, oif: u32, table: u32) -> (res: Option<Route6>)
    ensures
        res.is_some() ==> spec_route6_matches_table(res.unwrap(), dst, oif, table),
        res.is_some() ==> forall|k: int| 0 <= k < routes@.len() && spec_route6_matches_table(#[trigger] routes@[k], dst, oif, table)
            ==> spec_route6_ge(res.unwrap(), routes@[k]),
        res.is_none() ==> forall|k: int| 0 <= k < routes@.len() ==> !spec_route6_matches_table(#[trigger] routes@[k], dst, oif, table),
{
    let mut best: Option<Route6> = None;
    let mut i: usize = 0;
    while i < routes.len()
        invariant
            0 <= i <= routes@.len(),
            best.is_some() ==> spec_route6_matches_table(best.unwrap(), dst, oif, table),
            best.is_some() ==> forall|k: int| 0 <= k < i && spec_route6_matches_table(#[trigger] routes@[k], dst, oif, table)
                ==> spec_route6_ge(best.unwrap(), routes@[k]),
            best.is_none() ==> forall|k: int| 0 <= k < i ==> !spec_route6_matches_table(#[trigger] routes@[k], dst, oif, table),
        decreases routes@.len() - i,
    {
        let r = routes[i];
        if r.table == table && route6_matches(&r, dst, oif) {
            match best {
                None => best = Some(r),
                Some(b) => {
                    if route6_ge(&r, &b) {
                        best = Some(r);
                    }
                }
            }
        }
        i += 1;
    }
    best
}

pub fn default_fib_rules() -> Vec<FibRule> {
    let tiers: [(u32, u32, bool); 3] = [
        (0, RT_TABLE_LOCAL, true),
        (32766, RT_TABLE_MAIN, false),
        (32767, RT_TABLE_DEFAULT, false),
    ];
    let fams = [2u8 /* AF_INET */, 10u8 /* AF_INET6 */];
    let mut rules: Vec<FibRule> = Vec::with_capacity(6);
    let mut ti: usize = 0;
    while ti < 3
        invariant
            0 <= ti <= 3usize,
        decreases 3usize - ti,
    {
        let (prio, table, permanent) = tiers[ti];
        let mut fi: usize = 0;
        while fi < 2
            invariant
                0 <= fi <= 2usize,
            decreases 2usize - fi,
        {
            rules.push(FibRule {
                family: fams[fi],
                priority: prio,
                table,
                action: FR_ACT_TO_TBL,
                fwmark: 0,
                fwmask: 0,
                dst_prefix: 0,
                src_prefix: 0,
                dst4: 0,
                src4: 0,
                dst6: 0,
                src6: 0,
                uid_start: 0,
                uid_end: 0,
                has_uid_range: false,
                invert: false,
                oif_idx: 0,
                suppress_prefixlen: -1,
                permanent,
            });
            fi += 1;
        }
        ti += 1;
    }
    rules
}

pub fn fib_rule_matches(
    rule: &FibRule,
    family: u8,
    dst4: u32,
    dst6: u128,
    fwmark: u32,
    uid: u32,
    oif: u32,
) -> bool {
    if rule.family != family {
        return false;
    }
    let mut matched = true;
    if rule.fwmark != 0 || rule.fwmask != 0 {
        let m = if rule.fwmask != 0 { rule.fwmask } else { 0xffff_ffffu32 };
        if (fwmark & m) != (rule.fwmark & m) {
            matched = false;
        }
    }
    if matched && rule.has_uid_range {
        if uid < rule.uid_start || uid > rule.uid_end {
            matched = false;
        }
    }
    if matched && rule.oif_idx != 0 {
        if oif != rule.oif_idx {
            matched = false;
        }
    }
    if matched && rule.dst_prefix > 0 {
        if family == 2 {
            if (dst4 & mask(rule.dst_prefix)) != (rule.dst4 & mask(rule.dst_prefix)) {
                matched = false;
            }
        } else {
            if (dst6 & mask6(rule.dst_prefix)) != (rule.dst6 & mask6(rule.dst_prefix)) {
                matched = false;
            }
        }
    }
    if rule.invert { !matched } else { matched }
}

pub fn insert_fib_rule_sorted(rules: &mut Vec<FibRule>, r: FibRule) {
    let mut pos: usize = 0;
    while pos < rules.len()
        invariant
            0 <= pos <= rules@.len(),
        decreases rules@.len() - pos,
    {
        if r.priority < rules[pos].priority {
            break;
        }
        pos += 1;
    }
    rules.insert(pos, r);
}

pub fn compute_iface_flags(base_flags: u32, has_carrier: bool, promisc_cnt: u32) -> (res: u32)
    ensures
        res == spec_compute_flags(base_flags, has_carrier, promisc_cnt),
        ((res & IFF_UP) != 0u32) <==> ((base_flags & IFF_UP) != 0u32),
        has_carrier ==> ((res & IFF_RUNNING) != 0u32 && (res & IFF_LOWER_UP) != 0u32),
        (promisc_cnt > 0u32) ==> ((res & IFF_PROMISC) != 0u32),
{
    let mut f = base_flags;
    if has_carrier {
        f = f | (IFF_RUNNING | IFF_LOWER_UP);
    }
    let _f1 = f;
    if promisc_cnt > 0 {
        f = f | IFF_PROMISC;
    }
    proof {
        assert((IFF_UP & (IFF_RUNNING | IFF_LOWER_UP)) == 0u32 && (IFF_UP & IFF_PROMISC) == 0u32) by (bit_vector);
        assert(((base_flags | (IFF_RUNNING | IFF_LOWER_UP)) & IFF_UP) == (base_flags & IFF_UP)) by (bit_vector);
        assert((((base_flags | (IFF_RUNNING | IFF_LOWER_UP)) | IFF_PROMISC) & IFF_UP) == (base_flags & IFF_UP)) by (bit_vector);
        assert(((base_flags | IFF_PROMISC) & IFF_UP) == (base_flags & IFF_UP)) by (bit_vector);
        if has_carrier {
            assert(((base_flags | (IFF_RUNNING | IFF_LOWER_UP)) & IFF_RUNNING) != 0u32) by (bit_vector);
            assert(((base_flags | (IFF_RUNNING | IFF_LOWER_UP)) & IFF_LOWER_UP) != 0u32) by (bit_vector);
            assert((((base_flags | (IFF_RUNNING | IFF_LOWER_UP)) | IFF_PROMISC) & IFF_RUNNING) != 0u32) by (bit_vector);
            assert((((base_flags | (IFF_RUNNING | IFF_LOWER_UP)) | IFF_PROMISC) & IFF_LOWER_UP) != 0u32) by (bit_vector);
        }
        if promisc_cnt > 0 {
            assert((f & IFF_PROMISC) != 0u32) by (bit_vector)
                requires f == (_f1 | IFF_PROMISC);
        }
    }
    f
}

pub fn set_up_flags(flags: u32, up: bool) -> (res: u32)
    ensures
        res == spec_set_up_flags(flags, up),
        ((res & IFF_UP) != 0u32) <==> up,
        (res & !IFF_UP) == (flags & !IFF_UP),
{
    let res = if up { flags | IFF_UP } else { flags & !IFF_UP };
    proof {
        if up {
            assert(((flags | IFF_UP) & IFF_UP) != 0u32) by (bit_vector);
            assert(((flags | IFF_UP) & !IFF_UP) == (flags & !IFF_UP)) by (bit_vector);
        } else {
            assert(((flags & !IFF_UP) & IFF_UP) == 0u32) by (bit_vector);
            assert(((flags & !IFF_UP) & !IFF_UP) == (flags & !IFF_UP)) by (bit_vector);
        }
    }
    res
}

pub fn compute_operstate(up: bool, is_loopback: bool, has_carrier: bool) -> (res: &'static str)
    ensures
        !up ==> res == "down",
        up && is_loopback ==> res == "unknown",
        up && !is_loopback && has_carrier ==> res == "up",
        up && !is_loopback && !has_carrier ==> res == "lowerlayerdown",
{
    if !up {
        "down"
    } else if is_loopback {
        "unknown"
    } else if has_carrier {
        "up"
    } else {
        "lowerlayerdown"
    }
}

pub fn is_valid_ifname_bytes(b: &[u8]) -> (ok: bool)
    ensures
        ok == spec_valid_ifname_bytes(b@),
{
    if b.len() == 0 || b.len() > IFNAME_MAX {
        return false;
    }
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len() <= IFNAME_MAX,
            forall|k: int| 0 <= k < i ==> (#[trigger] b@[k]) != b'/' && b@[k] != 0u8,
        decreases b@.len() - i,
    {
        if b[i] == b'/' || b[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

pub fn default_prefix_for_ip(a: u32) -> (p: u8)
    ensures
        p <= 32u8,
        p == 8u8 || p == 16u8 || p == 24u8,
{
    let top = a >> 24;
    if top < 128 {
        8
    } else if top < 192 {
        16
    } else {
        24
    }
}

pub fn is_valid_unicast_mac(mac: [u8; 6]) -> (ok: bool)
    ensures
        ok <==> ((mac[0] & 1u8) == 0u8
            && !(mac[0] == 0u8 && mac[1] == 0u8 && mac[2] == 0u8 && mac[3] == 0u8 && mac[4] == 0u8 && mac[5] == 0u8)),
{
    (mac[0] & 1) == 0 && !(mac[0] == 0 && mac[1] == 0 && mac[2] == 0 && mac[3] == 0 && mac[4] == 0 && mac[5] == 0)
}

// ---- TUN/TAP framing (uapi/linux/if_tun.h) ---------------------------------------------

pub const IFF_TUN: u16 = 0x0001;
pub const IFF_TAP: u16 = 0x0002;
pub const IFF_NO_PI: u16 = 0x1000;
pub const IFF_MULTI_QUEUE: u16 = 0x0100;
pub const IFF_TUN_EXCL: u16 = 0x8000;

pub fn tun_pi_bytes(ethertype: u16) -> [u8; 4] {
    [0, 0, (ethertype >> 8) as u8, (ethertype & 0xff) as u8]
}

pub fn parse_tun_pi(buf: &[u8]) -> Option<(u16, usize)> {
    if buf.len() < 4 {
        return None;
    }
    let proto = ((buf[2] as u16) << 8) | (buf[3] as u16);
    Some((proto, 4))
}

pub fn tun_strip_for_user(flags: u16, frame: &[u8], ethertype: u16) -> Option<alloc::vec::Vec<u8>> {
    let is_tap = (flags & IFF_TAP) != 0;
    let payload: &[u8] = if is_tap {
        frame
    } else if frame.len() >= 14 {
        &frame[14..]
    } else {
        return None;
    };
    if payload.len() > usize::MAX - 4 {
        return None;
    }
    let no_pi = (flags & IFF_NO_PI) != 0;
    let mut out = alloc::vec::Vec::with_capacity(payload.len() + if no_pi { 0 } else { 4 });
    if !no_pi {
        let pi = tun_pi_bytes(ethertype);
        out.extend_from_slice(&pi);
    }
    out.extend_from_slice(payload);
    Some(out)
}

// ---- L2 Bridge FDB ---------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FdbEntry {
    pub mac: [u8; 6],
    pub port_ifindex: u32,
    pub is_local: bool,
    pub is_static: bool,
    pub updated_ns: u64,
}

pub fn fdb_learn(
    entries: &mut alloc::vec::Vec<FdbEntry>,
    mac: [u8; 6],
    port_ifindex: u32,
    now_ns: u64,
    is_local: bool,
    is_static: bool,
) {
    if !is_valid_unicast_mac(mac) {
        return;
    }
    let n = entries.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n == entries@.len(),
        decreases n - i,
    {
        if entries[i].mac == mac {
            let old = entries[i];
            if old.is_static && !is_static {
                return;
            }
            entries[i] = FdbEntry {
                mac,
                port_ifindex,
                is_local,
                is_static: old.is_static || is_static,
                updated_ns: now_ns,
            };
            return;
        }
        i += 1;
    }
    if entries.len() < 1024 {
        entries.push(FdbEntry {
            mac,
            port_ifindex,
            is_local,
            is_static,
            updated_ns: now_ns,
        });
    }
}

pub fn fdb_lookup(entries: &[FdbEntry], mac: [u8; 6], now_ns: u64, ageing_ns: u64) -> Option<u32> {
    if !is_valid_unicast_mac(mac) {
        return None;
    }
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
        decreases entries@.len() - i,
    {
        let e = entries[i];
        if e.mac == mac {
            if !e.is_static && !e.is_local && now_ns >= e.updated_ns && (now_ns - e.updated_ns) > ageing_ns {
                return None;
            }
            return Some(e.port_ifindex);
        }
        i += 1;
    }
    None
}

pub fn fdb_gc(entries: &mut alloc::vec::Vec<FdbEntry>, now_ns: u64, ageing_ns: u64) {
    let mut kept = alloc::vec::Vec::new();
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
        decreases entries@.len() - i,
    {
        let e = entries[i];
        let expired = !e.is_static && !e.is_local && now_ns >= e.updated_ns && (now_ns - e.updated_ns) > ageing_ns;
        if !expired {
            kept.push(e);
        }
        i += 1;
    }
    *entries = kept;
}

// ---- Qdisc (pfifo_fast + fq_codel) -----------------------------------------------------

pub const TC_H_ROOT: u32 = 0xffff_ffff;
pub const TC_H_INGRESS: u32 = 0xffff_fff1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QdiscKind {
    Noqueue,
    PfifoFast,
    FqCodel,
    Tbf,
}

impl QdiscKind {
    pub fn kind_name(&self) -> &'static str {
        match self {
            QdiscKind::Noqueue => "noqueue",
            QdiscKind::PfifoFast => "pfifo_fast",
            QdiscKind::FqCodel => "fq_codel",
            QdiscKind::Tbf => "tbf",
        }
    }

    pub fn from_name_bytes(b: &[u8]) -> Option<QdiscKind> {
        if eq_bytes(b, b"noqueue") {
            Some(QdiscKind::Noqueue)
        } else if eq_bytes(b, b"pfifo_fast") {
            Some(QdiscKind::PfifoFast)
        } else if eq_bytes(b, b"fq_codel") {
            Some(QdiscKind::FqCodel)
        } else if eq_bytes(b, b"tbf") {
            Some(QdiscKind::Tbf)
        } else {
            None
        }
    }
}

pub fn pfifo_fast_band(tos: u8, priority: u32) -> (band: usize)
    ensures
        band < 3,
{
    if priority != 0 {
        let p = priority & 0x0f;
        if p == 6 || p == 4 {
            return 0;
        } else if p == 1 || p == 2 || p == 5 {
            return 2;
        }
        return 1;
    }
    // Linux prio2band mapping for IPTOS bits [1..4] -> bands 0 (best/interactive), 1 (normal), 2 (bulk)
    let t = (tos >> 1) & 0x0f;
    if t == 8 || t == 9 || t == 12 || t == 13 || t == 14 || t == 15 {
        0
    } else if t == 4 || t == 5 {
        2
    } else {
        1
    }
}

pub fn isqrt_u64(x: u64) -> (r: u64)
    ensures
        x >= 1 ==> r >= 1,
{
    if x == 0 {
        return 0;
    }
    let mut lo: u64 = 1;
    let mut hi: u64 = if x < 0xffff_ffffu64 { x } else { 0xffff_ffffu64 };
    let mut ans: u64 = 1;
    while lo <= hi
        invariant
            lo >= 1,
            ans >= 1,
            hi <= 0xffff_ffffu64,
        decreases hi as int - lo as int + 1,
    {
        let mid = lo + (hi - lo) / 2;
        proof {
            assert(mid * mid <= 0xffff_ffffu64 * 0xffff_ffffu64) by (nonlinear_arith)
                requires
                    mid <= 0xffff_ffffu64,
            ;
        }
        let sq = mid * mid;
        if sq <= x {
            ans = mid;
            lo = mid + 1;
        } else {
            if mid == 0 { break; }
            hi = mid - 1;
        }
    }
    ans
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodelState {
    pub first_above_ns: u64,
    pub drop_next_ns: u64,
    pub count: u32,
    pub dropping: bool,
}

impl CodelState {
    pub fn empty() -> Self {
        CodelState { first_above_ns: 0, drop_next_ns: 0, count: 0, dropping: false }
    }
}

pub fn codel_control_law(t_ns: u64, interval_ns: u64, count: u32) -> u64 {
    let c = if count == 0 { 1u64 } else { count as u64 };
    let root = isqrt_u64(c);
    let step = interval_ns / root;
    if t_ns <= u64::MAX - step { t_ns + step } else { u64::MAX }
}

pub fn codel_step(
    st: &mut CodelState,
    now_ns: u64,
    sojourn_ns: u64,
    target_ns: u64,
    interval_ns: u64,
    qlen: usize,
) -> bool {
    if sojourn_ns < target_ns || qlen <= 1 {
        st.first_above_ns = 0;
        st.dropping = false;
        return false;
    }
    let mut ok_to_drop = false;
    if st.first_above_ns == 0 {
        st.first_above_ns = if now_ns <= u64::MAX - interval_ns { now_ns + interval_ns } else { u64::MAX };
    } else if now_ns >= st.first_above_ns {
        ok_to_drop = true;
    }
    if st.dropping {
        if !ok_to_drop {
            st.dropping = false;
            return false;
        }
        if now_ns >= st.drop_next_ns {
            st.count = if st.count < u32::MAX { st.count + 1 } else { u32::MAX };
            st.drop_next_ns = codel_control_law(now_ns, interval_ns, st.count);
            return true;
        }
        return false;
    }
    if ok_to_drop {
        st.dropping = true;
        let two_int = if interval_ns <= u64::MAX / 2 { interval_ns * 2 } else { u64::MAX };
        let delta = if st.count > 1 && now_ns >= st.drop_next_ns && (now_ns - st.drop_next_ns) < two_int {
            st.count - 2
        } else {
            1
        };
        st.count = if delta > 0 { delta } else { 1 };
        st.drop_next_ns = codel_control_law(now_ns, interval_ns, st.count);
        return true;
    }
    false
}

pub fn fq_codel_flow_hash(pkt: &[u8], bins: usize) -> (bin: usize)
    requires
        bins > 0,
    ensures
        bin < bins,
{
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
    if pkt.len() >= 14 {
        let et = ((pkt[12] as u16) << 8) | (pkt[13] as u16);
        let l3 = &pkt[14..];
        let cap = if l3.len() > 48 { 48usize } else { l3.len() };
        let start = if et == 0x0800 && cap >= 20 {
            12usize
        } else if et == 0x86dd && cap >= 40 {
            8usize
        } else {
            0usize
        };
        let end = if et == 0x0800 && cap >= 24 {
            24usize
        } else if et == 0x86dd && cap >= 44 {
            44usize
        } else {
            cap
        };
        let mut i = start;
        while i < end
            invariant
                start <= i <= end <= cap <= l3@.len(),
            decreases end - i,
        {
            h = (h ^ (l3[i] as u64)).wrapping_mul(0x0100_0000_01b3u64);
            i += 1;
        }
    }
    let rem = h % (bins as u64);
    rem as usize
}

pub fn eq_bytes(a: &[u8], b: &[u8]) -> (ok: bool)
    ensures
        ok <==> (a@ =~= b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub fn default_conf4_bytes(name: &[u8]) -> i32 {
    if eq_bytes(name, b"accept_redirects")
        || eq_bytes(name, b"send_redirects")
        || eq_bytes(name, b"secure_redirects")
    {
        1
    } else {
        0
    }
}

pub fn default_conf6_bytes(name: &[u8]) -> i32 {
    if eq_bytes(name, b"accept_dad")
        || eq_bytes(name, b"accept_ra")
        || eq_bytes(name, b"dad_transmits")
        || eq_bytes(name, b"accept_redirects")
        || eq_bytes(name, b"autoconf")
    {
        1
    } else if eq_bytes(name, b"router_solicitations") {
        3
    } else if eq_bytes(name, b"hop_limit") {
        64
    } else if eq_bytes(name, b"mtu") {
        1500
    } else {
        0
    }
}

pub fn default_neigh_bytes(name: &[u8]) -> i32 {
    if eq_bytes(name, b"base_reachable_time_ms") {
        30000
    } else if eq_bytes(name, b"delay_first_probe_time") {
        5
    } else if eq_bytes(name, b"gc_stale_time") {
        60
    } else {
        0
    }
}

pub const FEAT_TSO: u32 = 1;
pub const FEAT_GSO: u32 = 2;
pub const FEAT_GRO: u32 = 4;
pub const FEAT_RXCSUM: u32 = 8;
pub const FEAT_TXCSUM: u32 = 16;
pub const FEAT_SG: u32 = 32;
pub const FEAT_RX_GRO_LIST: u32 = 64;
pub const FEAT_TX_GSO_LIST: u32 = 128;
pub const FEAT_RX_UDP_GRO_FWD: u32 = 256;
pub const FEAT_TX_UDP_SEG: u32 = 512;
pub const FEAT_TX_IPXIP4_SEG: u32 = 1024;
pub const DEFAULT_OFFLOAD_FLAGS: u32 = 0x3bu32 | FEAT_TX_GSO_LIST | FEAT_TX_UDP_SEG | FEAT_TX_IPXIP4_SEG;

pub fn validate_ifaddr4_scope(existing_scopes: &[u8], new_scope: u8) -> Result<(), i32> {
    let mut i: usize = 0;
    while i < existing_scopes.len()
        invariant i <= existing_scopes@.len(),
        decreases existing_scopes@.len() - i,
    {
        if existing_scopes[i] != new_scope {
            return Err(-22i32); // -EINVAL: ipv4: Invalid scope value
        }
        i += 1;
    }
    Ok(())
}

pub fn ipv6_prefix_matches(a: u128, b: u128, plen: u8) -> bool {
    if plen == 0 {
        return true;
    }
    let p = if plen > 128 { 128u8 } else { plen };
    let m = mask6(p);
    (a & m) == (b & m)
}

/// RFC 6724 / Linux `ipv6_addr_label()`: longest matching prefix (and matching ifindex when non-zero).
pub fn ipv6_addr_label_pick(labels: &[(u128, u8, u32, u32)], addr: u128, ifidx: u32) -> u32 {
    let mut best_label: u32 = 1u32;
    let mut best_plen: i16 = -1i16;
    let mut best_has_if: bool = false;
    let mut i: usize = 0;
    while i < labels.len()
        invariant i <= labels@.len(),
        decreases labels@.len() - i,
    {
        let (pfx, plen, dev_idx, lbl) = labels[i];
        if (dev_idx == 0u32 || dev_idx == ifidx) && ipv6_prefix_matches(pfx, addr, plen) {
            let pl = plen as i16;
            let has_if = dev_idx != 0u32;
            if pl > best_plen || (pl == best_plen && has_if && !best_has_if) {
                best_plen = pl;
                best_has_if = has_if;
                best_label = lbl;
            }
        }
        i += 1;
    }
    best_label
}

pub fn ethtool_feature_toggle(cur: u32, bit: u32, enable: bool) -> u32 {
    if enable { cur | bit } else { cur & !bit }
}

pub fn parse_u16_dec(b: &[u8]) -> Option<u16> {
    if b.is_empty() {
        return None;
    }
    let mut v: u32 = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant i <= b@.len(), v <= 65535u32,
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            return None;
        }
        v = v * 10u32 + ((c - b'0') as u32);
        if v > 65535u32 {
            return None;
        }
        i += 1;
    }
    #[verifier::truncate]
    let out = v as u16;
    Some(out)
}

pub fn parse_u16_range(s: &[u8]) -> Result<(u16, u16), i32> {
    let n = s.len();
    let mut i: usize = 0;
    while i < n && (s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n')
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let s1 = i;
    while i < n && s[i] >= b'0' && s[i] <= b'9'
        invariant s1 <= i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let lo = parse_u16_dec(&s[s1..i]).ok_or(-22i32)?;
    while i < n && (s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n')
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let s2 = i;
    while i < n && s[i] >= b'0' && s[i] <= b'9'
        invariant s2 <= i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let hi = parse_u16_dec(&s[s2..i]).ok_or(-22i32)?;
    while i < n && (s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n')
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    if i != n || lo == 0u16 || lo > hi {
        return Err(-22i32);
    }
    Ok((lo, hi))
}

pub fn parse_reserved_ports_spec(s: &[u8]) -> Result<Vec<(u16, u16)>, i32> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    let n = s.len();
    while i < n && (s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n')
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    if i == n {
        return Ok(out);
    }
    while i < n
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        let old_i = i;
        while i < n && (s[i] == b',' || s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n')
            invariant old_i <= i <= n == s@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i >= n {
            break;
        }
        let start = i;
        while i < n && s[i] != b',' && s[i] != b' ' && s[i] != b'\t' && s[i] != b'\n'
            invariant old_i <= start <= i <= n == s@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i == old_i {
            i += 1;
            continue;
        }
        let tok = &s[start..i];
        if !tok.is_empty() {
            let mut dash: Option<usize> = None;
            let mut k: usize = 0;
            while k < tok.len()
                invariant k <= tok@.len(), dash.is_some() ==> dash.unwrap() < tok@.len(),
                decreases tok@.len() - k,
            {
                if tok[k] == b'-' {
                    dash = Some(k);
                    break;
                }
                k += 1;
            }
            match dash {
                Some(dp) => {
                    let lo = parse_u16_dec(&tok[..dp]).ok_or(-22i32)?;
                    let hi = parse_u16_dec(&tok[dp + 1..]).ok_or(-22i32)?;
                    if lo > hi { return Err(-22i32); }
                    out.push((lo, hi));
                }
                None => {
                    let p = parse_u16_dec(tok).ok_or(-22i32)?;
                    out.push((p, p));
                }
            }
        }
        while i < n && (s[i] == b',' || s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n')
            invariant old_i < i <= n == s@.len(),
            decreases n - i,
        {
            i += 1;
        }
    }
    Ok(out)
}

pub fn port_in_ranges(port: u16, ranges: &[(u16, u16)]) -> bool {
    let mut i: usize = 0;
    while i < ranges.len()
        invariant i <= ranges@.len(),
        decreases ranges@.len() - i,
    {
        let (lo, hi) = ranges[i];
        if port >= lo && port <= hi {
            return true;
        }
        i += 1;
    }
    false
}

/// Validates integer sysctl writes against exact Linux min/max bounds (`-EINVAL` = -22, `-ENOENT` = -2).
pub fn sysctl_net_bounds_check(is_v6: bool, key: &[u8], val: i32, extra_max: i32, is_init: bool) -> Result<i32, i32> {
    if !is_v6 {
        if eq_bytes(key, b"ip_default_ttl") {
            if val < 1 || val > 255 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ip_dynaddr") || eq_bytes(key, b"ip_forward_use_pmtu")
            || eq_bytes(key, b"ip_forward_update_priority") || eq_bytes(key, b"ip_nonlocal_bind")
            || eq_bytes(key, b"ip_autobind_reuse") || eq_bytes(key, b"ip_early_demux")
            || eq_bytes(key, b"tcp_early_demux") || eq_bytes(key, b"udp_early_demux")
            || eq_bytes(key, b"fwmark_reflect") || eq_bytes(key, b"tcp_backlog_ack_defer")
            || eq_bytes(key, b"tcp_shrink_window") || eq_bytes(key, b"tcp_plb_enabled")
            || eq_bytes(key, b"igmp_link_local_mcast_reports") || eq_bytes(key, b"icmp_echo_enable_probe")
        {
            if val < 0 || val > 1 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ip_no_pmtu_disc") {
            if val < 0 || val > 3 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"fib_notify_on_flag_change") {
            if val < 0 || val > 2 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_syn_retries") {
            if val < 1 || val > 127 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_syn_linear_timeouts") {
            if val < 0 || val > 127 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_synack_retries") || eq_bytes(key, b"tcp_retries1")
            || eq_bytes(key, b"tcp_retries2") || eq_bytes(key, b"tcp_orphan_retries")
            || eq_bytes(key, b"tcp_keepalive_probes") || eq_bytes(key, b"tcp_comp_sack_nr")
            || eq_bytes(key, b"tcp_plb_suspend_rto_sec")
        {
            if val < 0 || val > 255 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_tw_reuse") {
            if val < 0 || val > 2 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_tw_reuse_delay") {
            if val < 0 || val > 60000 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_adv_win_scale") {
            if val < -31 || val > 31 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_app_win") || eq_bytes(key, b"tcp_plb_idle_rehash_rounds")
            || eq_bytes(key, b"tcp_plb_rehash_rounds")
        {
            if val < 0 || val > 31 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_min_snd_mss") || eq_bytes(key, b"tcp_mtu_probe_floor") {
            if val < 48 || val > 65535 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_probe_interval") {
            if val < 0 || val > 17_179_869 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_rto_max_ms") {
            if val < 1000 || val > 120_000 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_rto_min_us") {
            if val < 1 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_min_rtt_wlen") {
            if val < 0 || val > 86_400 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_ecn") {
            if val < 0 || val > 5 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_ecn_option") {
            if val < 0 || val > 3 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_early_retrans") {
            if val < 0 || val > 4 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_recovery") || eq_bytes(key, b"tcp_invalid_ratelimit")
            || eq_bytes(key, b"tcp_keepalive_time") || eq_bytes(key, b"tcp_keepalive_intvl")
            || eq_bytes(key, b"udp_rmem_min") || eq_bytes(key, b"udp_wmem_min")
            || eq_bytes(key, b"tcp_fastopen_blackhole_timeout_sec") || eq_bytes(key, b"tcp_max_reordering")
            || eq_bytes(key, b"ipfrag_max_dist") || eq_bytes(key, b"tcp_fin_timeout")
            || eq_bytes(key, b"tcp_max_tw_buckets")
        {
            if val < 0 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_reordering") {
            if val < 0 || val > extra_max { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_pacing_ss_ratio") || eq_bytes(key, b"tcp_pacing_ca_ratio")
            || eq_bytes(key, b"tcp_comp_sack_rtt_percent")
        {
            if val < 0 || val > 1000 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_plb_cong_thresh") {
            if val < 0 || val > 256 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_pingpong_thresh") {
            if val < 1 || val > 255 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ip_unprivileged_port_start") {
            if val < 0 || val > 65535 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_child_ehash_entries") {
            if val < 0 || val > 16_777_216 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"udp_child_hash_entries") {
            if val < 0 || val > 65_536 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ipfrag_time") {
            if val < 1 || val > 8_589_934 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ipfrag_secret_interval") {
            if !is_init { return Err(-2i32); }
            if val < 0 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"tcp_low_latency") {
            if !is_init { return Err(-2i32); }
            if val < 0 || val > 1 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"fib_sync_mem") {
            if !is_init { return Err(-2i32); }
            if val < 65536 || val > 67_108_864 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"inet_peer_minttl") || eq_bytes(key, b"inet_peer_maxttl")
            || eq_bytes(key, b"inet_peer_threshold") || eq_bytes(key, b"tcp_max_orphans")
        {
            if !is_init { return Err(-2i32); }
            if val < 0 { return Err(-22i32); }
            return Ok(val);
        }
    } else {
        if eq_bytes(key, b"bindv6only") {
            if val < 0 || val > 255 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"auto_flowlabels") || eq_bytes(key, b"fib_multipath_hash_policy") {
            if val < 0 || val > 3 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"flowlabel_reflect") {
            if val < 0 || val > 7 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"fib_multipath_hash_fields") {
            if val < 1 || val > 0xfff { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"fib_notify_on_flag_change") {
            if val < 0 || val > 2 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ioam6_id") {
            if val < 0 || val > 16_777_215 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"idgen_delay") {
            if val < 0 || val > 2_147_483 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"idgen_retries") || eq_bytes(key, b"max_dst_opts_number")
            || eq_bytes(key, b"max_hbh_length")
        {
            if val < 0 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"seg6_flowlabel") {
            if val < -1 || val > 1 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"flowlabel_state_ranges") || eq_bytes(key, b"flowlabel_consistency")
            || eq_bytes(key, b"anycast_src_echo_reply") || eq_bytes(key, b"fwmark_reflect")
            || eq_bytes(key, b"ip_nonlocal_bind")
        {
            if val < 0 || val > 1 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ip6frag_time") {
            if val < 1 || val > 8_589_934 { return Err(-22i32); }
            return Ok(val);
        } else if eq_bytes(key, b"ip6frag_secret_interval") {
            if !is_init { return Err(-2i32); }
            if val < 0 { return Err(-22i32); }
            return Ok(val);
        }
    }
    Err(-2i32)
}

fn parse_u32_dec(b: &[u8]) -> Option<u32> {
    if b.is_empty() {
        return None;
    }
    let mut v: u64 = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant i <= b@.len(), v <= 4294967295u64,
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            return None;
        }
        v = v * 10u64 + ((c - b'0') as u64);
        if v > 4294967295u64 {
            return None;
        }
        i += 1;
    }
    #[verifier::truncate]
    let out = v as u32;
    Some(out)
}

pub fn parse_ping_group_range(s: &[u8]) -> Option<(u32, u32)> {
    let n = s.len();
    let mut i: usize = 0;
    while i < n && (s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n' || s[i] == b'\r')
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let s1 = i;
    while i < n && s[i] >= b'0' && s[i] <= b'9'
        invariant s1 <= i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let lo = parse_u32_dec(&s[s1..i])?;
    while i < n && (s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n' || s[i] == b'\r')
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let s2 = i;
    while i < n && s[i] >= b'0' && s[i] <= b'9'
        invariant s2 <= i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    let hi = parse_u32_dec(&s[s2..i])?;
    while i < n && (s[i] == b' ' || s[i] == b'\t' || s[i] == b'\n' || s[i] == b'\r')
        invariant i <= n == s@.len(),
        decreases n - i,
    {
        i += 1;
    }
    if i != n {
        return None;
    }
    Some((lo, hi))
}

pub fn parse_ioam6_wide(s: &[u8]) -> Option<u64> {
    let n = s.len();
    let mut lo: usize = 0;
    while lo < n && (s[lo] == b' ' || s[lo] == b'\t' || s[lo] == b'\n' || s[lo] == b'\r')
        invariant lo <= n == s@.len(),
        decreases n - lo,
    {
        lo += 1;
    }
    let mut hi: usize = n;
    while hi > lo && (s[hi - 1] == b' ' || s[hi - 1] == b'\t' || s[hi - 1] == b'\n' || s[hi - 1] == b'\r')
        invariant lo <= hi <= n == s@.len(),
        decreases hi - lo,
    {
        hi -= 1;
    }
    if lo == hi {
        return None;
    }
    let mut v: u64 = 0;
    let mut i: usize = lo;
    while i < hi
        invariant lo <= i <= hi <= n == s@.len(), v <= 72057594037927935u64,
        decreases hi - i,
    {
        let c = s[i];
        if c < b'0' || c > b'9' {
            return None;
        }
        let d = (c - b'0') as u64;
        if v > (72057594037927935u64 - d) / 10u64 {
            return None;
        }
        v = v * 10u64 + d;
        i += 1;
    }
    Some(v)
}

} // verus!
