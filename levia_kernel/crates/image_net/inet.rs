// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO inet protocol core extracted from `image/src/net/inet.rs`.
use alloc::vec;
use alloc::vec::Vec;
use crate::sock::{AF_INET, AF_INET6};
use vfs::errno::*;
use super::sock::{EADDRINUSE, EAFNOSUPPORT_, ENOBUFS};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const IPPROTO_IP: u32 = 0;
pub const IPPROTO_TCP: u32 = 6;
pub const IPPROTO_UDP: u32 = 17;
pub const IPPROTO_IPV6: u32 = 41;
pub const IPPROTO_ICMPV6: u32 = 58;
pub const IPPROTO_UDPLITE: u32 = 136;
pub const SOL_IP: u32 = 0;
pub const SOL_IPV6: u32 = 41;

pub type Addr = u128;

/// ip_local_port_range, as /proc/sys/net/ipv4/ip_local_port_range says.
pub const EPHEMERAL: (u16, u16) = (32768, 60999);

pub open spec fn spec_v4(a: u32) -> Addr {
    (0xffffu128 << 32u128) | (a as u128)
}

pub open spec fn spec_is_v4(a: Addr) -> bool {
    (a >> 32u128) == 0xffffu128
}

pub open spec fn spec_v4_of(a: Addr) -> u32 {
    a as u32
}

pub open spec fn spec_is_any(a: Addr) -> bool {
    a == 0u128 || a == spec_v4(0u32)
}

pub open spec fn spec_covers(addr: Addr, family: u16, v6only: bool) -> (bool, bool) {
    if !spec_is_any(addr) {
        (spec_is_v4(addr), !spec_is_v4(addr))
    } else if family == AF_INET {
        (true, false)
    } else {
        (!v6only, true)
    }
}

pub open spec fn spec_be16(b0: u8, b1: u8) -> u16 {
    (((b0 as u16) << 8u16) | (b1 as u16))
}

pub open spec fn spec_le16(b0: u8, b1: u8) -> u16 {
    ((b0 as u16) | ((b1 as u16) << 8u16))
}

pub open spec fn spec_be32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (((b0 as u32) << 24u32) | ((b1 as u32) << 16u32) | ((b2 as u32) << 8u32) | (b3 as u32))
}

pub open spec fn spec_le32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32))
}

pub open spec fn spec_be128(b: Seq<u8>, off: int) -> u128 {
    let w0 = spec_be32(b[off], b[off + 1], b[off + 2], b[off + 3]) as u128;
    let w1 = spec_be32(b[off + 4], b[off + 5], b[off + 6], b[off + 7]) as u128;
    let w2 = spec_be32(b[off + 8], b[off + 9], b[off + 10], b[off + 11]) as u128;
    let w3 = spec_be32(b[off + 12], b[off + 13], b[off + 14], b[off + 15]) as u128;
    (w0 << 96u128) | (w1 << 64u128) | (w2 << 32u128) | w3
}

fn get_be16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        res == spec_be16(b@[off as int], b@[off + 1]),
{
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

fn get_le16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        res == spec_le16(b@[off as int], b@[off + 1]),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

fn get_be32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        res == spec_be32(b@[off as int], b@[off + 1], b@[off + 2], b@[off + 3]),
{
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

fn get_le32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        res == spec_le32(b@[off as int], b@[off + 1], b@[off + 2], b@[off + 3]),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn get_be128(b: &[u8], off: usize) -> (res: u128)
    requires
        off + 16 <= b@.len(),
    ensures
        res == spec_be128(b@, off as int),
{
    let _blen = b.len();
    let w0 = get_be32(b, off) as u128;
    let w1 = get_be32(b, off + 4) as u128;
    let w2 = get_be32(b, off + 8) as u128;
    let w3 = get_be32(b, off + 12) as u128;
    (w0 << 96) | (w1 << 64) | (w2 << 32) | w3
}

pub const fn v4(a: u32) -> (res: Addr)
    ensures
        res == spec_v4(a),
        spec_is_v4(res),
        #[verifier::truncate] (res as u32) == a,
{
    let res = (0xffffu128 << 32u128) | (a as u128);
    proof {
        let a128 = a as u128;
        assert((res >> 32u128) == 0xffffu128 && (res as u32) == a) by (bit_vector)
            requires
                a128 <= 0xffff_ffffu128,
                res == (((0xffffu128 << 32u128) | a128)),
                a == (a128 as u32);
    }
    res
}

pub fn is_v4(a: Addr) -> (ok: bool)
    ensures
        ok == spec_is_v4(a),
{
    (a >> 32) == 0xffff
}

pub fn v4_of(a: Addr) -> (res: u32)
    ensures
        res == spec_v4_of(a),
{
    #[verifier::truncate]
    let res = a as u32;
    res
}

/// INADDR_ANY or in6addr_any.
pub fn is_any(a: Addr) -> (ok: bool)
    ensures
        ok == spec_is_any(a),
{
    a == 0 || a == v4(0)
}

pub fn is_multicast(a: Addr) -> (ok: bool)
    ensures
        spec_is_v4(a) ==> (ok <==> ((spec_v4_of(a) >> 28u32) == 0xeu32)),
        !spec_is_v4(a) ==> (ok <==> ((a >> 120u128) == 0xffu128)),
{
    if is_v4(a) {
        (v4_of(a) >> 28) == 0xe
    } else {
        (a >> 120) == 0xff
    }
}

/// A socket's unbound address.
pub fn any_for(family: u16) -> (res: Addr)
    ensures
        spec_is_any(res),
        family == AF_INET ==> spec_is_v4(res) && res == spec_v4(0u32),
        family != AF_INET ==> res == 0u128,
{
    if family == AF_INET { v4(0) } else { 0 }
}

pub fn family_of(a: &[u8]) -> (fam: u16)
    ensures
        a@.len() < 2 ==> fam == 0u16,
        a@.len() >= 2 ==> fam == spec_le16(a@[0], a@[1]),
{
    if a.len() >= 2 { get_le16(a, 0) } else { 0 }
}

/// Parse a sockaddr_in: (address, port), host order.
pub fn parse(a: &[u8]) -> (res: Result<(u32, u16), i32>)
    ensures
        res.is_ok() ==> a@.len() >= 16,
        res.is_ok() ==> (spec_le16(a@[0], a@[1]) == AF_INET || spec_le16(a@[0], a@[1]) == 0u16),
        res.is_ok() ==> res.unwrap() == (
            spec_be32(a@[4], a@[5], a@[6], a@[7]),
            spec_be16(a@[2], a@[3])
        ),
        a@.len() < 16 ==> res.is_err() && res.unwrap_err() == EINVAL,
{
    if a.len() < 16 {
        return Err(EINVAL);
    }
    let fam = get_le16(a, 0);
    if fam != AF_INET && fam != 0 {
        return Err(EAFNOSUPPORT_);
    }
    Ok((get_be32(a, 4), get_be16(a, 2)))
}

/// Parse a sockaddr_in6 (SIN6_LEN_RFC2133 = 24 bytes at least): address,
/// port and scope id.
pub fn parse6(a: &[u8]) -> (res: Result<(Addr, u16, u32), i32>)
    ensures
        res.is_ok() ==> a@.len() >= 24,
        res.is_ok() ==> spec_le16(a@[0], a@[1]) == AF_INET6,
        res.is_ok() ==> ({
            let (addr, port, scope) = res.unwrap();
            addr == spec_be128(a@, 8)
                && port == spec_be16(a@[2], a@[3])
                && (a@.len() < 28 ==> scope == 0u32)
                && (a@.len() >= 28 ==> scope == spec_le32(a@[24], a@[25], a@[26], a@[27]))
        }),
        a@.len() < 24 ==> res.is_err() && res.unwrap_err() == EINVAL,
{
    if a.len() < 24 {
        return Err(EINVAL);
    }
    if family_of(a) != AF_INET6 {
        return Err(EAFNOSUPPORT_);
    }
    let addr = get_be128(a, 8);
    let port = get_be16(a, 2);
    let scope = if a.len() >= 28 { get_le32(a, 24) } else { 0 };
    Ok((addr, port, scope))
}

pub fn sockaddr(ip: u32, port: u16) -> (v: Vec<u8>)
    ensures
        v@.len() == 16,
        spec_le16(v@[0], v@[1]) == AF_INET,
        spec_be16(v@[2], v@[3]) == port,
        spec_be32(v@[4], v@[5], v@[6], v@[7]) == ip,
{
    let mut v = vec![0u8; 16];
    #[verifier::truncate]
    let f0 = (AF_INET & 0xff) as u8;
    #[verifier::truncate]
    let f1 = (AF_INET >> 8) as u8;
    #[verifier::truncate]
    let p0 = (port >> 8) as u8;
    #[verifier::truncate]
    let p1 = (port & 0xff) as u8;
    #[verifier::truncate]
    let i0 = (ip >> 24) as u8;
    #[verifier::truncate]
    let i1 = ((ip >> 16) & 0xff) as u8;
    #[verifier::truncate]
    let i2 = ((ip >> 8) & 0xff) as u8;
    #[verifier::truncate]
    let i3 = (ip & 0xff) as u8;
    v[0] = f0;
    v[1] = f1;
    v[2] = p0;
    v[3] = p1;
    v[4] = i0;
    v[5] = i1;
    v[6] = i2;
    v[7] = i3;
    proof {
        assert(spec_le16(f0, f1) == AF_INET) by (bit_vector)
            requires f0 == ((AF_INET & 0xffu16) as u8), f1 == ((AF_INET >> 8u16) as u8);
        assert(spec_be16(p0, p1) == port) by (bit_vector)
            requires p0 == ((port >> 8u16) as u8), p1 == ((port & 0xffu16) as u8);
        assert(spec_be32(i0, i1, i2, i3) == ip) by (bit_vector)
            requires
                i0 == ((ip >> 24u32) as u8),
                i1 == (((ip >> 16u32) & 0xffu32) as u8),
                i2 == (((ip >> 8u32) & 0xffu32) as u8),
                i3 == ((ip & 0xffu32) as u8);
    }
    v
}

pub fn sockaddr6(a: Addr, port: u16, scope: u32) -> (v: Vec<u8>)
    ensures
        v@.len() == 28,
        spec_le16(v@[0], v@[1]) == AF_INET6,
        spec_be16(v@[2], v@[3]) == port,
        spec_be128(v@, 8) == a,
        spec_le32(v@[24], v@[25], v@[26], v@[27]) == scope,
{
    let mut v = vec![0u8; 28];
    #[verifier::truncate]
    let f0 = (AF_INET6 & 0xff) as u8;
    #[verifier::truncate]
    let f1 = (AF_INET6 >> 8) as u8;
    #[verifier::truncate]
    let p0 = (port >> 8) as u8;
    #[verifier::truncate]
    let p1 = (port & 0xff) as u8;
    v[0] = f0;
    v[1] = f1;
    v[2] = p0;
    v[3] = p1;
    #[verifier::truncate] let b8 = ((a >> 120u128) & 0xffu128) as u8;
    #[verifier::truncate] let b9 = ((a >> 112u128) & 0xffu128) as u8;
    #[verifier::truncate] let b10 = ((a >> 104u128) & 0xffu128) as u8;
    #[verifier::truncate] let b11 = ((a >> 96u128) & 0xffu128) as u8;
    #[verifier::truncate] let b12 = ((a >> 88u128) & 0xffu128) as u8;
    #[verifier::truncate] let b13 = ((a >> 80u128) & 0xffu128) as u8;
    #[verifier::truncate] let b14 = ((a >> 72u128) & 0xffu128) as u8;
    #[verifier::truncate] let b15 = ((a >> 64u128) & 0xffu128) as u8;
    #[verifier::truncate] let b16 = ((a >> 56u128) & 0xffu128) as u8;
    #[verifier::truncate] let b17 = ((a >> 48u128) & 0xffu128) as u8;
    #[verifier::truncate] let b18 = ((a >> 40u128) & 0xffu128) as u8;
    #[verifier::truncate] let b19 = ((a >> 32u128) & 0xffu128) as u8;
    #[verifier::truncate] let b20 = ((a >> 24u128) & 0xffu128) as u8;
    #[verifier::truncate] let b21 = ((a >> 16u128) & 0xffu128) as u8;
    #[verifier::truncate] let b22 = ((a >> 8u128) & 0xffu128) as u8;
    #[verifier::truncate] let b23 = (a & 0xffu128) as u8;
    v[8] = b8; v[9] = b9; v[10] = b10; v[11] = b11;
    v[12] = b12; v[13] = b13; v[14] = b14; v[15] = b15;
    v[16] = b16; v[17] = b17; v[18] = b18; v[19] = b19;
    v[20] = b20; v[21] = b21; v[22] = b22; v[23] = b23;
    #[verifier::truncate]
    let s0 = (scope & 0xff) as u8;
    #[verifier::truncate]
    let s1 = ((scope >> 8) & 0xff) as u8;
    #[verifier::truncate]
    let s2 = ((scope >> 16) & 0xff) as u8;
    #[verifier::truncate]
    let s3 = (scope >> 24) as u8;
    v[24] = s0;
    v[25] = s1;
    v[26] = s2;
    v[27] = s3;
    proof {
        assert(spec_le16(f0, f1) == AF_INET6) by (bit_vector)
            requires f0 == ((AF_INET6 & 0xffu16) as u8), f1 == ((AF_INET6 >> 8u16) as u8);
        assert(spec_be16(p0, p1) == port) by (bit_vector)
            requires p0 == ((port >> 8u16) as u8), p1 == ((port & 0xffu16) as u8);
        assert(spec_le32(s0, s1, s2, s3) == scope) by (bit_vector)
            requires
                s0 == ((scope & 0xffu32) as u8),
                s1 == (((scope >> 8u32) & 0xffu32) as u8),
                s2 == (((scope >> 16u32) & 0xffu32) as u8),
                s3 == ((scope >> 24u32) as u8);
        assert(
            ((((b8 as u32) << 24u32) | ((b9 as u32) << 16u32) | ((b10 as u32) << 8u32) | (b11 as u32)) as u128) << 96u128
                | (((((b12 as u32) << 24u32) | ((b13 as u32) << 16u32) | ((b14 as u32) << 8u32) | (b15 as u32)) as u128) << 64u128)
                | (((((b16 as u32) << 24u32) | ((b17 as u32) << 16u32) | ((b18 as u32) << 8u32) | (b19 as u32)) as u128) << 32u128)
                | ((((b20 as u32) << 24u32) | ((b21 as u32) << 16u32) | ((b22 as u32) << 8u32) | (b23 as u32)) as u128)
                == a
        ) by (bit_vector)
            requires
                b8 == (((a >> 120u128) & 0xffu128) as u8),
                b9 == (((a >> 112u128) & 0xffu128) as u8),
                b10 == (((a >> 104u128) & 0xffu128) as u8),
                b11 == (((a >> 96u128) & 0xffu128) as u8),
                b12 == (((a >> 88u128) & 0xffu128) as u8),
                b13 == (((a >> 80u128) & 0xffu128) as u8),
                b14 == (((a >> 72u128) & 0xffu128) as u8),
                b15 == (((a >> 64u128) & 0xffu128) as u8),
                b16 == (((a >> 56u128) & 0xffu128) as u8),
                b17 == (((a >> 48u128) & 0xffu128) as u8),
                b18 == (((a >> 40u128) & 0xffu128) as u8),
                b19 == (((a >> 32u128) & 0xffu128) as u8),
                b20 == (((a >> 24u128) & 0xffu128) as u8),
                b21 == (((a >> 16u128) & 0xffu128) as u8),
                b22 == (((a >> 8u128) & 0xffu128) as u8),
                b23 == ((a & 0xffu128) as u8);
    }
    v
}

/// The address as a socket of `family` names it.
pub fn sockaddr_for(family: u16, a: Addr, port: u16) -> (v: Vec<u8>)
    ensures
        family == AF_INET ==> v@.len() == 16,
        family != AF_INET ==> v@.len() == 28,
{
    if family == AF_INET { sockaddr(v4_of(a), port) } else { sockaddr6(a, port, 0) }
}

/// The families a binding takes packets for: (IPv4, IPv6).
fn covers(addr: Addr, family: u16, v6only: bool) -> (res: (bool, bool))
    ensures
        res == spec_covers(addr, family, v6only),
{
    if !is_any(addr) { return (is_v4(addr), !is_v4(addr)); }
    if family == AF_INET { (true, false) } else { (!v6only, true) }
}

/// Does a socket bound to `addr` (of `family`, IPV6_V6ONLY or not) take a
/// packet for `dst`?
pub fn accepts(addr: Addr, family: u16, v6only: bool, dst: Addr) -> (ok: bool)
    ensures
        !spec_is_any(addr) ==> (ok <==> addr == dst),
        spec_is_any(addr) && spec_is_v4(dst) ==> (ok <==> spec_covers(addr, family, v6only).0),
        spec_is_any(addr) && !spec_is_v4(dst) ==> (ok <==> spec_covers(addr, family, v6only).1),
{
    if !is_any(addr) { return addr == dst; }
    let (c4, c6) = covers(addr, family, v6only);
    if is_v4(dst) { c4 } else { c6 }
}

/// inet_bind_conflict(): do two bindings of one port overlap?
pub fn overlap(a: (Addr, u16, bool), b: (Addr, u16, bool)) -> (ok: bool)
    ensures
        (!spec_is_any(a.0) && !spec_is_any(b.0)) ==> (ok <==> a.0 == b.0),
{
    let (a4, a6) = covers(a.0, a.1, a.2);
    let (b4, b6) = covers(b.0, b.1, b.2);
    match (is_any(a.0), is_any(b.0)) {
        (false, false) => a.0 == b.0,
        (false, true) => if is_v4(a.0) { b4 } else { b6 },
        (true, false) => if is_v4(b.0) { a4 } else { a6 },
        (true, true) => (a4 && b4) || (a6 && b6),
    }
}

pub fn parse_sa_v4(sa: &[u8]) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> sa@.len() >= 16 && spec_le16(sa@[0], sa@[1]) == AF_INET,
        res.is_ok() ==> res.unwrap() == spec_be32(sa@[4], sa@[5], sa@[6], sa@[7]),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sa.len() < 16 || get_le16(sa, 0) != AF_INET { return Err(EINVAL); }
    Ok(get_be32(sa, 4))
}

pub fn parse_sa_v6(sa: &[u8]) -> (res: Result<u128, i32>)
    ensures
        res.is_ok() ==> sa@.len() >= 24 && spec_le16(sa@[0], sa@[1]) == AF_INET6,
        res.is_ok() ==> res.unwrap() == spec_be128(sa@, 8),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sa.len() < 24 || get_le16(sa, 0) != AF_INET6 { return Err(EINVAL); }
    Ok(get_be128(sa, 8))
}

pub fn ephemeral_port_at(seq: u32) -> (p: u16)
    ensures
        EPHEMERAL.0 <= p && p <= EPHEMERAL.1,
{
    let span = (EPHEMERAL.1 - EPHEMERAL.0 + 1) as u32;
    let off = (seq % span) as u16;
    EPHEMERAL.0 + off
}

pub fn clamp_max_limit(v: i32) -> (res: usize)
    ensures
        v <= 0i32 ==> res == 0usize,
        v > 0i32 ==> res == v as usize,
{
    if v <= 0 { 0 } else { v as usize }
}

pub fn can_join_mcast4(groups: &[(u32, u32)], g: u32, dev: u32, max_memb: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() ==> groups@.len() < max_memb,
        res.is_ok() ==> forall|k: int| 0 <= k < groups@.len() ==> groups@[k] != (g, dev),
        groups@.len() >= max_memb ==> res.is_err(),
{
    let mut i: usize = 0;
    while i < groups.len()
        invariant
            0 <= i <= groups@.len(),
            forall|k: int| 0 <= k < i ==> groups@[k] != (g, dev),
        decreases groups@.len() - i,
    {
        if groups[i].0 == g && groups[i].1 == dev {
            return Err(EADDRINUSE);
        }
        i += 1;
    }
    if groups.len() >= max_memb {
        return Err(ENOBUFS);
    }
    Ok(())
}

pub fn can_join_mcast6(groups: &[(u128, u32)], g: u128, dev: u32, max_memb: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() ==> groups@.len() < max_memb,
        res.is_ok() ==> forall|k: int| 0 <= k < groups@.len() ==> groups@[k] != (g, dev),
        groups@.len() >= max_memb ==> res.is_err(),
{
    let mut i: usize = 0;
    while i < groups.len()
        invariant
            0 <= i <= groups@.len(),
            forall|k: int| 0 <= k < i ==> groups@[k] != (g, dev),
        decreases groups@.len() - i,
    {
        if groups[i].0 == g && groups[i].1 == dev {
            return Err(EADDRINUSE);
        }
        i += 1;
    }
    if groups.len() >= max_memb {
        return Err(ENOBUFS);
    }
    Ok(())
}

pub fn validate_msfilter_bounds(
    vlen: usize,
    hdr_size: usize,
    entry_size: usize,
    fmode: u32,
    numsrc: usize,
    max_msf: usize,
) -> (res: Result<(), i32>)
    requires
        entry_size > 0,
        vlen >= hdr_size,
    ensures
        res.is_ok() ==> fmode <= 1u32 && numsrc <= max_msf && hdr_size + numsrc * entry_size <= vlen,
{
    if fmode > 1 {
        return Err(EINVAL);
    }
    let payload = match numsrc.checked_mul(entry_size) {
        Some(p) => p,
        None => return Err(EINVAL),
    };
    let need = match hdr_size.checked_add(payload) {
        Some(n) => n,
        None => return Err(EINVAL),
    };
    if vlen < need {
        return Err(EINVAL);
    }
    if numsrc > max_msf {
        return Err(ENOBUFS);
    }
    proof {
        assert(numsrc * entry_size == payload) by (nonlinear_arith)
            requires payload == numsrc * entry_size;
    }
    Ok(())
}

/// seg6_validate_srh() (not reduced): a type 4 routing header whose
/// length, segment counts and trailing TLVs agree with `len`.
pub fn seg6_valid(h: &[u8], len: usize) -> (ok: bool)
    ensures
        ok ==> len >= 8 && h@.len() >= 8 && len <= h@.len(),
        ok ==> h@[2] == 4u8,
{
    if len < 8 || h.len() < len || h[2] != 4 {
        return false;
    }
    if ((h[1] as usize + 1) << 3) != len {
        return false;
    }
    let segments_left = h[3] as i32;
    let first = h[4] as i32;
    if segments_left > first {
        return false;
    }
    let max_last_entry = ((h[1] as i32) / 2) - 1;
    if first > max_last_entry || segments_left > first + 1 {
        return false;
    }
    let mut off = 8usize + (((first as usize) + 1usize) * 16usize);
    if off > len {
        return false;
    }
    let mut trailing = len - off;
    while trailing > 0
        invariant
            off <= len <= h@.len(),
            trailing == len - off,
        decreases trailing,
    {
        if trailing < 2 {
            return false;
        }
        let tlv_len = 2usize + (h[off + 1] as usize);
        if trailing < tlv_len {
            return false;
        }
        trailing -= tlv_len;
        off += tlv_len;
    }
    true
}

pub fn flag_slot(bit: u32) -> (res: Option<(usize, u64)>)
    ensures
        res.is_some() <==> bit < 128u32,
        res.is_some() ==> res.unwrap().0 < 2usize && res.unwrap().1 != 0u64,
{
    if bit >= 128 {
        return None;
    }
    let w = (bit / 64) as usize;
    let sh = (bit % 64) as u64;
    let m = 1u64 << sh;
    proof {
        assert((1u64 << sh) != 0u64) by (bit_vector)
            requires sh < 64u64;
    }
    Some((w, m))
}

pub fn sin_bytes(ip: u32) -> [u8; 16] {
    let mut v = [0u8; 16];
    #[verifier::truncate] let f0 = (AF_INET & 0xff) as u8;
    #[verifier::truncate] let f1 = ((AF_INET >> 8) & 0xff) as u8;
    v[0] = f0;
    v[1] = f1;
    #[verifier::truncate] let b0 = ((ip >> 24) & 0xff) as u8;
    #[verifier::truncate] let b1 = ((ip >> 16) & 0xff) as u8;
    #[verifier::truncate] let b2 = ((ip >> 8) & 0xff) as u8;
    #[verifier::truncate] let b3 = (ip & 0xff) as u8;
    v[4] = b0; v[5] = b1; v[6] = b2; v[7] = b3;
    v
}

} // verus!
