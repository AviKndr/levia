// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO udp protocol core extracted from `image/src/net/udp.rs`.
use alloc::vec::Vec;
use crate::ip;
use crate::sock::ENETUNREACH;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

/// The most a datagram carries: 65535 less the headers (IPv4's 20, and 8).
pub const MAX4: usize = 65507;
pub const MAX6: usize = 65527;

pub fn udp_max_payload(is_v4: bool) -> (max_len: usize)
    ensures
        max_len <= 65527,
{
    if is_v4 { MAX4 } else { MAX6 }
}

fn udp_be16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
{
    let _len = b.len();
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

pub fn udplite_send_cov(send_cscov: u16, pkt_len: usize) -> (res: (u16, usize))
    requires
        8 <= pkt_len && pkt_len <= 65535,
    ensures
        ({
            let (field, csum_len) = res;
            8 <= csum_len && csum_len <= pkt_len
                && (send_cscov == 0 ==> (field == 0 && csum_len == pkt_len))
                && (send_cscov != 0 ==> ((field as usize) == csum_len))
        }),
{
    if send_cscov == 0 {
        (0u16, pkt_len)
    } else {
        let sc = send_cscov as usize;
        let capped = if sc < pkt_len { sc } else { pkt_len };
        let cov = if capped < 8 { 8 } else { capped };
        (cov as u16, cov)
    }
}

pub fn clamp_udplite_cscov(x: i32) -> (res: Result<u16, i32>)
    ensures
        res.is_ok() ==> (res.unwrap() == 0u16 || res.unwrap() >= 8u16),
{
    if x != 0 && x < 8 {
        return Err(EINVAL);
    }
    #[verifier::truncate]
    let xu = x as u32;
    let val = if xu > (u16::MAX as u32) { u16::MAX } else { xu as u16 };
    Ok(val)
}

pub fn parse_udp_rcv(d: &[u8], proto: u8) -> (res: Option<(u16, u16, usize, usize, u16, usize)>)
    ensures
        res.is_some() ==> ({
            let (_sp, _dp, len, csum_len, _ck, eff_cov) = res.unwrap();
            d@.len() >= 8
                && 8 <= len && len <= d@.len()
                && 8 <= csum_len && csum_len <= d@.len()
                && 8 <= eff_cov && eff_cov <= d@.len()
        }),
{
    let n = d.len();
    if n < 8 {
        return None;
    }
    let sport = udp_be16(d, 0);
    let dport = udp_be16(d, 2);
    let hdr_len = udp_be16(d, 4) as usize;
    let ck = udp_be16(d, 6);
    if proto == ip::PROTO_UDPLITE {
        if hdr_len != 0 && (hdr_len < 8 || hdr_len > n) {
            return None;
        }
        let csum_len = if hdr_len == 0 { n } else { hdr_len };
        Some((sport, dport, n, csum_len, ck, csum_len))
    } else {
        if hdr_len < 8 || hdr_len > n {
            return None;
        }
        Some((sport, dport, hdr_len, hdr_len, ck, hdr_len))
    }
}

pub fn udplite_cscov_accepts(eff_cov: usize, recv_cscov: u16) -> bool {
    eff_cov >= (recv_cscov as usize)
}

pub fn udp_dgram_charge(payload_len: usize) -> (charge: usize)
    ensures
        charge >= 256,
        payload_len <= usize::MAX - 256 ==> charge == payload_len + 256,
{
    if payload_len > usize::MAX - 256 {
        usize::MAX
    } else {
        payload_len + 256
    }
}

pub fn udp_can_enqueue(rx_bytes: usize, charge: usize, limit: usize, qlen: usize, shut_rd: bool) -> (ok: bool)
    ensures
        ok ==> (rx_bytes <= usize::MAX - charge && qlen < 4096 && !shut_rd),
{
    if shut_rd || qlen >= 4096 {
        return false;
    }
    let cap = if limit > charge { limit } else { charge };
    if charge > usize::MAX - rx_bytes {
        return false;
    }
    rx_bytes + charge <= cap
}

pub fn udp_score(lip_is_any: bool, rport: u16) -> (score: u8)
    ensures
        score <= 2u8,
{
    let a: u8 = if !lip_is_any { 1 } else { 0 };
    let b: u8 = if rport != 0 { 1 } else { 0 };
    a + b
}

pub fn udp_state_num(rport: u16) -> (st: u8)
    ensures
        st == 1u8 || st == 7u8,
{
    if rport != 0 { 1 } else { 7 }
}

pub fn build_udp_pkt(sport: u16, dport: u16, len_field: u16, data: &[u8]) -> (u: Vec<u8>)
    requires
        data@.len() <= MAX6,
    ensures
        u@.len() == 8 + data@.len(),
        u@.len() >= 8,
{
    let n = data.len();
    let mut u = Vec::with_capacity(8 + n);
    let s0 = (sport >> 8) as u8;
    #[verifier::truncate] let s1 = (sport & 0xff) as u8;
    let d0 = (dport >> 8) as u8;
    #[verifier::truncate] let d1 = (dport & 0xff) as u8;
    let l0 = (len_field >> 8) as u8;
    #[verifier::truncate] let l1 = (len_field & 0xff) as u8;
    u.push(s0); u.push(s1);
    u.push(d0); u.push(d1);
    u.push(l0); u.push(l1);
    u.push(0); u.push(0);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == data@.len(),
            u@.len() == 8 + k,
        decreases n - k,
    {
        u.push(data[k]);
        k = k + 1;
    }
    u
}

pub fn udp_parse_dest(a: &[u8], fam: u16, v6only: bool) -> Result<Option<(u128, u16)>, i32> {
    if fam == crate::sock::AF_INET {
        let (i, p) = crate::inet::parse(a)?;
        let dst = if i == 0 { crate::iface::LOOP4 } else { i };
        return Ok(Some((crate::inet::v4(dst), p)));
    }
    if a.len() < 2 {
        return Err(EINVAL);
    }
    let af = crate::inet::family_of(a);
    if af == crate::sock::AF_INET6 {
        let (x, p, _) = crate::inet::parse6(a)?;
        if crate::inet::is_v4(x) && v6only {
            return Err(ENETUNREACH);
        }
        let dst = if x == 0 {
            crate::iface::LOOP6
        } else if x == crate::inet::v4(0) {
            crate::inet::v4(crate::iface::LOOP4)
        } else {
            x
        };
        Ok(Some((dst, p)))
    } else if af == crate::sock::AF_INET {
        if v6only {
            return Err(EINVAL);
        }
        let (i, p) = crate::inet::parse(a)?;
        let dst = if i == 0 { crate::iface::LOOP4 } else { i };
        Ok(Some((crate::inet::v4(dst), p)))
    } else if af == 0 {
        Ok(None)
    } else {
        Err(EINVAL)
    }
}

} // verus!
