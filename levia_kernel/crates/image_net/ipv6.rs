// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO ipv6 protocol core extracted from `image/src/net/ipv6.rs`.
use alloc::vec::Vec;
use crate::iface;
use crate::inet::Addr;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
pub const ALL_ROUTERS: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0002;
pub const ALL_NODES_IFACE: u128 = 0xff01_0000_0000_0000_0000_0000_0000_0001;

pub open spec fn spec_v6_be16(b0: u8, b1: u8) -> u16 {
    (((b0 as u16) << 8u16) | (b1 as u16)) as u16
}

fn v6_be16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        res == spec_v6_be16(b@[off as int], b@[off + 1]),
{
    let _len = b.len();
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

fn v6_be32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    let _len = b.len();
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

fn v6_be128(b: &[u8], off: usize) -> (res: u128)
    requires
        off + 16 <= b@.len(),
{
    let _len = b.len();
    let w0 = v6_be32(b, off) as u128;
    let w1 = v6_be32(b, off + 4) as u128;
    let w2 = v6_be32(b, off + 8) as u128;
    let w3 = v6_be32(b, off + 12) as u128;
    (w0 << 96) | (w1 << 64) | (w2 << 32) | w3
}

fn push_be16(out: &mut Vec<u8>, v: u16)
    ensures
        final(out)@.len() == old(out)@.len() + 2,
        forall|m: int| 0 <= m < old(out)@.len() ==> final(out)@[m] == old(out)@[m],
        spec_v6_be16(final(out)@[old(out)@.len() as int], final(out)@[(old(out)@.len() + 1) as int]) == v,
{
    let b0_16 = v >> 8;
    let b1_16 = v & 0xff;
    proof {
        assert(b0_16 <= 255u16 && b1_16 <= 255u16) by (bit_vector)
            requires b0_16 == (v >> 8u16), b1_16 == (v & 0xffu16);
    }
    let b0 = b0_16 as u8;
    let b1 = b1_16 as u8;
    out.push(b0);
    out.push(b1);
    proof {
        assert(spec_v6_be16(b0, b1) == v) by (bit_vector)
            requires b0 == ((v >> 8u16) as u8), b1 == ((v & 0xffu16) as u8);
    }
}

fn push_be32(out: &mut Vec<u8>, v: u32)
    ensures
        final(out)@.len() == old(out)@.len() + 4,
        forall|m: int| 0 <= m < old(out)@.len() ==> final(out)@[m] == old(out)@[m],
{
    #[verifier::truncate] let b0 = (v >> 24) as u8;
    #[verifier::truncate] let b1 = ((v >> 16) & 0xff) as u8;
    #[verifier::truncate] let b2 = ((v >> 8) & 0xff) as u8;
    #[verifier::truncate] let b3 = (v & 0xff) as u8;
    out.push(b0);
    out.push(b1);
    out.push(b2);
    out.push(b3);
}

fn push_be128(out: &mut Vec<u8>, v: u128)
    ensures
        final(out)@.len() == old(out)@.len() + 16,
        forall|m: int| 0 <= m < old(out)@.len() ==> final(out)@[m] == old(out)@[m],
{
    #[verifier::truncate] let w0 = (v >> 96) as u32;
    #[verifier::truncate] let w1 = ((v >> 64) & 0xffff_ffffu128) as u32;
    #[verifier::truncate] let w2 = ((v >> 32) & 0xffff_ffffu128) as u32;
    #[verifier::truncate] let w3 = (v & 0xffff_ffffu128) as u32;
    push_be32(out, w0);
    push_be32(out, w1);
    push_be32(out, w2);
    push_be32(out, w3);
}

pub fn solicited_node(a: Addr) -> (res: Addr)
    ensures
        (res >> 24u128) == 0xff02_0000_0000_0000_0000_0001_ffu128,
        (res & 0xff_ffffu128) == (a & 0xff_ffffu128),
        (res >> 120u128) == 0xffu128,
{
    let base: u128 = 0xff02_0000_0000_0000_0000_0001_ff00_0000u128;
    let res = base | (a & 0xff_ffffu128);
    proof {
        assert((res >> 24u128) == 0xff02_0000_0000_0000_0000_0001_ffu128
            && (res & 0xff_ffffu128) == (a & 0xff_ffffu128)
            && (res >> 120u128) == 0xffu128)
            by (bit_vector)
            requires res == (0xff02_0000_0000_0000_0000_0001_ff00_0000u128 | (a & 0xff_ffffu128));
    }
    res
}

pub fn multicast_mac(a: Addr) -> (mac: [u8; 6])
    ensures
        mac[0] == 0x33u8 && mac[1] == 0x33u8,
{
    #[verifier::truncate] let b12 = ((a >> 24) & 0xffu128) as u8;
    #[verifier::truncate] let b13 = ((a >> 16) & 0xffu128) as u8;
    #[verifier::truncate] let b14 = ((a >> 8) & 0xffu128) as u8;
    #[verifier::truncate] let b15 = (a & 0xffu128) as u8;
    [0x33, 0x33, b12, b13, b14, b15]
}

#[derive(Clone, Copy)]
pub struct Ipv6Hdr {
    pub plen: usize,
    pub tclass: u8,
    pub nh: u8,
    pub hop: u8,
    pub src: u128,
    pub dst: u128,
}

pub fn parse_ipv6_hdr(p: &[u8]) -> (res: Option<Ipv6Hdr>)
    ensures
        res.is_some() ==> ({
            let h = res.unwrap();
            p@.len() >= 40
                && (p@[0] >> 4u8) == 6u8
                && h.plen <= p@.len() - 40
                && 40 + h.plen <= p@.len()
                && h.plen <= 65535
        }),
{
    let n = p.len();
    if n < 40 {
        return None;
    }
    if (p[0] >> 4) != 6 {
        return None;
    }
    let plen = v6_be16(p, 4) as usize;
    if plen > n - 40 {
        return None;
    }
    let tclass = ((p[0] & 0x0f) << 4) | (p[1] >> 4);
    let nh = p[6];
    let hop = p[7];
    let src = v6_be128(p, 8);
    let dst = v6_be128(p, 24);
    Some(Ipv6Hdr { plen, tclass, nh, hop, src, dst })
}

pub enum ExtHdrResult {
    Upper { nh: u8, off: usize },
    NeedReasm { inner_nh: u8, frag_off: usize, more: bool, frag_id: u32, body_off: usize },
    Drop,
}

pub fn walk_ipv6_exthdrs(p: &[u8], init_nh: u8) -> (res: ExtHdrResult)
    requires
        p@.len() >= 40,
    ensures
        match res {
            ExtHdrResult::Upper { off, .. } => 40 <= off && off <= p@.len(),
            ExtHdrResult::NeedReasm { frag_off, body_off, .. } =>
                48 <= body_off && body_off <= p@.len() && frag_off <= 0xfff8 && frag_off % 8 == 0,
            ExtHdrResult::Drop => true,
        },
{
    let n = p.len();
    let mut nh = init_nh;
    let mut off: usize = 40;
    loop
        invariant
            40 <= off && off <= n,
            n == p@.len(),
        decreases n - off,
    {
        match nh {
            0 => {
                if off != 40 || n - off < 8 {
                    return ExtHdrResult::Drop;
                }
                let len = ((p[off + 1] as usize) + 1) * 8;
                if len > n - off {
                    return ExtHdrResult::Drop;
                }
                nh = p[off];
                off = off + len;
            }
            60 => {
                if n - off < 8 {
                    return ExtHdrResult::Drop;
                }
                let len = ((p[off + 1] as usize) + 1) * 8;
                if len > n - off {
                    return ExtHdrResult::Drop;
                }
                nh = p[off];
                off = off + len;
            }
            43 => {
                if n - off < 8 {
                    return ExtHdrResult::Drop;
                }
                let len = ((p[off + 1] as usize) + 1) * 8;
                if p[off + 3] != 0 || len > n - off {
                    return ExtHdrResult::Drop;
                }
                nh = p[off];
                off = off + len;
            }
            44 => {
                if n - off < 8 {
                    return ExtHdrResult::Drop;
                }
                let inner_nh = p[off];
                let frag_field = v6_be16(p, off + 2);
                let ff_masked = frag_field & 0xfff8u16;
                proof {
                    assert(ff_masked <= 0xfff8u16 && ff_masked % 8u16 == 0u16) by (bit_vector)
                        requires ff_masked == (frag_field & 0xfff8u16);
                }
                let frag_off = ff_masked as usize;
                let more = (frag_field & 1) != 0;
                let frag_id = v6_be32(p, off + 4);
                if !more && frag_off == 0 {
                    nh = inner_nh;
                    off = off + 8;
                } else {
                    return ExtHdrResult::NeedReasm {
                        inner_nh,
                        frag_off,
                        more,
                        frag_id,
                        body_off: off + 8,
                    };
                }
            }
            _ => return ExtHdrResult::Upper { nh, off },
        }
    }
}

pub fn frag6_piece_bounds(o: usize, d_len: usize, total: usize) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() <==> (o < total && d_len > 0),
        res.is_some() ==> ({
            let (end, copy_len) = res.unwrap();
            o < end && end <= total && copy_len == end - o && copy_len <= d_len
        }),
{
    if o >= total || d_len == 0 {
        return None;
    }
    let rem = total - o;
    let copy_len = if d_len < rem { d_len } else { rem };
    Some((o + copy_len, copy_len))
}

pub fn parse_rthdr_first_hop(rthdr: Option<&[u8]>, dst: Addr) -> (res: (Addr, Option<Vec<u8>>))
    ensures
        res.1.is_some() ==> res.1.unwrap()@.len() >= 24,
{
    match rthdr {
        Some(h) if h.len() >= 24 => {
            let mut copy = Vec::with_capacity(h.len());
            let mut k: usize = 0;
            while k < h.len()
                invariant
                    k <= h@.len(),
                    copy@.len() == k,
                    forall|m: int| 0 <= m < k ==> copy@[m] == h@[m],
                decreases h@.len() - k,
            {
                copy.push(h[k]);
                k = k + 1;
            }
            #[verifier::truncate] let w0 = (dst >> 96) as u32;
            #[verifier::truncate] let w1 = ((dst >> 64) & 0xffff_ffffu128) as u32;
            #[verifier::truncate] let w2 = ((dst >> 32) & 0xffff_ffffu128) as u32;
            #[verifier::truncate] let w3 = (dst & 0xffff_ffffu128) as u32;
            let words = [w0, w1, w2, w3];
            let mut j: usize = 0;
            while j < 4
                invariant
                    j <= 4,
                    copy@.len() == h@.len() >= 24,
                decreases 4 - j,
            {
                let w = words[j];
                let base = 8 + 4 * j;
                #[verifier::truncate] let b0 = (w >> 24) as u8;
                #[verifier::truncate] let b1 = ((w >> 16) & 0xff) as u8;
                #[verifier::truncate] let b2 = ((w >> 8) & 0xff) as u8;
                #[verifier::truncate] let b3 = (w & 0xff) as u8;
                copy[base] = b0;
                copy[base + 1] = b1;
                copy[base + 2] = b2;
                copy[base + 3] = b3;
                j = j + 1;
            }
            let left = h[3] as usize;
            let hop_at = 8 + 16 * left;
            let fh = if hop_at <= h.len() && h.len() - hop_at >= 16 {
                v6_be128(h, hop_at)
            } else {
                dst
            };
            (fh, Some(copy))
        }
        _ => (dst, None),
    }
}

pub fn build_ipv6_fixed_hdr_fl(
    tclass: u8,
    flowlabel: u32,
    plen: u16,
    nh: u8,
    hop: u8,
    src: Addr,
    dst: Addr,
    extra_cap: usize,
) -> (pk: Vec<u8>)
    requires
        extra_cap <= usize::MAX - 40usize,
    ensures
        pk@.len() == 40,
        (pk@[0] >> 4u8) == 6u8,
        spec_v6_be16(pk@[4], pk@[5]) == plen,
        pk@[6] == nh,
        pk@[7] == hop,
{
    let fl = flowlabel & 0x000f_ffffu32;
    let b0 = 0x60u8 | ((tclass >> 4) & 0x0f);
    #[verifier::truncate]
    let fl_hi = ((fl >> 16) & 0x0f) as u8;
    let b1 = ((tclass & 0x0f) << 4) | fl_hi;
    #[verifier::truncate]
    let b2 = ((fl >> 8) & 0xff) as u8;
    #[verifier::truncate]
    let b3 = (fl & 0xff) as u8;
    let mut pk = Vec::with_capacity(40 + extra_cap);
    pk.push(b0);
    pk.push(b1);
    pk.push(b2);
    pk.push(b3);
    push_be16(&mut pk, plen);
    pk.push(nh);
    pk.push(hop);
    push_be128(&mut pk, src);
    push_be128(&mut pk, dst);
    proof {
        assert((b0 >> 4u8) == 6u8) by (bit_vector)
            requires b0 == (0x60u8 | ((tclass >> 4u8) & 0x0fu8));
    }
    pk
}

pub fn build_ipv6_fixed_hdr(
    tclass: u8,
    plen: u16,
    nh: u8,
    hop: u8,
    src: Addr,
    dst: Addr,
    extra_cap: usize,
) -> (pk: Vec<u8>)
    requires
        extra_cap <= usize::MAX - 40usize,
    ensures
        pk@.len() == 40,
        (pk@[0] >> 4u8) == 6u8,
        spec_v6_be16(pk@[4], pk@[5]) == plen,
        pk@[6] == nh,
        pk@[7] == hop,
{
    build_ipv6_fixed_hdr_fl(tclass, 0, plen, nh, hop, src, dst, extra_cap)
}

pub fn ipv6_frag_step(off: usize, max_frag: usize, total_len: usize) -> (res: (usize, bool, u16))
    requires
        off < total_len,
        total_len <= 65535,
        max_frag >= 8,
        off % 8 == 0,
        max_frag % 8 == 0,
    ensures
        ({
            let (end, more, frag_val) = res;
            off < end && end <= total_len
                && (end < total_len ==> end % 8 == 0)
                && (((frag_val & 0xfff8u16) as usize) == off)
                && ((frag_val & 1u16 != 0u16) <==> more)
        }),
{
    let rem = total_len - off;
    let step = if max_frag < rem { max_frag } else { rem };
    let end = off + step;
    let more = end < total_len;
    #[verifier::truncate]
    let off16 = (off as u16) & 0xfff8u16;
    let frag_val = off16 | if more { 1u16 } else { 0u16 };
    proof {
        assert(off16 == off as u16 && (off16 & 0xfff8u16) == off16 && (off16 & 1u16) == 0u16) by (bit_vector)
            requires off <= 65535, (off % 8) == 0, off16 == ((off as u16) & 0xfff8u16);
        assert((frag_val & 0xfff8u16) == off16 && ((frag_val & 1u16 != 0u16) <==> more)) by (bit_vector)
            requires
                (off16 & 0xfff8u16) == off16,
                (off16 & 1u16) == 0u16,
                frag_val == (off16 | if more { 1u16 } else { 0u16 });
        if end < total_len {
            assert(end == off + max_frag);
            assert((off + max_frag) % 8 == 0) by (nonlinear_arith)
                requires off % 8 == 0, max_frag % 8 == 0;
        }
    }
    (end, more, frag_val)
}

/// The link-layer address option (type 1 source, 2 target) of an NDP message.
pub fn lladdr(opts: &[u8], ty: u8) -> (res: Option<[u8; 6]>)
{
    let n = opts.len();
    let mut o: usize = 0;
    while n - o >= 2
        invariant
            o <= n,
            n == opts@.len(),
        decreases n - o,
    {
        let len = (opts[o + 1] as usize) * 8;
        if len == 0 || len > n - o {
            return None;
        }
        if opts[o] == ty && len >= 8 {
            return Some([
                opts[o + 2],
                opts[o + 3],
                opts[o + 4],
                opts[o + 5],
                opts[o + 6],
                opts[o + 7],
            ]);
        }
        o = o + len;
    }
    None
}

pub fn parse_icmpv6_quoted_ports(q: &[u8]) -> (res: Option<(u128, u16, u16, u8)>)
    ensures
        res.is_some() <==> q@.len() >= 44,
{
    if q.len() < 44 {
        return None;
    }
    let qdst = v6_be128(q, 24);
    let sport = v6_be16(q, 40);
    let dport = v6_be16(q, 42);
    let nh = q[6];
    Some((qdst, sport, dport, nh))
}

pub enum RaOpt {
    Prefix { addr: Addr },
    Mtu { mtu: u32 },
    Other,
}

pub fn next_ra_opt(opts: &[u8], o: usize, mac: [u8; 6]) -> (res: Option<(RaOpt, usize)>)
    requires
        o <= opts@.len(),
    ensures
        res.is_some() ==> ({
            let (_opt, next_o) = res.unwrap();
            o < next_o && next_o <= opts@.len()
        }),
{
    let n = opts.len();
    if n - o < 2 {
        return None;
    }
    let len = (opts[o + 1] as usize) * 8;
    if len == 0 || len > n - o {
        return None;
    }
    let next_o = o + len;
    if opts[o] == 3 && len == 32 {
        let plen = opts[o + 2];
        let autonomous = (opts[o + 3] & 0x40) != 0;
        let prefix = v6_be128(opts, o + 16);
        if autonomous && plen == 64 && (prefix >> 118) != 0x3fa {
            let m = iface::mask6(64);
            let ll = iface::link_local(mac);
            let addr = (prefix & m) | (ll & !m);
            return Some((RaOpt::Prefix { addr }, next_o));
        }
    } else if opts[o] == 5 && len == 8 {
        let mtu = v6_be32(opts, o + 4);
        return Some((RaOpt::Mtu { mtu }, next_o));
    }
    Some((RaOpt::Other, next_o))
}

pub const ALL_MLD2_ROUTERS: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0016;
pub const IFA_F_DADFAILED: u32 = 0x08;
pub const IFA_F_TENTATIVE: u32 = 0x40;
pub const IFA_F_PERMANENT: u32 = 0x80;

pub fn build_mldv2_report(group: u128, rec_type: u8, srcs: &[u128]) -> Vec<u8> {
    let nsrc: usize = if srcs.len() > 32 { 32 } else { srcs.len() };
    let mut m = Vec::with_capacity(28 + nsrc * 16);
    m.push(143u8); // MLDv2 Multicast Listener Report
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(1u8); // 1 address record
    m.push(rec_type);
    m.push(0u8); // aux data len
    m.push(0u8);
    #[verifier::truncate]
    let ns_lo = nsrc as u8;
    m.push(ns_lo);
    let mut k: isize = 15;
    while k >= 0
        invariant
            -1 <= k <= 15,
        decreases k + 1,
    {
        #[verifier::truncate]
        let b = ((group >> ((k as u32) * 8u32)) & 0xff) as u8;
        m.push(b);
        k -= 1;
    }
    let mut i: usize = 0;
    while i < nsrc
        invariant
            0 <= i <= nsrc <= srcs@.len(),
        decreases nsrc - i,
    {
        let s = srcs[i];
        let mut sk: isize = 15;
        while sk >= 0
            invariant
                -1 <= sk <= 15,
            decreases sk + 1,
        {
            #[verifier::truncate]
            let b = ((s >> ((sk as u32) * 8u32)) & 0xff) as u8;
            m.push(b);
            sk -= 1;
        }
        i += 1;
    }
    m
}

pub fn parse_mld_query(pkt: &[u8]) -> Option<u128> {
    if pkt.len() < 24 || pkt[0] != 130 {
        return None;
    }
    Some(v6_be128(pkt, 8))
}

pub fn parse_ra_header(d: &[u8]) -> Option<(u8, u16)> {
    if d.len() < 16 || d[0] != 134 {
        return None;
    }
    Some((d[4], v6_be16(d, 6)))
}

pub fn parse_ra_prefix_lifetimes(opts: &[u8], o: usize) -> Option<(u8, u8, u32, u32, u128, usize)> {
    if o > opts.len() || opts.len() - o < 2 {
        return None;
    }
    let len = (opts[o + 1] as usize) * 8;
    if len != 32 || opts[o] != 3 || len > opts.len() - o {
        return None;
    }
    let plen = opts[o + 2];
    let flags = opts[o + 3];
    let valid_lt = v6_be32(opts, o + 4);
    let pref_lt = v6_be32(opts, o + 8);
    let prefix = v6_be128(opts, o + 16);
    Some((plen, flags, valid_lt, pref_lt, prefix, o + 32))
}

pub fn sit_isatap_or_6to4_dst(sit_remote: u32, dst6: u128) -> u32 {
    if sit_remote != 0 {
        return sit_remote;
    }
    if ((dst6 >> 112) as u16) == 0x2002 {
        #[verifier::truncate]
        let v4 = ((dst6 >> 80) & 0xffff_ffffu128) as u32;
        return v4;
    }
    if ((dst6 >> 32) & 0xfdff_ffffu128) == 0x0000_5efeu128 {
        #[verifier::truncate]
        let v4 = (dst6 & 0xffff_ffffu128) as u32;
        return v4;
    }
    0
}

pub fn sit_tunnel_dst(is_isatap: bool, sit_remote: u32, nh6: u128, dst6: u128) -> u32 {
    if sit_remote != 0 {
        return sit_remote;
    }
    let cand = if nh6 != 0 { nh6 } else { dst6 };
    if is_isatap {
        if ((cand >> 32) & 0xfdff_ffffu128) == 0x0000_5efeu128 {
            #[verifier::truncate]
            let v4 = (cand & 0xffff_ffffu128) as u32;
            return v4;
        }
        return 0;
    }
    if ((dst6 >> 112) as u16) == 0x2002 {
        #[verifier::truncate]
        let v4 = ((dst6 >> 80) & 0xffff_ffffu128) as u32;
        return v4;
    }
    if (cand >> 32) == 0 && cand > 1 {
        #[verifier::truncate]
        let v4 = (cand & 0xffff_ffffu128) as u32;
        return v4;
    }
    0
}

pub fn isatap_ll_from_v4(local_v4: u32) -> Option<u128> {
    if local_v4 == 0 {
        return None;
    }
    let b0 = (local_v4 >> 24) & 0xff;
    let b1 = (local_v4 >> 16) & 0xff;
    let b2 = (local_v4 >> 8) & 0xff;
    let private_or_special = b0 == 0
        || b0 == 10
        || b0 == 127
        || (b0 == 169 && b1 == 254)
        || (b0 == 172 && b1 >= 16 && b1 <= 31)
        || (b0 == 192 && b1 == 0 && b2 == 2)
        || (b0 == 192 && b1 == 88 && b2 == 99)
        || (b0 == 192 && b1 == 168)
        || (b0 == 198 && (b1 == 18 || b1 == 19))
        || b0 >= 224;
    let hi32: u64 = if private_or_special { 0x0000_5efe } else { 0x0200_5efe };
    Some(0xfe80_0000_0000_0000_0000_0000_0000_0000u128 | ((hi32 as u128) << 32) | (local_v4 as u128))
}

pub fn auto_flowlabel_calc(src: u128, dst: u128, nh: u8) -> u32 {
    let rot = (dst << 17) | (dst >> 111);
    let x = src ^ rot ^ ((nh as u128) << 3);
    #[verifier::truncate]
    let h = ((x >> 96) ^ (x >> 64) ^ (x >> 32) ^ x) as u32;
    let fl = (h ^ (h >> 12)) & 0x000f_ffffu32;
    if fl == 0 { 1 } else { fl }
}

/// Parses `struct in6_flowlabel_req` (28 bytes):
/// `(dst, label, action, share, flags, expires, linger)`.
pub fn parse_flowlabel_mgr(b: &[u8]) -> Result<(u128, u32, u8, u8, u16, u16, u16), i32> {
    if b.len() < 28 {
        return Err(-22i32); // EINVAL
    }
    let dst = v6_be128(b, 0);
    let label = v6_be32(b, 16) & 0x000f_ffffu32;
    let action = b[20];
    let share = b[21];
    let flags = (b[22] as u16) | ((b[23] as u16) << 8u16);
    let expires = (b[24] as u16) | ((b[25] as u16) << 8u16);
    let linger = (b[26] as u16) | ((b[27] as u16) << 8u16);
    Ok((dst, label, action, share, flags, expires, linger))
}

fn push_hex4_padded(out: &mut Vec<u8>, val: u16) {
    let hex = b"0123456789abcdef";
    proof {
        assert(((val >> 12u16) & 0xfu16) < 16u16 && ((val >> 8u16) & 0xfu16) < 16u16
            && ((val >> 4u16) & 0xfu16) < 16u16 && (val & 0xfu16) < 16u16) by (bit_vector);
    }
    out.push(hex[((val >> 12u16) & 0xfu16) as usize]);
    out.push(hex[((val >> 8u16) & 0xfu16) as usize]);
    out.push(hex[((val >> 4u16) & 0xfu16) as usize]);
    out.push(hex[(val & 0xfu16) as usize]);
}

pub fn format_ipv6_full_hex(addr: u128) -> Vec<u8> {
    let mut out = Vec::new();
    let mut g: usize = 0;
    while g < 8usize
        invariant g <= 8usize,
        decreases 8usize - g,
    {
        if g > 0 {
            out.push(b':');
        }
        let shift = (7usize - g) * 16usize;
        #[verifier::truncate]
        let word = ((addr >> (shift as u32)) & 0xffffu128) as u16;
        push_hex4_padded(&mut out, word);
        g += 1;
    }
    out
}

pub fn parse_ipv6_ascii(s: &[u8]) -> Option<u128> {
    let mut end = s.len();
    while end > 0 && (s[end - 1] == b'\n' || s[end - 1] == b' ' || s[end - 1] == b'\t')
        invariant end <= s@.len(),
        decreases end,
    {
        end -= 1;
    }
    let mut start: usize = 0;
    while start < end && (s[start] == b' ' || s[start] == b'\t')
        invariant start <= end <= s@.len(),
        decreases end - start,
    {
        start += 1;
    }
    let b = &s[start..end];
    if b.is_empty() {
        return None;
    }
    let mut groups = [0u16; 8];
    let mut ng: usize = 0;
    let mut dcolon: Option<usize> = None;
    let mut i: usize = 0;
    while i < b.len()
        invariant i <= b@.len(), ng <= 8usize, dcolon.is_some() ==> dcolon.unwrap() <= ng,
        decreases b@.len() - i,
    {
        let old_i = i;
        if i + 1 < b.len() && b[i] == b':' && b[i + 1] == b':' {
            if dcolon.is_some() {
                return None;
            }
            dcolon = Some(ng);
            i += 2;
            if i == b.len() {
                break;
            }
            continue;
        }
        if b[i] == b':' {
            if i == 0 || ng == 0 {
                return None;
            }
            i += 1;
        }
        let mut val: u32 = 0;
        let mut digits: usize = 0;
        while i < b.len() && b[i] != b':'
            invariant old_i <= i <= b@.len(), digits <= 4usize, val <= 0xffffu32,
            decreases b@.len() - i,
        {
            if digits >= 4usize {
                return None;
            }
            let ch = b[i];
            let nib = if ch >= b'0' && ch <= b'9' {
                (ch - b'0') as u32
            } else if ch >= b'a' && ch <= b'f' {
                (ch - b'a' + 10) as u32
            } else if ch >= b'A' && ch <= b'F' {
                (ch - b'A' + 10) as u32
            } else {
                return None;
            };
            proof {
                assert((((val & 0x0fffu32) << 4u32) | nib) <= 0xffffu32) by (bit_vector)
                    requires nib < 16u32;
            }
            val = ((val & 0x0fffu32) << 4u32) | nib;
            digits += 1;
            i += 1;
        }
        if i == old_i || digits == 0 || ng >= 8usize {
            return None;
        }
        #[verifier::truncate]
        let w = val as u16;
        groups[ng] = w;
        ng += 1;
    }
    let mut full = [0u16; 8];
    if let Some(dc) = dcolon {
        if ng >= 8usize || dc > ng {
            return None;
        }
        let tail = ng - dc;
        let mut k: usize = 0;
        while k < dc
            invariant k <= dc <= ng < 8usize,
            decreases dc - k,
        {
            full[k] = groups[k];
            k += 1;
        }
        let tail_start = 8usize - tail;
        k = 0;
        while k < tail
            invariant k <= tail && dc + tail == ng && ng < 8usize && tail_start + tail == 8usize,
            decreases tail - k,
        {
            full[tail_start + k] = groups[dc + k];
            k += 1;
        }
    } else {
        if ng != 8usize {
            return None;
        }
        let mut k: usize = 0;
        while k < 8usize
            invariant k <= 8usize,
            decreases 8usize - k,
        {
            full[k] = groups[k];
            k += 1;
        }
    }
    let mut out: u128 = 0;
    let mut k: usize = 0;
    while k < 8usize
        invariant k <= 8usize,
        decreases 8usize - k,
    {
        out = (out << 16u32) | (full[k] as u128);
        k += 1;
    }
    Some(out)
}

/// Checks if quoted IPv6 packet contains a Routing Header or Fragment Header.
/// Returns `(has_frag, skip_len_past_frag)`: used by `icmp6_error` + `seg6_icmp_srh`.
pub fn ipv6_frag_exthdr_info(pkt: &[u8]) -> (bool, usize) {
    if pkt.len() < 40 {
        return (false, 0);
    }
    let mut nh = pkt[6];
    let mut off: usize = 40;
    let mut depth: usize = 0;
    while depth < 8usize && off < pkt.len()
        invariant depth <= 8usize && off <= pkt@.len(),
        decreases 8usize - depth,
    {
        if nh == 44u8 {
            if pkt.len() - off < 8 {
                return (false, off);
            }
            let frag_off = ((pkt[off + 2] as usize) << 8usize | (pkt[off + 3] as usize)) & 0xfff8usize;
            return (true, if frag_off == 0 { off + 8 } else { off });
        }
        if nh == 0u8 || nh == 43u8 || nh == 60u8 {
            if pkt.len() - off < 2 {
                break;
            }
            let next_nh = pkt[off];
            let elen = (pkt[off + 1] as usize + 1) * 8usize;
            if elen == 0 || elen > pkt.len() - off {
                break;
            }
            nh = next_nh;
            off += elen;
        } else {
            break;
        }
        depth += 1;
    }
    (false, off)
}

} // verus!
