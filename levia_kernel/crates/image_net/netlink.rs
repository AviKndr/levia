// SPDX-License-Identifier: Apache-2.0
//! Verified Sans-IO netlink protocol core extracted from `image/src/net/netlink.rs`.
use alloc::vec::Vec;
use crate::sock::{AF_INET, AF_INET6, EAFNOSUPPORT_};
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const NLMSG_ERROR: u16 = 2;
pub const NLMSG_DONE: u16 = 3;
pub const F_REQUEST: u16 = 1;
pub const F_MULTI: u16 = 2;
pub const F_ACK: u16 = 4;
pub const F_REPLACE: u16 = 0x100;
pub const F_EXCL: u16 = 0x200;
pub const F_CREATE: u16 = 0x400;
pub const F_APPEND: u16 = 0x800;
pub const F_DUMP: u16 = 0x300;

pub const RTNLGRP_LINK: u32 = 1;
pub const RTNLGRP_NEIGH: u32 = 3;
pub const RTNLGRP_IPV4_IFADDR: u32 = 5;
pub const RTNLGRP_IPV4_ROUTE: u32 = 7;
pub const RTNLGRP_IPV4_RULE: u32 = 8;
pub const RTNLGRP_IPV6_IFADDR: u32 = 9;
pub const RTNLGRP_IPV6_ROUTE: u32 = 11;
pub const RTNLGRP_IPV6_RULE: u32 = 12;

pub const RTM_NEWLINK: u16 = 16;
pub const RTM_DELLINK: u16 = 17;
pub const RTM_GETLINK: u16 = 18;
pub const RTM_SETLINK: u16 = 19;
pub const RTM_NEWADDR: u16 = 20;
pub const RTM_DELADDR: u16 = 21;
pub const RTM_GETADDR: u16 = 22;
pub const RTM_NEWROUTE: u16 = 24;
pub const RTM_DELROUTE: u16 = 25;
pub const RTM_GETROUTE: u16 = 26;
pub const RTM_NEWNEIGH: u16 = 28;
pub const RTM_DELNEIGH: u16 = 29;
pub const RTM_GETNEIGH: u16 = 30;
pub const RTM_NEWRULE: u16 = 32;
pub const RTM_DELRULE: u16 = 33;
pub const RTM_GETRULE: u16 = 34;
pub const RTM_NEWQDISC: u16 = 36;
pub const RTM_DELQDISC: u16 = 37;
pub const RTM_GETQDISC: u16 = 38;
pub const RTM_NEWNSID: u16 = 88;
pub const RTM_GETNSID: u16 = 90;
pub const RTM_NEWSTATS: u16 = 92;
pub const RTM_GETSTATS: u16 = 94;
pub const RTM_NEWNEXTHOP: u16 = 104;
pub const RTM_DELNEXTHOP: u16 = 105;
pub const RTM_GETNEXTHOP: u16 = 106;

pub const GENL_ID_CTRL: u16 = 16;
pub const GENL_ID_ETHTOOL: u16 = 17;
pub const GENL_ID_TCP_METRICS: u16 = 18;
pub const GENL_ID_IOAM6: u16 = 19;
pub const GENL_ID_SEG6: u16 = 20;
pub const CTRL_CMD_NEWFAMILY: u8 = 1;
pub const CTRL_CMD_GETFAMILY: u8 = 3;

const TCPDIAG_GETSOCK: u16 = 18;
pub const SOCK_DIAG_BY_FAMILY: u16 = 20;

fn nl_le16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
{
    let _len = b.len();
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

fn nl_le32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    let _len = b.len();
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn nl_be32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    let _len = b.len();
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

fn nl_be128(b: &[u8], off: usize) -> (res: u128)
    requires
        off + 16 <= b@.len(),
{
    let _len = b.len();
    let w0 = nl_be32(b, off) as u128;
    let w1 = nl_be32(b, off + 4) as u128;
    let w2 = nl_be32(b, off + 8) as u128;
    let w3 = nl_be32(b, off + 12) as u128;
    (w0 << 96) | (w1 << 64) | (w2 << 32) | w3
}

pub fn checked_align4(n: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> n <= usize::MAX - 3usize,
        res.is_some() ==> ({
            let r = res.unwrap();
            r % 4 == 0 && r >= n && r < n + 4
        }),
{
    if n > usize::MAX - 3 {
        return None;
    }
    let n64 = n as u64;
    let r64 = (n64 + 3u64) & !3u64;
    let r = r64 as usize;
    proof {
        assert((r64 & 3u64) == 0u64 && (r64 % 4u64) == 0u64 && r64 >= n64 && r64 < n64 + 4u64)
            by (bit_vector)
            requires
                n64 <= 0xffff_ffff_ffff_fffcu64,
                r64 == (((n64 + 3u64) as u64) & !3u64);
    }
    Some(r)
}

pub fn align4(n: usize) -> (res: usize)
    requires
        n <= usize::MAX - 3usize,
    ensures
        res % 4 == 0 && res >= n && res < n + 4,
{
    checked_align4(n).unwrap()
}

pub fn advance_aligned4(o: usize, len: usize, max_len: usize) -> (next_o: usize)
    requires
        o <= max_len,
        len >= 4,
        len <= max_len - o,
    ensures
        next_o > o,
        next_o <= max_len,
{
    match checked_align4(len) {
        Some(step) if step <= max_len - o => o + step,
        _ => max_len,
    }
}

pub fn parse_nlattr_step(b: &[u8], o: usize) -> (res: Option<(u16, usize, usize, usize)>)
    requires
        o <= b@.len(),
    ensures
        res.is_some() ==> ({
            let (_ty, val_start, val_end, next_o) = res.unwrap();
            val_start == o + 4
                && val_start <= val_end
                && val_end <= b@.len()
                && o < next_o
                && next_o <= b@.len()
        }),
{
    let n = b.len();
    if n - o < 4 {
        return None;
    }
    let l = nl_le16(b, o) as usize;
    let raw_ty = nl_le16(b, o + 2);
    let t = raw_ty & 0x3fffu16;
    if l < 4 || l > n - o {
        return None;
    }
    let val_start = o + 4;
    let val_end = o + l;
    let next_o = advance_aligned4(o, l, n);
    Some((t, val_start, val_end, next_o))
}

pub fn parse_nlmsg_hdr(data: &[u8], o: usize) -> (res: Option<(u16, u16, u32, usize, usize, usize)>)
    requires
        o <= data@.len(),
    ensures
        res.is_some() ==> ({
            let (_ty, _flags, _seq, msg_start, msg_end, next_o) = res.unwrap();
            msg_start == o
                && msg_start + 16 <= msg_end
                && msg_end <= data@.len()
                && o < next_o
                && next_o <= data@.len()
        }),
{
    let n = data.len();
    if n - o < 16 {
        return None;
    }
    let len = nl_le32(data, o) as usize;
    if len < 16 || len > n - o {
        return None;
    }
    let ty = nl_le16(data, o + 4);
    let flags = nl_le16(data, o + 6);
    let seq = nl_le32(data, o + 8);
    let msg_end = o + len;
    let next_o = advance_aligned4(o, len, n);
    Some((ty, flags, seq, o, msg_end, next_o))
}

pub fn cstr_slice_end(b: &[u8]) -> (end: usize)
    ensures
        end <= b@.len(),
        forall|m: int| 0 <= m < end ==> b@[m] != 0u8,
{
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == b@.len(),
            forall|m: int| 0 <= m < i ==> b@[m] != 0u8,
        decreases n - i,
    {
        if b[i] == 0 {
            return i;
        }
        i = i + 1;
    }
    n
}

pub fn nl_group_bit(group: u32) -> (res: Option<u32>)
    ensures
        res.is_some() <==> (1u32 <= group && group <= 32u32),
{
    if group < 1 || group > 32 {
        return None;
    }
    Some(1u32 << (group - 1))
}

pub fn parse_ifinfomsg_hdr(body: &[u8]) -> (res: Result<(i32, u32, u32), i32>)
    ensures
        res.is_ok() <==> body@.len() >= 16,
{
    let n = body.len();
    if n < 16 {
        return Err(EINVAL);
    }
    #[verifier::truncate]
    let idx = nl_le32(body, 4) as i32;
    let fl = nl_le32(body, 8);
    let change = nl_le32(body, 12);
    Ok((idx, fl, change))
}

pub fn validate_ifaddr_hdr(body: &[u8]) -> (res: Result<(u16, u8, u32), i32>)
    ensures
        res.is_ok() ==> ({
            let (fam, prefix, _idx) = res.unwrap();
            body@.len() >= 8
                && ((fam == AF_INET6 && prefix <= 128u8) || (fam == AF_INET && prefix <= 32u8))
        }),
{
    let n = body.len();
    if n < 8 {
        return Err(EINVAL);
    }
    let fam = body[0] as u16;
    let prefix = body[1];
    let idx = nl_le32(body, 4);
    if fam == AF_INET6 {
        if prefix > 128 { return Err(EINVAL); }
        Ok((fam, prefix, idx))
    } else if fam == AF_INET {
        if prefix > 32 { return Err(EINVAL); }
        Ok((fam, prefix, idx))
    } else {
        Err(EAFNOSUPPORT_)
    }
}

pub fn validate_rtmsg_route(body: &[u8]) -> (res: Result<(u16, u8, u8, u8), i32>)
    ensures
        res.is_ok() ==> ({
            let (fam, prefix, _proto, _scope) = res.unwrap();
            body@.len() >= 12
                && ((fam == AF_INET6 && prefix <= 128u8) || (fam == AF_INET && prefix <= 32u8))
        }),
{
    let n = body.len();
    if n < 12 {
        return Err(EINVAL);
    }
    let fam = body[0] as u16;
    let prefix = body[1];
    let rtm_proto = body[5];
    let rtm_scope = body[6];
    if fam == AF_INET6 {
        if prefix > 128 { return Err(EINVAL); }
        Ok((fam, prefix, rtm_proto, rtm_scope))
    } else if fam == AF_INET {
        if prefix > 32 { return Err(EINVAL); }
        Ok((fam, prefix, rtm_proto, rtm_scope))
    } else {
        Err(EAFNOSUPPORT_)
    }
}

pub fn attr_u32_le_or(b: &[u8], default: u32) -> u32 {
    if b.len() < 4 { default } else { nl_le32(b, 0) }
}

pub fn attr_u32_be_or(b: &[u8], default: u32) -> u32 {
    if b.len() < 4 { default } else { nl_be32(b, 0) }
}

pub fn attr_u128_be_or(b: &[u8], default: u128) -> u128 {
    if b.len() < 16 { default } else { nl_be128(b, 0) }
}

pub fn parse_sock_diag_req(ty: u16, body: &[u8]) -> (res: Option<(u16, u8, u32)>)
{
    let n = body.len();
    if ty == SOCK_DIAG_BY_FAMILY && n >= 8 {
        Some((body[0] as u16, body[1], nl_le32(body, 4)))
    } else if ty == TCPDIAG_GETSOCK && n >= 60 {
        Some((body[0] as u16, super::ip::PROTO_TCP, nl_le32(body, 52)))
    } else {
        None
    }
}

pub fn diag_state_matches(states: u32, state: u8) -> (res: bool)
    ensures
        state >= 32u8 ==> !res,
{
    if state >= 32 {
        return false;
    }
    (states & (1u32 << (state as u32))) != 0
}

pub fn nl_operstate(up: bool, is_loopback: bool, has_carrier: bool) -> (op: u8)
    ensures
        op <= 6u8,
{
    if !up {
        2
    } else if is_loopback {
        0
    } else if has_carrier {
        6
    } else {
        5
    }
}

pub fn genl_parse_hdr(body: &[u8]) -> Option<(u8, u8)> {
    if body.len() < 4 {
        return None;
    }
    Some((body[0], body[1]))
}

pub fn genl_family_id_by_name(b: &[u8]) -> Option<u16> {
    if crate::iface::eq_bytes(b, b"nlctrl") {
        Some(GENL_ID_CTRL)
    } else if crate::iface::eq_bytes(b, b"ethtool") {
        Some(GENL_ID_ETHTOOL)
    } else if crate::iface::eq_bytes(b, b"tcp_metrics") {
        Some(GENL_ID_TCP_METRICS)
    } else if crate::iface::eq_bytes(b, b"IOAM6") {
        Some(GENL_ID_IOAM6)
    } else if crate::iface::eq_bytes(b, b"SEG6") {
        Some(GENL_ID_SEG6)
    } else {
        None
    }
}

pub struct NlPkt(pub Vec<u8>);

impl NlPkt {
    pub fn new(ty: u16, flags: u16, seq: u32, pid: u32) -> NlPkt {
        let mut v = Vec::with_capacity(64);
        v.push(0); v.push(0); v.push(0); v.push(0);
        #[verifier::truncate] let t0 = (ty & 0xff) as u8;
        #[verifier::truncate] let t1 = ((ty >> 8) & 0xff) as u8;
        #[verifier::truncate] let f0 = (flags & 0xff) as u8;
        #[verifier::truncate] let f1 = ((flags >> 8) & 0xff) as u8;
        v.push(t0); v.push(t1);
        v.push(f0); v.push(f1);
        #[verifier::truncate] let s0 = (seq & 0xff) as u8;
        #[verifier::truncate] let s1 = ((seq >> 8) & 0xff) as u8;
        #[verifier::truncate] let s2 = ((seq >> 16) & 0xff) as u8;
        #[verifier::truncate] let s3 = ((seq >> 24) & 0xff) as u8;
        v.push(s0); v.push(s1); v.push(s2); v.push(s3);
        #[verifier::truncate] let p0 = (pid & 0xff) as u8;
        #[verifier::truncate] let p1 = ((pid >> 8) & 0xff) as u8;
        #[verifier::truncate] let p2 = ((pid >> 16) & 0xff) as u8;
        #[verifier::truncate] let p3 = ((pid >> 24) & 0xff) as u8;
        v.push(p0); v.push(p1); v.push(p2); v.push(p3);
        NlPkt(v)
    }

    pub fn put(&mut self, b: &[u8]) {
        let n = b.len();
        let mut k = 0usize;
        while k < n
            invariant k <= n && n == b@.len(),
            decreases n - k,
        {
            self.0.push(b[k]);
            k = k + 1;
        }
        let mut rem = (4usize - (self.0.len() % 4usize)) % 4usize;
        while rem > 0
            invariant rem <= 3,
            decreases rem,
        {
            self.0.push(0);
            rem = rem - 1;
        }
    }

    pub fn attr(&mut self, ty: u16, val: &[u8]) {
        let n = val.len();
        if n > 65531 { return; }
        let len = (4 + n) as u16;
        #[verifier::truncate] let l0 = (len & 0xff) as u8;
        #[verifier::truncate] let l1 = ((len >> 8) & 0xff) as u8;
        #[verifier::truncate] let t0 = (ty & 0xff) as u8;
        #[verifier::truncate] let t1 = ((ty >> 8) & 0xff) as u8;
        self.0.push(l0); self.0.push(l1);
        self.0.push(t0); self.0.push(t1);
        let mut k = 0usize;
        while k < n
            invariant k <= n && n == val@.len(),
            decreases n - k,
        {
            self.0.push(val[k]);
            k = k + 1;
        }
        let mut rem = (4usize - (n % 4usize)) % 4usize;
        while rem > 0
            invariant rem <= 3,
            decreases rem,
        {
            self.0.push(0);
            rem = rem - 1;
        }
    }

    pub fn done(mut self) -> Vec<u8> {
        let len = self.0.len();
        if len >= 4 {
            #[verifier::truncate] let l0 = (len & 0xff) as u8;
            #[verifier::truncate] let l1 = ((len >> 8) & 0xff) as u8;
            #[verifier::truncate] let l2 = ((len >> 16) & 0xff) as u8;
            #[verifier::truncate] let l3 = ((len >> 24) & 0xff) as u8;
            self.0[0] = l0;
            self.0[1] = l1;
            self.0[2] = l2;
            self.0[3] = l3;
        }
        self.0
    }
}

pub fn nl_err_msg(e: i32, req: &[u8], seq: u32, pid: u32) -> Vec<u8> {
    let mut m = NlPkt::new(NLMSG_ERROR, 0, seq, pid);
    let err = if e == i32::MIN { 0i32 } else { -e };
    #[verifier::truncate] let eu = err as u32;
    #[verifier::truncate] let e0 = (eu & 0xff) as u8;
    #[verifier::truncate] let e1 = ((eu >> 8) & 0xff) as u8;
    #[verifier::truncate] let e2 = ((eu >> 16) & 0xff) as u8;
    #[verifier::truncate] let e3 = ((eu >> 24) & 0xff) as u8;
    m.put(&[e0, e1, e2, e3]);
    let take = if req.len() < 16 { req.len() } else { 16 };
    let mut k = 0usize;
    while k < take
        invariant k <= take && take <= req@.len(),
        decreases take - k,
    {
        m.0.push(req[k]);
        k = k + 1;
    }
    let mut rem = (4usize - (m.0.len() % 4usize)) % 4usize;
    while rem > 0
        invariant rem <= 3,
        decreases rem,
    {
        m.0.push(0);
        rem = rem - 1;
    }
    m.done()
}

pub fn valid_ifname_bytes(b: &[u8]) -> Result<(), i32> {
    let n = b.len();
    if n == 0 || n > 15 { return Err(EINVAL); }
    let mut k = 0usize;
    while k < n
        invariant k <= n && n == b@.len(),
        decreases n - k,
    {
        if b[k] == b'/' || b[k] == 0 { return Err(EINVAL); }
        k = k + 1;
    }
    Ok(())
}

pub fn gen_mac_seed(idx: u32, now_ns: u64) -> [u8; 6] {
    #[verifier::truncate] let t = (now_ns >> 8) as u32;
    #[verifier::truncate] let b1 = 0x42u8 ^ (t as u8);
    #[verifier::truncate] let b2 = (idx >> 16) as u8;
    #[verifier::truncate] let b3 = (idx >> 8) as u8;
    #[verifier::truncate] let b4 = (idx as u8) ^ ((t >> 8) as u8);
    #[verifier::truncate] let b5 = ((idx ^ 0x5au32) as u8) | 1u8;
    [0x02, b1, b2, b3, b4, b5]
}

pub fn nl_attrs_offsets(b: &[u8]) -> Vec<(u16, usize, usize)> {
    let mut v = Vec::new();
    let mut o: usize = 0;
    let n = b.len();
    while n - o >= 4usize
        invariant o <= n == b@.len(),
        decreases n - o,
    {
        let len = (b[o] as usize) | ((b[o + 1] as usize) << 8usize);
        let ty = ((b[o + 2] as u16) | ((b[o + 3] as u16) << 8u16)) & 0x3fffu16;
        if len < 4usize || len > n - o || len > 65535usize {
            break;
        }
        v.push((ty, o + 4usize, o + len));
        let step = (len + 3usize) & !3usize;
        if step == 0usize || step > n - o {
            break;
        }
        o += step;
    }
    v
}

pub fn nl_cstr_end(b: &[u8]) -> (end: usize)
    ensures end <= b@.len(),
{
    let mut i: usize = 0;
    while i < b.len() && b[i] != 0u8
        invariant i <= b@.len(),
        decreases b@.len() - i,
    {
        i += 1;
    }
    i
}

pub fn parse_fib_lookup_req(b: &[u8]) -> Option<(u32, u32, u8, u8, u32)> {
    if b.len() < 36usize {
        return None;
    }
    let fl_addr = nl_be32(b, 0);
    let fl_fwmark = nl_le32(b, 4);
    let fl_tos = b[8];
    let fl_scope = b[9];
    let tb_id_in = nl_le32(b, 12);
    Some((fl_addr, fl_fwmark, fl_tos, fl_scope, tb_id_in))
}

fn le32_bytes(v: u32) -> [u8; 4] {
    #[verifier::truncate] let b0 = (v & 0xffu32) as u8;
    #[verifier::truncate] let b1 = ((v >> 8u32) & 0xffu32) as u8;
    #[verifier::truncate] let b2 = ((v >> 16u32) & 0xffu32) as u8;
    #[verifier::truncate] let b3 = ((v >> 24u32) & 0xffu32) as u8;
    [b0, b1, b2, b3]
}

fn le_i32_bytes(v: i32) -> [u8; 4] {
    #[verifier::truncate] let u = v as u32;
    le32_bytes(u)
}

fn le64_bytes(v: u64) -> [u8; 8] {
    #[verifier::truncate] let lo = (v & 0xffff_ffffu64) as u32;
    #[verifier::truncate] let hi = (v >> 32u64) as u32;
    let a = le32_bytes(lo);
    let b = le32_bytes(hi);
    [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
}

fn be128_bytes(v: u128) -> [u8; 16] {
    let mut out = [0u8; 16];
    let mut i: usize = 0;
    while i < 16usize
        invariant i <= 16usize,
        decreases 16usize - i,
    {
        let sh = (15usize - i) * 8usize;
        #[verifier::truncate] let b = ((v >> (sh as u32)) & 0xffu128) as u8;
        out[i] = b;
        i += 1;
    }
    out
}

pub fn build_fib_lookup_rep(
    seq: u32,
    pid: u32,
    fl_addr: u32,
    fl_fwmark: u32,
    fl_tos: u8,
    fl_scope: u8,
    tb_id_in: u32,
    tb_id_out: u32,
    err: i32,
    prefixlen: u8,
    nh_sel: u8,
    rtype: u8,
    scope_out: u8,
) -> Vec<u8> {
    let mut m = NlPkt::new(0, 0, seq, pid);
    let mut body = [0u8; 36];
    #[verifier::truncate] let a0 = ((fl_addr >> 24u32) & 0xffu32) as u8;
    #[verifier::truncate] let a1 = ((fl_addr >> 16u32) & 0xffu32) as u8;
    #[verifier::truncate] let a2 = ((fl_addr >> 8u32) & 0xffu32) as u8;
    #[verifier::truncate] let a3 = (fl_addr & 0xffu32) as u8;
    body[0] = a0; body[1] = a1; body[2] = a2; body[3] = a3;
    let fw = le32_bytes(fl_fwmark);
    body[4] = fw[0]; body[5] = fw[1]; body[6] = fw[2]; body[7] = fw[3];
    body[8] = fl_tos;
    body[9] = fl_scope;
    let ti = le32_bytes(tb_id_in);
    body[12] = ti[0]; body[13] = ti[1]; body[14] = ti[2]; body[15] = ti[3];
    let to = le32_bytes(tb_id_out);
    body[16] = to[0]; body[17] = to[1]; body[18] = to[2]; body[19] = to[3];
    let er = le_i32_bytes(err);
    body[20] = er[0]; body[21] = er[1]; body[22] = er[2]; body[23] = er[3];
    body[24] = prefixlen;
    body[25] = nh_sel;
    body[26] = rtype;
    body[27] = scope_out;
    m.put(&body);
    m.done()
}

pub fn build_netconf_msg(
    fam: u8,
    ifindex: i32,
    fwd: i32,
    rpf: i32,
    mcf: i32,
    prx: i32,
    ign_ld: i32,
    input: i32,
    ty: u16,
    flags: u16,
    seq: u32,
    pid: u32,
) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    m.put(&[fam, 0, 0, 0]);
    m.attr(1u16, &le_i32_bytes(ifindex)); // NETCONFA_IFINDEX
    m.attr(2u16, &le_i32_bytes(fwd));     // NETCONFA_FORWARDING
    if fam == 2u8 {
        m.attr(3u16, &le_i32_bytes(rpf)); // NETCONFA_RP_FILTER
    }
    m.attr(4u16, &le_i32_bytes(mcf));     // NETCONFA_MC_FORWARDING
    m.attr(5u16, &le_i32_bytes(prx));     // NETCONFA_PROXY_NEIGH
    m.attr(6u16, &le_i32_bytes(ign_ld));  // NETCONFA_IGNORE_ROUTES_WITH_LINKDOWN
    m.attr(7u16, &le_i32_bytes(input));   // NETCONFA_INPUT
    m.done()
}

pub fn build_addrlabel_msg(
    prefix: u128,
    plen: u8,
    ifindex: u32,
    label: u32,
    ty: u16,
    flags: u16,
    seq: u32,
    pid: u32,
) -> Vec<u8> {
    let mut m = NlPkt::new(ty, flags, seq, pid);
    let mut hdr = [0u8; 12];
    hdr[0] = 10u8; // AF_INET6
    hdr[2] = plen;
    hdr[3] = 0u8;
    let ib = le32_bytes(ifindex);
    hdr[4] = ib[0]; hdr[5] = ib[1]; hdr[6] = ib[2]; hdr[7] = ib[3];
    m.put(&hdr);
    let pb = be128_bytes(prefix);
    m.attr(1u16, &pb);                   // IFAL_ADDRESS
    m.attr(2u16, &le32_bytes(label));  // IFAL_LABEL
    m.done()
}

pub fn build_neightbl_msg(
    fam: u8,
    name: &[u8],
    dev_idx: u32,
    retrans_ms: u64,
    base_reach_ms: u64,
    gc_stale_ms: u64,
    delay_probe_ms: u64,
    ucast_p: u32,
    mcast_p: u32,
    app_p: u32,
    proxy_delay_ms: u64,
    flags: u16,
    seq: u32,
    pid: u32,
) -> Vec<u8> {
    let mut m = NlPkt::new(66u16, flags, seq, pid); // RTM_NEWNEIGHTBL = 66
    m.put(&[fam, 0, 0, 0]);
    let mut nbuf = Vec::with_capacity(name.len().saturating_add(1usize));
    let mut i: usize = 0;
    while i < name.len()
        invariant i <= name@.len(),
        decreases name@.len() - i,
    {
        nbuf.push(name[i]);
        i += 1;
    }
    nbuf.push(0u8);
    m.attr(1u16, &nbuf); // NDTA_NAME
    m.attr(2u16, &le32_bytes(1024u32)); // NDTA_THRESH1
    m.attr(3u16, &le32_bytes(2048u32)); // NDTA_THRESH2
    m.attr(4u16, &le32_bytes(4096u32)); // NDTA_THRESH3
    let mut parms = NlPkt::new(0, 0, 0, 0);
    parms.0.clear();
    if dev_idx != 0u32 {
        parms.attr(1u16, &le32_bytes(dev_idx)); // NDTPA_IFINDEX
    }
    parms.attr(4u16, &le32_bytes(ucast_p));         // NDTPA_UCAST_PROBES
    parms.attr(5u16, &le32_bytes(app_p));           // NDTPA_APP_PROBES
    parms.attr(6u16, &le32_bytes(mcast_p));         // NDTPA_MCAST_PROBES
    parms.attr(7u16, &le64_bytes(base_reach_ms));   // NDTPA_BASE_REACHABLE_TIME
    parms.attr(8u16, &le64_bytes(retrans_ms));      // NDTPA_RETRANS_TIME
    parms.attr(9u16, &le64_bytes(gc_stale_ms));     // NDTPA_GC_STALETIME
    parms.attr(10u16, &le64_bytes(delay_probe_ms)); // NDTPA_DELAY_PROBE_TIME
    parms.attr(11u16, &le32_bytes(3u32));           // NDTPA_QUEUE_LEN
    parms.attr(13u16, &le64_bytes(proxy_delay_ms)); // NDTPA_PROXY_DELAY
    parms.attr(14u16, &le32_bytes(64u32));          // NDTPA_PROXY_QLEN
    m.attr(7u16, &parms.0); // NDTA_PARMS
    m.done()
}

} // verus!
