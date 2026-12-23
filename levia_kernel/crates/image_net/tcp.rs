// SPDX-License-Identifier: Apache-2.0
//! Verified Sans-IO tcp protocol core extracted from `image/src/net/tcp.rs`.
use alloc::vec::Vec;
use vfs::errno::*;
use super::sock::{
    ByteQueue, EALREADY, ECONNRESET, EISCONN, ENETUNREACH, ENOPROTOOPT, ENOTCONN,
    POLLERR, POLLHUP, POLLIN, POLLOUT, POLLRDHUP, QPAGE,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const FIN: u8 = 1;
pub const SYN: u8 = 2;
pub const RST: u8 = 4;
pub const PSH: u8 = 8;
pub const ACK: u8 = 16;

pub const RTO_MIN: u64 = 200_000_000;
pub const RTO_MAX: u64 = 60_000_000_000;
pub const TIME_WAIT: u64 = 60_000_000_000;
pub const MAX_SCALED_WND: u32 = 1_073_725_440; // 65535 << 14

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum St {
    Closed,
    Listen,
    SynSent,
    SynRcvd,
    Established,
    FinWait1,
    FinWait2,
    CloseWait,
    Closing,
    LastAck,
    TimeWait,
}

pub open spec fn spec_u32_sub(a: u32, b: u32) -> u32 {
    if a >= b { (a - b) as u32 } else { (0x1_0000_0000u64 + a - b) as u32 }
}

pub open spec fn spec_u32_add(a: u32, b: u32) -> u32 {
    if (a as nat) + (b as nat) < 0x1_0000_0000nat {
        (a + b) as u32
    } else {
        (a + b - 0x1_0000_0000int) as u32
    }
}

pub open spec fn spec_seq_lt(a: u32, b: u32) -> bool {
    spec_u32_sub(a, b) >= 0x8000_0000u32
}

pub open spec fn spec_seq_le(a: u32, b: u32) -> bool {
    let d = spec_u32_sub(a, b);
    d == 0u32 || d >= 0x8000_0000u32
}

pub open spec fn spec_seq_gt(a: u32, b: u32) -> bool {
    spec_seq_lt(b, a)
}

pub open spec fn spec_seq_ge(a: u32, b: u32) -> bool {
    spec_seq_le(b, a)
}

pub open spec fn spec_seq_between(s: u32, lo: u32, hi: u32) -> bool {
    spec_seq_lt(lo, s) && spec_seq_le(s, hi)
}

pub fn seq_lt(a: u32, b: u32) -> (res: bool)
    ensures
        res == spec_seq_lt(a, b),
{
    let diff = a.wrapping_sub(b);
    #[verifier::truncate]
    let sdiff = diff as i32;
    proof {
        assert((sdiff < 0i32) <==> (diff >= 0x8000_0000u32)) by (bit_vector)
            requires sdiff == (diff as i32);
    }
    sdiff < 0
}

pub fn seq_le(a: u32, b: u32) -> (res: bool)
    ensures
        res == spec_seq_le(a, b),
{
    let diff = a.wrapping_sub(b);
    #[verifier::truncate]
    let sdiff = diff as i32;
    proof {
        assert((sdiff <= 0i32) <==> (diff == 0u32 || diff >= 0x8000_0000u32)) by (bit_vector)
            requires sdiff == (diff as i32);
    }
    sdiff <= 0
}

pub fn seq_gt(a: u32, b: u32) -> (res: bool)
    ensures
        res == spec_seq_gt(a, b),
{
    seq_lt(b, a)
}

pub fn seq_ge(a: u32, b: u32) -> (res: bool)
    ensures
        res == spec_seq_ge(a, b),
{
    seq_le(b, a)
}

pub fn seq_between(s: u32, lo: u32, hi: u32) -> (res: bool)
    ensures
        res == spec_seq_between(s, lo, hi),
{
    seq_lt(lo, s) && seq_le(s, hi)
}

pub fn seq_add_u32(a: u32, b: u32) -> (res: u32)
    ensures
        res == spec_u32_add(a, b),
{
    a.wrapping_add(b)
}

pub fn seq_add_usize(a: u32, off: usize) -> (res: u32)
    ensures
        ({
            #[verifier::truncate]
            let o32 = off as u32;
            res == spec_u32_add(a, o32)
        }),
{
    #[verifier::truncate]
    let o32 = off as u32;
    a.wrapping_add(o32)
}

pub fn seq_sub_u32(a: u32, b: u32) -> (res: u32)
    ensures
        res == spec_u32_sub(a, b),
{
    a.wrapping_sub(b)
}

pub proof fn lemma_seq_order_props(a: u32, b: u32, delta: u32)
    ensures
        !spec_seq_lt(a, a),
        spec_seq_le(a, a),
        (spec_seq_lt(a, b) && spec_seq_lt(b, a)) ==> (spec_u32_sub(a, b) == 0x8000_0000u32),
        (spec_seq_le(a, b) && spec_seq_le(b, a) && spec_u32_sub(a, b) != 0x8000_0000u32) ==> a == b,
        (1u32 <= delta && delta < 0x8000_0000u32) ==> spec_seq_lt(a, spec_u32_add(a, delta)),
        (delta < 0x8000_0000u32) ==> spec_seq_le(a, spec_u32_add(a, delta)),
{
    if 1u32 <= delta && delta < 0x8000_0000u32 {
        let next = spec_u32_add(a, delta);
        assert(spec_u32_sub(a, next) == 0x1_0000_0000u64 - delta);
    }
}

pub fn tcp_state_num(st: St) -> (num: u8)
    ensures
        1u8 <= num && num <= 11u8,
{
    match st {
        St::Established => 1,
        St::SynSent => 2,
        St::SynRcvd => 3,
        St::FinWait1 => 4,
        St::FinWait2 => 5,
        St::TimeWait => 6,
        St::Closed => 7,
        St::CloseWait => 8,
        St::LastAck => 9,
        St::Listen => 10,
        St::Closing => 11,
    }
}

/// Normal RFC 9293 TCP state transitions (excluding arbitrary reset/abort/disconnect to Closed).
pub open spec fn spec_valid_normal_tcp_transition(from: St, to: St) -> bool {
    if from == to {
        true
    } else {
        match (from, to) {
            (St::Closed, St::Listen)
            | (St::Closed, St::SynSent)
            | (St::Closed, St::SynRcvd)
            | (St::SynSent, St::Established)
            | (St::SynRcvd, St::Established)
            | (St::SynRcvd, St::CloseWait)
            | (St::Established, St::FinWait1)
            | (St::Established, St::CloseWait)
            | (St::FinWait1, St::FinWait2)
            | (St::FinWait1, St::Closing)
            | (St::FinWait2, St::TimeWait)
            | (St::CloseWait, St::LastAck)
            | (St::Closing, St::TimeWait)
            | (St::LastAck, St::Closed)
            | (St::TimeWait, St::Closed) => true,
            _ => false,
        }
    }
}

/// Valid reset/abort/disconnect/shutdown/release transitions closing any socket state to Closed.
pub open spec fn spec_valid_reset_abort_transition(from: St, to: St) -> bool {
    to == St::Closed
}

pub open spec fn spec_valid_tcp_transition(from: St, to: St) -> bool {
    spec_valid_normal_tcp_transition(from, to) || spec_valid_reset_abort_transition(from, to)
}

pub open spec fn spec_valid_tcp_step(from: St, to: St) -> bool {
    spec_valid_tcp_transition(from, to)
}

pub proof fn lemma_tcp_transition_properties()
    ensures
        forall|s: St| spec_valid_tcp_step(s, s) && spec_valid_tcp_transition(s, s),
        forall|s: St| spec_valid_tcp_step(s, St::Closed) && spec_valid_tcp_transition(s, St::Closed),
        !spec_valid_tcp_step(St::Closed, St::Established),
        !spec_valid_tcp_step(St::Listen, St::Established),
        !spec_valid_tcp_step(St::SynSent, St::FinWait2),
        !spec_valid_tcp_step(St::TimeWait, St::Established),
        !spec_valid_tcp_step(St::FinWait1, St::Established),
        !spec_valid_tcp_step(St::Closing, St::Established),
        !spec_valid_tcp_step(St::LastAck, St::CloseWait),
{
}

pub fn need_reset(st: St) -> (res: bool)
    ensures
        res <==> (st == St::Established || st == St::CloseWait || st == St::FinWait1 || st == St::FinWait2 || st == St::SynRcvd),
{
    matches!(st, St::Established | St::CloseWait | St::FinWait1 | St::FinWait2 | St::SynRcvd)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RstAction {
    Drop,
    ChallengeAck,
    Reset,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AckValidity {
    Valid,
    OldDup,
    ChallengeAck,
}

pub fn tcp_seg_acceptable(rcv_nxt: u32, rcv_wnd: u32, seg_seq: u32, seg_len: u32) -> (ok: bool)
    ensures
        (seg_len == 0 && seg_seq == rcv_nxt) ==> ok,
{
    let wnd = if rcv_wnd >= 0x4000_0000u32 { 0x3fff_ffffu32 } else { rcv_wnd };
    let end_wnd = rcv_nxt.wrapping_add(wnd);
    if seg_len == 0 {
        if wnd == 0 {
            seg_seq == rcv_nxt
        } else {
            seq_le(rcv_nxt, seg_seq) && seq_lt(seg_seq, end_wnd)
        }
    } else {
        if wnd == 0 {
            false
        } else {
            let seg_end = seg_seq.wrapping_add(seg_len - 1);
            (seq_le(rcv_nxt, seg_seq) && seq_lt(seg_seq, end_wnd))
                || (seq_le(rcv_nxt, seg_end) && seq_lt(seg_end, end_wnd))
                || (seq_lt(seg_seq, rcv_nxt) && seq_le(end_wnd, seg_end))
        }
    }
}

pub fn tcp_rst_action(rcv_nxt: u32, rcv_wnd: u32, seg_seq: u32) -> (act: RstAction)
    ensures
        seg_seq == rcv_nxt ==> act == RstAction::Reset,
{
    if !tcp_seg_acceptable(rcv_nxt, rcv_wnd, seg_seq, 0) {
        RstAction::Drop
    } else if seg_seq == rcv_nxt {
        RstAction::Reset
    } else {
        RstAction::ChallengeAck
    }
}

pub fn tcp_check_ack(snd_una: u32, snd_nxt: u32, max_wnd: u32, seg_ack: u32) -> (res: AckValidity) {
    if seq_lt(snd_nxt, seg_ack) {
        return AckValidity::ChallengeAck;
    }
    let wnd = if max_wnd >= 0x4000_0000u32 { 0x3fff_ffffu32 } else { max_wnd };
    let ack_floor = snd_una.wrapping_sub(wnd);
    if seq_lt(seg_ack, ack_floor) {
        AckValidity::ChallengeAck
    } else if seq_le(seg_ack, snd_una) {
        AckValidity::OldDup
    } else {
        AckValidity::Valid
    }
}

pub fn rst_error_for_state(st: St) -> (err: i32)
    ensures
        st == St::SynRcvd ==> err == 0,
        (st == St::CloseWait || st == St::TimeWait || st == St::LastAck || st == St::Closing) ==> err == EPIPE,
        (st != St::SynRcvd && st != St::CloseWait && st != St::TimeWait && st != St::LastAck && st != St::Closing) ==> err == ECONNRESET,
{
    match st {
        St::SynRcvd => 0,
        St::CloseWait | St::TimeWait | St::LastAck | St::Closing => EPIPE,
        _ => ECONNRESET,
    }
}

pub fn rst_reply_ack_seq(seq: u32, data_len: usize, flags: u8) -> (res: u32)
    ensures
        (flags & SYN == 0 && flags & FIN == 0) ==> ({
            #[verifier::truncate]
            let d32 = data_len as u32;
            res == spec_u32_add(seq, d32)
        }),
{
    #[verifier::truncate]
    let d32 = data_len as u32;
    let syn_inc: u32 = if (flags & SYN) != 0 { 1 } else { 0 };
    let fin_inc: u32 = if (flags & FIN) != 0 { 1 } else { 0 };
    seq.wrapping_add(d32).wrapping_add(syn_inc).wrapping_add(fin_inc)
}

pub fn on_listen_state(st: St) -> (res: Result<St, i32>)
    ensures
        res.is_ok() <==> (st == St::Closed || st == St::Listen),
        res.is_ok() ==> ({
            let next = res.unwrap();
            next == St::Listen
                && spec_valid_normal_tcp_transition(st, next)
                && spec_valid_tcp_step(st, next)
                && spec_valid_tcp_transition(st, next)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    match st {
        St::Closed | St::Listen => Ok(St::Listen),
        _ => Err(EINVAL),
    }
}

pub fn on_connect_state(st: St) -> (next: St)
    ensures
        spec_valid_normal_tcp_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        st == St::Closed ==> next == St::SynSent,
{
    match st {
        St::Closed => St::SynSent,
        x => x,
    }
}

pub fn on_passive_syn_state(st: St) -> (next: St)
    ensures
        spec_valid_normal_tcp_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        st == St::Closed ==> next == St::SynRcvd,
{
    match st {
        St::Closed => St::SynRcvd,
        x => x,
    }
}

pub fn on_syn_ack_rcvd_state(st: St) -> (next: St)
    ensures
        spec_valid_normal_tcp_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        st == St::SynSent ==> next == St::Established,
{
    match st {
        St::SynSent => St::Established,
        x => x,
    }
}

pub fn on_syn_rcvd_ack_state(st: St) -> (next: St)
    ensures
        spec_valid_normal_tcp_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        st == St::SynRcvd ==> next == St::Established,
{
    match st {
        St::SynRcvd => St::Established,
        x => x,
    }
}

pub fn on_fin_sent_state(st: St) -> (next: St)
    ensures
        spec_valid_normal_tcp_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        st == St::Established ==> next == St::FinWait1,
        st == St::CloseWait ==> next == St::LastAck,
{
    match st {
        St::Established => St::FinWait1,
        St::CloseWait => St::LastAck,
        s => s,
    }
}

pub fn on_fin_acked_state(st: St) -> (res: (St, bool))
    ensures
        spec_valid_normal_tcp_transition(st, res.0),
        spec_valid_tcp_step(st, res.0),
        spec_valid_tcp_transition(st, res.0),
        res.1 <==> (st == St::LastAck),
{
    match st {
        St::FinWait1 => (St::FinWait2, false),
        St::Closing => (St::TimeWait, false),
        St::LastAck => (St::Closed, true),
        x => (x, false),
    }
}

pub fn on_peer_fin_state(st: St) -> (next: St)
    ensures
        spec_valid_normal_tcp_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        (st == St::Established || st == St::SynRcvd) ==> next == St::CloseWait,
        st == St::FinWait1 ==> next == St::Closing,
        st == St::FinWait2 ==> next == St::TimeWait,
{
    match st {
        St::Established | St::SynRcvd => St::CloseWait,
        St::FinWait1 => St::Closing,
        St::FinWait2 => St::TimeWait,
        x => x,
    }
}

pub fn on_timewait_expire_state(st: St) -> (next: St)
    ensures
        spec_valid_normal_tcp_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        st == St::TimeWait ==> next == St::Closed,
{
    match st {
        St::TimeWait => St::Closed,
        x => x,
    }
}

pub fn on_abort_state(st: St) -> (next: St)
    ensures
        spec_valid_reset_abort_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        next == St::Closed,
{
    let _ = st;
    St::Closed
}

pub fn on_disconnect_state(st: St) -> (next: St)
    ensures
        spec_valid_reset_abort_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        next == St::Closed,
{
    let _ = st;
    St::Closed
}

pub fn on_listen_shutdown_state(st: St, how: u32) -> (next: St)
    ensures
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        (st == St::Listen && how != 1u32) ==> next == St::Closed,
        !(st == St::Listen && how != 1u32) ==> next == st,
{
    if matches!(st, St::Listen) && how != 1 {
        St::Closed
    } else {
        st
    }
}

pub fn on_release_close_state(st: St) -> (next: St)
    ensures
        spec_valid_reset_abort_transition(st, next),
        spec_valid_tcp_step(st, next),
        spec_valid_tcp_transition(st, next),
        next == St::Closed,
{
    let _ = st;
    St::Closed
}

pub fn backoff_rto(rto: u64) -> (next: u64)
    ensures
        next <= RTO_MAX,
        rto >= RTO_MIN ==> next >= RTO_MIN,
{
    if rto >= RTO_MAX / 2 {
        RTO_MAX
    } else {
        rto * 2
    }
}

pub fn compute_window(cap: usize, rcvbuf_len: usize) -> (wnd: u32)
    ensures
        wnd <= 65535u32,
{
    let avail = if cap > rcvbuf_len { cap - rcvbuf_len } else { 0 };
    let clamped = if avail > 65535 { 65535 } else { avail };
    clamped as u32
}

pub fn compute_scaled_window(cap: usize, rcvbuf_len: usize, use_wscale: bool, rcv_wscale: u8) -> (wnd: u32)
    requires
        rcv_wscale <= 14u8,
    ensures
        wnd <= MAX_SCALED_WND,
{
    if use_wscale {
        let avail = if cap > rcvbuf_len { cap - rcvbuf_len } else { 0 };
        let sh = rcv_wscale as usize;
        let scaled = avail >> sh;
        let shifted = if scaled > 65535 { 65535u32 } else { scaled as u32 };
        let s32 = rcv_wscale as u32;
        proof {
            assert((shifted << s32) <= 1_073_725_440u32) by (bit_vector)
                requires shifted <= 65535u32, s32 <= 14u32;
        }
        shifted << s32
    } else {
        compute_window(cap, rcvbuf_len)
    }
}

pub fn compute_advertised_wnd(
    cap: usize,
    rcvbuf_len: usize,
    is_syn: bool,
    use_wscale: bool,
    rcv_wscale: u8,
) -> (res: (u16, u32))
    requires
        rcv_wscale <= 14u8,
    ensures
        res.1 <= MAX_SCALED_WND,
        !use_wscale || is_syn ==> res.1 == res.0 as u32,
{
    if is_syn {
        let w = compute_window(cap, rcvbuf_len) as u16;
        (w, w as u32)
    } else if use_wscale {
        let avail = if cap > rcvbuf_len { cap - rcvbuf_len } else { 0 };
        let sh = rcv_wscale as usize;
        let scaled = avail >> sh;
        let raw = if scaled > 65535 { 65535u16 } else { scaled as u16 };
        let w = if raw == 0 && avail > 0 && rcvbuf_len == 0 { 1u16 } else { raw };
        let w32 = w as u32;
        let s32 = rcv_wscale as u32;
        proof {
            assert((w32 << s32) <= 1_073_725_440u32) by (bit_vector)
                requires w32 <= 65535u32, s32 <= 14u32;
        }
        (w, w32 << s32)
    } else {
        let w = compute_window(cap, rcvbuf_len) as u16;
        (w, w as u32)
    }
}

pub fn scale_peer_wnd(wnd: u32, use_wscale: bool, snd_wscale: u8) -> (eff: u32)
    ensures
        eff <= MAX_SCALED_WND,
{
    let w = if wnd > 65535u32 { 65535u32 } else { wnd };
    if use_wscale {
        let s = if snd_wscale > 14u8 { 14u8 } else { snd_wscale };
        let s32 = s as u32;
        proof {
            assert((w << s32) <= 1_073_725_440u32) by (bit_vector)
                requires w <= 65535u32, s32 <= 14u32;
        }
        w << s32
    } else {
        w
    }
}

pub fn compute_mss(route_mtu: Option<u32>, is_v4: bool) -> (mss: u16)
    ensures
        mss <= 65495u16,
{
    let hdr: u32 = if is_v4 { 40 } else { 60 };
    match route_mtu {
        None => 536u16,
        Some(m) => {
            let sub = if m > hdr { m - hdr } else { 0 };
            let c = if sub > 65495 { 65495 } else { sub };
            c as u16
        }
    }
}

pub fn tcp_eff_mss(mss: usize, use_ts: bool) -> (em: usize)
    ensures
        em >= 64,
        em <= (if mss >= 64 { mss } else { 64 }),
{
    let ts_hdr: usize = if use_ts { 12 } else { 0 };
    let sub = if mss > ts_hdr { mss - ts_hdr } else { 0 };
    if sub < 64 { 64 } else { sub }
}

pub fn tcp_snd_nxt(st: St, snd_una: u32, sent: usize, fin_sent: bool) -> u32 {
    let syn: u32 = match st {
        St::SynSent | St::SynRcvd => 1,
        _ => 0,
    };
    #[verifier::truncate]
    let s32 = sent as u32;
    let fin: u32 = if fin_sent { 1 } else { 0 };
    snd_una.wrapping_add(syn).wrapping_add(s32).wrapping_add(fin)
}

pub fn tcp_backlog_clamp(backlog: i32) -> (res: usize)
    ensures
        1 <= res && res <= 4096,
{
    let b = backlog as usize;
    if b < 1 {
        1
    } else if b > 4096 {
        4096
    } else {
        b
    }
}

pub fn validate_tcp_sockopt(name: u32, x: i32) -> (res: Result<bool, i32>)
{
    match name {
        2 => {
            if x < 0 || x > 32767 || (x != 0 && x < 88) {
                Err(EINVAL)
            } else {
                Ok(true)
            }
        }
        4 | 5 => {
            if x < 1 || x > 32767 { Err(EINVAL) } else { Ok(true) }
        }
        6 => {
            if x < 1 || x > 127 { Err(EINVAL) } else { Ok(true) }
        }
        7 => {
            if x < 1 || x > 255 { Err(EINVAL) } else { Ok(true) }
        }
        1 | 3 | 8 | 9 | 10 | 12 | 16 | 17 | 19 | 23 | 30 | 34 => Ok(true),
        18 | 37 => if x < 0 { Err(EINVAL) } else { Ok(true) },
        27 => if x < 0 || x > 2 { Err(EINVAL) } else { Ok(true) },
        36 => if x < 0 || x > 1 { Err(EINVAL) } else { Ok(true) },
        13 => Ok(false),
        _ => Err(ENOPROTOOPT),
    }
}

#[derive(Clone, Copy)]
pub struct TcpHdr {
    pub sport: u16,
    pub dport: u16,
    pub seq: u32,
    pub ack: u32,
    pub doff: usize,
    pub flags: u8,
    pub wnd: u32,
    pub peer_mss: usize,
    pub peer_wscale: Option<u8>,
    pub peer_sackok: bool,
    pub peer_ts: Option<(u32, u32)>,
}

fn tcp_be16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
{
    let _len = b.len();
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

fn tcp_be32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    let _len = b.len();
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

pub fn parse_tcp_hdr(d: &[u8]) -> (res: Option<TcpHdr>)
    ensures
        res.is_some() ==> ({
            let h = res.unwrap();
            d@.len() >= 20
                && h.doff >= 20
                && h.doff <= 60
                && h.doff % 4 == 0
                && h.doff <= d@.len()
                && h.wnd <= 65535u32
                && h.peer_mss >= 64
                && (h.peer_wscale.is_some() ==> h.peer_wscale.unwrap() <= 14u8)
        }),
{
    let n = d.len();
    if n < 20 {
        return None;
    }
    let b12 = d[12];
    proof {
        assert((b12 >> 4u8) <= 15u8) by (bit_vector);
    }
    let off = ((b12 >> 4) as usize) * 4;
    if off < 20 || off > n {
        return None;
    }
    let sport = tcp_be16(d, 0);
    let dport = tcp_be16(d, 2);
    let seq = tcp_be32(d, 4);
    let ack = tcp_be32(d, 8);
    let flags = d[13];
    let wnd = tcp_be16(d, 14) as u32;
    let mut peer_mss: usize = 536;
    let mut peer_wscale: Option<u8> = None;
    let mut peer_sackok: bool = false;
    let mut peer_ts: Option<(u32, u32)> = None;
    let mut o: usize = 20;
    while o < off
        invariant
            20 <= o && o <= off && off <= 60 && off <= n,
            n == d@.len(),
            peer_mss >= 64,
            peer_wscale.is_some() ==> peer_wscale.unwrap() <= 14u8,
        decreases off - o,
    {
        let kind = d[o];
        if kind == 0 {
            break;
        } else if kind == 1 {
            o = o + 1;
        } else if kind == 2 && off - o >= 4 && d[o + 1] == 4 {
            let m = tcp_be16(d, o + 2) as usize;
            peer_mss = if m < 64 { 64 } else { m };
            o = o + 4;
        } else if kind == 3 && off - o >= 3 && d[o + 1] == 3 {
            let ws = d[o + 2];
            peer_wscale = Some(if ws > 14 { 14 } else { ws });
            o = o + 3;
        } else if kind == 4 && off - o >= 2 && d[o + 1] == 2 {
            peer_sackok = true;
            o = o + 2;
        } else if kind == 8 && off - o >= 10 && d[o + 1] == 10 {
            let tsval = tcp_be32(d, o + 2);
            let tsecr = tcp_be32(d, o + 6);
            peer_ts = Some((tsval, tsecr));
            o = o + 10;
        } else {
            if off - o < 2 || d[o + 1] < 2 {
                break;
            }
            let olen = d[o + 1] as usize;
            if olen > off - o {
                break;
            }
            o = o + olen;
        }
    }
    Some(TcpHdr { sport, dport, seq, ack, doff: off, flags, wnd, peer_mss, peer_wscale, peer_sackok, peer_ts })
}

fn push_tcp_be16(out: &mut Vec<u8>, v: u16)
    ensures
        final(out)@.len() == old(out)@.len() + 2,
        forall|m: int| 0 <= m < old(out)@.len() ==> final(out)@[m] == old(out)@[m],
{
    let b0_16 = v >> 8;
    let b1_16 = v & 0xff;
    proof {
        assert(b0_16 <= 255u16 && b1_16 <= 255u16) by (bit_vector)
            requires b0_16 == (v >> 8u16), b1_16 == (v & 0xffu16);
    }
    out.push(b0_16 as u8);
    out.push(b1_16 as u8);
}

fn push_tcp_be32(out: &mut Vec<u8>, v: u32)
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

pub fn build_tcp_seg_opts_bytes(
    lport: u16,
    rport: u16,
    seq: u32,
    ack_num: u32,
    flags: u8,
    wnd: u16,
    my_mss: u16,
    sackok: bool,
    wscale: Option<u8>,
    ts: Option<(u32, u32)>,
    data: &[u8],
) -> (h: Vec<u8>)
    requires
        data@.len() <= usize::MAX - 40usize,
    ensures
        h@.len() >= 20 + data@.len(),
        h@.len() <= 40 + data@.len(),
        ((h@[12] >> 4u8) as usize) * 4 + data@.len() == h@.len(),
        h@[13] == flags,
{
    let has_syn = (flags & SYN) != 0;
    let has_ts = (flags & RST) == 0 && ts.is_some();
    let opt_len: usize = if has_syn {
        if sackok && has_ts && wscale.is_some() {
            20
        } else {
            let raw: usize = 4
                + (if sackok { 2usize } else { 0usize })
                + (if has_ts { 10usize } else { 0usize })
                + (if wscale.is_some() { 3usize } else { 0usize });
            if raw <= 4 { 4 } else if raw <= 8 { 8 } else if raw <= 12 { 12 } else if raw <= 16 { 16 } else { 20 }
        }
    } else if has_ts {
        12
    } else {
        0
    };
    let hl: usize = 20 + opt_len;
    let doff_words: u8 = if hl == 20 { 5 } else if hl == 24 { 6 } else if hl == 28 { 7 } else if hl == 32 { 8 } else if hl == 36 { 9 } else { 10 };
    let doff_byte: u8 = doff_words << 4u8;
    let mut h = Vec::with_capacity(hl + data.len());
    push_tcp_be16(&mut h, lport);
    push_tcp_be16(&mut h, rport);
    push_tcp_be32(&mut h, seq);
    push_tcp_be32(&mut h, ack_num);
    h.push(doff_byte);
    h.push(flags);
    push_tcp_be16(&mut h, wnd);
    h.push(0); h.push(0);
    h.push(0); h.push(0);
    if has_syn {
        h.push(2); h.push(4);
        push_tcp_be16(&mut h, my_mss);
        if sackok {
            h.push(4); h.push(2);
        }
        if has_ts {
            let (tv, te) = ts.unwrap();
            h.push(8); h.push(10);
            push_tcp_be32(&mut h, tv);
            push_tcp_be32(&mut h, te);
        }
        if sackok && has_ts && wscale.is_some() {
            h.push(1);
        }
        if let Some(ws) = wscale {
            h.push(3); h.push(3); h.push(ws);
        }
    } else if has_ts {
        let (tv, te) = ts.unwrap();
        h.push(1); h.push(1);
        h.push(8); h.push(10);
        push_tcp_be32(&mut h, tv);
        push_tcp_be32(&mut h, te);
    }
    while h.len() < hl
        invariant
            h@.len() >= 20 && h@.len() <= hl,
            hl <= 40,
            h@[12] == doff_byte,
            h@[13] == flags,
        decreases hl - h@.len(),
    {
        h.push(1);
    }
    vfs::vops::vec_extend_from_slice(&mut h, data);
    proof {
        assert((doff_byte >> 4u8) == doff_words) by (bit_vector)
            requires 5u8 <= doff_words && doff_words <= 10u8, doff_byte == (doff_words << 4u8);
    }
    h
}

pub fn tcp_snd_chunk_len(mss: usize, sent: usize, sndbuf_len: usize, wnd: usize) -> (n: usize)
    requires
        sent < sndbuf_len,
        sent < wnd,
    ensures
        n <= mss,
        sent + n <= sndbuf_len,
        sent + n <= wnd,
{
    let rem_buf = sndbuf_len - sent;
    let rem_wnd = wnd - sent;
    let c1 = if mss < rem_buf { mss } else { rem_buf };
    if c1 < rem_wnd { c1 } else { rem_wnd }
}

pub fn tcp_accept_ack_bounds(una: u32, ack: u32, nxt: u32, sent: usize) -> (res: Option<usize>)
    ensures
        res.is_some() ==> ({
            let data_acked = res.unwrap();
            data_acked <= sent && spec_seq_between(ack, una, nxt)
        }),
{
    if !seq_between(ack, una, nxt) {
        return None;
    }
    let acked = ack.wrapping_sub(una) as usize;
    let data_acked = if acked < sent { acked } else { sent };
    Some(data_acked)
}

pub fn tcp_recv_in_order_slice(seq: u32, rcv_nxt: u32, data_len: usize, space: usize) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() ==> ({
            let (skip, take) = res.unwrap();
            skip <= data_len && take <= data_len - skip && take <= space
        }),
{
    #[verifier::truncate]
    let d32 = data_len as u32;
    if !(seq == rcv_nxt || (seq_lt(seq, rcv_nxt) && seq_lt(rcv_nxt, seq.wrapping_add(d32)))) {
        return None;
    }
    let skip = rcv_nxt.wrapping_sub(seq) as usize;
    if skip > data_len {
        return None;
    }
    let rem = data_len - skip;
    let take = if rem < space { rem } else { space };
    Some((skip, take))
}

pub fn tcp_ooo_take(k: u32, v_len: usize, rcv_nxt: u32, room: usize) -> (res: Option<(usize, usize, bool)>)
    ensures
        res.is_some() ==> ({
            let (skip, take, more_left) = res.unwrap();
            skip <= v_len && take <= v_len - skip && take <= room && (more_left <==> (take < v_len - skip))
        }),
{
    #[verifier::truncate]
    let v32 = v_len as u32;
    let end = k.wrapping_add(v32);
    if seq_le(end, rcv_nxt) {
        return None;
    }
    let skip = rcv_nxt.wrapping_sub(k) as usize;
    if skip > v_len {
        return None;
    }
    let rem = v_len - skip;
    let take = if rem < room { rem } else { room };
    Some((skip, take, take < rem))
}

// ---- Production TCP: RFC 6298 RTT/RTO, CUBIC/Reno CC, SACK, PAWS, TCP_INFO -----------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SackBlk {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CongAlgo {
    Cubic,
    Reno,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RttEst {
    pub srtt_us: u64,
    pub rttvar_us: u64,
    pub rto_ns: u64,
}

impl RttEst {
    pub fn initial() -> (res: Self)
        ensures
            res.srtt_us == 0u64,
            res.rttvar_us == 0u64,
            res.rto_ns == 1_000_000_000u64,
            RTO_MIN <= res.rto_ns && res.rto_ns <= RTO_MAX,
    {
        RttEst { srtt_us: 0, rttvar_us: 0, rto_ns: 1_000_000_000 }
    }
}

pub fn rtt_sample(est: &mut RttEst, raw_rtt_us: u64)
    ensures
        final(est).srtt_us <= 120_000_000u64,
        final(est).rttvar_us <= 120_000_000u64,
        RTO_MIN <= final(est).rto_ns && final(est).rto_ns <= RTO_MAX,
{
    let rtt = if raw_rtt_us == 0 { 1u64 } else if raw_rtt_us > 120_000_000u64 { 120_000_000u64 } else { raw_rtt_us };
    let sr = if est.srtt_us > 120_000_000u64 { 120_000_000u64 } else { est.srtt_us };
    let rv = if est.rttvar_us > 120_000_000u64 { 120_000_000u64 } else { est.rttvar_us };
    if sr == 0 {
        est.srtt_us = rtt;
        est.rttvar_us = rtt / 2;
    } else {
        let diff = if sr >= rtt { sr - rtt } else { rtt - sr };
        let var_sum = 3u64 * rv + diff;
        est.rttvar_us = var_sum / 4;
        let srtt_sum = 7u64 * sr + rtt;
        est.srtt_us = srtt_sum / 8;
    }
    let four_var = est.rttvar_us.saturating_mul(4);
    let g_term = if four_var < 1000u64 { 1000u64 } else { four_var };
    let rto_us = est.srtt_us.saturating_add(g_term);
    let rto_ns = if rto_us > 120_000_000u64 { 120_000_000_000u64 } else { rto_us * 1000u64 };
    est.rto_ns = if rto_ns < RTO_MIN { RTO_MIN } else if rto_ns > RTO_MAX { RTO_MAX } else { rto_ns };
}

pub fn icbrt_u64(x: u64) -> (r: u64)
    ensures
        r <= 2_642_245u64,
        x == 0u64 ==> r == 0u64,
        x > 0u64 ==> (r >= 1u64 && (r * r) * r <= x),
{
    if x == 0 {
        return 0;
    }
    let mut lo: u64 = 1;
    let mut hi: u64 = if x < 2_642_245u64 { x } else { 2_642_245u64 };
    let mut ans: u64 = 1;
    while lo <= hi
        invariant
            lo >= 1,
            ans >= 1,
            ans <= 2_642_245u64,
            hi <= 2_642_245u64,
            (ans * ans) * ans <= x,
        decreases hi as int - lo as int + 1,
    {
        let mid = lo + (hi - lo) / 2;
        proof {
            assert(mid * mid <= 2_642_245u64 * 2_642_245u64) by (nonlinear_arith)
                requires mid <= 2_642_245u64;
            assert((mid * mid) * mid <= (2_642_245u64 * 2_642_245u64) * 2_642_245u64) by (nonlinear_arith)
                requires mid <= 2_642_245u64;
        }
        let cube = (mid * mid) * mid;
        if cube <= x {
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
pub struct CubicParams {
    pub fast_convergence: i32,
    pub beta: i32,
    pub initial_ssthresh: i32,
    pub bic_scale: i32,
    pub tcp_friendliness: i32,
    pub hystart: i32,
    pub hystart_detect: i32,
    pub hystart_low_window: i32,
    pub hystart_ack_delta_us: i32,
}

impl CubicParams {
    pub const fn default_cfg() -> (res: Self) {
        CubicParams {
            fast_convergence: 1,
            beta: 717,
            initial_ssthresh: 0,
            bic_scale: 41,
            tcp_friendliness: 1,
            hystart: 1,
            hystart_detect: 3,
            hystart_low_window: 16,
            hystart_ack_delta_us: 2000,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpCong {
    pub algo: CongAlgo,
    pub cwnd: u64,
    pub ssthresh: u64,
    pub cwnd_cnt: u64,
    pub w_max: u64,
    pub w_last_max: u64,
    pub epoch_start_ns: u64,
    pub origin_point: u64,
    pub k_ms: u64,
    pub w_tcp: u64,
    pub ca_state: u8,
    pub recover_seq: u32,
    pub dup_acks: u32,
    pub total_retrans: u32,
    pub cfg: CubicParams,
    pub last_ack_ns: u64,
    pub hystart_round_ns: u64,
    pub hystart_min_us: u64,
    pub hystart_curr_us: u64,
    pub hystart_samples: u8,
}

impl TcpCong {
    pub fn new(algo: CongAlgo, mss: usize) -> (res: Self)
        ensures
            res.cwnd >= 640u64,
            res.ca_state == 0u8,
            res.dup_acks == 0u32,
            res.total_retrans == 0u32,
    {
        let m = if mss < 64 { 64u64 } else if mss > 65535 { 65535u64 } else { mss as u64 };
        TcpCong {
            algo,
            cwnd: m * 10u64, // RFC 6928 IW10
            ssthresh: 0x7fff_ffffu64,
            cwnd_cnt: 0,
            w_max: 0,
            w_last_max: 0,
            epoch_start_ns: 0,
            origin_point: 0,
            k_ms: 0,
            w_tcp: 0,
            ca_state: 0,
            recover_seq: 0,
            dup_acks: 0,
            total_retrans: 0,
            cfg: CubicParams::default_cfg(),
            last_ack_ns: 0,
            hystart_round_ns: 0,
            hystart_min_us: u64::MAX,
            hystart_curr_us: u64::MAX,
            hystart_samples: 0,
        }
    }

    pub fn set_cfg(&mut self, cfg: CubicParams, mss: usize)
        ensures
            final(self).cwnd == old(self).cwnd,
            final(self).algo == old(self).algo,
            final(self).ca_state == old(self).ca_state,
    {
        self.cfg = cfg;
        let m = if mss < 64 { 64u64 } else if mss > 65535 { 65535u64 } else { mss as u64 };
        if self.ca_state == 0 && cfg.initial_ssthresh > 0 && self.ssthresh == 0x7fff_ffffu64 {
            let ss = (cfg.initial_ssthresh as u64).saturating_mul(m);
            let min_ss = m * 2;
            self.ssthresh = if ss < min_ss { min_ss } else { ss };
        }
    }
}

pub fn cong_on_loss(c: &mut TcpCong, mss: usize, recover_seq: u32, is_rto: bool)
    ensures
        final(c).cwnd >= 64u64,
        final(c).ssthresh >= 128u64,
        final(c).algo == old(c).algo,
        final(c).total_retrans == old(c).total_retrans,
        final(c).recover_seq == recover_seq,
        is_rto ==> (final(c).ca_state == 4u8 && final(c).dup_acks == 0u32),
        !is_rto ==> final(c).ca_state == 3u8,
{
    let m = if mss < 64 { 64u64 } else if mss > 65535 { 65535u64 } else { mss as u64 };
    c.epoch_start_ns = 0;
    c.hystart_samples = 0;
    c.hystart_min_us = u64::MAX;
    c.hystart_curr_us = u64::MAX;
    let two_m = m * 2;
    let cwnd_safe = if c.cwnd > 0x1_0000_0000u64 { 0x1_0000_0000u64 } else { c.cwnd };
    if c.algo == CongAlgo::Cubic {
        let beta: u64 = if c.cfg.beta <= 0 {
            1u64
        } else if c.cfg.beta >= 1024 {
            1023u64
        } else {
            c.cfg.beta as u64
        };
        if c.cfg.fast_convergence != 0 && cwnd_safe < c.w_last_max {
            c.w_last_max = cwnd_safe;
            c.w_max = cwnd_safe.saturating_mul(1024u64 + beta) / 2048u64;
        } else {
            c.w_last_max = cwnd_safe;
            c.w_max = cwnd_safe;
        }
        let ss = cwnd_safe.saturating_mul(beta) >> 10u64;
        c.ssthresh = if ss < two_m { two_m } else { ss };
    } else {
        let ss = cwnd_safe / 2u64;
        c.ssthresh = if ss < two_m { two_m } else { ss };
    }
    c.recover_seq = recover_seq;
    if is_rto {
        c.ca_state = 4; // TCP_CA_Loss
        c.cwnd = m;
        c.cwnd_cnt = 0;
        c.dup_acks = 0;
    } else {
        c.ca_state = 3; // TCP_CA_Recovery
        c.cwnd = c.ssthresh.saturating_add(m * 3u64);
        c.cwnd_cnt = 0;
    }
}

/// Computes W_cubic(t_ms) in bytes for given `w_max`, `k_ms`, `t_ms`, and `mss`.
pub fn cubic_w_target(origin_bytes: u64, k_ms: u64, t_ms: u64, mss: u64) -> (res: u64)
    ensures
        t_ms >= k_ms ==> res >= origin_bytes,
        t_ms < k_ms ==> res >= 128u64,
{
    let m = if mss < 64 { 64u64 } else if mss > 65535 { 65535u64 } else { mss };
    let dt_ms = if t_ms >= k_ms { t_ms - k_ms } else { k_ms - t_ms };
    // Work in 10ms units capped at 10_000 (100 seconds) so cube stays safely inside u64.
    let dt10 = dt_ms / 10u64;
    let dc = if dt10 > 10_000u64 { 10_000u64 } else { dt10 };
    proof {
        assert(dc * dc <= 100_000_000u64) by (nonlinear_arith)
            requires dc <= 10_000u64;
        assert((dc * dc) * dc <= 1_000_000_000_000u64) by (nonlinear_arith)
            requires dc <= 10_000u64;
    }
    // C = 0.4 -> delta_segs = 410 * (dc/100)^3 / 1024 = (410 * dc^3) / 1_024_000_000
    let cube = (dc * dc) * dc;
    let delta_segs = (cube / 1_000_000u64).saturating_mul(410u64) >> 10u64;
    let delta_bytes = delta_segs.saturating_mul(m);
    if t_ms >= k_ms {
        origin_bytes.saturating_add(delta_bytes)
    } else if origin_bytes > delta_bytes {
        let sub = origin_bytes - delta_bytes;
        if sub < m * 2u64 { m * 2u64 } else { sub }
    } else {
        m * 2u64
    }
}

pub fn cong_on_ack(c: &mut TcpCong, acked: u64, mss: usize, rtt_ms: u64, now_ns: u64, snd_una: u32)
    ensures
        old(c).cwnd >= 64u64 ==> final(c).cwnd >= 64u64,
        final(c).algo == old(c).algo,
{
    let m = if mss < 64 { 64u64 } else if mss > 65535 { 65535u64 } else { mss as u64 };
    if c.ca_state == 3 {
        if seq_ge(snd_una, c.recover_seq) {
            c.ca_state = 0;
            c.dup_acks = 0;
            c.cwnd = if c.cwnd < c.ssthresh { c.cwnd } else { c.ssthresh };
            if c.cwnd < m { c.cwnd = m; }
        } else {
            return;
        }
    } else if c.ca_state == 4 {
        if seq_ge(snd_una, c.recover_seq) {
            c.ca_state = 0;
        }
    }
    c.dup_acks = 0;
    // Idle restart epoch shift if quiet for >1s.
    if c.epoch_start_ns > 0 && c.last_ack_ns > 0 && now_ns > c.last_ack_ns {
        let gap = now_ns - c.last_ack_ns;
        if gap > 1_000_000_000u64 {
            c.epoch_start_ns = c.epoch_start_ns.saturating_add(gap);
            if c.epoch_start_ns > now_ns {
                c.epoch_start_ns = now_ns;
            }
        }
    }
    c.last_ack_ns = now_ns;
    if c.cwnd < c.ssthresh {
        // HyStart delay detection in CUBIC Slow Start.
        if c.algo == CongAlgo::Cubic && c.cfg.hystart != 0 && c.ca_state == 0 {
            let rtt_us = rtt_ms.saturating_mul(1000u64);
            if rtt_us > 0 {
                if rtt_us < c.hystart_min_us {
                    c.hystart_min_us = rtt_us;
                }
                if rtt_us < c.hystart_curr_us {
                    c.hystart_curr_us = rtt_us;
                }
                if c.hystart_samples < 16 {
                    c.hystart_samples = c.hystart_samples + 1;
                }
                let low_w = if c.cfg.hystart_low_window < 1 { 1u64 } else { c.cfg.hystart_low_window as u64 };
                if (c.cfg.hystart_detect & 2) != 0
                    && c.hystart_samples >= 8
                    && c.cwnd >= low_w.saturating_mul(m)
                {
                    let base = c.hystart_min_us;
                    let thr = if base >> 3u64 < 4000u64 {
                        4000u64
                    } else if base >> 3u64 > 16_000u64 {
                        16_000u64
                    } else {
                        base >> 3u64
                    };
                    if c.hystart_curr_us > base.saturating_add(thr) {
                        c.ssthresh = c.cwnd;
                        return;
                    }
                }
            }
        }
        // Slow start: increase cwnd by acked bytes (RFC 5681 / ABC capped at 2*MSS)
        let inc = if acked > m * 2u64 { m * 2u64 } else { acked };
        c.cwnd = c.cwnd.saturating_add(inc);
        return;
    }
    // Congestion avoidance
    if c.algo == CongAlgo::Reno {
        c.cwnd_cnt = c.cwnd_cnt.saturating_add(acked.saturating_mul(m));
        let cur = if c.cwnd < m { m } else { c.cwnd };
        if c.cwnd_cnt >= cur {
            let steps = c.cwnd_cnt / cur;
            let inc = steps.saturating_mul(m);
            c.cwnd = c.cwnd.saturating_add(inc);
            c.cwnd_cnt = c.cwnd_cnt % cur;
        }
        return;
    }
    // CUBIC congestion avoidance (RFC 8312)
    if c.epoch_start_ns == 0 {
        c.epoch_start_ns = now_ns;
        if c.cwnd < c.w_max {
            let d_segs = (c.w_max - c.cwnd) / m;
            let d_clamped = if d_segs > 10_000_000u64 { 10_000_000u64 } else { d_segs };
            let bs: u64 = if c.cfg.bic_scale <= 0 { 41u64 } else if c.cfg.bic_scale > 1024 { 1024u64 } else { c.cfg.bic_scale as u64 };
            let denom = bs * 10u64;
            let scaled = (d_clamped * 1024u64) / denom;
            c.k_ms = icbrt_u64(scaled).saturating_mul(1000u64);
            c.origin_point = c.w_max;
        } else {
            c.k_ms = 0;
            c.origin_point = c.cwnd;
        }
        c.w_tcp = c.cwnd;
        c.cwnd_cnt = 0;
    }
    let elapsed_ms = if now_ns >= c.epoch_start_ns { (now_ns - c.epoch_start_ns) / 1_000_000u64 } else { 0u64 };
    let t_ms = elapsed_ms.saturating_add(rtt_ms);
    let w_cub = cubic_w_target(c.origin_point, c.k_ms, t_ms, m);
    let target = if c.cfg.tcp_friendliness != 0 {
        let beta: u64 = if c.cfg.beta <= 0 { 1u64 } else if c.cfg.beta >= 1024 { 1023u64 } else { c.cfg.beta as u64 };
        let w_safe = if c.w_tcp < m { m } else { c.w_tcp };
        let num = (1024u64 - beta).saturating_mul(3072u64);
        let alpha_1024 = num / (1024u64 + beta);
        c.cwnd_cnt = c.cwnd_cnt.saturating_add(acked.saturating_mul(m).saturating_mul(alpha_1024) >> 10u64);
        if c.cwnd_cnt >= w_safe {
            let steps = c.cwnd_cnt / w_safe;
            c.w_tcp = c.w_tcp.saturating_add(steps.saturating_mul(m));
            c.cwnd_cnt = c.cwnd_cnt % w_safe;
        }
        if w_cub > c.w_tcp { w_cub } else { c.w_tcp }
    } else {
        w_cub
    };
    if target > c.cwnd {
        let diff = target - c.cwnd;
        let step = if diff > m { m } else { diff };
        c.cwnd = c.cwnd.saturating_add(step);
    }
}

pub fn paws_check(ts_recent: u32, seg_tsval: u32) -> bool {
    let diff = seg_tsval.wrapping_sub(ts_recent);
    diff <= 0x8000_0000u32
}

pub fn parse_tcp_sack_opts(d: &[u8], doff: usize) -> (res: ([SackBlk; 4], usize))
    ensures
        res.1 <= 4usize,
{
    let mut out = [SackBlk { start: 0, end: 0 }; 4];
    let mut cnt: usize = 0;
    let lim = if doff > d.len() { d.len() } else { doff };
    if lim <= 20 {
        return (out, 0);
    }
    let mut o: usize = 20;
    while o < lim
        invariant
            20 <= o <= lim <= d@.len(),
            cnt <= 4,
        decreases lim - o,
    {
        let kind = d[o];
        if kind == 0 {
            break;
        } else if kind == 1 {
            o += 1;
        } else {
            if lim - o < 2 || d[o + 1] < 2 {
                break;
            }
            let olen = d[o + 1] as usize;
            if olen > lim - o {
                break;
            }
            if kind == 5 && olen >= 10 && ((olen - 2) % 8) == 0 {
                let mut k: usize = 2;
                while k <= olen && olen - k >= 8 && cnt < 4
                    invariant
                        2 <= k <= olen <= lim - o,
                        o + olen <= d@.len(),
                        cnt <= 4,
                    decreases olen - k,
                {
                    let s = tcp_be32(d, o + k);
                    let e = tcp_be32(d, o + k + 4);
                    out[cnt] = SackBlk { start: s, end: e };
                    cnt += 1;
                    k += 8;
                }
            }
            o += olen;
        }
    }
    (out, cnt)
}

pub fn push_sack_blk(sacks: &mut Vec<SackBlk>, start: u32, seg_len: usize) -> (full: bool)
    requires
        old(sacks)@.len() < 3,
    ensures
        final(sacks)@.len() <= 3,
        !full ==> final(sacks)@.len() < 3,
{
    #[verifier::truncate]
    let len32 = seg_len as u32;
    let e = start.wrapping_add(len32);
    let n = sacks.len();
    if n > 0 {
        let last = sacks[n - 1];
        if last.end == start {
            sacks[n - 1] = SackBlk { start: last.start, end: e };
            return false;
        }
    }
    sacks.push(SackBlk { start, end: e });
    sacks.len() >= 3
}

pub fn build_tcp_seg_full_bytes(
    lport: u16,
    rport: u16,
    seq: u32,
    ack_num: u32,
    flags: u8,
    wnd: u16,
    my_mss: u16,
    sackok: bool,
    wscale: Option<u8>,
    ts: Option<(u32, u32)>,
    sacks: &[SackBlk],
    data: &[u8],
) -> (h: Vec<u8>)
    requires
        data@.len() <= usize::MAX - 60usize,
    ensures
        h@.len() >= 20 + data@.len(),
        h@.len() <= 60 + data@.len(),
        ((h@[12] >> 4u8) as usize) * 4 + data@.len() == h@.len(),
        h@[13] == flags,
{
    if (flags & SYN) != 0 || sacks.len() == 0 {
        return build_tcp_seg_opts_bytes(lport, rport, seq, ack_num, flags, wnd, my_mss, sackok, wscale, ts, data);
    }
    let has_ts = (flags & RST) == 0 && ts.is_some();
    let max_sacks: usize = if has_ts { 3 } else { 4 };
    let scount = if sacks.len() < max_sacks { sacks.len() } else { max_sacks };
    if scount == 0 {
        return build_tcp_seg_opts_bytes(lport, rport, seq, ack_num, flags, wnd, my_mss, sackok, wscale, ts, data);
    }
    let opt_len = (if has_ts { 12usize } else { 0usize }) + 4usize + scount * 8usize;
    let hl = 20usize + opt_len;
    let doff_words: u8 = if hl == 24 { 6 } else if hl == 28 { 7 } else if hl == 32 { 8 } else if hl == 36 { 9 } else if hl == 40 { 10 } else if hl == 44 { 11 } else if hl == 48 { 12 } else if hl == 52 { 13 } else if hl == 56 { 14 } else { 15 };
    let doff_byte = doff_words << 4u8;
    let mut h = Vec::with_capacity(hl + data.len());
    push_tcp_be16(&mut h, lport);
    push_tcp_be16(&mut h, rport);
    push_tcp_be32(&mut h, seq);
    push_tcp_be32(&mut h, ack_num);
    h.push(doff_byte);
    h.push(flags);
    push_tcp_be16(&mut h, wnd);
    h.push(0); h.push(0);
    h.push(0); h.push(0);
    if has_ts {
        let (tv, te) = ts.unwrap();
        h.push(1); h.push(1);
        h.push(8); h.push(10);
        push_tcp_be32(&mut h, tv);
        push_tcp_be32(&mut h, te);
    }
    h.push(1); h.push(1);
    h.push(5);
    #[verifier::truncate]
    let slen_b = (2usize + scount * 8usize) as u8;
    h.push(slen_b);
    let mut i: usize = 0;
    while i < scount
        invariant
            0 <= i <= scount <= sacks@.len(),
            h@.len() == 20 + (if has_ts { 12usize } else { 0usize }) + 4 + i * 8,
            hl == 20 + (if has_ts { 12usize } else { 0usize }) + 4 + scount * 8,
            scount <= 4,
            24 <= hl && hl <= 60,
            h@[12] == doff_byte,
            h@[13] == flags,
        decreases scount - i,
    {
        push_tcp_be32(&mut h, sacks[i].start);
        push_tcp_be32(&mut h, sacks[i].end);
        i += 1;
    }
    vfs::vops::vec_extend_from_slice(&mut h, data);
    proof {
        assert((doff_byte >> 4u8) == doff_words) by (bit_vector)
            requires 5u8 <= doff_words && doff_words <= 15u8, doff_byte == (doff_words << 4u8);
    }
    h
}

pub fn patch_tcp_csum(lip: u128, rip: u128, h: &mut Vec<u8>)
    requires
        old(h)@.len() >= 20,
    ensures
        final(h)@.len() == old(h)@.len(),
        final(h)@[13] == old(h)@[13],
{
    vfs::vops::vec_set(h, 16, 0u8);
    vfs::vops::vec_set(h, 17, 0u8);
    let p = crate::ip::pseudo(lip, rip, crate::ip::PROTO_TCP, h.len());
    let s = crate::ip::csum_add(p, h.as_slice());
    let c = crate::ip::csum_fold(s);
    let c0_16 = c >> 8;
    let c1_16 = c & 0xff;
    proof {
        assert(c0_16 <= 255u16 && c1_16 <= 255u16) by (bit_vector)
            requires c0_16 == (c >> 8u16), c1_16 == (c & 0xffu16);
    }
    vfs::vops::vec_set(h, 16, c0_16 as u8);
    vfs::vops::vec_set(h, 17, c1_16 as u8);
}

pub fn build_tcp_seg_checksummed_bq_into(
    lip: u128,
    rip: u128,
    lport: u16,
    rport: u16,
    seq: u32,
    ack_num: u32,
    flags: u8,
    wnd: u16,
    my_mss: u16,
    sackok: bool,
    wscale: Option<u8>,
    ts: Option<(u32, u32)>,
    sacks: &[SackBlk],
    bq: &ByteQueue,
    off: usize,
    data_len: usize,
    skip_csum: bool,
    h: &mut Vec<u8>,
)
    requires
        bq.inv(),
    ensures
        final(h)@.len() >= 20,
        final(h)@[13] == flags,
{
    let blen = bq.len();
    let avail = if off <= blen { blen - off } else { 0usize };
    let clamped = if data_len <= avail { data_len } else { avail };
    let max_d = usize::MAX - 60usize;
    let take = if clamped <= max_d { clamped } else { max_d };
    h.clear();
    if (flags & SYN) == 0 && sacks.len() == 0 {
        let has_ts = (flags & RST) == 0 && ts.is_some();
        let hl: usize = if has_ts { 32 } else { 20 };
        let doff_byte: u8 = if has_ts { 8u8 << 4u8 } else { 5u8 << 4u8 };
        h.reserve(hl + take);
        push_tcp_be16(h, lport);
        push_tcp_be16(h, rport);
        push_tcp_be32(h, seq);
        push_tcp_be32(h, ack_num);
        h.push(doff_byte);
        h.push(flags);
        push_tcp_be16(h, wnd);
        h.push(0); h.push(0);
        h.push(0); h.push(0);
        if has_ts {
            let (tv, te) = ts.unwrap();
            h.push(1); h.push(1);
            h.push(8); h.push(10);
            push_tcp_be32(h, tv);
            push_tcp_be32(h, te);
        }
    } else {
        let hdr = build_tcp_seg_full_bytes(
            lport,
            rport,
            seq,
            ack_num,
            flags,
            wnd,
            my_mss,
            sackok,
            wscale,
            ts,
            sacks,
            &[],
        );
        h.reserve(hdr.len() + take);
        vfs::vops::vec_extend_from_slice(h, hdr.as_slice());
    }
    if take > 0 && off <= blen {
        bq.append_to_vec(off, take, h);
    }
    if !skip_csum {
        patch_tcp_csum(lip, rip, h);
    }
}

pub fn build_tcp_seg_checksummed(
    lip: u128,
    rip: u128,
    lport: u16,
    rport: u16,
    seq: u32,
    ack_num: u32,
    flags: u8,
    wnd: u16,
    my_mss: u16,
    sackok: bool,
    wscale: Option<u8>,
    ts: Option<(u32, u32)>,
    sacks: &[SackBlk],
    data: &[u8],
) -> (h: Vec<u8>)
    ensures
        h@.len() >= 20,
        h@[13] == flags,
{
    let max_d = usize::MAX - 60usize;
    let payload: &[u8] = if data.len() <= max_d { data } else { &data[..max_d] };
    let mut h = build_tcp_seg_full_bytes(
        lport,
        rport,
        seq,
        ack_num,
        flags,
        wnd,
        my_mss,
        sackok,
        wscale,
        ts,
        sacks,
        payload,
    );
    let p = crate::ip::pseudo(lip, rip, crate::ip::PROTO_TCP, h.len());
    let s = crate::ip::csum_add(p, &h);
    let c = crate::ip::csum_fold(s);
    let c0_16 = c >> 8;
    let c1_16 = c & 0xff;
    proof {
        assert(c0_16 <= 255u16 && c1_16 <= 255u16) by (bit_vector)
            requires c0_16 == (c >> 8u16), c1_16 == (c & 0xffu16);
    }
    h[16] = c0_16 as u8;
    h[17] = c1_16 as u8;
    h
}

/// The offset one past the highest byte the peer has SACKed, or 0.
pub fn sack_high_off(snd_una: u32, sent: usize, sacks: &[SackBlk]) -> (hi: usize)
    ensures
        hi <= sent,
{
    let mut hi_off: usize = 0;
    let mut i: usize = 0;
    while i < sacks.len()
        invariant
            0 <= i <= sacks@.len(),
            hi_off <= sent,
        decreases sacks@.len() - i,
    {
        let blk = sacks[i];
        if seq_gt(blk.end, snd_una) && seq_lt(blk.start, blk.end) {
            let e_off = blk.end.wrapping_sub(snd_una) as usize;
            let e_clamped = if e_off < sent { e_off } else { sent };
            if e_clamped > hi_off {
                hi_off = e_clamped;
            }
        }
        i += 1;
    }
    hi_off
}

/// How much of the `len` bytes at `seq` comes before the next SACKed block.
pub fn sack_hole_len(seq: u32, len: usize, sacks: &[SackBlk]) -> (res: usize)
    ensures
        res <= len,
        len >= 1 ==> res >= 1,
{
    let mut res = len;
    let mut i: usize = 0;
    while i < sacks.len()
        invariant
            0 <= i <= sacks@.len(),
            res <= len,
            len >= 1 ==> res >= 1,
        decreases sacks@.len() - i,
    {
        let blk = sacks[i];
        if seq_gt(blk.start, seq) {
            let d = blk.start.wrapping_sub(seq) as usize;
            if d >= 1 && d < res {
                res = d;
            }
        }
        i += 1;
    }
    res
}

pub fn sack_first_hole(snd_una: u32, sent: usize, mss: usize, sacks: &[SackBlk]) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() ==> ({
            let (off, len) = res.unwrap();
            off < sent && len >= 1 && len <= mss && off + len <= sent
        }),
{
    if sacks.len() == 0 || sent == 0 || mss == 0 {
        return None;
    }
    let hi_off = sack_high_off(snd_una, sent, sacks);
    if hi_off == 0 {
        return None;
    }
    // Walk from offset 0 finding first byte not inside any SACK block
    let mut off: usize = 0;
    let mut iter: usize = 0;
    while off < hi_off && iter < 8
        invariant
            0 <= off <= hi_off <= sent,
            mss > 0,
        decreases 8 - iter,
    {
        let mut next_cov = off;
        let mut j: usize = 0;
        while j < sacks.len()
            invariant
                0 <= j <= sacks@.len(),
                off <= next_cov <= hi_off,
            decreases sacks@.len() - j,
        {
            let blk = sacks[j];
            #[verifier::truncate]
            let off32 = off as u32;
            let seq = snd_una.wrapping_add(off32);
            if seq_le(blk.start, seq) && seq_lt(seq, blk.end) {
                let end_off = blk.end.wrapping_sub(snd_una) as usize;
                let ec = if end_off < hi_off { end_off } else { hi_off };
                if ec > next_cov {
                    next_cov = ec;
                }
            }
            j += 1;
        }
        if next_cov == off {
            let rem = hi_off - off;
            let len = if rem < mss { rem } else { mss };
            return Some((off, len));
        }
        off = next_cov;
        iter += 1;
    }
    None
}

pub fn cong_algo_from_bytes(b: &[u8]) -> Option<CongAlgo> {
    if b.len() >= 5 && b[0] == b'c' && b[1] == b'u' && b[2] == b'b' && b[3] == b'i' && b[4] == b'c' && (b.len() == 5 || b[5] == 0) {
        Some(CongAlgo::Cubic)
    } else if b.len() >= 4 && b[0] == b'r' && b[1] == b'e' && b[2] == b'n' && b[3] == b'o' && (b.len() == 4 || b[4] == 0) {
        Some(CongAlgo::Reno)
    } else {
        None
    }
}

pub fn put_le32_tcp_info(buf: &mut Vec<u8>, off: usize, val: u32)
    requires
        off <= usize::MAX - 4,
        off + 4 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    #[verifier::truncate] let b0 = (val & 0xff) as u8;
    #[verifier::truncate] let b1 = ((val >> 8) & 0xff) as u8;
    #[verifier::truncate] let b2 = ((val >> 16) & 0xff) as u8;
    #[verifier::truncate] let b3 = ((val >> 24) & 0xff) as u8;
    buf[off] = b0;
    buf[off + 1] = b1;
    buf[off + 2] = b2;
    buf[off + 3] = b3;
}

pub fn tcp_ts_ms(now_ns: u64, offset: u32) -> u32 {
    #[verifier::truncate]
    let ms = (now_ns / 1_000_000) as u32;
    ms.wrapping_add(offset)
}

pub fn tcp_mss_for_mtu(mtu: u32, v4: bool) -> (mss: u16)
    ensures
        64u16 <= mss && mss <= 65495u16,
{
    let hdr = if v4 { 40u32 } else { 60u32 };
    let eff = if mtu > hdr { mtu - hdr } else { 0u32 };
    let clamped = if eff < 64u32 { 64u32 } else if eff > 65495u32 { 65495u32 } else { eff };
    clamped as u16
}

pub fn tcp_parse_sockaddr(a: &[u8], fam: u16, v6only: bool, connect: bool) -> Result<(u128, u16), i32> {
    if fam == crate::sock::AF_INET {
        if a.len() < 16 { return Err(EINVAL); }
        if crate::inet::family_of(a) != crate::sock::AF_INET { return Err(crate::sock::EAFNOSUPPORT_); }
        let (ip, port) = crate::inet::parse(a)?;
        let tip = if connect && ip == 0 { crate::iface::LOOP4 } else { ip };
        return Ok((crate::inet::v4(tip), port));
    }
    let (x, port, _) = crate::inet::parse6(a)?;
    if crate::inet::is_v4(x) && v6only && !(x == crate::inet::v4(0) && !connect) {
        return Err(if connect { ENETUNREACH } else { EINVAL });
    }
    let out = if connect && x == 0 {
        crate::iface::LOOP6
    } else if connect && x == crate::inet::v4(0) {
        crate::inet::v4(crate::iface::LOOP4)
    } else {
        x
    };
    Ok((out, port))
}

pub fn pack_tcp_info(
    st: u8,
    ca_state: u8,
    retrans: u8,
    probes: u8,
    opts_bits: u8,
    wscale_byte: u8,
    rto_us: u32,
    ato_us: u32,
    snd_mss: u32,
    rcv_mss: u32,
    unacked: u32,
    sacked: u32,
    last_data_sent: u32,
    last_ack_sent: u32,
    last_data_recv: u32,
    last_ack_recv: u32,
    pmtu: u32,
    rcv_ssthresh: u32,
    rtt_us: u32,
    rttvar_us: u32,
    snd_ssthresh: u32,
    snd_cwnd: u32,
    advmss: u32,
    reordering: u32,
    snd_wnd: u32,
    total_retrans: u32,
) -> (v: Vec<u8>)
    ensures
        v@.len() == 104usize,
{
    let mut v = Vec::with_capacity(104);
    let mut k = 0usize;
    while k < 104
        invariant v@.len() == k && k <= 104,
        decreases 104 - k,
    {
        v.push(0);
        k = k + 1;
    }
    v[0] = st;
    v[1] = ca_state;
    v[2] = retrans;
    v[3] = probes;
    v[4] = retrans;
    v[5] = opts_bits;
    v[6] = wscale_byte;
    put_le32_tcp_info(&mut v, 8, rto_us);
    put_le32_tcp_info(&mut v, 12, ato_us);
    put_le32_tcp_info(&mut v, 16, snd_mss);
    put_le32_tcp_info(&mut v, 20, rcv_mss);
    put_le32_tcp_info(&mut v, 24, unacked);
    put_le32_tcp_info(&mut v, 28, sacked);
    put_le32_tcp_info(&mut v, 44, last_data_sent);
    put_le32_tcp_info(&mut v, 48, last_ack_sent);
    put_le32_tcp_info(&mut v, 52, last_data_recv);
    put_le32_tcp_info(&mut v, 56, last_ack_recv);
    put_le32_tcp_info(&mut v, 60, pmtu);
    put_le32_tcp_info(&mut v, 64, rcv_ssthresh);
    put_le32_tcp_info(&mut v, 68, rtt_us);
    put_le32_tcp_info(&mut v, 72, rttvar_us);
    put_le32_tcp_info(&mut v, 76, snd_ssthresh);
    put_le32_tcp_info(&mut v, 80, snd_cwnd);
    put_le32_tcp_info(&mut v, 84, advmss);
    put_le32_tcp_info(&mut v, 88, reordering);
    put_le32_tcp_info(&mut v, 96, snd_wnd);
    put_le32_tcp_info(&mut v, 100, total_retrans);
    v
}

pub fn tcp_listener_hash(src: u128, dst: u128, sport: u16, dport: u16, pool_len: usize) -> (idx: usize)
    requires
        pool_len > 0,
    ensures
        idx < pool_len,
{
    let mix: u128 = src ^ dst ^ ((sport as u128) << 16u128) ^ (dport as u128);
    #[verifier::truncate]
    let m_u = mix as usize;
    m_u % pool_len
}

pub fn tcp_syn_queue_admit(max_backlog: usize, backlog_len: usize, syn_backlog_cnt: usize) -> (res: (bool, bool)) {
    let syn_cap = if max_backlog < 32 { 32 } else if max_backlog > 4096 { 4096 } else { max_backlog };
    let aq = backlog_len > max_backlog;
    let sq = syn_backlog_cnt >= syn_cap;
    (aq, sq)
}

pub fn tcp_zc_merges(last_hi: u32, seq: u32) -> (res: bool) {
    last_hi.wrapping_add(1) == seq
}

#[derive(Clone, Copy)]
pub struct TcpPeerOpts {
    pub wscale: Option<u8>,
    pub sackok: bool,
    pub ts: Option<(u32, u32)>,
    pub allow_ws: bool,
    pub allow_sack: bool,
    pub allow_ts: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynSentStep {
    Ignore,
    SendRst,
    AttemptFail,
    Established,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DupAckAction {
    None,
    FastRetrans(usize, usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeepaliveAction {
    None,
    Probe(u32),
    Timeout,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynRcvdTimeout {
    DeferEstablished,
    Drop,
    Retry(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataTimeout {
    None,
    ZeroWndProbe(u8, u32),
    SnmpTimeoutFail,
    RetransData(usize),
    RetransFin(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShutdownOutcome {
    ListenHandled,
    NoOutput,
    NeedOutput,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReleaseAction {
    Noop,
    CloseListener,
    CloseUnhash,
    ResetAndClose { snd_nxt: u32, was_syn_rcvd: bool },
    QueueFinOutput { was_syn_rcvd: bool },
}

pub struct TcpCore {
    pub st: St,
    pub lip: u128,
    pub lport: u16,
    pub rip: u128,
    pub rport: u16,
    pub iss: u32,
    pub snd_una: u32,
    pub snd_wnd: u32,
    pub rcv_nxt: u32,
    pub sndbuf: ByteQueue,
    pub sent: usize,
    pub lost_out: usize,
    pub retrans_out: usize,
    pub rtx_cursor: usize,
    pub reordering: u32,
    pub snd_cwnd_clamp: u32,
    pub rto_min_ns: u64,
    pub tfo_req_cookie: bool,
    pub tfo_cookie: [u8; 16],
    pub tfo_cookie_len: u8,
    pub fin_queued: bool,
    pub fin_sent: bool,
    pub rcvbuf: ByteQueue,
    pub peer_fin: bool,
    pub mss: usize,
    pub my_mss: u16,
    pub rto: u64,
    pub rtt: RttEst,
    pub cong: TcpCong,
    pub peer_sacks: [SackBlk; 4],
    pub peer_sack_cnt: usize,
    pub unacked_ts: Option<(u32, u64)>,
    pub retrans_active: bool,
    pub first_unacked_ns: Option<u64>,
    pub delack_deadline: Option<u64>,
    pub delack_segs: u8,
    pub ka_probes: u8,
    pub ka_next_ns: u64,
    pub last_data_sent_ns: u64,
    pub last_ack_sent_ns: u64,
    pub last_data_recv_ns: u64,
    pub last_ack_recv_ns: u64,
    pub pmtu_last: u32,
    pub syn_backlog_cnt: usize,
    pub defer_wait_data: bool,
    pub deadline: Option<u64>,
    pub retries: u32,
    pub max_backlog: usize,
    pub shut_rd: bool,
    pub shut_wr: bool,
    pub was_connected: bool,
    pub more: bool,
    pub port_locked: bool,
    pub addr_locked: bool,
    pub adv_wnd: u32,
    pub oif: u32,
    pub snd_wscale: u8,
    pub rcv_wscale: u8,
    pub use_wscale: bool,
    pub use_sack: bool,
    pub use_ts: bool,
    pub ts_recent: u32,
    pub ts_offset: u32,
    pub zc_seq: u32,
}

impl TcpCore {
    pub closed spec fn spec_st(&self) -> St {
        self.st
    }

    pub closed spec fn spec_sent(&self) -> usize {
        self.sent
    }

    pub closed spec fn spec_sndbuf_len(&self) -> nat {
        self.sndbuf.view().len()
    }

    pub closed spec fn spec_rcvbuf_len(&self) -> nat {
        self.rcvbuf.view().len()
    }

    pub closed spec fn inv(&self) -> bool {
        self.sndbuf.inv()
            && self.rcvbuf.inv()
            && (self.sent as int) <= self.sndbuf.view().len()
            && self.lost_out <= self.sent
            && self.retrans_out <= self.sent
            && self.rtx_cursor <= self.sent
            && self.mss >= 64usize
            && self.rto >= RTO_MIN
            && self.rto <= RTO_MAX
            && self.rto_min_ns >= RTO_MIN
            && self.rto_min_ns <= RTO_MAX
            && self.tfo_cookie_len <= 16u8
            && self.rtt.srtt_us <= 120_000_000u64
            && self.rtt.rttvar_us <= 120_000_000u64
            && self.rtt.rto_ns >= RTO_MIN
            && self.rtt.rto_ns <= RTO_MAX
            && self.cong.cwnd >= 64u64
            && self.snd_wscale <= 14u8
            && self.rcv_wscale <= 14u8
            && self.peer_sack_cnt <= 4usize
    }

    pub fn new(any_addr: u128, algo: CongAlgo) -> (c: Self)
        ensures
            c.inv(),
            c.spec_st() == St::Closed,
            c.spec_sent() == 0usize,
            c.spec_sndbuf_len() == 0,
            c.spec_rcvbuf_len() == 0,
    {
        TcpCore {
            st: St::Closed,
            lip: any_addr,
            lport: 0,
            rip: any_addr,
            rport: 0,
            iss: 0,
            snd_una: 0,
            snd_wnd: 0,
            rcv_nxt: 0,
            sndbuf: ByteQueue::new(),
            sent: 0,
            lost_out: 0,
            retrans_out: 0,
            rtx_cursor: 0,
            reordering: 3,
            snd_cwnd_clamp: 0x7fff_ffff,
            rto_min_ns: RTO_MIN,
            tfo_req_cookie: false,
            tfo_cookie: [0u8; 16],
            tfo_cookie_len: 0,
            fin_queued: false,
            fin_sent: false,
            rcvbuf: ByteQueue::new(),
            peer_fin: false,
            mss: 536,
            my_mss: 1460,
            rto: 1_000_000_000,
            rtt: RttEst::initial(),
            cong: TcpCong::new(algo, 1460),
            peer_sacks: [SackBlk { start: 0, end: 0 }; 4],
            peer_sack_cnt: 0,
            unacked_ts: None,
            retrans_active: false,
            first_unacked_ns: None,
            delack_deadline: None,
            delack_segs: 0,
            ka_probes: 0,
            ka_next_ns: 0,
            last_data_sent_ns: 0,
            last_ack_sent_ns: 0,
            last_data_recv_ns: 0,
            last_ack_recv_ns: 0,
            pmtu_last: 1500,
            syn_backlog_cnt: 0,
            defer_wait_data: false,
            deadline: None,
            retries: 0,
            max_backlog: 0,
            shut_rd: false,
            shut_wr: false,
            was_connected: false,
            more: false,
            port_locked: false,
            addr_locked: false,
            adv_wnd: 0,
            oif: 0,
            snd_wscale: 0,
            rcv_wscale: 0,
            use_wscale: false,
            use_sack: false,
            use_ts: false,
            ts_recent: 0,
            ts_offset: 0,
            zc_seq: 0,
        }
    }

    pub fn st(&self) -> (s: St)
        ensures
            s == self.spec_st(),
    {
        self.st
    }

    pub fn sent(&self) -> (n: usize)
        requires
            self.inv(),
        ensures
            n == self.spec_sent(),
            (n as int) <= self.spec_sndbuf_len(),
    {
        self.sent
    }

    pub fn mss(&self) -> (m: usize)
        requires
            self.inv(),
        ensures
            m >= 64usize,
    {
        self.mss
    }

    pub fn cong_algo(&self) -> CongAlgo {
        self.cong.algo
    }

    pub fn set_cong_algo(&mut self, algo: CongAlgo)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.cong.algo = algo;
    }

    pub fn clamp_user_mss(&mut self, x: i32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if x > 0 {
            let x16 = if x > 65535 { 65535u16 } else { x as u16 };
            if x16 < self.my_mss {
                self.my_mss = x16;
            }
        }
    }

    pub fn sndbuf_len(&self) -> (n: usize)
        requires
            self.inv(),
        ensures
            (n as int) == self.spec_sndbuf_len(),
    {
        self.sndbuf.len()
    }

    pub fn sndbuf_is_empty(&self) -> (empty: bool)
        requires
            self.inv(),
        ensures
            empty <==> (self.spec_sndbuf_len() == 0),
    {
        self.sndbuf.is_empty()
    }

    pub fn can_fast_loopback_send(&self, n: usize) -> (ok: bool)
        requires
            self.inv(),
        ensures
            ok ==> self.spec_sndbuf_len() == 0,
    {
        self.st == St::Established
            && !self.shut_wr
            && !self.fin_sent
            && !self.more
            && self.sndbuf.is_empty()
            && self.sent == 0
            && n > 0
    }

    pub fn push_recv_direct_slice(&mut self, data: &[u8], cap: usize) -> (adv_opt: Option<u32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let st_ok = self.st == St::Established || self.st == St::FinWait1 || self.st == St::FinWait2;
        if !st_ok || self.shut_rd || self.peer_fin {
            return None;
        }
        let rcv_len = self.rcvbuf.len();
        let max_cap = usize::MAX - 2 * QPAGE;
        let eff_cap = if cap < max_cap { cap } else { max_cap };
        if eff_cap <= rcv_len || data.len() > eff_cap - rcv_len {
            return None;
        }
        self.rcvbuf.push(data);
        self.rcv_nxt = seq_add_usize(self.rcv_nxt, data.len());
        let (_w16, adv) = compute_advertised_wnd(cap, self.rcvbuf.len(), false, self.use_wscale, self.rcv_wscale);
        self.adv_wnd = adv;
        Some(adv)
    }

    pub fn push_recv_direct_pages(&mut self, pgs: &mut Vec<Vec<u8>>, total_bytes: usize, cap: usize) -> (adv_opt: Option<u32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let st_ok = self.st == St::Established || self.st == St::FinWait1 || self.st == St::FinWait2;
        if !st_ok || self.shut_rd || self.peer_fin || total_bytes == 0 || pgs.is_empty() {
            return None;
        }
        let n_pgs = pgs.len();
        let mut sum: usize = 0;
        let mut ci: usize = 0;
        while ci < n_pgs
            invariant
                self.inv(),
                self.spec_st() == old(self).spec_st(),
                0 <= ci <= n_pgs == pgs@.len(),
                sum <= total_bytes,
            decreases n_pgs - ci,
        {
            let plen = pgs[ci].len();
            if plen == 0 || plen > QPAGE || plen > total_bytes - sum {
                return None;
            }
            sum += plen;
            ci += 1;
        }
        if sum != total_bytes {
            return None;
        }
        let rcv_len = self.rcvbuf.len();
        let max_cap = usize::MAX - 2 * QPAGE;
        let eff_cap = if cap < max_cap { cap } else { max_cap };
        if eff_cap <= rcv_len || total_bytes > eff_cap - rcv_len {
            return None;
        }
        let mut pushed_bytes: usize = 0;
        let mut pi: usize = 0;
        while pi < n_pgs
            invariant
                self.inv(),
                self.spec_st() == old(self).spec_st(),
                0 <= pi <= n_pgs == pgs@.len(),
                max_cap == usize::MAX - 2 * QPAGE,
                pushed_bytes <= total_bytes,
            decreases n_pgs - pi,
        {
            let cur_len = self.rcvbuf.len();
            let plen = pgs[pi].len();
            if plen == 0 || plen > QPAGE || cur_len > max_cap - plen || plen > total_bytes - pushed_bytes {
                break;
            }
            let pg = vfs::vops::mem_replace(&mut pgs[pi], Vec::new());
            self.rcvbuf.push_page_vec(pg);
            pushed_bytes += plen;
            pi += 1;
        }
        self.rcv_nxt = seq_add_usize(self.rcv_nxt, pushed_bytes);
        let (_w16, adv) = compute_advertised_wnd(cap, self.rcvbuf.len(), false, self.use_wscale, self.rcv_wscale);
        self.adv_wnd = adv;
        Some(adv)
    }

    pub fn sync_fast_wnd(&mut self, wnd: u32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if wnd > 0 {
            self.snd_wnd = wnd;
        }
    }

    pub fn begin_fast_loopback_send(&mut self, n: usize) -> (prev: (u32, Option<u64>))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let old_una = self.snd_una;
        let old_first = self.first_unacked_ns;
        self.snd_una = seq_add_usize(self.snd_una, n);
        self.first_unacked_ns = None;
        (old_una, old_first)
    }

    pub fn rollback_fast_loopback_send(&mut self, n: usize, old_una: u32, old_first: Option<u64>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if self.snd_una == seq_add_usize(old_una, n) && self.sent == 0 {
            self.snd_una = old_una;
            self.first_unacked_ns = old_first;
        }
    }

    pub fn advance_rcv_direct_len(&mut self, n: usize, queued_bytes: usize, cap: usize) -> (adv_opt: Option<u32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let st_ok = self.st == St::Established || self.st == St::FinWait1 || self.st == St::FinWait2;
        if !st_ok || self.shut_rd || self.peer_fin || !self.rcvbuf.is_empty() || n == 0 {
            return None;
        }
        let max_cap = usize::MAX - 2 * QPAGE;
        let eff_cap = if cap < max_cap { cap } else { max_cap };
        if queued_bytes > eff_cap || n > eff_cap - queued_bytes {
            return None;
        }
        let new_len = queued_bytes + n;
        self.rcv_nxt = seq_add_usize(self.rcv_nxt, n);
        let (_w16, adv) = compute_advertised_wnd(cap, new_len, false, self.use_wscale, self.rcv_wscale);
        self.adv_wnd = adv;
        Some(adv)
    }

    pub fn reopen_rcv_direct(&mut self, remaining_fc_bytes: usize, cap: usize) -> (reopen: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let mss_u32 = if self.mss > 0x7fff_ffff { 0x7fff_ffffu32 } else { self.mss as u32 };
        let two_mss = mss_u32.saturating_mul(2);
        let cap_u32 = if cap > u32::MAX as usize { u32::MAX } else { cap as u32 };
        let half_cap = cap_u32 / 2;
        let thresh = if two_mss < half_cap { two_mss } else { half_cap };
        let cur_occ = self.rcvbuf.len().saturating_add(remaining_fc_bytes);
        let cur_wnd = cap_u32.saturating_sub(if cur_occ > cap_u32 as usize { cap_u32 } else { cur_occ as u32 });
        self.adv_wnd < two_mss
            && cur_wnd >= thresh
            && matches!(self.st, St::Established | St::FinWait1 | St::FinWait2)
    }

    pub fn push_rcvbuf_raw(&mut self, data: &[u8])
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let max_cap = usize::MAX - 2 * QPAGE;
        let cur = self.rcvbuf.len();
        if cur < max_cap {
            let avail = max_cap - cur;
            let take = if data.len() < avail { data.len() } else { avail };
            if take > 0 {
                self.rcvbuf.push(&data[..take]);
            }
        }
    }

    pub fn release_closed_bufs(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.rcvbuf.clear_and_release();
        self.sndbuf.release_spare();
        if self.sndbuf.is_empty() {
            self.sent = 0;
            self.lost_out = 0;
            self.retrans_out = 0;
            self.rtx_cursor = 0;
            self.sndbuf.clear_and_release();
        }
    }

    pub fn rcvbuf_len(&self) -> (n: usize)
        requires
            self.inv(),
        ensures
            (n as int) == self.spec_rcvbuf_len(),
    {
        self.rcvbuf.len()
    }

    pub fn rcvbuf_is_empty(&self) -> (empty: bool)
        requires
            self.inv(),
        ensures
            empty <==> (self.spec_rcvbuf_len() == 0),
    {
        self.rcvbuf.is_empty()
    }

    pub fn set_tuple_for_rst(&mut self, lip: u128, lport: u16, rip: u128, rport: u16)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.lip = lip;
        self.lport = lport;
        self.rip = rip;
        self.rport = rport;
    }

    pub fn set_rst_reply_ack(&mut self, seq: u32, data_len: usize, flags: u8)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.rcv_nxt = rst_reply_ack_seq(seq, data_len, flags);
    }

    pub fn set_bind_no_port(&mut self, ip: u128, is_any_ip: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.lip = ip;
        self.addr_locked = !is_any_ip;
        self.port_locked = false;
    }

    pub fn set_bound(&mut self, ip: u128, port: u16, port_locked: bool, is_any_ip: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.lip = ip;
        self.lport = port;
        self.port_locked = port_locked;
        self.addr_locked = !is_any_ip;
    }

    pub fn set_listen_bound(&mut self, ip: u128, port: u16)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.lip = ip;
        self.lport = port;
        self.port_locked = false;
    }

    pub fn inc_syn_backlog(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if self.syn_backlog_cnt < usize::MAX {
            self.syn_backlog_cnt += 1;
        }
    }

    pub fn dec_syn_backlog(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if self.syn_backlog_cnt > 0 {
            self.syn_backlog_cnt -= 1;
        }
    }

    pub fn window(&self, cap: usize) -> (wnd: u32)
        requires
            self.inv(),
        ensures
            wnd <= MAX_SCALED_WND,
    {
        compute_scaled_window(cap, self.rcvbuf.len(), self.use_wscale, self.rcv_wscale)
    }

    pub fn snd_nxt(&self) -> u32 {
        tcp_snd_nxt(self.st, self.snd_una, self.sent, self.fin_sent)
    }

    pub fn arm(&mut self, now: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            final(self).spec_sent() == old(self).spec_sent(),
            final(self).spec_sndbuf_len() == old(self).spec_sndbuf_len(),
    {
        if self.deadline.is_none() {
            self.deadline = Some(now.saturating_add(self.rto));
        }
    }

    pub fn set_rto_deadline(&mut self, now: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.deadline = Some(now.saturating_add(self.rto));
    }

    pub fn eff_mss(&self) -> (em: usize)
        requires
            self.inv(),
        ensures
            em >= 64usize,
    {
        tcp_eff_mss(self.mss, self.use_ts)
    }

    pub fn on_pmtu(&mut self, mtu: u32, is_v4: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let m = compute_mss(Some(mtu), is_v4);
        let new_mss: usize = if m < 64 { 64 } else { m as usize };
        self.pmtu_last = mtu;
        if new_mss < self.mss {
            self.mss = new_mss;
            let nm16 = new_mss as u16;
            if nm16 < self.my_mss {
                self.my_mss = nm16;
            }
        }
    }

    pub fn build_and_record_seg(
        &mut self,
        seq: u32,
        flags: u8,
        data: &[u8],
        cap: usize,
        now_ns: u64,
        sacks: &[SackBlk],
    ) -> (h: Vec<u8>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            h@.len() >= 20,
            h@[13] == flags,
    {
        let is_syn = (flags & SYN) != 0;
        let rcv_len = self.rcvbuf.len();
        let (w16, adv) = compute_advertised_wnd(cap, rcv_len, is_syn, self.use_wscale, self.rcv_wscale);
        self.adv_wnd = adv;
        let ack_num = if (flags & ACK) != 0 { self.rcv_nxt } else { 0 };
        let wscale_opt = if is_syn && self.rcv_wscale > 0 && ((flags & ACK) == 0 || self.use_wscale) {
            Some(self.rcv_wscale)
        } else {
            None
        };
        let ts_opt = if (flags & RST) == 0 && self.use_ts {
            Some((tcp_ts_ms(now_ns, self.ts_offset), self.ts_recent))
        } else {
            None
        };
        let h = build_tcp_seg_checksummed(
            self.lip,
            self.rip,
            self.lport,
            self.rport,
            seq,
            ack_num,
            flags,
            w16,
            self.my_mss,
            self.use_sack,
            wscale_opt,
            ts_opt,
            sacks,
            data,
        );
        if (flags & ACK) != 0 {
            self.delack_deadline = None;
            self.delack_segs = 0;
            self.last_ack_sent_ns = now_ns;
        }
        if !data.is_empty() {
            self.last_data_sent_ns = now_ns;
        }
        h
    }

    pub fn build_and_record_seg_from_sndbuf_into(
        &mut self,
        off: usize,
        len: usize,
        seq: u32,
        flags: u8,
        cap: usize,
        now_ns: u64,
        sacks: &[SackBlk],
        skip_csum: bool,
        h: &mut Vec<u8>,
    )
        requires
            old(self).inv(),
            off <= old(self).spec_sndbuf_len(),
            len <= old(self).spec_sndbuf_len() - off,
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            final(h)@.len() >= 20,
            final(h)@[13] == flags,
    {
        let is_syn = (flags & SYN) != 0;
        let rcv_len = self.rcvbuf.len();
        let (w16, adv) = compute_advertised_wnd(cap, rcv_len, is_syn, self.use_wscale, self.rcv_wscale);
        self.adv_wnd = adv;
        let ack_num = if (flags & ACK) != 0 { self.rcv_nxt } else { 0 };
        let wscale_opt = if is_syn && self.rcv_wscale > 0 && ((flags & ACK) == 0 || self.use_wscale) {
            Some(self.rcv_wscale)
        } else {
            None
        };
        let ts_opt = if (flags & RST) == 0 && self.use_ts {
            Some((tcp_ts_ms(now_ns, self.ts_offset), self.ts_recent))
        } else {
            None
        };
        build_tcp_seg_checksummed_bq_into(
            self.lip,
            self.rip,
            self.lport,
            self.rport,
            seq,
            ack_num,
            flags,
            w16,
            self.my_mss,
            self.use_sack,
            wscale_opt,
            ts_opt,
            sacks,
            &self.sndbuf,
            off,
            len,
            skip_csum,
            h,
        );
        if (flags & ACK) != 0 {
            self.delack_deadline = None;
            self.delack_segs = 0;
            self.last_ack_sent_ns = now_ns;
        }
        if len > 0 {
            self.last_data_sent_ns = now_ns;
        }
    }

    pub fn prepare_rexmit(&self, off: usize, len: usize) -> (res: Option<(usize, u32, bool)>)
        requires
            self.inv(),
        ensures
            res.is_some() ==> ({
                let (take, _, _) = res.unwrap();
                take >= 1 && off + take <= self.spec_sent() && off + take <= self.spec_sndbuf_len()
            }),
    {
        if off >= self.sent || len == 0 {
            return None;
        }
        let rem = self.sent - off;
        let take = if len < rem { len } else { rem };
        let seq = seq_add_usize(self.snd_una, off);
        let last = off + take == self.sndbuf.len();
        Some((take, seq, last))
    }

    pub fn copy_sndbuf_slice(&self, off: usize, out: &mut [u8]) -> (ok: bool)
        requires
            self.inv(),
        ensures
            final(out)@.len() == old(out)@.len(),
            ok <==> (off <= self.spec_sndbuf_len() && old(out)@.len() <= self.spec_sndbuf_len() - off),
    {
        let blen = self.sndbuf.len();
        if off <= blen && out.len() <= blen - off {
            self.sndbuf.copy_out(off, out);
            true
        } else {
            false
        }
    }

    pub fn record_rexmit(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.retrans_active = true;
        self.cong.total_retrans = self.cong.total_retrans.saturating_add(1);
    }

    pub fn push_send_data(&mut self, data: &[u8], limit: usize, more: bool) -> (taken: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            taken <= data@.len(),
    {
        let cur = self.sndbuf.len();
        let max_cap = usize::MAX - 2 * QPAGE;
        let eff_lim = if limit < max_cap { limit } else { max_cap };
        let room = if eff_lim > cur { eff_lim - cur } else { 0 };
        if room > 0 {
            let n = if room < data.len() { room } else { data.len() };
            self.sndbuf.push(&data[..n]);
            self.more = more;
            n
        } else {
            0
        }
    }

    /// Move pre-filled `1..=QPAGE` pages from `pgs[start_idx..]` directly into `sndbuf`
    /// without copying bytes, returning `(bytes_pushed, new_start_idx)`.
    pub fn push_send_pages(
        &mut self,
        pgs: &mut Vec<Vec<u8>>,
        start_idx: usize,
        limit: usize,
        more: bool,
    ) -> (res: (usize, usize))
        requires
            old(self).inv(),
            start_idx <= old(pgs)@.len(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            start_idx <= res.1 <= final(pgs)@.len(),
            final(pgs)@.len() == old(pgs)@.len(),
    {
        let max_cap = usize::MAX - 2 * QPAGE;
        let eff_lim = if limit < max_cap { limit } else { max_cap };
        let mut pushed: usize = 0;
        let mut idx = start_idx;
        let total = pgs.len();
        while idx < total
            invariant
                self.inv(),
                self.spec_st() == old(self).spec_st(),
                start_idx <= idx <= total == pgs@.len(),
                eff_lim <= max_cap,
                max_cap == usize::MAX - 2 * QPAGE,
            decreases total - idx,
        {
            let cur = self.sndbuf.len();
            let room = if eff_lim > cur { eff_lim - cur } else { 0 };
            let plen = pgs[idx].len();
            if plen == 0 || plen > QPAGE || room < plen {
                break;
            }
            let pg = vfs::vops::mem_replace(&mut pgs[idx], Vec::new());
            self.sndbuf.push_page_vec(pg);
            pushed = pushed.saturating_add(plen);
            idx += 1;
        }
        if pushed > 0 {
            self.more = more;
        }
        (pushed, idx)
    }

    pub fn in_flight(&self) -> (res: usize)
        requires
            self.inv(),
        ensures
            res <= self.spec_sent(),
    {
        let unlost = if self.sent >= self.lost_out { self.sent - self.lost_out } else { 0 };
        let inf = unlost.saturating_add(self.retrans_out);
        if inf > self.sent { self.sent } else { inf }
    }

    /// tcp_xmit_retransmit_queue(): the next lost range to send again. After a
    /// timeout everything unacknowledged is lost. In fast recovery only what
    /// lies below the highest SACKed byte is; without SACK, each partial ACK
    /// names the next segment (find_partial_hole()).
    pub fn next_loss_rexmit(&mut self) -> (res: Option<(usize, usize)>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            match res {
                Some((off, len)) => {
                    &&& len >= 1
                    &&& off < final(self).spec_sent()
                    &&& off + len <= final(self).spec_sent()
                    &&& final(self).spec_sent() <= final(self).spec_sndbuf_len()
                }
                None => true,
            },
    {
        if self.cong.ca_state != 4u8 && self.cong.ca_state != 3u8 {
            return None;
        }
        if !matches!(self.st, St::Established | St::CloseWait | St::FinWait1 | St::Closing | St::LastAck) {
            return None;
        }
        let wnd_peer = self.snd_wnd as usize;
        let cwnd_u = if self.cong.cwnd <= usize::MAX as u64 { self.cong.cwnd as usize } else { usize::MAX };
        let recovery = self.cong.ca_state == 3u8;
        // what is sent again was inside the peer's window the first time
        let wnd = if recovery || cwnd_u < wnd_peer { cwnd_u } else { wnd_peer };
        let eff_mss = self.eff_mss();
        let hi = if !recovery {
            self.sent
        } else if self.use_sack {
            let sc = if self.peer_sack_cnt < 4 { self.peer_sack_cnt } else { 4 };
            sack_high_off(self.snd_una, self.sent, &self.peer_sacks[..sc])
        } else {
            0
        };
        while self.rtx_cursor < hi
            invariant
                self.inv(),
                hi <= self.sent,
                eff_mss >= 64usize,
            decreases self.sent - self.rtx_cursor,
        {
            let cur_seq = seq_add_usize(self.snd_una, self.rtx_cursor);
            let mut sack_skip: usize = 0;
            if self.use_sack {
                let sc = if self.peer_sack_cnt < 4 { self.peer_sack_cnt } else { 4 };
                let mut si: usize = 0;
                while si < sc
                    invariant si <= sc && sc <= 4,
                    decreases sc - si,
                {
                    let b = self.peer_sacks[si];
                    if seq_ge(cur_seq, b.start) && seq_lt(cur_seq, b.end) {
                        let span = seq_sub_u32(b.end, cur_seq) as usize;
                        if span > sack_skip {
                            sack_skip = span;
                        }
                    }
                    si += 1;
                }
            }
            if sack_skip > 0 {
                let rem = self.sent - self.rtx_cursor;
                let adv = if sack_skip < rem { sack_skip } else { rem };
                self.rtx_cursor += adv;
                continue;
            }
            let inflight = self.in_flight();
            if inflight >= wnd {
                return None;
            }
            let avail = wnd - inflight;
            let rem = hi - self.rtx_cursor;
            let c1 = if eff_mss < rem { eff_mss } else { rem };
            let take = if self.use_sack {
                let sc = if self.peer_sack_cnt < 4 { self.peer_sack_cnt } else { 4 };
                sack_hole_len(cur_seq, c1, &self.peer_sacks[..sc])
            } else {
                c1
            };
            // A segment goes whole or not at all: filling a small gap in the
            // window with slivers would send thousands of them.
            if avail < take && inflight > 0 {
                return None;
            }
            let off = self.rtx_cursor;
            self.rtx_cursor += take;
            if recovery {
                let nl = self.lost_out.saturating_add(take);
                self.lost_out = if nl > self.sent { self.sent } else { nl };
            }
            let nr = self.retrans_out.saturating_add(take);
            self.retrans_out = if nr > self.sent { self.sent } else { nr };
            return Some((off, take));
        }
        None
    }

    pub fn next_output_chunk(&self, nagle_hold: bool, cork_opt: bool) -> (res: Option<(usize, u32, bool)>)
        requires
            self.inv(),
        ensures
            res.is_some() ==> ({
                let (n, _, _) = res.unwrap();
                n >= 1 && self.spec_sent() + n <= self.spec_sndbuf_len()
            }),
    {
        if !matches!(self.st, St::Established | St::CloseWait | St::FinWait1 | St::Closing | St::LastAck) {
            return None;
        }
        let wnd_peer = self.snd_wnd as usize;
        let cwnd_u = if self.cong.cwnd <= usize::MAX as u64 { self.cong.cwnd as usize } else { usize::MAX };
        let wnd = if wnd_peer < cwnd_u { wnd_peer } else { cwnd_u };
        let eff_mss = self.eff_mss();
        let corked = (self.more || cork_opt) && !self.fin_queued;
        let hold_tail = corked || (nagle_hold && !self.fin_queued);
        let slen = self.sndbuf.len();
        let inflight = self.in_flight();
        if !(self.sent < slen && inflight < wnd) {
            return None;
        }
        let avail = wnd - inflight;
        let eff_wnd = self.sent.saturating_add(avail);
        if !(self.sent < eff_wnd) {
            return None;
        }
        let n = tcp_snd_chunk_len(eff_mss, self.sent, slen, eff_wnd);
        if n == 0 {
            return None;
        }
        if hold_tail && n < eff_mss && self.sent + n == slen {
            return None;
        }
        let seq = seq_add_usize(self.snd_una, self.sent);
        let last = self.sent + n == slen;
        Some((n, seq, last))
    }

    pub fn record_output_sent(&mut self, seq: u32, n: usize, now: u64)
        requires
            old(self).inv(),
            old(self).spec_sent() + n <= old(self).spec_sndbuf_len(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let _slen = self.sndbuf.len();
        if self.unacked_ts.is_none() && !self.retrans_active {
            self.unacked_ts = Some((seq_add_usize(seq, n), now));
        }
        if self.first_unacked_ns.is_none() {
            self.first_unacked_ns = Some(now);
        }
        self.sent += n;
        self.arm(now);
    }

    pub fn plan_fin_send(&self) -> (res: Option<u32>)
        requires
            self.inv(),
    {
        if !matches!(self.st, St::Established | St::CloseWait | St::FinWait1 | St::Closing | St::LastAck) {
            return None;
        }
        if self.fin_queued && !self.fin_sent && self.sent == self.sndbuf.len() {
            Some(seq_add_usize(self.snd_una, self.sent))
        } else {
            None
        }
    }

    pub fn commit_fin_sent(&mut self, now: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
    {
        self.fin_sent = true;
        if self.first_unacked_ns.is_none() {
            self.first_unacked_ns = Some(now);
        }
        self.st = on_fin_sent_state(self.st);
        self.arm(now);
    }

    pub fn arm_zero_wnd_probe(&mut self, now: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if self.sent < self.sndbuf.len() && self.snd_wnd == 0 {
            self.arm(now);
        }
    }

    pub fn on_listen(&mut self, backlog: i32) -> (res: Result<bool, i32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            res.is_ok() ==> ({
                final(self).spec_st() == St::Listen
                    && spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st())
                    && spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st())
                    && spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st())
            }),
            res.is_err() ==> final(self).spec_st() == old(self).spec_st(),
    {
        let next = on_listen_state(self.st)?;
        let was_not_listening = self.st != St::Listen;
        self.max_backlog = tcp_backlog_clamp(backlog);
        self.st = next;
        Ok(was_not_listening)
    }

    pub fn connect_precheck(&self) -> (res: Result<(), i32>) {
        match self.st {
            St::SynSent => Err(EALREADY),
            St::Listen => Err(EISCONN),
            St::Closed if self.was_connected => Err(EISCONN),
            St::Closed => Ok(()),
            _ => Err(EISCONN),
        }
    }

    pub fn on_connect(
        &mut self,
        lip: u128,
        lport: u16,
        rip: u128,
        rport: u16,
        oif: u32,
        iss: u32,
        my_mss: u16,
        pmtu: u32,
        allow_ws: bool,
        allow_sack: bool,
        allow_ts: bool,
        ts_offset: u32,
    )
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            old(self).spec_st() == St::Closed ==> final(self).spec_st() == St::SynSent,
    {
        self.lip = lip;
        self.lport = lport;
        self.rip = rip;
        self.rport = rport;
        self.oif = oif;
        self.iss = iss;
        self.snd_una = iss;
        self.st = on_connect_state(self.st);
        self.my_mss = my_mss;
        self.rto = 1_000_000_000;
        self.rtt = RttEst::initial();
        self.retries = 0;
        self.cong = TcpCong::new(self.cong.algo, my_mss as usize);
        self.pmtu_last = pmtu;
        self.snd_wscale = 0;
        self.rcv_wscale = if allow_ws { 7 } else { 0 };
        self.use_wscale = false;
        self.use_sack = allow_sack;
        self.use_ts = allow_ts;
        self.ts_recent = 0;
        self.ts_offset = ts_offset;
    }

    fn apply_ws_opt(&mut self, allow_ws: bool, wscale: Option<u8>, set_rcv_ws: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if allow_ws {
            if let Some(ws) = wscale {
                self.snd_wscale = if ws > 14 { 14 } else { ws };
                if set_rcv_ws {
                    self.rcv_wscale = 7;
                }
                self.use_wscale = true;
            } else {
                self.snd_wscale = 0;
                self.rcv_wscale = 0;
                self.use_wscale = false;
            }
        } else {
            self.snd_wscale = 0;
            self.rcv_wscale = 0;
            self.use_wscale = false;
        }
    }

    fn apply_ts_opt(&mut self, allow_ts: bool, ts: Option<(u32, u32)>) -> (te_out: u32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let mut new_use_ts = false;
        let mut new_ts_recent = 0u32;
        let mut te_out = 0u32;
        if allow_ts {
            if let Some((tv, te)) = ts {
                new_use_ts = true;
                new_ts_recent = tv;
                te_out = te;
            }
        }
        self.use_ts = new_use_ts;
        self.ts_recent = new_ts_recent;
        te_out
    }

    fn sample_ts_rtt(&mut self, te: u32, ts_now_ns: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if te != 0 {
            let ms = seq_sub_u32(tcp_ts_ms(ts_now_ns, self.ts_offset), te) as u64;
            if ms < 120_000 {
                rtt_sample(&mut self.rtt, ms * 1000);
                self.rto = self.rtt.rto_ns;
            }
        }
    }

    fn apply_peer_opts(&mut self, opts: TcpPeerOpts, set_rcv_ws: bool) -> (te_out: u32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.apply_ws_opt(opts.allow_ws, opts.wscale, set_rcv_ws);
        self.use_sack = opts.sackok && opts.allow_sack;
        self.apply_ts_opt(opts.allow_ts, opts.ts)
    }

    pub fn on_passive_syn(
        &mut self,
        lip: u128,
        lport: u16,
        rip: u128,
        rport: u16,
        iss: u32,
        peer_seq: u32,
        wnd: u32,
        peer_mss: usize,
        my_mss: u16,
        pmtu: u32,
        oif: u32,
        defer_wait_data: bool,
        now: u64,
        ts_offset: u32,
        opts: TcpPeerOpts,
    )
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            old(self).spec_st() == St::Closed ==> final(self).spec_st() == St::SynRcvd,
    {
        self.st = on_passive_syn_state(self.st);
        self.lip = lip;
        self.lport = lport;
        self.rip = rip;
        self.rport = rport;
        self.iss = iss;
        self.snd_una = iss;
        self.rcv_nxt = seq_add_u32(peer_seq, 1);
        self.snd_wnd = wnd;
        let mss_clamped = if peer_mss < 64 { 64 } else { peer_mss };
        self.mss = mss_clamped;
        self.my_mss = my_mss;
        self.oif = oif;
        self.cong = TcpCong::new(self.cong.algo, mss_clamped);
        self.pmtu_last = pmtu;
        self.defer_wait_data = defer_wait_data;
        self.last_data_recv_ns = now;
        self.ts_offset = ts_offset;
        let _ = self.apply_peer_opts(opts, true);
    }

    pub fn on_syn_sent_step(
        &mut self,
        seq: u32,
        ack: u32,
        flags: u8,
        wnd: u32,
        peer_mss: usize,
        pmtu: u32,
        now: u64,
        ts_now_ns: u64,
        opts: TcpPeerOpts,
    ) -> (step: SynSentStep)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            (step == SynSentStep::Established && old(self).spec_st() == St::SynSent)
                ==> final(self).spec_st() == St::Established,
    {
        if (flags & ACK) != 0 && ack != seq_add_u32(self.iss, 1) {
            if (flags & RST) == 0 {
                return SynSentStep::SendRst;
            }
            return SynSentStep::Ignore;
        }
        if (flags & RST) != 0 {
            if (flags & ACK) != 0 {
                return SynSentStep::AttemptFail;
            }
            return SynSentStep::Ignore;
        }
        if (flags & SYN) != 0 && (flags & ACK) != 0 {
            self.rcv_nxt = seq_add_u32(seq, 1);
            self.snd_una = ack;
            self.snd_wnd = wnd;
            let mss_clamped = if peer_mss < 64 { 64 } else { peer_mss };
            self.mss = mss_clamped;
            self.cong = TcpCong::new(self.cong.algo, mss_clamped);
            self.pmtu_last = pmtu;
            self.last_data_recv_ns = now;
            self.last_ack_recv_ns = now;
            let te = self.apply_peer_opts(opts, false);
            self.sample_ts_rtt(te, ts_now_ns);
            self.st = on_syn_ack_rcvd_state(self.st);
            self.was_connected = true;
            self.deadline = None;
            self.retries = 0;
            self.ka_probes = 0;
            return SynSentStep::Established;
        }
        SynSentStep::Ignore
    }

    pub fn paws_failed(&self, peer_ts: Option<(u32, u32)>) -> bool {
        if !self.use_ts {
            return false;
        }
        match peer_ts {
            Some((tv, _)) => tv != 0 && self.ts_recent != 0 && !paws_check(self.ts_recent, tv),
            None => false,
        }
    }

    pub fn scale_peer_wnd(&self, wnd: u32) -> (eff: u32)
        requires
            self.inv(),
        ensures
            eff <= MAX_SCALED_WND,
    {
        scale_peer_wnd(wnd, self.use_wscale, self.snd_wscale)
    }

    pub fn on_valid_seg_preamble(&mut self, peer_ts: Option<(u32, u32)>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.ka_probes = 0;
        if self.use_ts {
            if let Some((tv, _)) = peer_ts {
                self.ts_recent = tv;
            }
        }
    }

    pub fn mark_ack_recv(&mut self, now: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.last_ack_recv_ns = now;
    }

    pub fn set_peer_sacks(&mut self, sblks: [SackBlk; 4], scnt: usize)
        requires
            old(self).inv(),
            scnt <= 4usize,
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.peer_sacks = sblks;
        self.peer_sack_cnt = scnt;
    }

    /// Returns 0 = send_rst, 1 = established, 2 = deferred_wait_data.
    pub fn on_syn_rcvd_ack(
        &mut self,
        ack: u32,
        eff_wnd: u32,
        has_data: bool,
        defer_sec: i32,
        now: u64,
    ) -> (res: u8)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            (res == 1u8 && old(self).spec_st() == St::SynRcvd) ==> final(self).spec_st() == St::Established,
    {
        if ack != seq_add_u32(self.iss, 1) {
            return 0;
        }
        self.snd_una = ack;
        self.snd_wnd = eff_wnd;
        if !self.defer_wait_data || has_data {
            self.st = on_syn_rcvd_ack_state(self.st);
            self.was_connected = true;
            self.deadline = None;
            self.retries = 0;
            1
        } else {
            let secs: u64 = if defer_sec > 1 { defer_sec as u64 } else { 1 };
            self.deadline = Some(now.saturating_add(secs.saturating_mul(1_000_000_000)));
            2
        }
    }

    pub fn is_dup_ack(&self, ack: u32, data_len: usize, flags: u8, eff_wnd: u32) -> bool {
        ack == self.snd_una
            && data_len == 0
            && (flags & FIN) == 0
            && (self.sent > 0 || self.fin_sent)
            && eff_wnd == self.snd_wnd
    }

    pub fn on_dup_ack(&mut self, eff_mss: usize, now: u64) -> (act: DupAckAction)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            match act {
                DupAckAction::None => true,
                DupAckAction::FastRetrans(off, len) => off < final(self).spec_sent() && len >= 1 && off + len <= final(self).spec_sent(),
            },
    {
        if self.cong.ca_state == 4 {
            return DupAckAction::None;
        }
        self.cong.dup_acks = self.cong.dup_acks.saturating_add(1);
        let eff_m = if eff_mss < 64 { 64usize } else { eff_mss };
        if self.cong.dup_acks == 3 {
            let rec = self.snd_nxt();
            cong_on_loss(&mut self.cong, eff_m, rec, false);
            self.deadline = Some(now.saturating_add(self.rto));
            if self.sent == 0 {
                return DupAckAction::None;
            }
            let (off, rlen) = if self.use_sack {
                let sc = if self.peer_sack_cnt < 4 { self.peer_sack_cnt } else { 4 };
                match sack_first_hole(self.snd_una, self.sent, eff_m, &self.peer_sacks[..sc]) {
                    Some(x) => x,
                    None => (0, if eff_m < self.sent { eff_m } else { self.sent }),
                }
            } else {
                (0, if eff_m < self.sent { eff_m } else { self.sent })
            };
            self.lost_out = if rlen <= self.sent { rlen } else { self.sent };
            self.retrans_out = self.lost_out;
            let cur = off.saturating_add(rlen);
            self.rtx_cursor = if cur <= self.sent { cur } else { self.sent };
            DupAckAction::FastRetrans(off, rlen)
        } else if self.cong.dup_acks > 3 && self.cong.ca_state == 3 {
            // Each duplicate ACK is a segment that left the network. What it lets
            // go is next_loss_rexmit()'s to choose: a hole is sent again once.
            self.cong.cwnd = self.cong.cwnd.saturating_add(eff_m as u64);
            DupAckAction::None
        } else {
            DupAckAction::None
        }
    }

    fn apply_ack_rtt(&mut self, ack: u32, now: u64, ts_now_ns: u64, peer_ts: Option<(u32, u32)>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            final(self).spec_sent() == old(self).spec_sent(),
            final(self).spec_sndbuf_len() == old(self).spec_sndbuf_len(),
    {
        if self.use_ts {
            if let Some((_, te)) = peer_ts {
                if te != 0 {
                    let ms = tcp_ts_ms(ts_now_ns, self.ts_offset).wrapping_sub(te) as u64;
                    if ms < 120_000 {
                        rtt_sample(&mut self.rtt, ms * 1000);
                        self.rto = self.rtt.rto_ns;
                    }
                }
            }
        } else if !self.retrans_active {
            if let Some((ts_seq, ts_ns)) = self.unacked_ts {
                if seq_ge(ack, ts_seq) {
                    let us = if now >= ts_ns { (now - ts_ns) / 1000 } else { 0 };
                    rtt_sample(&mut self.rtt, us);
                    self.rto = self.rtt.rto_ns;
                    self.unacked_ts = None;
                }
            }
        }
    }

    fn find_partial_hole(&self, eff_m: usize) -> (res: (usize, usize))
        requires
            self.inv(),
            self.spec_sent() > 0,
            eff_m >= 64usize,
        ensures
            res.0 < self.spec_sent(),
            res.1 >= 1usize,
            res.0 + res.1 <= self.spec_sent(),
    {
        if self.use_sack {
            let sc = if self.peer_sack_cnt < 4 { self.peer_sack_cnt } else { 4 };
            match sack_first_hole(self.snd_una, self.sent, eff_m, &self.peer_sacks[..sc]) {
                Some(x) => x,
                None => (0, if eff_m < self.sent { eff_m } else { self.sent }),
            }
        } else {
            (0, if eff_m < self.sent { eff_m } else { self.sent })
        }
    }

    fn finish_fin_acked(&mut self, now: u64, l2_opt: i32, fin_tmo_sysctl: i32) -> (rem: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
    {
        let (nst, r) = on_fin_acked_state(self.st);
        self.st = nst;
        self.first_unacked_ns = None;
        match self.st {
            St::TimeWait => {
                self.deadline = Some(now.saturating_add(TIME_WAIT));
                self.release_closed_bufs();
            }
            St::FinWait2 => {
                let secs: u64 = if l2_opt > 0 {
                    l2_opt as u64
                } else if fin_tmo_sysctl > 1 {
                    fin_tmo_sysctl as u64
                } else {
                    1u64
                };
                self.deadline = Some(now.saturating_add(secs.saturating_mul(1_000_000_000)));
            }
            _ => {}
        }
        r
    }

    fn on_ack_consume_and_rtt(
        &mut self,
        ack: u32,
        data_acked: usize,
        now: u64,
        ts_now_ns: u64,
        peer_ts: Option<(u32, u32)>,
    )
        requires
            old(self).inv(),
            data_acked <= old(self).spec_sent(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            final(self).spec_sent() == (old(self).spec_sent() - data_acked) as usize,
    {
        self.apply_ack_rtt(ack, now, ts_now_ns, peer_ts);
        self.sndbuf.consume(data_acked);
        self.sent -= data_acked;
        self.lost_out = if self.lost_out > data_acked { self.lost_out - data_acked } else { 0 };
        self.retrans_out = if self.retrans_out > data_acked { self.retrans_out - data_acked } else { 0 };
        self.rtx_cursor = if self.retrans_out == 0 {
            0
        } else if self.rtx_cursor > data_acked {
            self.rtx_cursor - data_acked
        } else {
            0
        };
        self.snd_una = ack;
        self.retries = 0;
        if self.sent == 0 && !self.fin_sent {
            self.first_unacked_ns = None;
            self.retrans_active = false;
        } else if seq_ge(ack, self.cong.recover_seq) {
            self.retrans_active = false;
        }
    }

    fn on_ack_update_cong_and_hole(
        &mut self,
        ack: u32,
        data_acked: usize,
        eff_m: usize,
        now: u64,
        partial: bool,
        fin_acked: bool,
    ) -> (res: Option<(usize, usize)>)
        requires
            old(self).inv(),
            eff_m >= 64usize,
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            final(self).spec_sent() == old(self).spec_sent(),
            match res {
                None => true,
                Some((off, len)) => off < final(self).spec_sent() && len >= 1 && off + len <= final(self).spec_sent(),
            },
    {
        let rtt_ms_raw = self.rtt.srtt_us / 1000;
        let rtt_ms = if rtt_ms_raw < 1 { 1u64 } else { rtt_ms_raw };
        cong_on_ack(&mut self.cong, data_acked as u64, eff_m, rtt_ms, now, ack);
        let max_cw = (self.snd_cwnd_clamp as u64).saturating_mul(eff_m as u64);
        if self.snd_cwnd_clamp > 0 && max_cw >= 64u64 && self.cong.cwnd > max_cw {
            self.cong.cwnd = max_cw;
        }
        if self.cong.ca_state == 0 {
            self.lost_out = 0;
            self.retrans_out = 0;
            self.rtx_cursor = 0;
        }
        self.deadline = None;
        if !fin_acked && partial && self.sent > 0 {
            let h = self.find_partial_hole(eff_m);
            if self.use_sack && self.rtx_cursor > h.0 {
                // already on its way again
                return None;
            }
            let cur = h.0 + h.1;
            if self.rtx_cursor < cur {
                self.rtx_cursor = cur;
            }
            Some(h)
        } else {
            None
        }
    }

    pub fn on_ack_accepted(
        &mut self,
        ack: u32,
        nxt: u32,
        eff_mss: usize,
        now: u64,
        ts_now_ns: u64,
        peer_ts: Option<(u32, u32)>,
        l2_opt: i32,
        fin_tmo_sysctl: i32,
    ) -> (res: Option<(bool, bool, Option<(usize, usize)>)>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            res.is_some() ==> match res.unwrap().2 {
                None => true,
                Some((off, len)) => off < final(self).spec_sent() && len >= 1 && off + len <= final(self).spec_sent(),
            },
    {
        let data_acked = match tcp_accept_ack_bounds(self.snd_una, ack, nxt, self.sent) {
            Some(d) => d,
            None => return None,
        };
        self.on_ack_consume_and_rtt(ack, data_acked, now, ts_now_ns, peer_ts);
        let partial = self.cong.ca_state == 3 && seq_lt(ack, self.cong.recover_seq) && self.sent > 0;
        let eff_m = if eff_mss < 64 { 64usize } else { eff_mss };
        let fin_acked = self.fin_sent && ack == nxt;
        let partial_hole = self.on_ack_update_cong_and_hole(ack, data_acked, eff_m, now, partial, fin_acked);
        if fin_acked {
            let rem = self.finish_fin_acked(now, l2_opt, fin_tmo_sysctl);
            Some((true, rem, None))
        } else {
            if self.sent > 0 || self.fin_sent {
                self.arm(now);
            }
            Some((false, false, partial_hole))
        }
    }

    pub fn maybe_update_snd_wnd(&mut self, una: u32, ack: u32, eff_wnd: u32) {
        if seq_le(una, ack) {
            self.snd_wnd = eff_wnd;
        }
    }

    pub fn can_accept_data(&self) -> bool {
        matches!(self.st, St::Established | St::FinWait1 | St::FinWait2)
    }

    pub fn on_recv_data_prefix(&mut self, seq: u32, data: &[u8], cap: usize, now: u64) -> (matched: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.last_data_recv_ns = now;
        let cur = self.rcvbuf.len();
        let space = if cap > cur { cap - cur } else { 0 };
        let max_cap = usize::MAX - 2 * QPAGE;
        let buf_room = if max_cap > cur { max_cap - cur } else { 0 };
        let safe_space = if space < buf_room { space } else { buf_room };
        if let Some((skip, take)) = tcp_recv_in_order_slice(seq, self.rcv_nxt, data.len(), safe_space) {
            if take > 0 && cur <= max_cap {
                self.rcvbuf.push(&data[skip..skip + take]);
                self.rcv_nxt = seq_add_usize(self.rcv_nxt, take);
            }
            true
        } else {
            false
        }
    }

    pub fn push_ooo_segment(&mut self, k: u32, v: &[u8], cap: usize) -> (res: Option<bool>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let cur = self.rcvbuf.len();
        let room = if cap > cur { cap - cur } else { 0 };
        let max_cap = usize::MAX - 2 * QPAGE;
        let buf_room = if max_cap > cur { max_cap - cur } else { 0 };
        let safe_room = if room < buf_room { room } else { buf_room };
        let (skip, take, more_left) = match tcp_ooo_take(k, v.len(), self.rcv_nxt, safe_room) {
            Some(x) => x,
            None => return None,
        };
        if take > 0 && cur <= max_cap {
            self.rcvbuf.push(&v[skip..skip + take]);
            self.rcv_nxt = seq_add_usize(self.rcv_nxt, take);
        }
        Some(more_left)
    }

    pub fn on_in_order_delack(&mut self, qack: bool, ooo_nonempty: bool, now: u64) -> (ack_needed: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if qack || ooo_nonempty || self.delack_segs >= 1 {
            true
        } else {
            self.delack_segs += 1;
            if self.delack_deadline.is_none() {
                self.delack_deadline = Some(now.saturating_add(40_000_000));
            }
            false
        }
    }

    pub fn try_accept_peer_fin(&mut self, flags: u8, seq: u32, raw_data_len: usize, now: u64) -> (accepted: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
    {
        if (flags & FIN) != 0 && seq_add_usize(seq, raw_data_len) == self.rcv_nxt && !self.peer_fin {
            self.rcv_nxt = seq_add_u32(self.rcv_nxt, 1);
            self.peer_fin = true;
            self.st = on_peer_fin_state(self.st);
            if self.st == St::TimeWait {
                self.deadline = Some(now.saturating_add(TIME_WAIT));
                self.release_closed_bufs();
            }
            true
        } else {
            false
        }
    }

    pub fn delack_due(&self, now: u64) -> bool {
        match self.delack_deadline {
            Some(dl) => now >= dl,
            None => false,
        }
    }

    pub fn user_timeout_expired(&self, utime: i32, now: u64) -> bool {
        if utime > 0 && (self.sent > 0 || self.fin_sent) {
            if let Some(t0) = self.first_unacked_ns {
                let elapsed = if now >= t0 { now - t0 } else { 0 };
                return elapsed >= (utime as u64).saturating_mul(1_000_000);
            }
        }
        false
    }

    pub fn keepalive_tick(
        &mut self,
        now: u64,
        keepalive_enabled: bool,
        keepidle_opt: i32,
        keepintvl_opt: i32,
        keepcnt_opt: i32,
    ) -> (act: KeepaliveAction)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        if !keepalive_enabled || self.st != St::Established || self.sent != 0 {
            return KeepaliveAction::None;
        }
        let idle_s: u64 = if keepidle_opt > 1 { keepidle_opt as u64 } else { 1 };
        let intvl_s: u64 = if keepintvl_opt > 1 { keepintvl_opt as u64 } else { 1 };
        let keepidle = idle_s.saturating_mul(1_000_000_000);
        let keepintvl = intvl_s.saturating_mul(1_000_000_000);
        let keepcnt: u8 = if keepcnt_opt < 1 { 1 } else if keepcnt_opt > 255 { 255 } else { keepcnt_opt as u8 };
        let idle_since = if self.last_data_recv_ns > self.last_ack_recv_ns {
            self.last_data_recv_ns
        } else {
            self.last_ack_recv_ns
        };
        let elapsed = if now >= idle_since { now - idle_since } else { 0 };
        if idle_since > 0 && elapsed >= keepidle {
            if self.ka_probes == 0 || now >= self.ka_next_ns {
                if self.ka_probes >= keepcnt {
                    return KeepaliveAction::Timeout;
                }
                let seq = self.snd_una.wrapping_sub(1);
                self.ka_probes = self.ka_probes + 1;
                self.ka_next_ns = now.saturating_add(keepintvl);
                return KeepaliveAction::Probe(seq);
            }
        }
        KeepaliveAction::None
    }

    pub fn take_expired_deadline(&mut self, now: u64) -> (expired: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        match self.deadline {
            Some(d) if now >= d => {
                self.deadline = None;
                true
            }
            _ => false,
        }
    }

    pub fn on_timewait_timeout(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            old(self).spec_st() == St::TimeWait ==> final(self).spec_st() == St::Closed,
    {
        self.st = on_timewait_expire_state(self.st);
    }

    pub fn on_syn_sent_timeout(&mut self, max_syn_opt: i32) -> (retry_iss: Option<u32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.retries = self.retries.saturating_add(1);
        let max_syn: u32 = if max_syn_opt < 1 { 1 } else if max_syn_opt > 127 { 127 } else { max_syn_opt as u32 };
        if self.retries > max_syn {
            None
        } else {
            self.rto = backoff_rto(self.rto);
            if self.rto < RTO_MIN {
                self.rto = RTO_MIN;
            }
            Some(self.iss)
        }
    }

    pub fn on_syn_rcvd_timeout(&mut self) -> (act: SynRcvdTimeout)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_normal_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            (act == SynRcvdTimeout::DeferEstablished && old(self).spec_st() == St::SynRcvd)
                ==> final(self).spec_st() == St::Established,
    {
        if self.defer_wait_data && self.snd_una == seq_add_u32(self.iss, 1) {
            self.defer_wait_data = false;
            self.st = on_syn_rcvd_ack_state(self.st);
            self.was_connected = true;
            self.retries = 0;
            SynRcvdTimeout::DeferEstablished
        } else {
            self.retries = self.retries.saturating_add(1);
            if self.retries > 5 {
                SynRcvdTimeout::Drop
            } else {
                self.rto = backoff_rto(self.rto);
                if self.rto < RTO_MIN {
                    self.rto = RTO_MIN;
                }
                SynRcvdTimeout::Retry(self.iss)
            }
        }
    }

    pub fn on_data_timeout(&mut self) -> (act: DataTimeout)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            match act {
                DataTimeout::RetransData(take) => take >= 1 && take <= final(self).spec_sent() && take <= final(self).spec_sndbuf_len(),
                _ => true,
            },
    {
        let unacked = self.sent > 0 || self.fin_sent;
        if !unacked && self.sent < self.sndbuf.len() && self.snd_wnd == 0 {
            let b0 = self.sndbuf.get(0);
            let seq = self.snd_una;
            self.rto = backoff_rto(self.rto);
            if self.rto < RTO_MIN {
                self.rto = RTO_MIN;
            }
            DataTimeout::ZeroWndProbe(b0, seq)
        } else if unacked {
            self.retries = self.retries.saturating_add(1);
            if self.retries > 15 {
                DataTimeout::SnmpTimeoutFail
            } else {
                self.rto = backoff_rto(self.rto);
                if self.rto < RTO_MIN {
                    self.rto = RTO_MIN;
                }
                let eff_mss = self.eff_mss();
                let rseq = self.snd_nxt();
                cong_on_loss(&mut self.cong, eff_mss, rseq, true);
                if self.sent > 0 {
                    let take = if eff_mss < self.sent { eff_mss } else { self.sent };
                    self.lost_out = self.sent;
                    self.retrans_out = take;
                    self.rtx_cursor = take;
                    DataTimeout::RetransData(take)
                } else if self.fin_sent {
                    let seq = self.snd_una;
                    self.cong.total_retrans = self.cong.total_retrans.saturating_add(1);
                    DataTimeout::RetransFin(seq)
                } else {
                    DataTimeout::None
                }
            }
        } else {
            DataTimeout::None
        }
    }

    pub fn on_abort(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_reset_abort_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            final(self).spec_st() == St::Closed,
            final(self).spec_sent() == 0usize,
            final(self).spec_sndbuf_len() == 0,
    {
        self.st = on_abort_state(self.st);
        self.deadline = None;
        self.sndbuf.clear_and_release();
        self.sent = 0;
        self.lost_out = 0;
        self.retrans_out = 0;
        self.rtx_cursor = 0;
        self.reordering = 3;
        self.snd_cwnd_clamp = 0x7fff_ffff;
        self.rto_min_ns = RTO_MIN;
    }

    pub fn disconnect_needs_reset(&self) -> bool {
        need_reset(self.st) || (self.sent > 0 && matches!(self.st, St::Closing | St::LastAck))
    }

    pub fn on_disconnect(&mut self, any_addr: u128) -> (keep_port: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_reset_abort_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            final(self).spec_st() == St::Closed,
    {
        self.st = on_disconnect_state(self.st);
        self.deadline = None;
        self.retries = 0;
        self.rto = 1_000_000_000;
        self.rtt = RttEst::initial();
        self.cong = TcpCong::new(self.cong.algo, self.mss);
        self.peer_sack_cnt = 0;
        self.unacked_ts = None;
        self.retrans_active = false;
        self.first_unacked_ns = None;
        self.delack_deadline = None;
        self.delack_segs = 0;
        self.ka_probes = 0;
        self.defer_wait_data = false;
        self.sndbuf.clear_and_release();
        self.sent = 0;
        self.lost_out = 0;
        self.retrans_out = 0;
        self.rtx_cursor = 0;
        self.reordering = 3;
        self.snd_cwnd_clamp = 0x7fff_ffff;
        self.rto_min_ns = RTO_MIN;
        self.fin_queued = false;
        self.fin_sent = false;
        self.rcvbuf.clear_and_release();
        self.peer_fin = false;
        self.shut_rd = false;
        self.shut_wr = false;
        self.was_connected = false;
        self.more = false;
        self.snd_wscale = 0;
        self.rcv_wscale = 0;
        self.use_wscale = false;
        self.use_sack = false;
        self.use_ts = false;
        self.ts_recent = 0;
        self.rip = any_addr;
        self.rport = 0;
        if !self.addr_locked {
            self.lip = any_addr;
        }
        if !self.port_locked {
            self.lport = 0;
        }
        self.port_locked
    }

    pub fn recv_take_at(&mut self, dst: &mut [u8], peek: bool, peek_off: usize, cap: usize) -> (res: (usize, bool))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            res.0 <= old(dst)@.len(),
            final(dst)@.len() == old(dst)@.len(),
    {
        let avail = self.rcvbuf.len();
        let off = if peek { peek_off } else { 0usize };
        if avail == 0 || dst.len() == 0 || off >= avail {
            return (0, false);
        }
        let rem = avail - off;
        let k = if dst.len() < rem { dst.len() } else { rem };
        self.rcvbuf.copy_out(off, &mut dst[..k]);
        if !peek {
            self.rcvbuf.consume(k);
            let mss_u32 = if self.mss > 0x7fff_ffff { 0x7fff_ffffu32 } else { self.mss as u32 };
            let two_mss = mss_u32.saturating_mul(2);
            let cap_u32 = if cap > u32::MAX as usize { u32::MAX } else { cap as u32 };
            let half_cap = cap_u32 / 2;
            let thresh = if two_mss < half_cap { two_mss } else { half_cap };
            let reopen = self.adv_wnd < two_mss
                && self.window(cap) >= thresh
                && matches!(self.st, St::Established | St::FinWait1 | St::FinWait2);
            (k, reopen)
        } else {
            (k, false)
        }
    }

    pub fn recv_take(&mut self, dst: &mut [u8], peek: bool, cap: usize) -> (res: (usize, bool))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            res.0 <= old(dst)@.len(),
            final(dst)@.len() == old(dst)@.len(),
    {
        self.recv_take_at(dst, peek, 0, cap)
    }

    pub fn recv_take_chunks(&mut self, max_len: usize, cap: usize) -> (res: (Vec<(Vec<u8>, usize, usize)>, usize, bool))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            res.1 <= max_len,
            forall|i: int| 0 <= i < res.0@.len() ==>
                (#[trigger] res.0@[i]).1 <= res.0@[i].2 && res.0@[i].2 <= res.0@[i].0@.len(),
    {
        let (chunks, k) = self.rcvbuf.pop_front_chunks(max_len);
        if k == 0 {
            return (chunks, 0, false);
        }
        let mss_u32 = if self.mss > 0x7fff_ffff { 0x7fff_ffffu32 } else { self.mss as u32 };
        let two_mss = mss_u32.saturating_mul(2);
        let cap_u32 = if cap > u32::MAX as usize { u32::MAX } else { cap as u32 };
        let half_cap = cap_u32 / 2;
        let thresh = if two_mss < half_cap { two_mss } else { half_cap };
        let reopen = self.adv_wnd < two_mss
            && self.window(cap) >= thresh
            && matches!(self.st, St::Established | St::FinWait1 | St::FinWait2);
        (chunks, k, reopen)
    }

    pub fn on_shutdown(&mut self, how: u32) -> (res: Result<ShutdownOutcome, i32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            (old(self).spec_st() == St::Listen && how != 1u32) ==> final(self).spec_st() == St::Closed,
    {
        if matches!(self.st, St::Closed | St::SynSent) && !self.was_connected {
            return Err(ENOTCONN);
        }
        match self.st {
            St::Listen => {
                if how != 1 {
                    self.st = on_listen_shutdown_state(self.st, how);
                    self.shut_rd = true;
                }
                return Ok(ShutdownOutcome::ListenHandled);
            }
            _ => {}
        }
        if how != 1 {
            self.shut_rd = true;
        }
        if how != 0 && !self.shut_wr {
            self.shut_wr = true;
            if matches!(self.st, St::Established | St::CloseWait) {
                self.fin_queued = true;
                return Ok(ShutdownOutcome::NeedOutput);
            }
        }
        Ok(ShutdownOutcome::NoOutput)
    }

    pub fn on_release_step(&mut self, linger0: bool) -> (act: ReleaseAction)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            match act {
                ReleaseAction::CloseListener | ReleaseAction::CloseUnhash | ReleaseAction::ResetAndClose { .. } =>
                    final(self).spec_st() == St::Closed,
                _ => true,
            },
    {
        match self.st {
            St::Listen => {
                self.st = on_release_close_state(self.st);
                ReleaseAction::CloseListener
            }
            St::SynSent | St::Closed => {
                self.st = on_release_close_state(self.st);
                ReleaseAction::CloseUnhash
            }
            St::SynRcvd | St::Established | St::CloseWait => {
                let was_syn_rcvd = self.st == St::SynRcvd;
                if linger0 || !self.rcvbuf.is_empty() {
                    let s = self.snd_nxt();
                    self.st = on_release_close_state(self.st);
                    ReleaseAction::ResetAndClose { snd_nxt: s, was_syn_rcvd }
                } else {
                    self.fin_queued = true;
                    ReleaseAction::QueueFinOutput { was_syn_rcvd }
                }
            }
            _ => ReleaseAction::Noop,
        }
    }

    pub fn on_release_close(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            spec_valid_reset_abort_transition(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_step(old(self).spec_st(), final(self).spec_st()),
            spec_valid_tcp_transition(old(self).spec_st(), final(self).spec_st()),
            final(self).spec_st() == St::Closed,
    {
        self.st = on_release_close_state(self.st);
    }

    pub fn next_zc_seq(&mut self) -> u32 {
        let s = self.zc_seq;
        self.zc_seq = s.wrapping_add(1);
        s
    }

    pub fn tcp_metrics_entry(&self) -> (u32, u32, u32)
        requires
            self.inv(),
    {
        let sr = if self.rtt.srtt_us > u32::MAX as u64 { u32::MAX } else { self.rtt.srtt_us as u32 };
        let rv = if self.rtt.rttvar_us > u32::MAX as u64 { u32::MAX } else { self.rtt.rttvar_us as u32 };
        let segs = self.cong.cwnd / (self.mss as u64);
        let cw = if segs < 1 { 1u32 } else if segs > u32::MAX as u64 { u32::MAX } else { segs as u32 };
        (sr, rv, cw)
    }

    pub fn timewait_expires_ms(&self, now: u64) -> u32 {
        let rem = match self.deadline {
            Some(d) => if d > now { d - now } else { 0 },
            None => 0,
        };
        let ms = rem / 1_000_000;
        if ms < 1 { 1u32 } else if ms > u32::MAX as u64 { u32::MAX } else { ms as u32 }
    }

    pub fn build_tcp_info(&self, now: u64, cap: usize) -> (info: Vec<u8>)
        requires
            self.inv(),
        ensures
            info@.len() == 104usize,
    {
        let eff_mss_sz = self.eff_mss();
        let eff_mss = if eff_mss_sz > u32::MAX as usize { u32::MAX } else { eff_mss_sz as u32 };
        let ms_last_ds = if self.last_data_sent_ns > 0 && now >= self.last_data_sent_ns {
            let d = (now - self.last_data_sent_ns) / 1_000_000;
            if d > u32::MAX as u64 { u32::MAX } else { d as u32 }
        } else { 0u32 };
        let ms_last_as = if self.last_ack_sent_ns > 0 && now >= self.last_ack_sent_ns {
            let d = (now - self.last_ack_sent_ns) / 1_000_000;
            if d > u32::MAX as u64 { u32::MAX } else { d as u32 }
        } else { 0u32 };
        let ms_last_dr = if self.last_data_recv_ns > 0 && now >= self.last_data_recv_ns {
            let d = (now - self.last_data_recv_ns) / 1_000_000;
            if d > u32::MAX as u64 { u32::MAX } else { d as u32 }
        } else { 0u32 };
        let ms_last_ar = if self.last_ack_recv_ns > 0 && now >= self.last_ack_recv_ns {
            let d = (now - self.last_ack_recv_ns) / 1_000_000;
            if d > u32::MAX as u64 { u32::MAX } else { d as u32 }
        } else { 0u32 };
        let opts_bits: u8 = (if self.use_ts { 1u8 } else { 0u8 })
            | (if self.use_sack { 2u8 } else { 0u8 })
            | (if self.use_wscale { 4u8 } else { 0u8 });
        let wscale_byte: u8 = ((self.rcv_wscale & 0x0f) << 4) | (self.snd_wscale & 0x0f);
        let rto_us64 = self.rto / 1000;
        let rto_us = if rto_us64 > u32::MAX as u64 { u32::MAX } else { rto_us64 as u32 };
        let unacked_segs = if self.sent == 0 {
            0u32
        } else {
            let num = (self.sent - 1) / eff_mss_sz + 1;
            if num > u32::MAX as usize { u32::MAX } else { num as u32 }
        };
        let cap_u32 = if cap > u32::MAX as usize { u32::MAX } else { cap as u32 };
        let srtt32 = if self.rtt.srtt_us > u32::MAX as u64 { u32::MAX } else { self.rtt.srtt_us as u32 };
        let rttvar32 = if self.rtt.rttvar_us > u32::MAX as u64 { u32::MAX } else { self.rtt.rttvar_us as u32 };
        let eff_m64 = eff_mss as u64;
        let ss64 = self.cong.ssthresh / eff_m64;
        let ss32 = if ss64 > u32::MAX as u64 { u32::MAX } else { ss64 as u32 };
        let cw64 = self.cong.cwnd / eff_m64;
        let cw_raw = if cw64 < 1 { 1u32 } else if cw64 > u32::MAX as u64 { u32::MAX } else { cw64 as u32 };
        let cw32 = if self.snd_cwnd_clamp > 0 && cw_raw > self.snd_cwnd_clamp {
            self.snd_cwnd_clamp
        } else {
            cw_raw
        };
        let ret_u8 = if self.retries > 255 { 255u8 } else { self.retries as u8 };
        let scnt_u32 = self.peer_sack_cnt as u32;
        pack_tcp_info(
            tcp_state_num(self.st),
            self.cong.ca_state,
            ret_u8,
            self.ka_probes,
            opts_bits,
            wscale_byte,
            rto_us,
            40_000,
            eff_mss,
            self.my_mss as u32,
            unacked_segs,
            scnt_u32,
            ms_last_ds,
            ms_last_as,
            ms_last_dr,
            ms_last_ar,
            self.pmtu_last,
            cap_u32,
            srtt32,
            rttvar32,
            ss32,
            cw32,
            self.my_mss as u32,
            self.reordering,
            self.window(cap),
            self.cong.total_retrans,
        )
    }

    pub fn poll_events(
        &self,
        err: i32,
        lowat: usize,
        sndbuf_limit: usize,
        has_zc_err: bool,
        backlog_nonempty: bool,
    ) -> u16
        requires
            self.inv(),
    {
        let mut r: u16 = 0;
        match self.st {
            St::Listen => {
                if backlog_nonempty {
                    r |= POLLIN;
                }
                return r | 0x8000;
            }
            St::SynSent | St::SynRcvd => {}
            St::Closed => {
                r |= POLLHUP | if self.was_connected || err != 0 { POLLIN } else { POLLOUT };
                if !self.rcvbuf.is_empty() {
                    r |= POLLIN;
                }
            }
            _ => {
                if self.rcvbuf.len() >= lowat || self.peer_fin || self.shut_rd {
                    r |= POLLIN;
                }
                if self.peer_fin || self.shut_rd {
                    r |= POLLRDHUP;
                }
                if matches!(self.st, St::Established | St::CloseWait)
                    && !self.shut_wr
                    && self.sndbuf.len() < sndbuf_limit
                {
                    r |= POLLOUT;
                }
                if self.shut_wr && self.peer_fin {
                    r |= POLLHUP;
                }
            }
        }
        if err != 0 || has_zc_err {
            r |= POLLERR;
        }
        r
    }

    pub fn sync_cubic_cfg(&mut self, cfg: CubicParams)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.cong.set_cfg(cfg, self.mss);
    }

    #[allow(clippy::too_many_arguments)]
    pub fn apply_init_metrics(
        &mut self,
        srtt_raw_us: u32,
        cwnd_segs: u32,
        cwnd_locked: bool,
        ssthresh_segs: u32,
        use_ssthresh: bool,
        reordering: u32,
        rto_min_ms: u32,
    )
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        let m = self.eff_mss() as u64;
        if cwnd_locked && cwnd_segs > 0 {
            self.snd_cwnd_clamp = cwnd_segs;
            let clamp_b = (cwnd_segs as u64).saturating_mul(m);
            let clamp_safe = if clamp_b < 64u64 { 64u64 } else { clamp_b };
            if self.cong.cwnd > clamp_safe {
                self.cong.cwnd = clamp_safe;
            }
        }
        if use_ssthresh && ssthresh_segs > 0 {
            let eff_ss = if self.snd_cwnd_clamp > 0 && ssthresh_segs > self.snd_cwnd_clamp {
                self.snd_cwnd_clamp
            } else {
                ssthresh_segs
            };
            self.cong.ssthresh = (eff_ss as u64).saturating_mul(m);
        } else if use_ssthresh {
            self.cong.ssthresh = 0x7fff_ffffu64;
        }
        if reordering > 0 {
            self.reordering = reordering;
        }
        if rto_min_ms > 0 {
            let rm_ns = (rto_min_ms as u64).saturating_mul(1_000_000u64);
            self.rto_min_ns = if rm_ns < RTO_MIN {
                RTO_MIN
            } else if rm_ns > RTO_MAX {
                RTO_MAX
            } else {
                rm_ns
            };
        }
        let crtt_us = srtt_raw_us / 8u32;
        if (crtt_us as u64) > self.rtt.srtt_us {
            let crtt_ms = (crtt_us / 1000u32) as u64;
            let rto_min_eff = self.rto_min_ns / 1_000_000u64;
            let two_c = crtt_ms.saturating_mul(2u64);
            let tail = if two_c > rto_min_eff { two_c } else { rto_min_eff };
            let tot_ms = crtt_ms.saturating_add(tail);
            let rns = tot_ms.saturating_mul(1_000_000u64);
            let clamped = if rns < RTO_MIN { RTO_MIN } else if rns > RTO_MAX { RTO_MAX } else { rns };
            self.rto = clamped;
            self.rtt.rto_ns = clamped;
        }
    }

    pub fn metrics_snapshot(&self) -> (res: (u32, u32, u32, u32, u32, u8))
        requires
            self.inv(),
    {
        let sr_raw = self.rtt.srtt_us.saturating_mul(8u64);
        let sr = if sr_raw > u32::MAX as u64 { u32::MAX } else { sr_raw as u32 };
        let rv_raw = self.rtt.rttvar_us.saturating_mul(4u64);
        let rv = if rv_raw > u32::MAX as u64 { u32::MAX } else { rv_raw as u32 };
        let m = self.eff_mss() as u64;
        let cw64 = self.cong.cwnd / m;
        let cw = if cw64 < 1 { 1u32 } else if cw64 > u32::MAX as u64 { u32::MAX } else { cw64 as u32 };
        let ss64 = if self.cong.ssthresh < 0x7fff_ffffu64 { self.cong.ssthresh / m } else { 0u64 };
        let ss = if ss64 > u32::MAX as u64 { u32::MAX } else { ss64 as u32 };
        (sr, rv, ss, cw, self.reordering, self.cong.ca_state)
    }

    pub fn repair_connect(&mut self, lip: u128, lport: u16, rip: u128, rport: u16, oif: u32, my_mss: u16)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == St::Established,
    {
        self.lip = lip;
        self.lport = lport;
        self.rip = rip;
        self.rport = rport;
        self.oif = oif;
        let m = if my_mss < 64 { 64usize } else { my_mss as usize };
        self.my_mss = my_mss;
        self.mss = m;
        self.st = St::Established;
        self.was_connected = true;
    }

    pub fn repair_queue_seq(&mut self, queue: u8, set: Option<u32>) -> (res: Result<u32, i32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        match queue {
            2 => {
                if let Some(v) = set {
                    self.snd_una = v;
                }
                Ok(self.snd_nxt())
            }
            1 => {
                if let Some(v) = set {
                    self.rcv_nxt = v;
                }
                Ok(self.rcv_nxt)
            }
            _ => Err(EINVAL),
        }
    }

    pub fn repair_set_opt(&mut self, code: u32, val: u32) -> (res: Result<(), i32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        match code {
            2 => {
                let m = if val < 64 { 64usize } else if val > 65535 { 65535usize } else { val as usize };
                self.mss = m;
                self.my_mss = m as u16;
                Ok(())
            }
            3 => {
                let sw = ((val >> 16) & 0xff) as u8;
                let rw = (val & 0xff) as u8;
                if sw > 14u8 || rw > 14u8 {
                    return Err(EINVAL);
                }
                self.use_wscale = true;
                self.snd_wscale = sw;
                self.rcv_wscale = rw;
                Ok(())
            }
            4 => {
                self.use_sack = true;
                Ok(())
            }
            8 => {
                self.use_ts = true;
                Ok(())
            }
            _ => Err(EINVAL),
        }
    }

    pub fn repair_set_snd_wnd(&mut self, wnd: u32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.snd_wnd = wnd;
    }

    pub fn repair_set_ts_offset(&mut self, ts_offset: u32)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
    {
        self.ts_offset = ts_offset;
    }

    pub fn repair_inject_rx(&mut self, data: &[u8]) -> (taken: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_st() == old(self).spec_st(),
            taken <= data@.len(),
    {
        let cur = self.rcvbuf.len();
        let max_cap = usize::MAX - 2 * QPAGE;
        if cur >= max_cap {
            return 0;
        }
        let room = max_cap - cur;
        let n = if room < data.len() { room } else { data.len() };
        if n > 0 {
            self.rcvbuf.push(&data[..n]);
            self.rcv_nxt = seq_add_usize(self.rcv_nxt, n);
        }
        n
    }
}

pub fn tfo_cookie_digest(key: [u32; 4], is_v4: bool, src: u128) -> (out: [u8; 8])
{
    #[verifier::truncate]
    let src_lo = src as u64;
    #[verifier::truncate]
    let src_hi = (src >> 64) as u64;
    let peer_tag = if is_v4 {
        #[verifier::truncate]
        let s32 = src as u32;
        s32 as u64
    } else {
        src_lo ^ src_hi
    };
    let k01 = (key[0] as u64) | ((key[1] as u64) << 32u64);
    let d0 = peer_tag ^ k01 ^ ((key[2] as u64) << 16u64) ^ (key[3] as u64);
    let d = d0.wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
    #[verifier::truncate] let b0 = d as u8;
    #[verifier::truncate] let b1 = (d >> 8) as u8;
    #[verifier::truncate] let b2 = (d >> 16) as u8;
    #[verifier::truncate] let b3 = (d >> 24) as u8;
    #[verifier::truncate] let b4 = (d >> 32) as u8;
    #[verifier::truncate] let b5 = (d >> 40) as u8;
    #[verifier::truncate] let b6 = (d >> 48) as u8;
    #[verifier::truncate] let b7 = (d >> 56) as u8;
    [b0, b1, b2, b3, b4, b5, b6, b7]
}

pub fn parse_tcp_tfo_opt(d: &[u8], doff: usize) -> (res: Option<([u8; 16], usize)>)
    ensures
        match res {
            Some((_, n)) => n <= 16usize,
            None => true,
        },
{
    if doff <= 20 || doff > d.len() {
        return None;
    }
    let mut i: usize = 20;
    while i < doff
        invariant 20 <= i && i <= doff && doff <= d@.len(),
        decreases doff - i,
    {
        let kind = d[i];
        if kind == 0 {
            break;
        }
        if kind == 1 {
            i = i + 1;
            continue;
        }
        if i + 1 >= doff {
            break;
        }
        let olen = d[i + 1] as usize;
        if olen < 2 || olen > doff - i {
            break;
        }
        if kind == 34 {
            let clen = olen - 2;
            if clen == 0 || (clen >= 4 && clen <= 16) {
                let mut buf = [0u8; 16];
                let mut k: usize = 0;
                while k < clen
                    invariant k <= clen && clen <= 16 && i + 2 + clen <= doff && doff <= d@.len(),
                    decreases clen - k,
                {
                    buf[k] = d[i + 2 + k];
                    k = k + 1;
                }
                return Some((buf, clen));
            }
            return None;
        }
        i = i + olen;
    }
    None
}

pub fn tcp_metric_hash_idx(net_id: u32, daddr: u128, nchains: usize, mix: u32) -> (idx: usize)
    requires nchains > 0,
    ensures idx < nchains,
{
    let lo = daddr as u64;
    let hi = (daddr >> 64) as u64;
    let h = lo ^ hi ^ ((net_id as u64).wrapping_mul(0x9e37_79b9)) ^ (mix as u64);
    let fold = (h ^ (h >> 32)) as usize;
    fold % nchains
}

pub fn tcpm_parse_hash_entries(cmdline: &[u8]) -> (res: Option<usize>)
{
    let pat = b"tcpmhash_entries=";
    let n = cmdline.len();
    let plen = pat.len();
    if n < plen {
        return None;
    }
    let mut i: usize = 0;
    while i <= n - plen
        invariant i <= n - plen + 1 && n == cmdline@.len() && plen == pat@.len() && n >= plen,
        decreases (n - plen + 1) - i,
    {
        let ok_bound = i == 0 || cmdline[i - 1] == b' ' || cmdline[i - 1] == b'\t';
        if ok_bound {
            let mut m = true;
            let mut k: usize = 0;
            while k < plen
                invariant k <= plen && i + plen <= n && n == cmdline@.len() && plen == pat@.len(),
                decreases plen - k,
            {
                if cmdline[i + k] != pat[k] {
                    m = false;
                    break;
                }
                k = k + 1;
            }
            if m {
                let mut j = i + plen;
                let mut val: usize = 0;
                let mut any = false;
                while j < n && cmdline[j] >= b'0' && cmdline[j] <= b'9'
                    invariant j <= n && n == cmdline@.len(),
                    decreases n - j,
                {
                    let d = (cmdline[j] - b'0') as usize;
                    if let Some(nx) = val.checked_mul(10) {
                        if let Some(sum) = nx.checked_add(d) {
                            val = sum;
                            any = true;
                        }
                    }
                    j = j + 1;
                }
                if any && val > 0 {
                    return Some(val);
                }
            }
        }
        i = i + 1;
    }
    None
}

fn parse_hex8_u32(b: &[u8]) -> (res: Option<u32>)
    ensures
        res.is_some() ==> b@.len() == 8,
{
    if b.len() != 8 {
        return None;
    }
    let mut v: u32 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant i <= 8 && b@.len() == 8,
        decreases 8 - i,
    {
        let c = b[i];
        let d: u32 = if c >= b'0' && c <= b'9' {
            (c - b'0') as u32
        } else if c >= b'a' && c <= b'f' {
            (c - b'a' + 10) as u32
        } else if c >= b'A' && c <= b'F' {
            (c - b'A' + 10) as u32
        } else {
            return None;
        };
        v = (v << 4u32) | d;
        i = i + 1;
    }
    Some(v)
}

fn parse_tfo_key35(b: &[u8]) -> (res: Option<[u32; 4]>) {
    if b.len() != 35 || b[8] != b'-' || b[17] != b'-' || b[26] != b'-' {
        return None;
    }
    let a = parse_hex8_u32(&b[0..8])?;
    let b0 = parse_hex8_u32(&b[9..17])?;
    let c = parse_hex8_u32(&b[18..26])?;
    let d = parse_hex8_u32(&b[27..35])?;
    Some([a, b0, c, d])
}

pub fn parse_tfo_key_str(s: &[u8]) -> (res: Option<([u32; 4], Option<[u32; 4]>)>) {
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
    let t = &s[lo..hi];
    if t.len() == 35 {
        let k0 = parse_tfo_key35(t)?;
        Some((k0, None))
    } else if t.len() == 71 && t[35] == b',' {
        let k0 = parse_tfo_key35(&t[0..35])?;
        let k1 = parse_tfo_key35(&t[36..71])?;
        Some((k0, Some(k1)))
    } else {
        None
    }
}

} // verus!
