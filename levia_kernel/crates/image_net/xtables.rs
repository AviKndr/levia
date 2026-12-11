// SPDX-License-Identifier: Apache-2.0
//! Verified `ip_tables` (`SOL_IP`) and `ip6_tables` (`SOL_IPV6`) rule validation & packet evaluator.
extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const IPT_ENTRY_HDR_LEN: usize = 112;
pub const IP6T_ENTRY_HDR_LEN: usize = 168;
pub const XT_EXT_HDR_LEN: usize = 32;
pub const XT_STD_TARGET_LEN: usize = 40;
pub const XT_ERR_TARGET_LEN: usize = 64;
pub const XT_EXT_NAME_LEN: usize = 29;
pub const XT_MAX_STEPS: usize = 1024;
pub const XT_MAX_CALL_DEPTH: usize = 16;

// Linux Netfilter verdicts encoded as standard target `verdict` in u32 two's complement (`-verdict - 1`):
pub const XT_VERDICT_DROP: u32 = 0xffff_ffff_u32;    // -NF_DROP - 1
pub const XT_VERDICT_ACCEPT: u32 = 0xffff_fffe_u32;  // -NF_ACCEPT - 1
pub const XT_VERDICT_STOLEN: u32 = 0xffff_fffd_u32;  // -NF_STOLEN - 1
pub const XT_VERDICT_QUEUE: u32 = 0xffff_fffc_u32;   // -NF_QUEUE - 1
pub const XT_RETURN_VERDICT: u32 = 0xffff_fffb_u32;  // XT_RETURN (-NF_REPEAT - 1)

// ipt_ip / ip6t_ip6 flags & invflags
pub const IPT_F_FRAG: u8 = 0x01;
pub const IPT_F_GOTO: u8 = 0x02;
pub const IP6T_F_PROTO: u8 = 0x01;
pub const IP6T_F_TOS: u8 = 0x02;
pub const IP6T_F_GOTO: u8 = 0x04;

pub const XT_INV_VIA_IN: u8 = 0x01;
pub const XT_INV_VIA_OUT: u8 = 0x02;
pub const XT_INV_TOS: u8 = 0x04;
pub const XT_INV_SRCIP: u8 = 0x08;
pub const XT_INV_DSTIP: u8 = 0x10;
pub const XT_INV_FRAG: u8 = 0x20;
pub const XT_INV_PROTO: u8 = 0x40;

pub const XT_STATE_INVALID: u32 = 1;
pub const XT_STATE_ESTABLISHED: u32 = 2;
pub const XT_STATE_RELATED: u32 = 4;
pub const XT_STATE_NEW: u32 = 8;
pub const XT_STATE_UNTRACKED: u32 = 64;

pub const XT_CONNMARK_SET: u8 = 0;
pub const XT_CONNMARK_SAVE: u8 = 1;
pub const XT_CONNMARK_RESTORE: u8 = 2;

pub trait XtBpfHook {
    fn eval_bpf_pinned(&self, path: &str, pkt: &[u8], uid: u32) -> bool;
}

pub struct NoBpfHook;
impl XtBpfHook for NoBpfHook {
    fn eval_bpf_pinned(&self, _path: &str, _pkt: &[u8], _uid: u32) -> bool {
        false
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum XtVerdict {
    Accept,
    Drop,
    Reject,
}

#[derive(Clone, Copy)]
pub struct XtPktMeta {
    pub is_v6: bool,
    pub src_v4: u32,
    pub dst_v4: u32,
    pub src_v6: u128,
    pub dst_v6: u128,
    pub proto: u8,
    pub in_if: [u8; 16],
    pub out_if: [u8; 16],
    pub is_frag: bool,
    pub tos: u8,
    pub sport: u16,
    pub dport: u16,
    pub tcp_flags: u8,
    pub icmp_type: u8,
    pub icmp_code: u8,
    pub fwmark: u32,
    pub uid: u32,
    pub gid: u32,
    pub has_owner: bool,
    pub pkt_len: u64,
    pub ct_mark: u32,
    pub ct_state: u32,
    /// The packet carries an xfrm sec path: an IPsec state decapsulated it
    /// on input (`-m policy --dir in`).
    pub xfrm_sec_path: bool,
    /// An xfrm bundle transforms the packet on output (`-m policy --dir out`).
    pub xfrm_bundle: bool,
    pub has_rev_route: bool,
    pub clamp_mss: Option<u16>,
    pub nflog_hits: u32,
    pub pkt_head: [u8; 128],
    pub pkt_head_len: usize,
    /// Monotonic time in ns when the packet reached the hook (`limit` match).
    pub now_ns: u64,
}

impl XtPktMeta {
    pub fn empty_v4() -> Self {
        XtPktMeta {
            is_v6: false,
            src_v4: 0,
            dst_v4: 0,
            src_v6: 0,
            dst_v6: 0,
            proto: 0,
            in_if: [0u8; 16],
            out_if: [0u8; 16],
            is_frag: false,
            tos: 0,
            sport: 0,
            dport: 0,
            tcp_flags: 0,
            icmp_type: 0,
            icmp_code: 0,
            fwmark: 0,
            uid: 0,
            gid: 0,
            has_owner: false,
            pkt_len: 0,
            ct_mark: 0,
            ct_state: XT_STATE_NEW,
            xfrm_sec_path: false,
            xfrm_bundle: false,
            has_rev_route: true,
            clamp_mss: None,
            nflog_hits: 0,
            pkt_head: [0u8; 128],
            pkt_head_len: 0,
            now_ns: 0,
        }
    }

    pub fn empty_v6() -> Self {
        let mut m = Self::empty_v4();
        m.is_v6 = true;
        m
    }
}

fn r16_le(b: &[u8], off: usize) -> (v: u16)
    requires off + 2usize <= b@.len(),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8u16)
}

fn r32_le(b: &[u8], off: usize) -> (v: u32)
    requires off + 4usize <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

fn r64_le(b: &[u8], off: usize) -> (v: u64)
    requires off + 8usize <= b@.len(), b@.len() <= usize::MAX,
{
    (r32_le(b, off) as u64) | ((r32_le(b, off + 4) as u64) << 32u64)
}

fn r32_be(b: &[u8], off: usize) -> (v: u32)
    requires off + 4usize <= b@.len(),
{
    ((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32)
}

fn r128_be(b: &[u8], off: usize) -> (v: u128)
    requires off + 16usize <= b@.len(), b@.len() <= usize::MAX,
{
    let w0 = r32_be(b, off) as u128;
    let w1 = r32_be(b, off + 4) as u128;
    let w2 = r32_be(b, off + 8) as u128;
    let w3 = r32_be(b, off + 12) as u128;
    (w0 << 96u128) | (w1 << 64u128) | (w2 << 32u128) | w3
}

fn w64_le(b: &mut [u8], off: usize, v: u64)
    requires off + 8usize <= old(b)@.len(), old(b)@.len() <= usize::MAX,
    ensures final(b)@.len() == old(b)@.len(),
{
    let le = vfs::vops::u64_to_le(v);
    vfs::vops::slice_copy(&mut b[off..off + 8], &le);
}

fn parse_ext_name(b: &[u8], off: usize) -> Option<String> {
    if off > b.len() || b.len() - off < XT_EXT_NAME_LEN {
        return None;
    }
    let slice = &b[off..off + XT_EXT_NAME_LEN];
    let mut end: usize = 0;
    while end < slice.len()
        invariant 0usize <= end <= slice@.len(),
        decreases slice@.len() - end,
    {
        if slice[end] == 0 {
            break;
        }
        end += 1;
    }
    vfs::vops::bytes_slice_to_utf8_string(&slice[..end]).ok()
}

pub fn xt_match_supported_rev(is_v6: bool, name: &str, rev: u8) -> bool {
    if vfs::vops::str_eq(name, "tcp")
        || vfs::vops::str_eq(name, "udp")
        || vfs::vops::str_eq(name, "comment")
        || vfs::vops::str_eq(name, "state")
        || vfs::vops::str_eq(name, "u32")
        || vfs::vops::str_eq(name, "policy")
        || vfs::vops::str_eq(name, "rpfilter")
        || vfs::vops::str_eq(name, "limit")
    {
        return rev == 0;
    }
    // owner rev 0 (ipt_owner_info: pid/sid/comm) and multiport rev 0
    // (xt_multiport without per-port flags) have layouts the evaluator does
    // not decode; Linux itself only registers revision 1 of both.
    if vfs::vops::str_eq(name, "owner") || vfs::vops::str_eq(name, "multiport") {
        return rev == 1;
    }
    if vfs::vops::str_eq(name, "mark") || vfs::vops::str_eq(name, "connmark") {
        return rev <= 1;
    }
    if vfs::vops::str_eq(name, "conntrack") {
        return rev >= 1 && rev <= 3;
    }
    if vfs::vops::str_eq(name, "bpf") {
        return rev == 1;
    }
    if is_v6 {
        vfs::vops::str_eq(name, "icmp6") && rev == 0
    } else {
        vfs::vops::str_eq(name, "icmp") && rev == 0
    }
}

/// `xt_conntrack` match_flags the evaluator implements: STATE (0x1), PROTO
/// (0x2) and STATE_ALIAS (0x2000, set for `-m state` translated by
/// iptables-nft). Any other criterion (addresses, ports, status, expiry,
/// direction) is refused at SET_REPLACE rather than silently ignored.
pub const XT_CONNTRACK_SUPPORTED_FLAGS: u16 = 0x0001 | 0x0002 | 0x2000;

/// Per-match checks of the match data itself, done once at SET_REPLACE (the
/// role of Linux `checkentry`). A rule the evaluator cannot honour exactly is
/// refused with EOPNOTSUPP, never accepted and silently ignored.
pub fn xt_match_data_supported(name: &str, rev: u8, data: &[u8]) -> Result<(), i32> {
    if vfs::vops::str_eq(name, "conntrack") {
        if data.len() < 152 {
            return Err(EINVAL);
        }
        let mflags = r16_le(data, 146);
        if (mflags & !XT_CONNTRACK_SUPPORTED_FLAGS) != 0 {
            return Err(EOPNOTSUPP);
        }
        let _ = rev;
        return Ok(());
    }
    if vfs::vops::str_eq(name, "limit") {
        // xt_rateinfo: avg, burst, then kernel-private state (>= 24 bytes used)
        if data.len() < 24 {
            return Err(EINVAL);
        }
        if r32_le(data, 0) == 0 || r32_le(data, 4) == 0 {
            return Err(EINVAL);
        }
        return Ok(());
    }
    if vfs::vops::str_eq(name, "policy") {
        // struct xt_policy_info: 4 x 76-byte xt_policy_elem, then u16 flags
        // at 304 and u16 len at 306. Linux policy_mt_check: a direction is
        // required and at most XT_POLICY_MAX_ELEM (4) elements.
        if data.len() < 308 {
            return Err(EINVAL);
        }
        let flags = r16_le(data, 304);
        let plen = r16_le(data, 306);
        if (flags & (XT_POLICY_MATCH_IN | XT_POLICY_MATCH_OUT)) == 0 || plen > 4u16 {
            return Err(EINVAL);
        }
        if (flags & XT_POLICY_MATCH_NONE) != 0 {
            return Ok(());
        }
        // The packet path records whether a sec path or bundle exists, not
        // the states in it, so only `--pol ipsec` without per-state criteria
        // (one non-strict element with no match bits) can be evaluated.
        if !xt_policy_any_ipsec(flags, plen, data[74]) {
            return Err(EOPNOTSUPP);
        }
        return Ok(());
    }
    if vfs::vops::str_eq(name, "rpfilter") {
        // The packet path has no reverse-route lookup to feed this match;
        // refuse it instead of matching on a constant.
        return Err(EOPNOTSUPP);
    }
    Ok(())
}

/// `xt_policy_info.flags` bits (Linux include/uapi/linux/netfilter/xt_policy.h).
pub const XT_POLICY_MATCH_IN: u16 = 0x1;
pub const XT_POLICY_MATCH_OUT: u16 = 0x2;
pub const XT_POLICY_MATCH_NONE: u16 = 0x4;
pub const XT_POLICY_MATCH_STRICT: u16 = 0x8;

/// The `--pol ipsec` form the evaluator implements: not strict, exactly one
/// element, and that element's `match` bits (saddr, daddr, proto, mode, spi,
/// reqid) all clear, so any sec path or bundle satisfies it.
pub fn xt_policy_any_ipsec(flags: u16, plen: u16, elem0_match: u8) -> (ok: bool)
    ensures ok == ((flags & XT_POLICY_MATCH_STRICT) == 0u16 && plen == 1u16 && elem0_match == 0u8),
{
    (flags & XT_POLICY_MATCH_STRICT) == 0 && plen == 1 && elem0_match == 0
}

/// Linux policy_mt for the forms `xt_match_data_supported` accepts:
/// `--dir in` looks at the sec path, `--dir out` at the bundle; `--pol none`
/// matches when there is none.
pub fn xt_policy_eval(flags: u16, plen: u16, elem0_match: u8, sec_path: bool, bundle: bool) -> (hit: bool)
    ensures
        hit == ({
            let present = if (flags & XT_POLICY_MATCH_IN) != 0u16 { sec_path } else { bundle };
            if (flags & XT_POLICY_MATCH_NONE) != 0u16 {
                !present
            } else {
                present && (flags & XT_POLICY_MATCH_STRICT) == 0u16 && plen == 1u16 && elem0_match == 0u8
            }
        }),
{
    let present = if (flags & XT_POLICY_MATCH_IN) != 0 { sec_path } else { bundle };
    if (flags & XT_POLICY_MATCH_NONE) != 0 {
        return !present;
    }
    present && xt_policy_any_ipsec(flags, plen, elem0_match)
}

/// Token-bucket `limit` match (Linux xt_limit) over the rule's own
/// kernel-private bytes: `prev_ns` at 8 and `credit_ns` at 16. `avg` is the
/// period per packet in 1/10000 s (XT_LIMIT_SCALE) and `burst` the bucket size.
pub fn xt_limit_match(data: &mut [u8], now_ns: u64) -> bool {
    if data.len() < 24 {
        return false;
    }
    let avg = r32_le(data, 0) as u64;
    let burst = r32_le(data, 4) as u64;
    if avg == 0 || burst == 0 {
        return false;
    }
    let cost = avg * 100_000u64;
    let cap = match cost.checked_mul(burst) {
        Some(v) => v,
        None => u64::MAX,
    };
    let prev = r64_le(data, 8);
    let mut credit = r64_le(data, 16);
    if prev == 0 || prev > now_ns {
        // first packet (or garbage from user space): start with a full bucket
        credit = cap;
    } else {
        let elapsed = now_ns - prev;
        credit = if credit > u64::MAX - elapsed { u64::MAX } else { credit + elapsed };
        if credit > cap {
            credit = cap;
        }
    }
    let hit = credit >= cost;
    if hit {
        credit = credit - cost;
    }
    w64_le(data, 8, if now_ns == 0 { 1 } else { now_ns });
    w64_le(data, 16, credit);
    hit
}

pub fn xt_match_supported(is_v6: bool, name: &str) -> bool {
    xt_match_supported_rev(is_v6, name, 0)
        || xt_match_supported_rev(is_v6, name, 1)
        || xt_match_supported_rev(is_v6, name, 3)
}

pub fn xt_target_supported_rev(_is_v6: bool, name: &str, rev: u8) -> bool {
    if vfs::vops::str_eq(name, "")
        || vfs::vops::str_eq(name, "STANDARD")
        || vfs::vops::str_eq(name, "ERROR")
        || vfs::vops::str_eq(name, "REJECT")
        || vfs::vops::str_eq(name, "RETURN")
        || vfs::vops::str_eq(name, "TCPMSS")
        || vfs::vops::str_eq(name, "NFLOG")
    {
        return rev == 0;
    }
    if vfs::vops::str_eq(name, "MARK") {
        return rev <= 2;
    }
    if vfs::vops::str_eq(name, "CONNMARK") {
        return rev == 1 || rev == 2;
    }
    false
}

pub fn xt_target_supported(is_v6: bool, name: &str) -> bool {
    xt_target_supported_rev(is_v6, name, 0)
        || xt_target_supported_rev(is_v6, name, 1)
}

fn offset_in_list(starts: &Vec<u32>, target: u32) -> bool {
    let mut lo: usize = 0;
    let mut hi: usize = starts.len();
    while lo < hi
        invariant 0usize <= lo <= hi <= starts@.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let v = starts[mid];
        if v == target {
            return true;
        } else if v < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    false
}

/// Validate an `ip_tables` or `ip6_tables` `REPLACE` blob and return whether the table has any non-trivial filter rules.
pub fn validate_xt_table(
    is_v6: bool,
    valid_hooks: u32,
    hook_entry: &[u32; 5],
    underflow: &[u32; 5],
    num_entries: u32,
    entries: &[u8],
) -> Result<bool, i32> {
    let hdr_len = if is_v6 { IP6T_ENTRY_HDR_LEN } else { IPT_ENTRY_HDR_LEN };
    let toff_pos: usize = if is_v6 { 0x8c } else { 0x58 };
    let noff_pos: usize = if is_v6 { 0x8e } else { 0x5a };
    let mut starts: Vec<u32> = Vec::new();
    let mut pos: usize = 0;
    let mut count: u32 = 0;
    let mut has_rules = false;

    while pos < entries.len()
        invariant
            0usize <= pos <= entries@.len(),
            hdr_len >= 112usize,
            toff_pos + 2usize <= hdr_len,
            noff_pos + 2usize <= hdr_len,
        decreases entries@.len() - pos,
    {
        if entries.len() - pos < hdr_len {
            return Err(EINVAL);
        }
        let target_off = r16_le(entries, pos + toff_pos) as usize;
        let next_off = r16_le(entries, pos + noff_pos) as usize;
        if target_off < hdr_len || (target_off % 8) != 0 || (next_off % 8) != 0 || next_off <= target_off {
            return Err(EINVAL);
        }
        if next_off > entries.len() - pos {
            return Err(EINVAL);
        }
        if next_off - target_off < XT_EXT_HDR_LEN {
            return Err(EINVAL);
        }

        // Check matches in [pos + hdr_len .. pos + target_off)
        let mut mp = pos + hdr_len;
        let mend = pos + target_off;
        while mp < mend
            invariant
                pos + hdr_len <= mp <= mend <= entries@.len(),
            decreases mend - mp,
        {
            if mend - mp < XT_EXT_HDR_LEN {
                return Err(EINVAL);
            }
            let msz = r16_le(entries, mp) as usize;
            if msz < XT_EXT_HDR_LEN || (msz % 8) != 0 || msz > mend - mp {
                return Err(EINVAL);
            }
            let Some(mname) = parse_ext_name(entries, mp + 2) else {
                return Err(EINVAL);
            };
            let mrev = entries[mp + 31];
            if !xt_match_supported_rev(is_v6, mname.as_str(), mrev) {
                return Err(ENOENT);
            }
            let mdata = &entries[mp + XT_EXT_HDR_LEN..mp + msz];
            if let Err(e) = xt_match_data_supported(mname.as_str(), mrev, mdata) {
                return Err(e);
            }
            has_rules = true;
            mp += msz;
        }

        // Check target at pos + target_off
        let tp = pos + target_off;
        let tsz = r16_le(entries, tp) as usize;
        if tsz < XT_EXT_HDR_LEN || (tsz % 8) != 0 || tsz > next_off - target_off {
            return Err(EINVAL);
        }
        let Some(tname) = parse_ext_name(entries, tp + 2) else {
            return Err(EINVAL);
        };
        let trev = entries[tp + 31];
        if !xt_target_supported_rev(is_v6, tname.as_str(), trev) {
            return Err(ENOENT);
        }
        if tname.is_empty() || vfs::vops::str_eq(tname.as_str(), "STANDARD") {
            if tsz < XT_STD_TARGET_LEN {
                return Err(EINVAL);
            }
            let v = r32_le(entries, tp + 32);
            if v != XT_VERDICT_ACCEPT {
                has_rules = true;
            }
        } else if !vfs::vops::str_eq(tname.as_str(), "ERROR") {
            has_rules = true;
        }

        if starts.try_reserve(1).is_err() {
            return Err(ENOMEM);
        }
        if pos > u32::MAX as usize {
            return Err(EINVAL);
        }
        starts.push(pos as u32);
        count = match count.checked_add(1) {
            Some(c) => c,
            None => return Err(EINVAL),
        };
        pos += next_off;
    }

    if count != num_entries || starts.is_empty() {
        return Err(EINVAL);
    }

    // Validate hook_entry and underflow offsets for all enabled hooks
    let mut h: usize = 0;
    while h < 5
        invariant 0usize <= h <= 5usize,
        decreases 5usize - h,
    {
        if (valid_hooks & (1u32 << (h as u32))) != 0 {
            if !offset_in_list(&starts, hook_entry[h]) || !offset_in_list(&starts, underflow[h]) {
                return Err(EINVAL);
            }
            if underflow[h] < hook_entry[h] {
                return Err(EINVAL);
            }
        }
        h += 1;
    }

    // Validate positive jump targets land on entry boundaries
    let mut si: usize = 0;
    while si < starts.len()
        invariant
            0usize <= si <= starts@.len(),
            hdr_len >= 112usize,
            toff_pos + 2usize <= hdr_len,
        decreases starts@.len() - si,
    {
        let eoff = starts[si] as usize;
        if eoff <= entries.len() && entries.len() - eoff >= hdr_len {
            let target_off = r16_le(entries, eoff + toff_pos) as usize;
            if target_off <= entries.len() - eoff {
                let tp = eoff + target_off;
                if entries.len() - tp >= XT_STD_TARGET_LEN {
                    if let Some(tname) = parse_ext_name(entries, tp + 2) {
                        if tname.is_empty() || vfs::vops::str_eq(tname.as_str(), "STANDARD") {
                            let v = r32_le(entries, tp + 32);
                            if v < 0x8000_0000_u32 {
                                if !offset_in_list(&starts, v) {
                                    return Err(EINVAL);
                                }
                            } else if v < XT_RETURN_VERDICT {
                                return Err(EINVAL);
                            }
                        }
                    }
                }
            }
        }
        si += 1;
    }

    Ok(has_rules)
}

pub fn apply_add_counters(
    is_v6: bool,
    entries: &mut [u8],
    num_entries: u32,
    payload: &[u8],
) -> Result<(), i32> {
    if payload.len() < 40 {
        return Err(EINVAL);
    }
    let cnt_n = r32_le(payload, 32);
    if cnt_n != num_entries {
        return Err(EINVAL);
    }
    let need = match (cnt_n as usize).checked_mul(16usize) {
        Some(n) => match 40usize.checked_add(n) {
            Some(tot) => tot,
            None => return Err(EINVAL),
        },
        None => return Err(EINVAL),
    };
    if need > payload.len() {
        return Err(EINVAL);
    }
    let hdr_len = if is_v6 { IP6T_ENTRY_HDR_LEN } else { IPT_ENTRY_HDR_LEN };
    let noff_pos: usize = if is_v6 { 0x8e } else { 0x5a };
    let cnt_pos: usize = if is_v6 { 0x98 } else { 0x60 };

    let _elen = entries.len();
    let _plen = payload.len();
    let mut pos: usize = 0;
    let mut ci: usize = 0;
    while pos < entries.len() && ci < (cnt_n as usize)
        invariant
            0usize <= pos <= entries@.len(),
            entries@.len() <= usize::MAX,
            payload@.len() <= usize::MAX,
            0usize <= ci <= (cnt_n as usize),
            40usize + (cnt_n as usize) * 16usize <= payload@.len(),
            hdr_len >= 112usize,
            noff_pos + 2usize <= hdr_len,
            cnt_pos + 16usize <= hdr_len,
        decreases entries@.len() - pos,
    {
        if entries.len() - pos < hdr_len {
            return Err(EINVAL);
        }
        let next_off = r16_le(entries, pos + noff_pos) as usize;
        if next_off < hdr_len || next_off > entries.len() - pos {
            return Err(EINVAL);
        }
        let p_old = r64_le(entries, pos + cnt_pos);
        let b_old = r64_le(entries, pos + cnt_pos + 8);
        let p_add = r64_le(payload, 40 + ci * 16);
        let b_add = r64_le(payload, 40 + ci * 16 + 8);
        w64_le(entries, pos + cnt_pos, p_old.saturating_add(p_add));
        w64_le(entries, pos + cnt_pos + 8, b_old.saturating_add(b_add));
        pos += next_off;
        ci += 1;
    }
    Ok(())
}

fn iface_matches(pkt_if: &[u8; 16], rule_if: &[u8], mask_if: &[u8]) -> bool
    requires rule_if@.len() >= 16usize, mask_if@.len() >= 16usize,
{
    let mut i: usize = 0;
    while i < 16
        invariant 0usize <= i <= 16usize, rule_if@.len() >= 16usize, mask_if@.len() >= 16usize,
        decreases 16usize - i,
    {
        if ((pkt_if[i] ^ rule_if[i]) & mask_if[i]) != 0 {
            return false;
        }
        if mask_if[i] != 0 && rule_if[i] == 0 {
            return true;
        }
        i += 1;
    }
    true
}

fn match_v4_header(e: &[u8], off: usize, m: &XtPktMeta) -> (bool, u8) {
    if off > e.len() || e.len() - off < IPT_ENTRY_HDR_LEN {
        return (false, 0);
    }
    let src = r32_be(e, off);
    let dst = r32_be(e, off + 4);
    let smsk = r32_be(e, off + 8);
    let dmsk = r32_be(e, off + 12);
    let proto = r16_le(e, off + 80);
    let flags = e[off + 82];
    let inv = e[off + 83];

    let s_ok = ((m.src_v4 & smsk) == (src & smsk)) ^ ((inv & XT_INV_SRCIP) != 0);
    if !s_ok {
        return (false, flags);
    }
    let d_ok = ((m.dst_v4 & dmsk) == (dst & dmsk)) ^ ((inv & XT_INV_DSTIP) != 0);
    if !d_ok {
        return (false, flags);
    }
    let in_ok = iface_matches(&m.in_if, &e[off + 16..off + 32], &e[off + 48..off + 64]) ^ ((inv & XT_INV_VIA_IN) != 0);
    if !in_ok {
        return (false, flags);
    }
    let out_ok = iface_matches(&m.out_if, &e[off + 32..off + 48], &e[off + 64..off + 80]) ^ ((inv & XT_INV_VIA_OUT) != 0);
    if !out_ok {
        return (false, flags);
    }
    if proto != 0 {
        let p_ok = ((m.proto as u16) == proto) ^ ((inv & XT_INV_PROTO) != 0);
        if !p_ok {
            return (false, flags);
        }
    }
    if (flags & IPT_F_FRAG) != 0 {
        let f_ok = m.is_frag ^ ((inv & XT_INV_FRAG) != 0);
        if !f_ok {
            return (false, flags);
        }
    }
    (true, flags)
}

fn match_v6_header(e: &[u8], off: usize, m: &XtPktMeta) -> (bool, u8) {
    if off > e.len() || e.len() - off < IP6T_ENTRY_HDR_LEN {
        return (false, 0);
    }
    let src = r128_be(e, off);
    let dst = r128_be(e, off + 16);
    let smsk = r128_be(e, off + 32);
    let dmsk = r128_be(e, off + 48);
    let proto = r16_le(e, off + 128);
    let tos = e[off + 130];
    let flags = e[off + 131];
    let inv = e[off + 132];

    let s_ok = ((m.src_v6 & smsk) == (src & smsk)) ^ ((inv & XT_INV_SRCIP) != 0);
    if !s_ok {
        return (false, flags);
    }
    let d_ok = ((m.dst_v6 & dmsk) == (dst & dmsk)) ^ ((inv & XT_INV_DSTIP) != 0);
    if !d_ok {
        return (false, flags);
    }
    let in_ok = iface_matches(&m.in_if, &e[off + 64..off + 80], &e[off + 96..off + 112]) ^ ((inv & XT_INV_VIA_IN) != 0);
    if !in_ok {
        return (false, flags);
    }
    let out_ok = iface_matches(&m.out_if, &e[off + 80..off + 96], &e[off + 112..off + 128]) ^ ((inv & XT_INV_VIA_OUT) != 0);
    if !out_ok {
        return (false, flags);
    }
    if (flags & IP6T_F_PROTO) != 0 && proto != 0 {
        let p_ok = ((m.proto as u16) == proto) ^ ((inv & XT_INV_PROTO) != 0);
        if !p_ok {
            return (false, flags);
        }
    }
    if (flags & IP6T_F_TOS) != 0 {
        let t_ok = (m.tos == tos) ^ ((inv & XT_INV_TOS) != 0);
        if !t_ok {
            return (false, flags);
        }
    }
    (true, flags)
}

fn eval_single_match<H: XtBpfHook>(mname: &str, mrev: u8, data: &[u8], m: &XtPktMeta, bpf_hook: &H) -> bool {
    if vfs::vops::str_eq(mname, "comment") {
        return true;
    }
    if vfs::vops::str_eq(mname, "tcp") {
        if m.proto != 6 || data.len() < 12 {
            return false;
        }
        let smin = r16_le(data, 0);
        let smax = r16_le(data, 2);
        let dmin = r16_le(data, 4);
        let dmax = r16_le(data, 6);
        let flg_mask = data[9];
        let flg_cmp = data[10];
        let inv = data[11];
        let sp_ok = (m.sport >= smin && m.sport <= smax) ^ ((inv & 0x01) != 0);
        let dp_ok = (m.dport >= dmin && m.dport <= dmax) ^ ((inv & 0x02) != 0);
        let fl_ok = (flg_mask == 0 || (m.tcp_flags & flg_mask) == flg_cmp) ^ ((inv & 0x04) != 0);
        return sp_ok && dp_ok && fl_ok;
    }
    if vfs::vops::str_eq(mname, "udp") {
        if m.proto != 17 || data.len() < 10 {
            return false;
        }
        let smin = r16_le(data, 0);
        let smax = r16_le(data, 2);
        let dmin = r16_le(data, 4);
        let dmax = r16_le(data, 6);
        let inv = data[8];
        let sp_ok = (m.sport >= smin && m.sport <= smax) ^ ((inv & 0x01) != 0);
        let dp_ok = (m.dport >= dmin && m.dport <= dmax) ^ ((inv & 0x02) != 0);
        return sp_ok && dp_ok;
    }
    if vfs::vops::str_eq(mname, "icmp") {
        if m.is_v6 || m.proto != 1 || data.len() < 4 {
            return false;
        }
        let ty = data[0];
        let cmin = data[1];
        let cmax = data[2];
        let inv = data[3];
        let hit = (ty == 0xff || m.icmp_type == ty) && m.icmp_code >= cmin && m.icmp_code <= cmax;
        return hit ^ ((inv & 0x01) != 0);
    }
    if vfs::vops::str_eq(mname, "icmp6") {
        if !m.is_v6 || m.proto != 58 || data.len() < 4 {
            return false;
        }
        let ty = data[0];
        let cmin = data[1];
        let cmax = data[2];
        let inv = data[3];
        let hit = (ty == 0xff || m.icmp_type == ty) && m.icmp_code >= cmin && m.icmp_code <= cmax;
        return hit ^ ((inv & 0x01) != 0);
    }
    if vfs::vops::str_eq(mname, "mark") {
        if data.len() < 9 {
            return false;
        }
        let mark = r32_le(data, 0);
        let mask = r32_le(data, 4);
        let inv = data[8] != 0;
        return ((m.fwmark & mask) == mark) ^ inv;
    }
    if vfs::vops::str_eq(mname, "owner") {
        if data.len() < 18 {
            return false;
        }
        let uid_min = r32_le(data, 0);
        let uid_max = r32_le(data, 4);
        let gid_min = r32_le(data, 8);
        let gid_max = r32_le(data, 12);
        let match_flags = data[16];
        let inv_flags = data[17];
        if !m.has_owner {
            return false;
        }
        if (match_flags & 0x01) != 0 {
            let ok = (m.uid >= uid_min && m.uid <= uid_max) ^ ((inv_flags & 0x01) != 0);
            if !ok {
                return false;
            }
        }
        if (match_flags & 0x02) != 0 {
            let ok = (m.gid >= gid_min && m.gid <= gid_max) ^ ((inv_flags & 0x02) != 0);
            if !ok {
                return false;
            }
        }
        return true;
    }
    if vfs::vops::str_eq(mname, "multiport") {
        if (m.proto != 6 && m.proto != 17) || data.len() < 48 {
            return false;
        }
        let fl = data[0];
        let cnt = data[1] as usize;
        let cnt = if cnt > 15usize { 15usize } else { cnt };
        let inv = data[47] != 0;
        let mut hit = false;
        let mut pi: usize = 0;
        while pi < cnt
            invariant 0usize <= pi <= cnt <= 15usize, data@.len() >= 48usize,
            decreases cnt - pi,
        {
            let port = r16_le(data, 2 + pi * 2);
            let is_range = data[32 + pi] != 0;
            let hi = if is_range && pi + 1 < cnt { r16_le(data, 2 + (pi + 1) * 2) } else { port };
            let m_src = m.sport >= port && m.sport <= hi;
            let m_dst = m.dport >= port && m.dport <= hi;
            if (fl == 0 && m_src) || (fl == 1 && m_dst) || (fl == 2 && (m_src || m_dst)) {
                hit = true;
                break;
            }
            if is_range && pi + 1 < cnt {
                pi += 2;
            } else {
                pi += 1;
            }
        }
        return hit ^ inv;
    }
    if vfs::vops::str_eq(mname, "connmark") {
        if mrev == 0 {
            if data.len() < 17 {
                return false;
            }
            #[verifier::truncate]
            let mark = r32_le(data, 0);
            #[verifier::truncate]
            let mask = r32_le(data, 8);
            let inv = data[16] != 0;
            return ((m.ct_mark & mask) == (mark & mask)) ^ inv;
        }
        if data.len() < 9 {
            return false;
        }
        let mark = r32_le(data, 0);
        let mask = r32_le(data, 4);
        let inv = data[8] != 0;
        return ((m.ct_mark & mask) == (mark & mask)) ^ inv;
    }
    if vfs::vops::str_eq(mname, "state") {
        if data.len() < 4 {
            return false;
        }
        let mask = r32_le(data, 0);
        return (m.ct_state & mask) != 0;
    }
    if vfs::vops::str_eq(mname, "conntrack") {
        if data.len() < 152 {
            return false;
        }
        let mflags = r16_le(data, 146);
        let iflags = r16_le(data, 148);
        if (mflags & !XT_CONNTRACK_SUPPORTED_FLAGS) != 0 {
            return false;
        }
        // rev 1 (xt_conntrack_mtinfo1) has a u8 state_mask; rev 2/3 a u16
        let smask = if mrev == 1 { data[150] as u32 } else { r16_le(data, 150) as u32 };
        if (mflags & 0x2001u16) != 0 {
            if !(((m.ct_state & smask) != 0) ^ ((iflags & 0x2001u16) != 0)) {
                return false;
            }
        }
        if (mflags & 2u16) != 0 {
            let l4 = r16_le(data, 136);
            if !(((m.proto as u16) == l4) ^ ((iflags & 2u16) != 0)) {
                return false;
            }
        }
        return true;
    }
    if vfs::vops::str_eq(mname, "u32") {
        if data.len() < 1982 {
            return false;
        }
        let plen = if m.pkt_head_len <= 128usize { m.pkt_head_len } else { 128usize };
        let ntests = if (data[1980] as usize) > 10usize { 10usize } else { data[1980] as usize };
        let inv = data[1981] != 0;
        let mut all_hit = true;
        let mut ti: usize = 0;
        while ti < ntests
            invariant
                0usize <= ti <= ntests <= 10usize,
                data@.len() >= 1982usize,
                data@.len() <= usize::MAX,
                plen <= 128usize,
                m.pkt_head@.len() == 128usize,
            decreases ntests - ti,
        {
            let base = ti * 180usize;
            let nnums = if (data[base + 176] as usize) > 10usize { 10usize } else { data[base + 176] as usize };
            let nvals = if (data[base + 177] as usize) > 10usize { 10usize } else { data[base + 177] as usize };
            if nnums == 0 || nvals == 0 {
                all_hit = false;
                break;
            }
            let mut at: usize = 0;
            let pos0 = r32_le(data, base) as usize;
            if pos0 > plen || plen - pos0 < 4usize {
                all_hit = false;
                break;
            }
            let mut val = r32_be(&m.pkt_head, pos0);
            let mut ni: usize = 1;
            let mut loc_ok = true;
            while ni < nnums
                invariant
                    1usize <= ni <= nnums <= 10usize,
                    base + 88usize <= data@.len(),
                    data@.len() <= usize::MAX,
                    plen <= 128usize,
                    m.pkt_head@.len() == 128usize,
                decreases nnums - ni,
            {
                let prev_off = base + (ni - 1usize) * 8usize;
                let cur_off = base + ni * 8usize;
                let nextop = r32_le(data, prev_off + 4usize);
                let num = r32_le(data, cur_off);
                if nextop == 0u32 {
                    val = val & num;
                } else if nextop == 1u32 {
                    val = if num >= 32u32 { 0u32 } else { val << num };
                } else if nextop == 2u32 {
                    val = if num >= 32u32 { 0u32 } else { val >> num };
                } else if nextop == 3u32 {
                    let Some(at2) = at.checked_add(val as usize) else {
                        loc_ok = false;
                        break;
                    };
                    at = at2;
                    let Some(rd) = at.checked_add(num as usize) else {
                        loc_ok = false;
                        break;
                    };
                    if rd > plen || plen - rd < 4usize {
                        loc_ok = false;
                        break;
                    }
                    val = r32_be(&m.pkt_head, rd);
                } else {
                    loc_ok = false;
                    break;
                }
                ni += 1;
            }
            if !loc_ok {
                all_hit = false;
                break;
            }
            let mut val_hit = false;
            let mut vi: usize = 0;
            while vi < nvals
                invariant
                    0usize <= vi <= nvals <= 10usize,
                    base + 168usize <= data@.len(),
                    data@.len() <= usize::MAX,
                decreases nvals - vi,
            {
                let voff = base + (88usize + vi * 8usize);
                let vmin = r32_le(data, voff);
                let vmax = r32_le(data, voff + 4usize);
                if val >= vmin && val <= vmax {
                    val_hit = true;
                    break;
                }
                vi += 1;
            }
            if !val_hit {
                all_hit = false;
                break;
            }
            ti += 1;
        }
        return all_hit ^ inv;
    }
    if vfs::vops::str_eq(mname, "bpf") {
        if data.len() < 520 {
            return false;
        }
        let mode = r16_le(data, 0);
        if mode != 1u16 {
            return false;
        }
        let slice = &data[8..520];
        let mut end: usize = 0;
        while end < slice.len()
            invariant 0usize <= end <= slice@.len(),
            decreases slice@.len() - end,
        {
            if slice[end] == 0 {
                break;
            }
            end += 1;
        }
        let Ok(path) = vfs::vops::bytes_slice_to_utf8_string(&slice[..end]) else {
            return false;
        };
        let plen = if m.pkt_head_len <= 128usize { m.pkt_head_len } else { 128usize };
        return bpf_hook.eval_bpf_pinned(path.as_str(), &m.pkt_head[..plen], m.uid);
    }
    if vfs::vops::str_eq(mname, "policy") {
        if data.len() < 308 {
            return false;
        }
        return xt_policy_eval(r16_le(data, 304), r16_le(data, 306), data[74], m.xfrm_sec_path, m.xfrm_bundle);
    }
    if vfs::vops::str_eq(mname, "rpfilter") {
        if data.is_empty() {
            return false;
        }
        let inv = (data[0] & 0x08u8) != 0;
        return m.has_rev_route ^ inv;
    }
    // `limit` is evaluated by `xt_limit_match` on the mutable rule bytes;
    // `rpfilter` is refused at SET_REPLACE.
    false
}

/// Evaluate an `ip_tables` or `ip6_tables` chain starting at `hook_entry[hook]`.
pub fn eval_xt_table<H: XtBpfHook>(
    is_v6: bool,
    hook: usize,
    valid_hooks: u32,
    hook_entry: &[u32; 5],
    underflow: &[u32; 5],
    entries: &mut [u8],
    meta: &mut XtPktMeta,
    bpf_hook: &H,
) -> XtVerdict {
    if hook >= 5 || (valid_hooks & (1u32 << (hook as u32))) == 0 {
        return XtVerdict::Accept;
    }
    let hdr_len = if is_v6 { IP6T_ENTRY_HDR_LEN } else { IPT_ENTRY_HDR_LEN };
    let toff_pos: usize = if is_v6 { 0x8c } else { 0x58 };
    let noff_pos: usize = if is_v6 { 0x8e } else { 0x5a };
    let cnt_pos: usize = if is_v6 { 0x98 } else { 0x60 };
    let goto_bit: u8 = if is_v6 { IP6T_F_GOTO } else { IPT_F_GOTO };

    let mut stack: [usize; 16] = [0usize; 16];
    let mut sp: usize = 0;
    let mut off = hook_entry[hook] as usize;
    let mut steps: usize = 0;

    while steps < XT_MAX_STEPS
        invariant
            0usize <= steps <= XT_MAX_STEPS,
            0usize <= sp <= XT_MAX_CALL_DEPTH,
            hook < 5usize,
            underflow@.len() == 5usize,
            stack@.len() == XT_MAX_CALL_DEPTH,
            entries@.len() == old(entries)@.len(),
            hdr_len >= 112usize,
            toff_pos + 2usize <= hdr_len,
            noff_pos + 2usize <= hdr_len,
            cnt_pos + 16usize <= hdr_len,
        decreases XT_MAX_STEPS - steps,
    {
        if off >= entries.len() || entries.len() - off < hdr_len {
            return XtVerdict::Drop;
        }
        let target_off = r16_le(entries, off + toff_pos) as usize;
        let next_off = r16_le(entries, off + noff_pos) as usize;
        if target_off < hdr_len
            || next_off <= target_off
            || next_off > entries.len() - off
            || next_off - target_off < XT_EXT_HDR_LEN
        {
            return XtVerdict::Drop;
        }

        let (hdr_ok, flags) = if is_v6 {
            match_v6_header(entries, off, meta)
        } else {
            match_v4_header(entries, off, meta)
        };

        let mut matched = hdr_ok;
        if matched {
            let mut mp = off + hdr_len;
            let mend = off + target_off;
            while mp < mend
                invariant
                    off + hdr_len <= mp <= mend <= entries@.len(),
                    entries@.len() == old(entries)@.len(),
                decreases mend - mp,
            {
                if mend - mp < XT_EXT_HDR_LEN {
                    return XtVerdict::Drop;
                }
                let msz = r16_le(entries, mp) as usize;
                if msz < XT_EXT_HDR_LEN || msz > mend - mp {
                    return XtVerdict::Drop;
                }
                let Some(mname) = parse_ext_name(entries, mp + 2) else {
                    return XtVerdict::Drop;
                };
                let mrev = entries[mp + 31];
                let hit = if vfs::vops::str_eq(mname.as_str(), "limit") {
                    xt_limit_match(&mut entries[mp + XT_EXT_HDR_LEN..mp + msz], meta.now_ns)
                } else {
                    eval_single_match(mname.as_str(), mrev, &entries[mp + XT_EXT_HDR_LEN..mp + msz], meta, bpf_hook)
                };
                if !hit {
                    matched = false;
                    break;
                }
                mp += msz;
            }
        }

        if matched {
            // Update entry packet and byte counters
            let pcnt = r64_le(entries, off + cnt_pos);
            let bcnt = r64_le(entries, off + cnt_pos + 8);
            w64_le(entries, off + cnt_pos, pcnt.saturating_add(1));
            w64_le(entries, off + cnt_pos + 8, bcnt.saturating_add(meta.pkt_len));

            let tp = off + target_off;
            if entries.len() - tp < XT_EXT_HDR_LEN {
                return XtVerdict::Drop;
            }
            let Some(tname) = parse_ext_name(entries, tp + 2) else {
                return XtVerdict::Drop;
            };
            let trev = entries[tp + 31];
            let tsz = r16_le(entries, tp) as usize;
            if tsz < XT_EXT_HDR_LEN || tsz > entries.len() - tp {
                return XtVerdict::Drop;
            }
            if tname.is_empty() || vfs::vops::str_eq(tname.as_str(), "STANDARD") {
                if entries.len() - tp < 36usize {
                    return XtVerdict::Drop;
                }
                let v = r32_le(entries, tp + 32);
                if v >= 0x8000_0000_u32 {
                    if v == XT_VERDICT_ACCEPT {
                        return XtVerdict::Accept;
                    } else if v == XT_VERDICT_DROP || v == XT_VERDICT_QUEUE || v == XT_VERDICT_STOLEN {
                        // No userspace queue exists (Linux drops NF_QUEUE
                        // without a listener); STOLEN means no delivery.
                        return XtVerdict::Drop;
                    } else if v == XT_RETURN_VERDICT {
                        if sp > 0 {
                            sp -= 1;
                            off = stack[sp];
                        } else {
                            off = underflow[hook] as usize;
                        }
                        steps += 1;
                        continue;
                    } else {
                        return XtVerdict::Drop;
                    }
                } else {
                    if (flags & goto_bit) == 0 {
                        if sp >= XT_MAX_CALL_DEPTH {
                            return XtVerdict::Drop;
                        }
                        stack[sp] = off + next_off;
                        sp += 1;
                    }
                    off = v as usize;
                    steps += 1;
                    continue;
                }
            } else if vfs::vops::str_eq(tname.as_str(), "REJECT") {
                return XtVerdict::Reject;
            } else if vfs::vops::str_eq(tname.as_str(), "RETURN") {
                if sp > 0 {
                    sp -= 1;
                    off = stack[sp];
                } else {
                    off = underflow[hook] as usize;
                }
                steps += 1;
                continue;
            } else if vfs::vops::str_eq(tname.as_str(), "MARK") {
                if tsz >= XT_EXT_HDR_LEN + 8 && entries.len() - tp >= XT_EXT_HDR_LEN + 8 {
                    let mark = r32_le(entries, tp + XT_EXT_HDR_LEN);
                    let mask = r32_le(entries, tp + XT_EXT_HDR_LEN + 4);
                    meta.fwmark = (meta.fwmark & !mask) ^ mark;
                } else if tsz >= XT_EXT_HDR_LEN + 4 && entries.len() - tp >= XT_EXT_HDR_LEN + 4 {
                    meta.fwmark = r32_le(entries, tp + XT_EXT_HDR_LEN);
                }
            } else if vfs::vops::str_eq(tname.as_str(), "CONNMARK") {
                let need = if trev >= 2 { 15usize } else { 13usize };
                if tsz >= XT_EXT_HDR_LEN + need && entries.len() - tp >= XT_EXT_HDR_LEN + need {
                    let ctmark = r32_le(entries, tp + XT_EXT_HDR_LEN);
                    let ctmask = r32_le(entries, tp + XT_EXT_HDR_LEN + 4);
                    let nfmask = r32_le(entries, tp + XT_EXT_HDR_LEN + 8);
                    let (sdir, sbits, mode) = if trev >= 2 {
                        (entries[tp + XT_EXT_HDR_LEN + 12], (entries[tp + XT_EXT_HDR_LEN + 13] % 32u8) as u32, entries[tp + XT_EXT_HDR_LEN + 14])
                    } else {
                        (0u8, 0u32, entries[tp + XT_EXT_HDR_LEN + 12])
                    };
                    if mode == XT_CONNMARK_SET {
                        meta.ct_mark = (meta.ct_mark & !ctmask) ^ ctmark;
                    } else if mode == XT_CONNMARK_SAVE {
                        let fw = if trev >= 2 && sbits > 0u32 {
                            if sdir == 0 { meta.fwmark << sbits } else { meta.fwmark >> sbits }
                        } else {
                            meta.fwmark
                        };
                        meta.ct_mark = (meta.ct_mark & !ctmask) | (fw & nfmask);
                    } else if mode == XT_CONNMARK_RESTORE {
                        let cm = if trev >= 2 && sbits > 0u32 {
                            if sdir == 0 { meta.ct_mark << sbits } else { meta.ct_mark >> sbits }
                        } else {
                            meta.ct_mark
                        };
                        meta.fwmark = (meta.fwmark & !nfmask) | (cm & ctmask);
                    }
                }
            } else if vfs::vops::str_eq(tname.as_str(), "TCPMSS") {
                if tsz >= XT_EXT_HDR_LEN + 2 && entries.len() - tp >= XT_EXT_HDR_LEN + 2 {
                    meta.clamp_mss = Some(r16_le(entries, tp + XT_EXT_HDR_LEN));
                }
            } else if vfs::vops::str_eq(tname.as_str(), "NFLOG") {
                meta.nflog_hits = meta.nflog_hits.saturating_add(1);
            } else if vfs::vops::str_eq(tname.as_str(), "ERROR") {
                if sp > 0 {
                    sp -= 1;
                    off = stack[sp];
                    steps += 1;
                    continue;
                }
                return XtVerdict::Drop;
            }
        }

        off += next_off;
        steps += 1;
    }
    XtVerdict::Drop
}

} // verus!
