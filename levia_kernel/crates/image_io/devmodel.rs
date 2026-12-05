// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified driver-model modalias matcher, kobject uevent builder, and Device/Bus/Driver types.
extern crate alloc;
use alloc::string::String;
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const UEVENT_BUF_CAP: usize = 4096;
pub const UEVENT_SEQ_RESERVE: usize = 32; // "SEQNUM=" (7) + 20 digits + '\0' (1) + slack

pub open spec fn spec_seq_valid(seq: u64) -> bool {
    seq >= 1u64
}

pub open spec fn spec_next_seq(cur: u64) -> Option<(u64, u64)> {
    if cur < u64::MAX {
        Some((cur, (cur + 1) as u64))
    } else {
        None
    }
}

pub const fn next_uevent_seq(cur: u64) -> (res: Option<(u64, u64)>)
    requires
        spec_seq_valid(cur),
    ensures
        res == spec_next_seq(cur),
        res.is_some() <==> cur < u64::MAX,
        res.is_some() ==> ({
            let (assigned, next) = res.unwrap();
            assigned == cur
                && next == cur + 1
                && next > assigned
                && spec_seq_valid(assigned)
                && spec_seq_valid(next)
        }),
{
    if cur < u64::MAX {
        Some((cur, cur + 1))
    } else {
        None
    }
}

pub fn bytes_eq(a: &[u8], b: &[u8]) -> (ok: bool)
    ensures
        ok <==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

pub fn is_valid_uevent_action(act: &[u8]) -> (ok: bool)
    ensures
        ok <==> (
            act@ == b"add"@
                || act@ == b"remove"@
                || act@ == b"change"@
                || act@ == b"move"@
                || act@ == b"online"@
                || act@ == b"offline"@
                || act@ == b"bind"@
                || act@ == b"unbind"@
        ),
{
    bytes_eq(act, b"add")
        || bytes_eq(act, b"remove")
        || bytes_eq(act, b"change")
        || bytes_eq(act, b"move")
        || bytes_eq(act, b"online")
        || bytes_eq(act, b"offline")
        || bytes_eq(act, b"bind")
        || bytes_eq(act, b"unbind")
}

pub const fn is_valid_devnum(maj: u32, min: u32) -> (ok: bool)
    ensures
        ok <==> (maj <= 0xfffu32 && min <= 0xfffffu32),
{
    maj <= 0xfff && min <= 0xfffff
}

pub fn trim_leading_slashes_idx(b: &[u8]) -> (idx: usize)
    ensures
        idx <= b@.len(),
        forall|k: int| 0 <= k < idx ==> #[trigger] b@[k] == b'/',
        idx < b@.len() ==> b@[idx as int] != b'/',
{
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] b@[k] == b'/',
        decreases b@.len() - i,
    {
        if b[i] != b'/' {
            return i;
        }
        i += 1;
    }
    i
}

pub fn leaf_start_idx(b: &[u8]) -> (idx: usize)
    ensures
        idx <= b@.len(),
        forall|k: int| (idx as int) <= k < b@.len() ==> #[trigger] b@[k] != b'/',
{
    let mut i = b.len();
    while i > 0
        invariant
            0 <= i <= b@.len(),
            forall|k: int| (i as int) <= k < b@.len() ==> #[trigger] b@[k] != b'/',
        decreases i,
    {
        if b[i - 1] == b'/' {
            return i;
        }
        i -= 1;
    }
    0
}

pub fn name_before_at_idx(b: &[u8]) -> (end: usize)
    ensures
        end <= b@.len(),
        forall|k: int| 0 <= k < end ==> #[trigger] b@[k] != b'@',
        end < b@.len() ==> b@[end as int] == b'@',
{
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] b@[k] != b'@',
        decreases b@.len() - i,
    {
        if b[i] == b'@' {
            return i;
        }
        i += 1;
    }
    i
}

pub fn append_bytes_bounded(buf: &mut Vec<u8>, s: &[u8], cap: usize) -> (ok: bool)
    requires
        old(buf)@.len() <= cap,
    ensures
        final(buf)@.len() <= cap,
        ok <==> old(buf)@.len() + s@.len() <= cap,
        ok ==> final(buf)@ == old(buf)@ + s@,
        !ok ==> final(buf)@ == old(buf)@,
{
    let avail = cap - buf.len();
    if s.len() > avail {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            s@.len() <= avail,
            avail == cap - old(buf)@.len(),
            old(buf)@.len() <= cap,
            buf@ == old(buf)@ + s@.take(i as int),
        decreases s@.len() - i,
    {
        buf.push(s[i]);
        proof {
            assert(s@.take((i + 1) as int) =~= s@.take(i as int).push(s@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(s@.take(s@.len() as int) =~= s@);
    }
    true
}

pub fn append_u64_dec_bounded(buf: &mut Vec<u8>, v: u64, cap: usize) -> (ok: bool)
    requires
        old(buf)@.len() <= cap,
    ensures
        final(buf)@.len() <= cap,
        ok ==> (
            final(buf)@.len() > old(buf)@.len()
            && final(buf)@.len() <= old(buf)@.len() + 20
            && forall|k: int| old(buf)@.len() <= k < final(buf)@.len()
                ==> (b'0' <= #[trigger] final(buf)@[k] && final(buf)@[k] <= b'9')
        ),
        !ok ==> final(buf)@ == old(buf)@,
{
    let mut digits = [0u8; 20];
    let mut n: usize = 0;
    let mut x = v;
    if x == 0 {
        digits[0] = b'0';
        n = 1;
    } else {
        while x > 0 && n < 20
            invariant
                0 <= n <= 20,
                n == 0 ==> x > 0,
                forall|k: int| 0 <= k < n ==> (b'0' <= #[trigger] digits[k] && digits[k] <= b'9'),
            decreases x,
        {
            let d = (x % 10) as u8;
            digits[n] = b'0' + d;
            n += 1;
            x /= 10;
        }
    }
    let avail = cap - buf.len();
    if n > avail {
        return false;
    }
    let mut i = n;
    while i > 0
        invariant
            0 <= i <= n <= 20,
            n <= avail,
            avail == cap - old(buf)@.len(),
            old(buf)@.len() <= cap,
            buf@.len() == old(buf)@.len() + (n - i),
            forall|k: int| 0 <= k < n ==> (b'0' <= #[trigger] digits[k] && digits[k] <= b'9'),
            forall|k: int| (old(buf)@.len() as int) <= k < buf@.len()
                ==> (b'0' <= #[trigger] buf@[k] && buf@[k] <= b'9'),
        decreases i,
    {
        i -= 1;
        buf.push(digits[i]);
    }
    true
}

pub fn append_uevent_header(
    buf: &mut Vec<u8>,
    action: &[u8],
    devpath: &[u8],
    cap: usize,
) -> (ok: bool)
    requires
        old(buf)@.len() <= cap,
    ensures
        final(buf)@.len() <= cap,
        ok ==> (final(buf)@.len() > old(buf)@.len() && final(buf)@.last() == 0u8),
        !ok ==> final(buf)@ == old(buf)@,
{
    let skip = trim_leading_slashes_idx(devpath);
    let dp_len = devpath.len() - skip;
    let avail = cap - buf.len();
    if action.len() > avail || avail - action.len() < 3 || avail - action.len() - 3 < dp_len {
        return false;
    }
    let ok = append_bytes_bounded(buf, action, cap);
    if !ok {
        return false;
    }
    if cap - buf.len() < dp_len + 3 {
        return false;
    }
    buf.push(b'@');
    buf.push(b'/');
    let mut i = skip;
    while i < devpath.len()
        invariant
            skip <= i <= devpath@.len(),
            buf@.len() > old(buf)@.len(),
            buf@.len() + (devpath@.len() - i) + 1 <= cap,
        decreases devpath@.len() - i,
    {
        buf.push(devpath[i]);
        i += 1;
    }
    buf.push(0u8);
    true
}

pub fn append_uevent_kv(
    buf: &mut Vec<u8>,
    key: &[u8],
    val: &[u8],
    term: u8,
    cap: usize,
) -> (ok: bool)
    requires
        old(buf)@.len() <= cap,
    ensures
        final(buf)@.len() <= cap,
        ok ==> (
            final(buf)@.len() == old(buf)@.len() + key@.len() + 1 + val@.len() + 1
            && final(buf)@.last() == term
        ),
        !ok ==> final(buf)@ == old(buf)@,
{
    let avail = cap - buf.len();
    if key.len() > avail || avail - key.len() < 2 || avail - key.len() - 2 < val.len() {
        return false;
    }
    let _ = append_bytes_bounded(buf, key, cap);
    buf.push(b'=');
    let _ = append_bytes_bounded(buf, val, cap);
    buf.push(term);
    true
}

pub fn append_uevent_prefixed_kv(
    buf: &mut Vec<u8>,
    prefix: &[u8],
    key: &[u8],
    val: &[u8],
    term: u8,
    cap: usize,
) -> (ok: bool)
    requires
        old(buf)@.len() <= cap,
    ensures
        final(buf)@.len() <= cap,
        ok ==> (
            final(buf)@.len() == old(buf)@.len() + prefix@.len() + key@.len() + 1 + val@.len() + 1
            && final(buf)@.last() == term
        ),
        !ok ==> final(buf)@ == old(buf)@,
{
    let avail = cap - buf.len();
    if prefix.len() > avail {
        return false;
    }
    let r1 = avail - prefix.len();
    if key.len() > r1 || r1 - key.len() < 2 || r1 - key.len() - 2 < val.len() {
        return false;
    }
    let _ = append_bytes_bounded(buf, prefix, cap);
    let _ = append_bytes_bounded(buf, key, cap);
    buf.push(b'=');
    let _ = append_bytes_bounded(buf, val, cap);
    buf.push(term);
    true
}

pub fn append_uevent_u64_kv(
    buf: &mut Vec<u8>,
    key: &[u8],
    val: u64,
    term: u8,
    cap: usize,
) -> (ok: bool)
    requires
        old(buf)@.len() <= cap,
    ensures
        final(buf)@.len() <= cap,
        ok ==> (final(buf)@.len() > old(buf)@.len() && final(buf)@.last() == term),
        !ok ==> final(buf)@ == old(buf)@,
{
    let avail = cap - buf.len();
    if key.len() > avail || avail - key.len() < 22 {
        return false;
    }
    let _ = append_bytes_bounded(buf, key, cap);
    buf.push(b'=');
    let _ = append_u64_dec_bounded(buf, val, cap - 1);
    buf.push(term);
    true
}

fn parse_path_segments(path: &[u8]) -> (segs: Vec<(usize, usize)>)
    ensures
        segs@.len() <= path@.len(),
        forall|k: int| 0 <= k < segs@.len() ==> (
            (#[trigger] segs@[k]).0 < segs@[k].1 && segs@[k].1 <= path@.len()
        ),
{
    let mut segs: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < path.len()
        invariant
            0 <= i <= path@.len(),
            segs@.len() <= i,
            forall|k: int| 0 <= k < segs@.len() ==> (
                (#[trigger] segs@[k]).0 < segs@[k].1 && segs@[k].1 <= i
            ),
        decreases path@.len() - i,
    {
        let _prev_i: usize = i;
        while i < path.len() && path[i] == b'/'
            invariant
                _prev_i <= i <= path@.len(),
                segs@.len() <= _prev_i,
                forall|k: int| 0 <= k < segs@.len() ==> (
                    (#[trigger] segs@[k]).0 < segs@[k].1 && segs@[k].1 <= _prev_i
                ),
            decreases path@.len() - i,
        {
            i += 1;
        }
        if i >= path.len() {
            break;
        }
        let start = i;
        i += 1;
        while i < path.len() && path[i] != b'/'
            invariant
                start < i <= path@.len(),
                _prev_i <= start,
                segs@.len() <= start,
                forall|k: int| 0 <= k < segs@.len() ==> (
                    (#[trigger] segs@[k]).0 < segs@[k].1 && segs@[k].1 <= start
                ),
            decreases path@.len() - i,
        {
            i += 1;
        }
        segs.push((start, i));
    }
    segs
}

fn seg_eq(a: &[u8], sa: (usize, usize), b: &[u8], sb: (usize, usize)) -> (eq: bool)
    requires
        sa.0 < sa.1 <= a@.len(),
        sb.0 < sb.1 <= b@.len(),
    ensures
        eq <==> (sa.1 - sa.0 == sb.1 - sb.0
            && forall|k: int| 0 <= k < sa.1 - sa.0 ==> #[trigger] a@[sa.0 + k] == b@[sb.0 + k]),
{
    let la = sa.1 - sa.0;
    let lb = sb.1 - sb.0;
    if la != lb {
        return false;
    }
    let mut k: usize = 0;
    while k < la
        invariant
            0 <= k <= la,
            la == sa.1 - sa.0,
            la == sb.1 - sb.0,
            sa.0 < sa.1 <= a@.len(),
            sb.0 < sb.1 <= b@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] a@[sa.0 + j] == b@[sb.0 + j],
        decreases la - k,
    {
        if a[sa.0 + k] != b[sb.0 + k] {
            return false;
        }
        k += 1;
    }
    true
}

pub fn rel_path_bytes(from_dir: &[u8], to_path: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() >= 1,
{
    let from = parse_path_segments(from_dir);
    let to = parse_path_segments(to_path);
    let mut common: usize = 0;
    while common < from.len() && common < to.len()
        invariant
            0 <= common <= from@.len(),
            common <= to@.len(),
            forall|k: int| 0 <= k < from@.len() ==> (
                (#[trigger] from@[k]).0 < from@[k].1 && from@[k].1 <= from_dir@.len()
            ),
            forall|k: int| 0 <= k < to@.len() ==> (
                (#[trigger] to@[k]).0 < to@[k].1 && to@[k].1 <= to_path@.len()
            ),
        decreases from@.len() - common,
    {
        if !seg_eq(from_dir, from[common], to_path, to[common]) {
            break;
        }
        common += 1;
    }
    if common == from.len() && common == to.len() {
        let mut out = Vec::new();
        out.push(b'.');
        return out;
    }
    let mut out = Vec::new();
    let mut first = true;
    let mut i = common;
    while i < from.len()
        invariant
            common <= i <= from@.len(),
            first <==> (i == common),
            !first ==> out@.len() >= 2,
        decreases from@.len() - i,
    {
        if !first {
            out.push(b'/');
        }
        out.push(b'.');
        out.push(b'.');
        first = false;
        i += 1;
    }
    let mut j = common;
    while j < to.len()
        invariant
            common <= j <= to@.len(),
            !first ==> out@.len() >= 1,
            first ==> (j == common && common == from@.len() && common < to@.len()),
            forall|k: int| 0 <= k < to@.len() ==> (
                (#[trigger] to@[k]).0 < to@[k].1 && to@[k].1 <= to_path@.len()
            ),
        decreases to@.len() - j,
    {
        if !first {
            out.push(b'/');
        }
        let (s, e) = to[j];
        let mut k = s;
        while k < e
            invariant
                s <= k <= e <= to_path@.len(),
                s < e,
                k > s ==> out@.len() >= 1,
            decreases e - k,
        {
            out.push(to_path[k]);
            k += 1;
        }
        first = false;
        j += 1;
    }
    if out.is_empty() {
        out.push(b'.');
    }
    out
}

pub const EPROBE_DEFER: i32 = 517;

pub fn modalias_wildcard_match(pat: &[u8], s: &[u8]) -> (ok: bool) {
    let mut pi: usize = 0;
    let mut si: usize = 0;
    let mut star_pi: Option<usize> = None;
    let mut star_si: usize = 0;
    let mut steps: usize = 0;
    let max_steps = pat.len().saturating_mul(s.len().saturating_add(1)).saturating_add(pat.len()).saturating_add(4);
    while si < s.len() && steps < max_steps
        invariant
            0 <= pi <= pat.len(),
            0 <= si <= s.len(),
            star_si <= s.len(),
            star_pi.is_none() || star_pi.unwrap() < pat.len(),
            steps <= max_steps,
        decreases max_steps - steps,
    {
        steps += 1;
        if pi < pat.len() && (pat[pi] == b'?' || pat[pi] == s[si]) {
            pi += 1;
            si += 1;
        } else if pi < pat.len() && pat[pi] == b'*' {
            star_pi = Some(pi);
            star_si = si;
            pi += 1;
        } else if let Some(sp) = star_pi {
            if star_si < s.len() {
                pi = sp + 1;
                star_si += 1;
                si = star_si;
            } else {
                return false;
            }
        } else {
            return false;
        }
    }
    if si < s.len() {
        return false;
    }
    while pi < pat.len() && pat[pi] == b'*'
        invariant 0 <= pi <= pat.len(),
        decreases pat.len() - pi,
    {
        pi += 1;
    }
    pi == pat.len()
}

pub fn is_valid_bus_or_drv_name(name: &[u8]) -> (ok: bool) {
    if name.is_empty() || name.len() > 64 {
        return false;
    }
    let mut i: usize = 0;
    while i < name.len()
        invariant 0 <= i <= name.len(),
        decreases name.len() - i,
    {
        let c = name[i];
        if c == 0 || c == b'/' || c == b'\n' || c == b'\r' {
            return false;
        }
        i += 1;
    }
    true
}

#[derive(Clone)]
pub struct Device {
    pub devpath: String,
    pub subsystem: &'static str,
    pub is_bus: bool,
    pub devname: Option<String>,
    pub devnum: Option<(u32, u32)>,
    pub is_block: bool,
    pub driver: Option<&'static str>,
    pub modalias: Option<String>,
    pub parent_devpath: Option<String>,
    pub extra_uevent: Vec<(String, String)>,
}

#[derive(Clone)]
pub struct Bus {
    pub name: &'static str,
    pub autoprobe: bool,
}

} // verus!
