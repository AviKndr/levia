// SPDX-License-Identifier: Apache-2.0
//! Verified zero-TCB collection, slice, string, and integer-formatting helpers
//! usable inside `verus!` blocks across `rust_kernel`.
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;

use crate::errno::EINVAL;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

/// Replace `v[idx]` with `val`, unifying Verus `Vec::set` and standard indexing.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn vec_set<T>(v: &mut Vec<T>, idx: usize, val: T)
    requires
        idx < old(v)@.len(),
    ensures
        final(v)@ == old(v)@.update(idx as int, val),
        final(v)@.len() == old(v)@.len(),
        final(v)@[idx as int] == val,
        forall|i: int| 0 <= i < old(v)@.len() && i != idx ==> final(v)@[i] == old(v)@[i],
{
    #[cfg(verus_keep_ghost)]
    {
        v.set(idx, val);
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v[idx] = val;
    }
}

/// Allocate a zero-initialized `Vec<u8>` of length `n`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn vec_zeroed(n: usize) -> (v: Vec<u8>)
    ensures
        v@.len() == n,
        forall|i: int| 0 <= i < n ==> v@[i] == 0u8,
{
    #[cfg(verus_keep_ghost)]
    {
        let mut v: Vec<u8> = Vec::with_capacity(n);
        vec_resize(&mut v, n, 0u8);
        v
    }
    #[cfg(not(verus_keep_ghost))]
    {
        alloc::vec![0u8; n]
    }
}

/// Clone byte slice `b` into a fresh `Vec<u8>`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn vec_from_slice(b: &[u8]) -> (v: Vec<u8>)
    ensures
        v@ =~= b@,
{
    #[cfg(verus_keep_ghost)]
    {
        let mut v: Vec<u8> = Vec::with_capacity(b.len());
        vec_extend_from_slice(&mut v, b);
        v
    }
    #[cfg(not(verus_keep_ghost))]
    {
        b.to_vec()
    }
}

/// Fallible empty `Vec<T>` allocation reserving `cap` slots (`None` on OOM).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn try_vec_with_capacity<T>(cap: usize) -> (res: Option<Vec<T>>)
    ensures
        res.is_some() ==> res.unwrap()@.len() == 0usize,
{
    let mut v: Vec<T> = Vec::new();
    if cap > 0 && v.try_reserve_exact(cap).is_err() {
        return None;
    }
    Some(v)
}

/// Fallible zero-initialized `Vec<u8>` of length `n` (`None` on OOM).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn try_vec_zeroed(n: usize) -> (res: Option<Vec<u8>>)
    ensures
        res.is_some() ==> ({
            let v = res.unwrap();
            v@.len() == n && forall|i: int| 0 <= i < n ==> v@[i] == 0u8
        }),
{
    let mut v: Vec<u8> = Vec::new();
    if n > 0 && v.try_reserve_exact(n).is_err() {
        return None;
    }
    vec_resize(&mut v, n, 0u8);
    Some(v)
}

/// A zeroed transfer buffer of `want` bytes, or a smaller one when memory is
/// too fragmented for that: for loops that move data in as many steps as the
/// buffer needs. Only the last resort, one page, may not fail.
pub fn vec_zeroed_upto(want: usize) -> (v: Vec<u8>)
    ensures
        v@.len() <= want,
        want > 0 ==> v@.len() > 0,
        v@.len() == want || v@.len() >= 4096,
        want % 4096 == 0 ==> v@.len() % 4096 == 0,
{
    let mut n = want;
    while n > 4096
        invariant
            n <= want,
            n == want || (n >= 4096 && n % 4096 == 0),
        decreases n,
    {
        if let Some(v) = try_vec_zeroed(n) {
            return v;
        }
        let pages = n / 8192;
        n = if pages == 0 { 4096 } else { pages * 4096 };
    }
    vec_zeroed(n)
}

/// Fallible clone of byte slice `b` into a fresh `Vec<u8>` (`None` on OOM).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn try_vec_from_slice(b: &[u8]) -> (res: Option<Vec<u8>>)
    ensures
        res.is_some() ==> res.unwrap()@ =~= b@,
{
    let n = b.len();
    let mut v: Vec<u8> = Vec::new();
    if n > 0 && v.try_reserve_exact(n).is_err() {
        return None;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
            v@.len() == i,
            forall|k: int| 0 <= k < i ==> v@[k] == b@[k],
        decreases n - i,
    {
        v.push(b[i]);
        i += 1;
    }
    Some(v)
}

/// Copy `src` into `dst` of equal length.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn slice_copy_from_slice<T: Copy>(dst: &mut [T], src: &[T])
    requires
        old(dst)@.len() == src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|i: int| 0 <= i < src@.len() ==> final(dst)@[i] == src@[i],
{
    #[cfg(verus_keep_ghost)]
    {
        let n = src.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == src@.len(),
                dst@.len() == n,
                0 <= i <= n,
                forall|k: int| 0 <= k < i ==> dst@[k] == src@[k],
            decreases n - i,
        {
            dst[i] = src[i];
            i += 1;
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        dst.copy_from_slice(src);
    }
}

/// Replace `*dest` with `src`, returning the previous value.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn mem_replace<T>(dest: &mut T, mut src: T) -> (old_v: T)
    ensures
        *final(dest) == src,
        old_v == *old(dest),
{
    core::mem::swap(dest, &mut src);
    src
}

/// Compare two byte slices for exact equality.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn bytes_eq(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq <==> (a@ =~= b@),
{
    #[cfg(verus_keep_ghost)]
    {
        if a.len() != b.len() {
            return false;
        }
        let mut i: usize = 0;
        let n = a.len();
        while i < n
            invariant
                n == a@.len(),
                n == b@.len(),
                0 <= i <= n,
                forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
            decreases n - i,
        {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }
    #[cfg(not(verus_keep_ghost))]
    {
        a == b
    }
}

/// Return true if `s` begins with prefix `pfx`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn bytes_starts_with(s: &[u8], pfx: &[u8]) -> (ok: bool)
    ensures
        ok <==> (pfx@.len() <= s@.len() && s@.subrange(0, pfx@.len() as int) =~= pfx@),
{
    #[cfg(verus_keep_ghost)]
    {
        if pfx.len() > s.len() {
            return false;
        }
        let plen = pfx.len();
        let mut i: usize = 0;
        while i < plen
            invariant
                plen == pfx@.len(),
                plen <= s@.len(),
                0 <= i <= plen,
                forall|j: int| 0 <= j < i ==> s@[j] == pfx@[j],
            decreases plen - i,
        {
            if s[i] != pfx[i] {
                return false;
            }
            i += 1;
        }
        true
    }
    #[cfg(not(verus_keep_ghost))]
    {
        s.starts_with(pfx)
    }
}

/// Return true if `s` ends with suffix `sfx`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn bytes_ends_with(s: &[u8], sfx: &[u8]) -> (ok: bool)
    ensures
        ok <==> (
            sfx@.len() <= s@.len()
                && s@.subrange((s@.len() - sfx@.len()) as int, s@.len() as int) =~= sfx@
        ),
{
    #[cfg(verus_keep_ghost)]
    {
        if sfx.len() > s.len() {
            return false;
        }
        let slen = s.len();
        let xlen = sfx.len();
        let base = slen - xlen;
        let mut i: usize = 0;
        while i < xlen
            invariant
                slen == s@.len(),
                xlen == sfx@.len(),
                xlen <= slen,
                base == slen - xlen,
                0 <= i <= xlen,
                forall|j: int| 0 <= j < i ==> s@[(base as int) + j] == sfx@[j],
            decreases xlen - i,
        {
            if s[base + i] != sfx[i] {
                return false;
            }
            i += 1;
        }
        true
    }
    #[cfg(not(verus_keep_ghost))]
    {
        s.ends_with(sfx)
    }
}

pub open spec fn spec_is_ascii_ws(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' || c == 0x0bu8 || c == 0x0cu8
}

fn is_ascii_ws(c: u8) -> (ok: bool)
    ensures
        ok <==> spec_is_ascii_ws(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' || c == 0x0b || c == 0x0c
}

/// Trim leading and trailing ASCII whitespace bytes.
pub fn bytes_trim(b: &[u8]) -> (out: &[u8])
    ensures
        out@.len() <= b@.len(),
{
    let mut start: usize = 0;
    let mut end: usize = b.len();
    while start < end && is_ascii_ws(b[start])
        invariant
            0 <= start <= end <= b@.len(),
        decreases end - start,
    {
        start += 1;
    }
    while end > start && is_ascii_ws(b[end - 1])
        invariant
            0 <= start <= end <= b@.len(),
        decreases end - start,
    {
        end -= 1;
    }
    &b[start..end]
}

/// Full RFC 3629 UTF-8 byte-stream validator (rejects overlong forms,
/// UTF-16 surrogates U+D800..=U+DFFF, >U+10FFFF, truncated sequences,
/// and invalid continuation bytes).
pub fn is_valid_utf8(b: &[u8]) -> bool {
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let b0 = b[i];
        if b0 < 0x80u8 {
            i += 1;
        } else if b0 < 0xc2u8 {
            return false;
        } else if b0 < 0xe0u8 {
            if n - i < 2 {
                return false;
            }
            let b1 = b[i + 1];
            if (b1 & 0xc0u8) != 0x80u8 {
                return false;
            }
            i += 2;
        } else if b0 < 0xf0u8 {
            if n - i < 3 {
                return false;
            }
            let b1 = b[i + 1];
            let b2 = b[i + 2];
            if (b1 & 0xc0u8) != 0x80u8 || (b2 & 0xc0u8) != 0x80u8 {
                return false;
            }
            if b0 == 0xe0u8 && b1 < 0xa0u8 {
                return false;
            }
            if b0 == 0xedu8 && b1 >= 0xa0u8 {
                return false;
            }
            i += 3;
        } else if b0 < 0xf5u8 {
            if n - i < 4 {
                return false;
            }
            let b1 = b[i + 1];
            let b2 = b[i + 2];
            let b3 = b[i + 3];
            if (b1 & 0xc0u8) != 0x80u8 || (b2 & 0xc0u8) != 0x80u8 || (b3 & 0xc0u8) != 0x80u8 {
                return false;
            }
            if b0 == 0xf0u8 && b1 < 0x90u8 {
                return false;
            }
            if b0 == 0xf4u8 && b1 > 0x8fu8 {
                return false;
            }
            i += 4;
        } else {
            return false;
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
fn bytes_to_ascii_lossy(b: &[u8]) -> String {
    let mut out = String::new();
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let c = b[i];
        if c < 0x80u8 {
            out.push(c as char);
        } else {
            out.push('?');
        }
        i += 1;
    }
    out
}

/// Validate RFC 3629 UTF-8 and convert an owned byte vector into `String`.
pub fn bytes_to_utf8_string(v: Vec<u8>) -> (res: core::result::Result<String, i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if !is_valid_utf8(v.as_slice()) {
        return Err(EINVAL);
    }
    #[cfg(verus_keep_ghost)]
    {
        Ok(bytes_to_ascii_lossy(v.as_slice()))
    }
    #[cfg(not(verus_keep_ghost))]
    {
        alloc::string::String::from_utf8(v).map_err(|_| EINVAL)
    }
}

/// Validate RFC 3629 UTF-8 and copy a byte slice into `String`.
pub fn bytes_slice_to_utf8_string(b: &[u8]) -> (res: core::result::Result<String, i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if !is_valid_utf8(b) {
        return Err(EINVAL);
    }
    let v = vec_from_slice(b);
    bytes_to_utf8_string(v)
}

/// Validate RFC 3629 UTF-8 and borrow a byte slice as `&str` with zero allocation.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn bytes_as_utf8_str<'a>(b: &'a [u8]) -> (res: core::result::Result<&'a str, i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    #[cfg(verus_keep_ghost)]
    {
        if !is_valid_utf8(b) {
            return Err(EINVAL);
        }
        Ok("")
    }
    #[cfg(not(verus_keep_ghost))]
    {
        core::str::from_utf8(b).map_err(|_| EINVAL)
    }
}

/// Borrow a UTF-8 subslice `&s[start..end]` with zero allocation.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn str_subslice<'a>(s: &'a str, start: usize, end: usize) -> Option<&'a str> {
    #[cfg(verus_keep_ghost)]
    {
        if start <= end && end <= s.as_bytes().len() {
            Some(s)
        } else {
            None
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        s.get(start..end)
    }
}

/// Append unsigned decimal representation of `v` onto `out`.
pub fn push_dec_u64(out: &mut String, v: u64) {
    push_dec_u64_padded(out, v, 0, ' ');
}

/// Append lowercase hexadecimal representation of `v` (without `0x` prefix) onto `out`.
pub fn push_hex_u64(out: &mut String, v: u64) {
    push_hex_u64_padded(out, v, 0, false);
}

/// Sort `v` in ascending (`!desc`) or descending (`desc`) order.
pub fn sort_u64(v: &mut Vec<u64>, desc: bool)
    ensures
        final(v)@.len() == old(v)@.len(),
{
    let n = v.len();
    if n == 0 {
        return;
    }
    let mut i: usize = 1;
    while i < n
        invariant
            n == v@.len(),
            n == old(v)@.len(),
            1 <= i <= n,
        decreases n - i,
    {
        let mut j = i;
        while j > 0
            invariant
                n == v@.len(),
                0 <= j <= i < n,
            decreases j,
        {
            let a = v[j - 1];
            let b = v[j];
            let swap_needed = if desc { a < b } else { a > b };
            if !swap_needed {
                break;
            }
            vec_set(v, j - 1, b);
            vec_set(v, j, a);
            j -= 1;
        }
        i += 1;
    }
}

/// Append signed decimal representation of `v` onto `out` (safe for `i64::MIN`).
pub fn push_dec_i64(out: &mut String, v: i64) {
    if v < 0 {
        out.push('-');
        let mag: u64 = if v == i64::MIN {
            0x8000_0000_0000_0000u64
        } else {
            (-v) as u64
        };
        push_dec_u64(out, mag);
    } else {
        push_dec_u64(out, v as u64);
    }
}

/// Append unsigned decimal representation of `v` left-padded with `pad` to `width`.
pub fn push_dec_u64_padded(out: &mut String, v: u64, width: usize, pad: char) {
    let mut rev: [u8; 24] = [0u8; 24];
    let mut len: usize = 0;
    if v == 0 {
        rev[0] = b'0';
        len = 1;
    } else {
        let mut x = v;
        while x > 0 && len < 24
            invariant
                0 <= len <= 24usize,
            decreases x,
        {
            let d = (x % 10) as u8;
            rev[len] = b'0' + d;
            len += 1;
            x = x / 10;
        }
    }
    let mut p = len;
    while p < width
        decreases width - p,
    {
        out.push(pad);
        p += 1;
    }
    #[cfg(verus_keep_ghost)]
    {
        let mut i = len;
        while i > 0
            invariant
                i <= len <= 24usize,
            decreases i,
        {
            i -= 1;
            out.push(rev[i] as char);
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let mut fwd: [u8; 24] = [0u8; 24];
        let mut i: usize = 0;
        while i < len {
            fwd[i] = rev[len - 1 - i];
            i += 1;
        }
        if let Ok(s) = core::str::from_utf8(&fwd[..len]) {
            out.push_str(s);
        }
    }
}

/// Append hexadecimal representation of `v` zero-padded on the left to `width`.
pub fn push_hex_u64_padded(out: &mut String, v: u64, width: usize, upper: bool) {
    let mut rev: [u8; 24] = [0u8; 24];
    let mut len: usize = 0;
    if v == 0 {
        rev[0] = b'0';
        len = 1;
    } else {
        let mut x = v;
        while x > 0 && len < 24
            invariant
                0 <= len <= 24usize,
            decreases x,
        {
            let d = (x % 16u64) as u8;
            let ch = if d < 10 {
                b'0' + d
            } else if upper {
                b'A' + (d - 10)
            } else {
                b'a' + (d - 10)
            };
            rev[len] = ch;
            len += 1;
            x = x / 16u64;
        }
    }
    #[cfg(verus_keep_ghost)]
    {
        let mut p = len;
        while p < width
            decreases width - p,
        {
            out.push('0');
            p += 1;
        }
        let mut i = len;
        while i > 0
            invariant
                i <= len <= 24usize,
            decreases i,
        {
            i -= 1;
            out.push(rev[i] as char);
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let zeros = width.saturating_sub(len);
        if zeros + len <= 24 {
            let mut fwd: [u8; 24] = [b'0'; 24];
            let mut i: usize = 0;
            while i < len {
                fwd[zeros + i] = rev[len - 1 - i];
                i += 1;
            }
            if let Ok(s) = core::str::from_utf8(&fwd[..zeros + len]) {
                out.push_str(s);
            }
        } else {
            let mut p = len;
            while p < width {
                out.push('0');
                p += 1;
            }
            let mut fwd: [u8; 24] = [0u8; 24];
            let mut i: usize = 0;
            while i < len {
                fwd[i] = rev[len - 1 - i];
                i += 1;
            }
            if let Ok(s) = core::str::from_utf8(&fwd[..len]) {
                out.push_str(s);
            }
        }
    }
}

/// Append dotted-quad IPv4 address (`a.b.c.d`) onto `out`.
pub fn push_ipv4(out: &mut String, ip: [u8; 4]) {
    push_dec_u64(out, ip[0] as u64);
    out.push('.');
    push_dec_u64(out, ip[1] as u64);
    out.push('.');
    push_dec_u64(out, ip[2] as u64);
    out.push('.');
    push_dec_u64(out, ip[3] as u64);
}

/// Append lowercase colon-separated MAC address (`xx:xx:xx:xx:xx:xx`) onto `out`.
pub fn push_mac(out: &mut String, mac: [u8; 6]) {
    let mut i: usize = 0;
    while i < 6
        invariant
            0 <= i <= 6usize,
        decreases 6usize - i,
    {
        if i > 0 {
            out.push(':');
        }
        push_hex_u64_padded(out, mac[i] as u64, 2, false);
        i += 1;
    }
}

/// Compare two UTF-8 strings for byte equality.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn str_eq(a: &str, b: &str) -> bool {
    bytes_eq(a.as_bytes(), b.as_bytes())
}

/// Return true if `s` starts with `pfx`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn str_starts_with(s: &str, pfx: &str) -> bool {
    bytes_starts_with(s.as_bytes(), pfx.as_bytes())
}

/// Return true if `s` ends with `sfx`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn str_ends_with(s: &str, sfx: &str) -> bool {
    bytes_ends_with(s.as_bytes(), sfx.as_bytes())
}

/// Trim leading and trailing ASCII whitespace from a UTF-8 string slice.
pub fn str_trim(s: &str) -> (out: &str) {
    #[cfg(verus_keep_ghost)]
    {
        let _ = bytes_trim(s.as_bytes());
        s
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let b = s.as_bytes();
        let mut start = 0usize;
        let mut end = b.len();
        while start < end && is_ascii_ws(b[start]) {
            start += 1;
        }
        while end > start && is_ascii_ws(b[end - 1]) {
            end -= 1;
        }
        &s[start..end]
    }
}

/// Parse non-empty unsigned decimal ASCII bytes into `u64`, rejecting overflow and invalid bytes.
pub fn parse_u64_dec(b: &[u8]) -> Option<u64> {
    if b.is_empty() {
        return None;
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            return None;
        }
        let d = (c - b'0') as u64;
        let m = match acc.checked_mul(10) {
            Some(v) => v,
            None => return None,
        };
        acc = match m.checked_add(d) {
            Some(v) => v,
            None => return None,
        };
        i += 1;
    }
    Some(acc)
}

/// Parse signed decimal ASCII bytes (`[+-]?[0-9]+`) into `i64` (handles `i64::MIN`).
pub fn parse_i64_dec(b: &[u8]) -> Option<i64> {
    if b.is_empty() {
        return None;
    }
    let mut neg = false;
    let mut start: usize = 0;
    if b[0] == b'-' {
        neg = true;
        start = 1;
    } else if b[0] == b'+' {
        start = 1;
    }
    if start >= b.len() {
        return None;
    }
    let mag = parse_u64_dec(&b[start..])?;
    if neg {
        let min_mag = 0x8000_0000_0000_0000u64;
        if mag > min_mag {
            None
        } else if mag == min_mag {
            Some(i64::MIN)
        } else {
            Some(-(mag as i64))
        }
    } else if mag > (i64::MAX as u64) {
        None
    } else {
        Some(mag as i64)
    }
}

/// Parse non-empty ASCII hexadecimal bytes (`[0-9a-fA-F]+`) into `u64`.
pub fn parse_u64_hex(b: &[u8]) -> Option<u64> {
    if b.is_empty() {
        return None;
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let c = b[i];
        let d: u64 = if c >= b'0' && c <= b'9' {
            (c - b'0') as u64
        } else if c >= b'a' && c <= b'f' {
            (10 + (c - b'a')) as u64
        } else if c >= b'A' && c <= b'F' {
            (10 + (c - b'A')) as u64
        } else {
            return None;
        };
        if acc > 0x0fff_ffff_ffff_ffffu64 {
            return None;
        }
        acc = (acc * 16) | d;
        i += 1;
    }
    Some(acc)
}

/// Extend `dst` by appending all copied elements from `src`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn vec_extend_from_slice<T: Copy>(dst: &mut Vec<T>, src: &[T])
    ensures
        final(dst)@.len() == old(dst)@.len() + src@.len(),
        final(dst)@ =~= old(dst)@ + src@,
{
    #[cfg(verus_keep_ghost)]
    {
        let n = src.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == src@.len(),
                0 <= i <= n,
                dst@ =~= old(dst)@ + src@.subrange(0, i as int),
            decreases n - i,
        {
            dst.push(src[i]);
            proof {
                assert(src@.subrange(0, (i + 1) as int) =~= src@.subrange(0, i as int).push(src@[i as int]));
            }
            i += 1;
        }
        proof {
            assert(src@.subrange(0, n as int) =~= src@);
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        dst.extend_from_slice(src);
    }
}

/// Fill every element of slice `s` with `val`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn slice_fill<T: Copy>(s: &mut [T], val: T)
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|i: int| 0 <= i < old(s)@.len() ==> final(s)@[i] == val,
{
    #[cfg(verus_keep_ghost)]
    {
        let n = s.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == old(s)@.len(),
                s@.len() == n,
                0 <= i <= n,
                forall|k: int| 0 <= k < i ==> s@[k] == val,
            decreases n - i,
        {
            s[i] = val;
            i += 1;
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        s.fill(val);
    }
}

/// Resize `v` to `new_len`, truncating or pushing copies of `val` as needed.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn vec_resize<T: Copy>(v: &mut Vec<T>, new_len: usize, val: T)
    ensures
        final(v)@.len() == new_len,
        forall|i: int| old(v)@.len() <= i < new_len ==> final(v)@[i] == val,
        forall|i: int| 0 <= i < old(v)@.len() && i < new_len ==> final(v)@[i] == old(v)@[i],
{
    #[cfg(verus_keep_ghost)]
    {
        if v.len() >= new_len {
            while v.len() > new_len
                invariant
                    v@.len() >= new_len,
                    v@.len() <= old(v)@.len(),
                    forall|i: int| 0 <= i < v@.len() ==> v@[i] == old(v)@[i],
                decreases v@.len(),
            {
                let _ = v.pop();
            }
        } else {
            while v.len() < new_len
                invariant
                    old(v)@.len() <= v@.len() <= new_len,
                    forall|i: int| 0 <= i < old(v)@.len() ==> v@[i] == old(v)@[i],
                    forall|i: int| old(v)@.len() <= i < v@.len() ==> v@[i] == val,
                decreases new_len - v@.len(),
            {
                v.push(val);
            }
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.resize(new_len, val);
    }
}

/// Copy `src` bytes into `dst` of equal length.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn slice_copy(dst: &mut [u8], src: &[u8])
    requires
        old(dst)@.len() == src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        final(dst)@ =~= src@,
{
    #[cfg(verus_keep_ghost)]
    {
        slice_copy_from_slice(dst, src);
    }
    #[cfg(not(verus_keep_ghost))]
    {
        dst.copy_from_slice(src);
    }
}

/// Encode `v` as little-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u16_to_le(v: u16) -> (bytes: [u8; 2])
    ensures
        bytes[0] == (v & 0xffu16) as u8,
        bytes[1] == ((v >> 8u16) & 0xffu16) as u8,
{
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let b0 = (v & 0xffu16) as u8;
        #[verifier::truncate] let b1 = ((v >> 8u16) & 0xffu16) as u8;
        [b0, b1]
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_le_bytes()
    }
}

/// Encode `v` as little-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn i16_to_le(v: i16) -> [u8; 2] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let u = v as u16;
        u16_to_le(u)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_le_bytes()
    }
}

/// Encode `v` as little-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u32_to_le(v: u32) -> (bytes: [u8; 4])
    ensures
        bytes[0] == (v & 0xffu32) as u8,
        bytes[1] == ((v >> 8u32) & 0xffu32) as u8,
        bytes[2] == ((v >> 16u32) & 0xffu32) as u8,
        bytes[3] == ((v >> 24u32) & 0xffu32) as u8,
{
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let b0 = (v & 0xffu32) as u8;
        #[verifier::truncate] let b1 = ((v >> 8u32) & 0xffu32) as u8;
        #[verifier::truncate] let b2 = ((v >> 16u32) & 0xffu32) as u8;
        #[verifier::truncate] let b3 = ((v >> 24u32) & 0xffu32) as u8;
        [b0, b1, b2, b3]
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_le_bytes()
    }
}

/// Encode `v` as little-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn i32_to_le(v: i32) -> [u8; 4] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let u = v as u32;
        u32_to_le(u)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_le_bytes()
    }
}

/// Encode `v` as little-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u64_to_le(v: u64) -> [u8; 8] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let b0 = (v & 0xffu64) as u8;
        #[verifier::truncate] let b1 = ((v >> 8u64) & 0xffu64) as u8;
        #[verifier::truncate] let b2 = ((v >> 16u64) & 0xffu64) as u8;
        #[verifier::truncate] let b3 = ((v >> 24u64) & 0xffu64) as u8;
        #[verifier::truncate] let b4 = ((v >> 32u64) & 0xffu64) as u8;
        #[verifier::truncate] let b5 = ((v >> 40u64) & 0xffu64) as u8;
        #[verifier::truncate] let b6 = ((v >> 48u64) & 0xffu64) as u8;
        #[verifier::truncate] let b7 = ((v >> 56u64) & 0xffu64) as u8;
        [b0, b1, b2, b3, b4, b5, b6, b7]
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_le_bytes()
    }
}

/// Encode `v` as little-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn i64_to_le(v: i64) -> [u8; 8] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let u = v as u64;
        u64_to_le(u)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_le_bytes()
    }
}

/// Encode `v` as big-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u16_to_be(v: u16) -> [u8; 2] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let b0 = ((v >> 8u16) & 0xffu16) as u8;
        #[verifier::truncate] let b1 = (v & 0xffu16) as u8;
        [b0, b1]
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_be_bytes()
    }
}

/// Encode `v` as big-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u32_to_be(v: u32) -> [u8; 4] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let b0 = ((v >> 24u32) & 0xffu32) as u8;
        #[verifier::truncate] let b1 = ((v >> 16u32) & 0xffu32) as u8;
        #[verifier::truncate] let b2 = ((v >> 8u32) & 0xffu32) as u8;
        #[verifier::truncate] let b3 = (v & 0xffu32) as u8;
        [b0, b1, b2, b3]
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_be_bytes()
    }
}

/// Encode `v` as big-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u64_to_be(v: u64) -> [u8; 8] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let b0 = ((v >> 56u64) & 0xffu64) as u8;
        #[verifier::truncate] let b1 = ((v >> 48u64) & 0xffu64) as u8;
        #[verifier::truncate] let b2 = ((v >> 40u64) & 0xffu64) as u8;
        #[verifier::truncate] let b3 = ((v >> 32u64) & 0xffu64) as u8;
        #[verifier::truncate] let b4 = ((v >> 24u64) & 0xffu64) as u8;
        #[verifier::truncate] let b5 = ((v >> 16u64) & 0xffu64) as u8;
        #[verifier::truncate] let b6 = ((v >> 8u64) & 0xffu64) as u8;
        #[verifier::truncate] let b7 = (v & 0xffu64) as u8;
        [b0, b1, b2, b3, b4, b5, b6, b7]
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_be_bytes()
    }
}

/// Encode `v` as big-endian bytes.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u128_to_be(v: u128) -> [u8; 16] {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let hi = (v >> 64u128) as u64;
        #[verifier::truncate] let lo = v as u64;
        let hb = u64_to_be(hi);
        let lb = u64_to_be(lo);
        [
            hb[0], hb[1], hb[2], hb[3], hb[4], hb[5], hb[6], hb[7],
            lb[0], lb[1], lb[2], lb[3], lb[4], lb[5], lb[6], lb[7],
        ]
    }
    #[cfg(not(verus_keep_ghost))]
    {
        v.to_be_bytes()
    }
}

/// Decode little-endian bytes into `u16`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u16_from_le(b: [u8; 2]) -> (v: u16)
    ensures
        v == ((b[0] as u16) | ((b[1] as u16) << 8u16)),
{
    #[cfg(verus_keep_ghost)]
    {
        (b[0] as u16) | ((b[1] as u16) << 8u16)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        u16::from_le_bytes(b)
    }
}

/// Decode little-endian bytes into `i16`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn i16_from_le(b: [u8; 2]) -> i16 {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let s = u16_from_le(b) as i16;
        s
    }
    #[cfg(not(verus_keep_ghost))]
    {
        i16::from_le_bytes(b)
    }
}

/// Decode little-endian bytes into `u32`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u32_from_le(b: [u8; 4]) -> (v: u32)
    ensures
        v == ((b[0] as u32) | ((b[1] as u32) << 8u32) | ((b[2] as u32) << 16u32) | ((b[3] as u32) << 24u32)),
{
    #[cfg(verus_keep_ghost)]
    {
        (b[0] as u32)
            | ((b[1] as u32) << 8u32)
            | ((b[2] as u32) << 16u32)
            | ((b[3] as u32) << 24u32)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        u32::from_le_bytes(b)
    }
}

/// Decode little-endian bytes into `i32`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn i32_from_le(b: [u8; 4]) -> i32 {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let s = u32_from_le(b) as i32;
        s
    }
    #[cfg(not(verus_keep_ghost))]
    {
        i32::from_le_bytes(b)
    }
}

/// Decode little-endian bytes into `u64`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u64_from_le(b: [u8; 8]) -> u64 {
    #[cfg(verus_keep_ghost)]
    {
        (b[0] as u64)
            | ((b[1] as u64) << 8u64)
            | ((b[2] as u64) << 16u64)
            | ((b[3] as u64) << 24u64)
            | ((b[4] as u64) << 32u64)
            | ((b[5] as u64) << 40u64)
            | ((b[6] as u64) << 48u64)
            | ((b[7] as u64) << 56u64)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        u64::from_le_bytes(b)
    }
}

/// Decode little-endian bytes into `i64`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn i64_from_le(b: [u8; 8]) -> i64 {
    #[cfg(verus_keep_ghost)]
    {
        #[verifier::truncate] let s = u64_from_le(b) as i64;
        s
    }
    #[cfg(not(verus_keep_ghost))]
    {
        i64::from_le_bytes(b)
    }
}

/// Decode big-endian bytes into `u16`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u16_from_be(b: [u8; 2]) -> u16 {
    #[cfg(verus_keep_ghost)]
    {
        ((b[0] as u16) << 8u16) | (b[1] as u16)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        u16::from_be_bytes(b)
    }
}

/// Decode big-endian bytes into `u32`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u32_from_be(b: [u8; 4]) -> u32 {
    #[cfg(verus_keep_ghost)]
    {
        ((b[0] as u32) << 24u32)
            | ((b[1] as u32) << 16u32)
            | ((b[2] as u32) << 8u32)
            | (b[3] as u32)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        u32::from_be_bytes(b)
    }
}

/// Copy `src` into `a[dst_off..dst_off + src.len()]` in-place when uniquely owned,
/// or copy-on-write if another reader holds a clone of `a`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn arc_vec_copy_in(a: &mut Arc<Vec<u8>>, dst_off: usize, src: &[u8]) {
    #[cfg(verus_keep_ghost)]
    {
        let mut v = vec_from_slice(a.as_slice());
        if dst_off <= v.len() && src.len() <= v.len() - dst_off {
            slice_copy(&mut v.as_mut_slice()[dst_off..dst_off + src.len()], src);
        }
        *a = Arc::new(v);
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let v = Arc::make_mut(a);
        if dst_off <= v.len() && src.len() <= v.len() - dst_off {
            v[dst_off..dst_off + src.len()].copy_from_slice(src);
        }
    }
}

/// Zero `a[start..end]` in-place when uniquely owned, or copy-on-write if shared.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn arc_vec_zero_range(a: &mut Arc<Vec<u8>>, start: usize, end: usize) {
    #[cfg(verus_keep_ghost)]
    {
        let mut v = vec_from_slice(a.as_slice());
        let vlen = v.len();
        if start <= end && end <= vlen {
            let s = v.as_mut_slice();
            let mut i = start;
            while i < end
                invariant start <= i <= end <= vlen, s@.len() == vlen,
                decreases end - i,
            {
                s[i] = 0;
                i += 1;
            }
        }
        *a = Arc::new(v);
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let v = Arc::make_mut(a);
        if start <= end && end <= v.len() {
            v[start..end].fill(0);
        }
    }
}

/// Mutate an `Arc<Vec<u8>>`'s byte slice in-place (zero copy when uniquely owned).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn arc_vec_with_mut<R, F: FnOnce(&mut [u8]) -> R>(a: &mut Arc<Vec<u8>>, f: F) -> R
    requires
        forall|s: &mut [u8]| f.requires((s,)),
{
    #[cfg(verus_keep_ghost)]
    {
        let mut v = vec_from_slice(a.as_slice());
        let r = f(v.as_mut_slice());
        *a = Arc::new(v);
        r
    }
    #[cfg(not(verus_keep_ghost))]
    {
        f(Arc::make_mut(a).as_mut_slice())
    }
}

/// True when `a` has strong count == 1 (safe to reuse in-place without cloning).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn arc_is_unique<T>(a: &Arc<T>) -> bool {
    #[cfg(verus_keep_ghost)]
    {
        let _ = a;
        false
    }
    #[cfg(not(verus_keep_ghost))]
    {
        Arc::strong_count(a) == 1
    }
}

/// Decode big-endian bytes into `u64`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u64_from_be(b: [u8; 8]) -> (res: u64)
    ensures
        res == (((b[0] as u64) << 56u64)
            | ((b[1] as u64) << 48u64)
            | ((b[2] as u64) << 40u64)
            | ((b[3] as u64) << 32u64)
            | ((b[4] as u64) << 24u64)
            | ((b[5] as u64) << 16u64)
            | ((b[6] as u64) << 8u64)
            | (b[7] as u64)),
{
    #[cfg(verus_keep_ghost)]
    {
        ((b[0] as u64) << 56u64)
            | ((b[1] as u64) << 48u64)
            | ((b[2] as u64) << 40u64)
            | ((b[3] as u64) << 32u64)
            | ((b[4] as u64) << 24u64)
            | ((b[5] as u64) << 16u64)
            | ((b[6] as u64) << 8u64)
            | (b[7] as u64)
    }
    #[cfg(not(verus_keep_ghost))]
    {
        u64::from_be_bytes(b)
    }
}

/// Decode big-endian bytes into `u128`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u128_from_be(b: [u8; 16]) -> u128 {
    #[cfg(verus_keep_ghost)]
    {
        let hi = u64_from_be([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]) as u128;
        let lo = u64_from_be([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]) as u128;
        (hi << 64u128) | lo
    }
    #[cfg(not(verus_keep_ghost))]
    {
        u128::from_be_bytes(b)
    }
}

/// Drop a value explicitly inside `verus!` (zero-TCB replacement for `core::mem::drop`).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn drop_val<T>(_v: T) {}

/// Return `true` iff `q` is empty (`q@.len() == 0`).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn vecdeque_is_empty<T>(q: &VecDeque<T>) -> (empty: bool)
    ensures
        empty <==> q@.len() == 0,
{
    q.len() == 0
}

/// Borrow the front element of `q`, if non-empty.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn vecdeque_front<T>(q: &VecDeque<T>) -> (res: Option<&T>)
    ensures
        res.is_some() <==> q@.len() > 0,
        res.is_some() ==> *res.unwrap() == q@[0],
{
    if q.len() == 0 {
        None
    } else {
        Some(&q[0])
    }
}

/// Borrow the back element of `q`, if non-empty.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn vecdeque_back<T>(q: &VecDeque<T>) -> (res: Option<&T>)
    ensures
        res.is_some() <==> q@.len() > 0,
        res.is_some() ==> *res.unwrap() == q@[q@.len() - 1],
{
    let n = q.len();
    if n == 0 {
        None
    } else {
        Some(&q[n - 1])
    }
}

/// Borrow element `idx` of `q`, if in bounds.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn vecdeque_get<T>(q: &VecDeque<T>, idx: usize) -> (res: Option<&T>)
    ensures
        res.is_some() <==> idx < q@.len(),
        res.is_some() ==> *res.unwrap() == q@[idx as int],
{
    if idx < q.len() {
        Some(&q[idx])
    } else {
        None
    }
}

/// Replace `*opt` with `Some(val)`, returning the old `Option<T>`.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn option_replace<T>(opt: &mut Option<T>, val: T) -> (old_v: Option<T>)
    ensures
        *final(opt) == Some(val),
        old_v == *old(opt),
{
    mem_replace(opt, Some(val))
}

/// Saturating `i64` addition.
pub fn i64_saturating_add(a: i64, b: i64) -> (r: i64)
    ensures
        (a as int) + (b as int) > i64::MAX ==> r == i64::MAX,
        (a as int) + (b as int) < i64::MIN ==> r == i64::MIN,
        i64::MIN <= (a as int) + (b as int) <= i64::MAX ==> r == (a as int) + (b as int),
{
    let sum = (a as i128) + (b as i128);
    if sum > (i64::MAX as i128) {
        i64::MAX
    } else if sum < (i64::MIN as i128) {
        i64::MIN
    } else {
        sum as i64
    }
}

/// Saturating `i64` multiplication.
pub fn i64_saturating_mul(a: i64, b: i64) -> (r: i64)
    ensures
        (a as int) * (b as int) > i64::MAX ==> r == i64::MAX,
        (a as int) * (b as int) < i64::MIN ==> r == i64::MIN,
        i64::MIN <= (a as int) * (b as int) <= i64::MAX ==> r == (a as int) * (b as int),
{
    proof {
        assert(
            (i128::MIN as int) <= (a as int) * (b as int) <= (i128::MAX as int)
        ) by (nonlinear_arith)
            requires
                (i64::MIN as int) <= (a as int) <= (i64::MAX as int),
                (i64::MIN as int) <= (b as int) <= (i64::MAX as int),
        ;
    }
    let prod = (a as i128) * (b as i128);
    if prod > (i64::MAX as i128) {
        i64::MAX
    } else if prod < (i64::MIN as i128) {
        i64::MIN
    } else {
        prod as i64
    }
}

/// Saturating `i32` negation.
pub fn i32_saturating_neg(a: i32) -> (r: i32)
    ensures
        a == i32::MIN ==> r == i32::MAX,
        a != i32::MIN ==> r == -(a as int),
{
    if a == i32::MIN {
        i32::MAX
    } else {
        -a
    }
}

/// Wrapping `i64` negation.
pub fn i64_wrapping_neg(a: i64) -> (r: i64)
    ensures
        a == i64::MIN ==> r == i64::MIN,
        a != i64::MIN ==> r == -(a as int),
{
    if a == i64::MIN {
        i64::MIN
    } else {
        -a
    }
}

/// Collect a `BTreeMap`'s keys in ascending order.
#[verifier::exec_allows_no_decreases_clause]
pub fn btree_keys<K: Clone, V>(m: &BTreeMap<K, V>) -> (out: Vec<K>) {
    let mut out: Vec<K> = Vec::new();
    let mut it = m.iter();
    while let Some((k, _)) = it.next() {
        out.push(k.clone());
    }
    out
}

/// Collect a `BTreeMap`'s `(key, value)` entries in ascending key order.
#[verifier::exec_allows_no_decreases_clause]
pub fn btree_entries<K: Clone, V: Clone>(m: &BTreeMap<K, V>) -> (out: Vec<(K, V)>) {
    let mut out: Vec<(K, V)> = Vec::new();
    let mut it = m.iter();
    while let Some((k, v)) = it.next() {
        out.push((k.clone(), v.clone()));
    }
    out
}

/// Look up a `&str` key in a `BTreeMap<String, V>` with zero allocation.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn btree_str_get<'a, V>(m: &'a BTreeMap<String, V>, k: &str) -> Option<&'a V> {
    #[cfg(verus_keep_ghost)]
    {
        m.get(&String::from(k))
    }
    #[cfg(not(verus_keep_ghost))]
    {
        m.get(k)
    }
}

/// Check whether a `BTreeMap<String, V>` contains `&str` key `k` with zero allocation.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn btree_str_contains_key<V>(m: &BTreeMap<String, V>, k: &str) -> bool {
    #[cfg(verus_keep_ghost)]
    {
        m.contains_key(&String::from(k))
    }
    #[cfg(not(verus_keep_ghost))]
    {
        m.contains_key(k)
    }
}

/// Remove a `&str` key from a `BTreeMap<String, V>` with zero allocation.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn btree_str_remove<V>(m: &mut BTreeMap<String, V>, k: &str) -> Option<V> {
    #[cfg(verus_keep_ghost)]
    {
        m.remove(&String::from(k))
    }
    #[cfg(not(verus_keep_ghost))]
    {
        m.remove(k)
    }
}

/// Pop up to `dst.len()` bytes from the front of `q` into `dst`, returning the count read.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn vecdeque_read_into(q: &mut VecDeque<u8>, dst: &mut [u8]) -> (n: usize)
    ensures
        final(dst)@.len() == old(dst)@.len(),
        n <= old(dst)@.len(),
        n <= old(q)@.len(),
{
    let blen = q.len();
    let olen = dst.len();
    let n = if olen < blen { olen } else { blen };
    if n == 0 {
        return 0;
    }
    #[cfg(verus_keep_ghost)]
    {
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n <= olen,
                olen == dst@.len(),
                n <= old(q)@.len(),
            decreases n - i,
        {
            if let Some(c) = q.pop_front() {
                dst[i] = c;
            }
            i += 1;
        }
        n
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let (s1, s2) = q.as_slices();
        let n1 = if n < s1.len() { n } else { s1.len() };
        dst[..n1].copy_from_slice(&s1[..n1]);
        let n2 = n - n1;
        if n2 > 0 {
            dst[n1..n].copy_from_slice(&s2[..n2]);
        }
        let _ = q.drain(..n);
        n
    }
}

/// Push all bytes of `src` onto the back of `q`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn vecdeque_push_slice(q: &mut VecDeque<u8>, src: &[u8]) {
    #[cfg(verus_keep_ghost)]
    {
        let n = src.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == src@.len(),
                0 <= i <= n,
            decreases n - i,
        {
            q.push_back(src[i]);
            i += 1;
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        q.extend(src);
    }
}

/// A list that grows in blocks, for lists with an entry per page of a process.
/// A `Vec` needs one contiguous block, and copies itself to grow: 8 MiB for the
/// pages of a 4 GiB mapping, more than the page allocator hands out at once.
pub struct PagedVec<T> {
    blocks: Vec<Vec<T>>,
    n: usize,
}

pub const PAGED_VEC_BLOCK: usize = 256;

impl<T> PagedVec<T> {
    /// Every block but the last is full, and `n` counts the entries.
    /// `new` starts so and every operation keeps it.
    pub closed spec fn wf(&self) -> bool {
        &&& forall|b: int| 0 <= b < self.blocks@.len() ==> (#[trigger] self.blocks@[b])@.len() <= PAGED_VEC_BLOCK
        &&& forall|b: int| 0 <= b < self.blocks@.len() - 1 ==> (#[trigger] self.blocks@[b])@.len() == PAGED_VEC_BLOCK
        &&& self.n == if self.blocks@.len() == 0 {
            0
        } else {
            (self.blocks@.len() - 1) * PAGED_VEC_BLOCK + self.blocks@.last()@.len()
        }
    }

    pub closed spec fn count(&self) -> nat {
        self.n as nat
    }

    pub closed spec fn block_count(&self) -> nat {
        self.blocks@.len()
    }

    pub fn new() -> (s: Self)
        ensures s.count() == 0, s.wf(),
    {
        PagedVec { blocks: Vec::new(), n: 0 }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn len(&self) -> (r: usize)
        ensures r == self.count(),
    {
        self.n
    }

    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.count() == 0),
    {
        self.n == 0
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn push(&mut self, val: T)
        ensures
            old(self).count() < usize::MAX ==> final(self).count() == old(self).count() + 1,
            old(self).wf() && old(self).count() < usize::MAX ==> final(self).wf(),
    {
        let mut last = match self.blocks.pop() {
            Some(b) => if b.len() < PAGED_VEC_BLOCK {
                b
            } else {
                self.blocks.push(b);
                Vec::with_capacity(PAGED_VEC_BLOCK)
            },
            // most lists are short: the first block grows as a `Vec` does
            None => Vec::new(),
        };
        last.push(val);
        self.blocks.push(last);
        self.n = self.n.saturating_add(1);
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn get(&self, i: usize) -> (r: Option<&T>)
        ensures
            i >= self.count() ==> r.is_none(),
            self.wf() ==> r.is_some() == (i < self.count()),
    {
        let b = i / PAGED_VEC_BLOCK;
        let k = i % PAGED_VEC_BLOCK;
        if i < self.n && b < self.blocks.len() && k < self.blocks[b].len() {
            Some(&self.blocks[b][k])
        } else {
            None
        }
    }

    /// Take the entries out a block at a time, last block first.
    pub fn pop_block(&mut self) -> (r: Option<Vec<T>>)
        ensures
            r.is_none() == (old(self).block_count() == 0),
            r.is_some() ==> final(self).block_count() == old(self).block_count() - 1,
            old(self).wf() ==> final(self).wf(),
    {
        match self.blocks.pop() {
            Some(b) => {
                self.n = self.n.saturating_sub(b.len());
                Some(b)
            }
            None => None,
        }
    }

    pub fn block(&self, b: usize) -> (r: Option<&Vec<T>>)
        ensures
            r.is_some() == (b < self.block_count()),
    {
        if b < self.blocks.len() { Some(&self.blocks[b]) } else { None }
    }

    pub fn clear(&mut self)
        ensures
            final(self).count() == 0,
            final(self).wf(),
    {
        self.n = 0;
        self.blocks.clear();
    }
}

/// Where `btree_keys_in_range_u64` puts the keys.
pub trait KeySink {
    spec fn keys(&self) -> nat;

    fn put(&mut self, key: u64)
        ensures
            old(self).keys() < usize::MAX ==> final(self).keys() == old(self).keys() + 1;
}

impl KeySink for Vec<u64> {
    open spec fn keys(&self) -> nat { self@.len() }

    fn put(&mut self, key: u64) { self.push(key); }
}

impl KeySink for PagedVec<u64> {
    open spec fn keys(&self) -> nat { self.count() }

    fn put(&mut self, key: u64) { self.push(key); }
}

/// Push all keys `k` in `m` with `start <= k < end` into `out` in O(log N + K) time.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn btree_keys_in_range_u64<V, S: KeySink>(m: &BTreeMap<u64, V>, start: u64, end: u64, out: &mut S) {
    if start >= end || m.is_empty() {
        return;
    }
    #[cfg(verus_keep_ghost)]
    {
        let keys = btree_keys(m);
        let mut i: usize = 0;
        let n = keys.len();
        while i < n
            invariant
                0 <= i <= n,
                n == keys@.len(),
            decreases n - i,
        {
            let k = keys[i];
            if k >= end {
                break;
            }
            if k >= start {
                out.put(k);
            }
            i += 1;
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        for (&k, _) in m.range(start..end) {
            out.put(k);
        }
    }
}

/// Return whether `m` contains any key `k` with `start <= k < end` in O(log N) time.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn btree_has_key_in_range_u64<V>(m: &BTreeMap<u64, V>, start: u64, end: u64) -> bool {
    if start >= end || m.is_empty() {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    {
        let keys = btree_keys(m);
        let mut i: usize = 0;
        let n = keys.len();
        while i < n
            invariant
                0 <= i <= n,
                n == keys@.len(),
            decreases n - i,
        {
            let k = keys[i];
            if k >= end {
                return false;
            }
            if k >= start {
                return true;
            }
            i += 1;
        }
        false
    }
    #[cfg(not(verus_keep_ghost))]
    {
        m.range(start..end).next().is_some()
    }
}

/// Return the greatest key strictly less than `key`, if any, in O(log N) time.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn btree_prev_key_u64<V>(m: &BTreeMap<u64, V>, key: u64) -> Option<u64> {
    if m.is_empty() {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    {
        let keys = btree_keys(m);
        let mut best: Option<u64> = None;
        let mut i: usize = 0;
        let n = keys.len();
        while i < n
            invariant
                0 <= i <= n,
                n == keys@.len(),
            decreases n - i,
        {
            let k = keys[i];
            if k < key {
                best = Some(k);
            } else {
                break;
            }
            i += 1;
        }
        best
    }
    #[cfg(not(verus_keep_ghost))]
    {
        m.range(..key).next_back().map(|(&k, _)| k)
    }
}

/// Return the least key strictly greater than `key`, if any, in O(log N) time.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn btree_next_key_u64<V>(m: &BTreeMap<u64, V>, key: u64) -> Option<u64> {
    if m.is_empty() {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    {
        let keys = btree_keys(m);
        let mut i: usize = 0;
        let n = keys.len();
        while i < n
            invariant
                0 <= i <= n,
                n == keys@.len(),
            decreases n - i,
        {
            let k = keys[i];
            if k > key {
                return Some(k);
            }
            i += 1;
        }
        None
    }
    #[cfg(not(verus_keep_ghost))]
    {
        m.range((core::ops::Bound::Excluded(key), core::ops::Bound::Unbounded))
            .next()
            .map(|(&k, _)| k)
    }
}

/// Return the value for the greatest key `<= key`, if any, in O(log N) time.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn btree_floor_val_u64<'a, V>(m: &'a BTreeMap<u64, V>, key: u64) -> Option<&'a V> {
    if m.is_empty() {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    {
        if let Some(v) = m.get(&key) {
            return Some(v);
        }
        match btree_prev_key_u64(m, key) {
            Some(pk) => m.get(&pk),
            None => None,
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        m.range(..=key).next_back().map(|(_, v)| v)
    }
}

/// Remove all keys `k` in `m` with `start <= k <= end`, returning how many were removed.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn btree_remove_range_u64_inclusive<V>(m: &mut BTreeMap<u64, V>, start: u64, end: u64) -> usize {
    if start > end || m.is_empty() {
        return 0;
    }
    #[cfg(verus_keep_ghost)]
    {
        let keys = btree_keys(m);
        let mut i: usize = 0;
        let mut removed: usize = 0;
        let n = keys.len();
        while i < n
            invariant
                0 <= i <= n,
                n == keys@.len(),
            decreases n - i,
        {
            let k = keys[i];
            if k >= start && k <= end {
                if m.remove(&k).is_some() {
                    removed = removed.saturating_add(1);
                }
            }
            i += 1;
        }
        removed
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let before = m.len();
        m.retain(|&k, _| k < start || k > end);
        before.saturating_sub(m.len())
    }
}

/// Remove all entries from `m` whose key's first tuple component equals `first`,
/// returning the sum of inner map lengths removed.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn btree_remove_submaps_by_first<K2: Copy + Ord, K3, V>(
    m: &mut BTreeMap<(usize, K2), BTreeMap<K3, V>>,
    first: usize,
) -> usize {
    if m.is_empty() {
        return 0;
    }
    #[cfg(verus_keep_ghost)]
    {
        let keys = btree_keys(m);
        let mut i: usize = 0;
        let mut removed: usize = 0;
        let n = keys.len();
        while i < n
            invariant
                0 <= i <= n,
                n == keys@.len(),
            decreases n - i,
        {
            if keys[i].0 == first {
                if let Some(sub) = m.remove(&keys[i]) {
                    removed = removed.saturating_add(sub.len());
                }
            }
            i += 1;
        }
        removed
    }
    #[cfg(not(verus_keep_ghost))]
    {
        let mut removed: usize = 0;
        m.retain(|k, v| {
            if k.0 == first {
                removed = removed.saturating_add(v.len());
                false
            } else {
                true
            }
        });
        removed
    }
}

/// Allocate a `String` with pre-reserved capacity (no-op capacity hint in Verus).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn string_with_capacity(cap: usize) -> String {
    #[cfg(verus_keep_ghost)]
    {
        let _ = cap;
        String::new()
    }
    #[cfg(not(verus_keep_ghost))]
    {
        String::with_capacity(cap)
    }
}

/// Consume a `String` into its underlying `Vec<u8>` buffer without copying.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn string_into_bytes(s: String) -> Vec<u8> {
    #[cfg(verus_keep_ghost)]
    {
        vec_from_slice(s.as_str().as_bytes())
    }
    #[cfg(not(verus_keep_ghost))]
    {
        s.into_bytes()
    }
}

} // verus!
