// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO raw protocol core extracted from `image/src/net/raw.rs`.
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

fn raw_be16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
{
    let _len = b.len();
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

fn raw_be32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    let _len = b.len();
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

fn raw_le32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    let _len = b.len();
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub fn parse_icmp_echo_id(d: &[u8]) -> (res: Option<u16>)
    ensures
        res.is_some() <==> d@.len() >= 6,
{
    if d.len() < 6 {
        return None;
    }
    Some(raw_be16(d, 4))
}

pub fn raw_hdrincl_parse(data: &[u8]) -> (res: Result<(u8, u32, usize, u8, u8, bool), i32>)
    ensures
        res.is_ok() ==> ({
            let (_proto, _src, payload_off, ttl, _tos, _df) = res.unwrap();
            data@.len() >= 20
                && payload_off <= data@.len()
                && payload_off <= 60
                && ttl >= 1u8
        }),
{
    let n = data.len();
    if n < 20 {
        return Err(EINVAL);
    }
    let proto = data[9];
    let src = raw_be32(data, 12);
    let b0 = data[0];
    proof {
        assert((b0 & 15u8) <= 15u8) by (bit_vector);
    }
    let ihl = ((b0 & 15) as usize) * 4;
    let payload_off = if ihl < n { ihl } else { n };
    let ttl = if data[8] < 1 { 1 } else { data[8] };
    let tos = data[1];
    let df = (data[6] & 0x40) != 0;
    Ok((proto, src, payload_off, ttl, tos, df))
}

pub fn icmp_echo_prepare(data: &[u8], id: u16) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> ({
            let m = res.unwrap();
            m@.len() == data@.len() && m@.len() >= 8 && m@[2] == 0u8 && m@[3] == 0u8
        }),
{
    let n = data.len();
    if n < 8 || data[0] != 8 || data[1] != 0 {
        return Err(EINVAL);
    }
    let mut m = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == data@.len(),
            n >= 8,
            m@.len() == k,
        decreases n - k,
    {
        m.push(data[k]);
        k = k + 1;
    }
    #[verifier::truncate] let i0 = (id >> 8) as u8;
    #[verifier::truncate] let i1 = (id & 0xff) as u8;
    m[4] = i0;
    m[5] = i1;
    m[2] = 0;
    m[3] = 0;
    Ok(m)
}

pub fn icmp6_filter_blocked(flt: &[u32], ty: u8) -> (blocked: bool)
    requires
        flt@.len() == 8,
{
    let idx = (ty as usize) >> 5usize;
    let bit = (ty as usize) & 31usize;
    proof {
        let t = ty as usize;
        assert((t >> 5usize) < 8usize && (t & 31usize) < 32usize) by (bit_vector)
            requires t <= 255usize;
    }
    ((flt[idx] >> (bit as u32)) & 1u32) != 0
}

pub fn validate_ipv6_csum_opt(proto: u8, v: &[u8]) -> (res: Result<i32, i32>)
    ensures
        res.is_ok() ==> ({
            let off = res.unwrap();
            off == -1i32 || (off >= 0i32 && off % 2i32 == 0i32)
        }),
{
    if proto == 58 {
        return Err(EINVAL);
    }
    if v.len() < 4 {
        return Err(EINVAL);
    }
    #[verifier::truncate]
    let val = raw_le32(v, 0) as i32;
    if val > 0 && (val & 1i32) != 0 {
        return Err(EINVAL);
    }
    if val < 0 {
        Ok(-1)
    } else {
        proof {
            assert((val >= 0i32 && (val & 1i32) == 0i32) ==> (val % 2i32) == 0i32) by (bit_vector);
        }
        Ok(val)
    }
}

pub fn raw6_csum_bounds(payload_len: usize, csum_off: i32) -> (res: Result<Option<usize>, ()>)
    ensures
        res.is_ok() ==> match res.unwrap() {
            None => csum_off < 0i32,
            Some(off) => csum_off >= 0i32 && off + 2 <= payload_len,
        },
{
    if csum_off < 0 {
        return Ok(None);
    }
    let off = csum_off as usize;
    if payload_len < 2 || off > payload_len - 2 {
        return Err(());
    }
    Ok(Some(off))
}

} // verus!
