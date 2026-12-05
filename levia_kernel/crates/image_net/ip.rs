// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO ip protocol core extracted from `image/src/net/ip.rs`.
use alloc::vec::Vec;
use crate::inet::{self, Addr};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const PROTO_ICMP: u8 = 1;
pub const PROTO_IGMP: u8 = 2;
pub const PROTO_IPIP: u8 = 4;
pub const PROTO_TCP: u8 = 6;
pub const PROTO_UDP: u8 = 17;
pub const PROTO_IPV6: u8 = 41;
pub const PROTO_GRE: u8 = 47;
pub const PROTO_ICMPV6: u8 = 58;
pub const PROTO_UDPLITE: u8 = 136;

pub const IGMPV3_ALL_MCR: u32 = 0xe000_0016;
pub const NUD_INCOMPLETE: u16 = 0x01;
pub const NUD_REACHABLE: u16 = 0x02;
pub const NUD_STALE: u16 = 0x04;
pub const NUD_DELAY: u16 = 0x08;
pub const NUD_PROBE: u16 = 0x10;
pub const NUD_FAILED: u16 = 0x20;
pub const NUD_NOARP: u16 = 0x40;
pub const NUD_PERMANENT: u16 = 0x80;

pub const ETH_HLEN: usize = 14;
pub const ETH_P_IP: u16 = 0x0800;
pub const ETH_P_ARP: u16 = 0x0806;
pub const ETH_P_IPV6: u16 = 0x86dd;
pub const ETH_P_8021Q: u16 = 0x8100;
pub const ETH_P_8021AD: u16 = 0x88a8;

pub open spec fn spec_ip_be16(b0: u8, b1: u8) -> u16 {
    (((b0 as u16) << 8u16) | (b1 as u16)) as u16
}

pub open spec fn spec_ip_be32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (((b0 as u32) << 24u32)
        | ((b1 as u32) << 16u32)
        | ((b2 as u32) << 8u32)
        | (b3 as u32)) as u32
}

pub fn ip_be16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        res == spec_ip_be16(b@[off as int], b@[off + 1]),
{
    let _len = b.len();
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

pub fn ip_be32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        res == spec_ip_be32(b@[off as int], b@[off + 1], b@[off + 2], b@[off + 3]),
{
    let _len = b.len();
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

pub open spec fn spec_csum_bytes(data: Seq<u8>, idx: int) -> nat
    decreases data.len() - idx,
{
    if idx < 0 || idx >= data.len() {
        0
    } else if idx + 1 < data.len() {
        ((data[idx] as nat) * 256 + (data[idx + 1] as nat)) + spec_csum_bytes(data, idx + 2)
    } else {
        (data[idx] as nat) * 256
    }
}

proof fn lemma_csum_step_bound(data: Seq<u8>, i: int)
    requires
        0 <= i <= data.len(),
    ensures
        spec_csum_bytes(data, i) <= (data.len() - i) * 65535,
    decreases data.len() - i,
{
    if i >= data.len() {
    } else if i + 1 < data.len() {
        lemma_csum_step_bound(data, i + 2);
        let w = (data[i] as nat) * 256 + (data[i + 1] as nat);
        assert(w <= 65535);
    } else {
        assert((data[i] as nat) * 256 <= 65280);
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn swar_u64_sum_4be(x: u64) -> (res: u64)
    ensures
        ({
            let w0 = ((x >> 48u64) & 0xffffu64) as nat;
            let w1 = ((x >> 32u64) & 0xffffu64) as nat;
            let w2 = ((x >> 16u64) & 0xffffu64) as nat;
            let w3 = (x & 0xffffu64) as nat;
            let hi = (res >> 32u64) as nat;
            let lo = (res & 0xffff_ffffu64) as nat;
            hi == w0 + w1 && lo == w2 + w3 && hi <= 0x1_fffeu64 && lo <= 0x1_fffeu64
        }),
{
    let m: u64 = 0x0000_ffff_0000_ffffu64;
    let a = (x >> 16u64) & m;
    let b = x & m;
    proof {
        assert(a <= 0x0000_ffff_0000_ffffu64 && b <= 0x0000_ffff_0000_ffffu64) by (bit_vector)
            requires m == 0x0000_ffff_0000_ffffu64, a == ((x >> 16u64) & m), b == (x & m);
    }
    let r = a + b;
    proof {
        assert(
            ((r >> 32u64) == ((x >> 48u64) & 0xffffu64) + ((x >> 32u64) & 0xffffu64))
            && ((r & 0xffff_ffffu64) == ((x >> 16u64) & 0xffffu64) + (x & 0xffffu64))
            && ((r >> 32u64) <= 0x1_fffeu64)
            && ((r & 0xffff_ffffu64) <= 0x1_fffeu64)
        ) by (bit_vector)
            requires m == 0x0000_ffff_0000_ffffu64, a == ((x >> 16u64) & m), b == (x & m), r == a + b;
    }
    r
}

proof fn lemma_u64_be_csum_8(data: Seq<u8>, i: int, x: u64)
    requires
        0 <= i && i + 8 <= data.len(),
        x == (((data[i] as u64) << 56u64)
            | ((data[i + 1] as u64) << 48u64)
            | ((data[i + 2] as u64) << 40u64)
            | ((data[i + 3] as u64) << 32u64)
            | ((data[i + 4] as u64) << 24u64)
            | ((data[i + 5] as u64) << 16u64)
            | ((data[i + 6] as u64) << 8u64)
            | (data[i + 7] as u64)),
    ensures
        spec_csum_bytes(data, i) ==
            (((x >> 48u64) & 0xffffu64) as nat)
            + (((x >> 32u64) & 0xffffu64) as nat)
            + (((x >> 16u64) & 0xffffu64) as nat)
            + ((x & 0xffffu64) as nat)
            + spec_csum_bytes(data, i + 8),
{
    let b0 = data[i];
    let b1 = data[i + 1];
    let b2 = data[i + 2];
    let b3 = data[i + 3];
    let b4 = data[i + 4];
    let b5 = data[i + 5];
    let b6 = data[i + 6];
    let b7 = data[i + 7];
    assert(
        (((x >> 48u64) & 0xffffu64) as nat == (b0 as nat) * 256 + (b1 as nat))
        && (((x >> 32u64) & 0xffffu64) as nat == (b2 as nat) * 256 + (b3 as nat))
        && (((x >> 16u64) & 0xffffu64) as nat == (b4 as nat) * 256 + (b5 as nat))
        && ((x & 0xffffu64) as nat == (b6 as nat) * 256 + (b7 as nat))
    ) by (bit_vector)
        requires
            x == (((b0 as u64) << 56u64)
                | ((b1 as u64) << 48u64)
                | ((b2 as u64) << 40u64)
                | ((b3 as u64) << 32u64)
                | ((b4 as u64) << 24u64)
                | ((b5 as u64) << 16u64)
                | ((b6 as u64) << 8u64)
                | (b7 as u64));
    assert(spec_csum_bytes(data, i) == (b0 as nat) * 256 + (b1 as nat) + spec_csum_bytes(data, i + 2));
    assert(spec_csum_bytes(data, i + 2) == (b2 as nat) * 256 + (b3 as nat) + spec_csum_bytes(data, i + 4));
    assert(spec_csum_bytes(data, i + 4) == (b4 as nat) * 256 + (b5 as nat) + spec_csum_bytes(data, i + 6));
    assert(spec_csum_bytes(data, i + 6) == (b6 as nat) * 256 + (b7 as nat) + spec_csum_bytes(data, i + 8));
}

/// The Internet checksum over `data`, starting from `sum`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn csum_add(init_sum: u32, data: &[u8]) -> (res: u32)
    ensures
        (init_sum as nat) + spec_csum_bytes(data@, 0) <= 0xffff_ffffnat
            ==> (res as nat) == (init_sum as nat) + spec_csum_bytes(data@, 0),
{
    let mut sum: u32 = init_sum;
    let n = data.len();
    let mut i: usize = 0;
    while n - i >= 32
        invariant
            i <= n,
            n == data@.len(),
            (init_sum as nat) + spec_csum_bytes(data@, 0) <= 0xffff_ffffnat ==>
                (sum as nat) + spec_csum_bytes(data@, i as int) == (init_sum as nat) + spec_csum_bytes(data@, 0),
        decreases n - i,
    {
        let c = &data[i..i + 32];
        let x0 = vfs::vops::u64_from_be([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
        let x1 = vfs::vops::u64_from_be([c[8], c[9], c[10], c[11], c[12], c[13], c[14], c[15]]);
        let x2 = vfs::vops::u64_from_be([c[16], c[17], c[18], c[19], c[20], c[21], c[22], c[23]]);
        let x3 = vfs::vops::u64_from_be([c[24], c[25], c[26], c[27], c[28], c[29], c[30], c[31]]);
        let s0 = swar_u64_sum_4be(x0);
        let s1 = swar_u64_sum_4be(x1);
        let s2 = swar_u64_sum_4be(x2);
        let s3 = swar_u64_sum_4be(x3);
        proof {
            assert(s0 <= 0x0001_fffe_0001_fffeu64 && s1 <= 0x0001_fffe_0001_fffeu64
                && s2 <= 0x0001_fffe_0001_fffeu64 && s3 <= 0x0001_fffe_0001_fffeu64) by (bit_vector)
                requires
                    (s0 >> 32u64) <= 0x1_fffeu64, (s0 & 0xffff_ffffu64) <= 0x1_fffeu64,
                    (s1 >> 32u64) <= 0x1_fffeu64, (s1 & 0xffff_ffffu64) <= 0x1_fffeu64,
                    (s2 >> 32u64) <= 0x1_fffeu64, (s2 & 0xffff_ffffu64) <= 0x1_fffeu64,
                    (s3 >> 32u64) <= 0x1_fffeu64, (s3 & 0xffff_ffffu64) <= 0x1_fffeu64;
        }
        let s01 = s0 + s1;
        let s23 = s2 + s3;
        let s03 = s01 + s23;
        proof {
            lemma_u64_be_csum_8(data@, i as int, x0);
            lemma_u64_be_csum_8(data@, i as int + 8, x1);
            lemma_u64_be_csum_8(data@, i as int + 16, x2);
            lemma_u64_be_csum_8(data@, i as int + 24, x3);
            assert(
                ((s03 >> 32u64) == (s0 >> 32u64) + (s1 >> 32u64) + (s2 >> 32u64) + (s3 >> 32u64))
                && ((s03 & 0xffff_ffffu64) == (s0 & 0xffff_ffffu64) + (s1 & 0xffff_ffffu64) + (s2 & 0xffff_ffffu64) + (s3 & 0xffff_ffffu64))
                && ((s03 >> 32u64) + (s03 & 0xffff_ffffu64) <= 0x10_0000u64)
            ) by (bit_vector)
                requires
                    (s0 >> 32u64) <= 0x1_fffeu64, (s0 & 0xffff_ffffu64) <= 0x1_fffeu64,
                    (s1 >> 32u64) <= 0x1_fffeu64, (s1 & 0xffff_ffffu64) <= 0x1_fffeu64,
                    (s2 >> 32u64) <= 0x1_fffeu64, (s2 & 0xffff_ffffu64) <= 0x1_fffeu64,
                    (s3 >> 32u64) <= 0x1_fffeu64, (s3 & 0xffff_ffffu64) <= 0x1_fffeu64,
                    s01 == s0 + s1, s23 == s2 + s3, s03 == s01 + s23;
        }
        let d32 = ((s03 >> 32u64) + (s03 & 0xffff_ffffu64)) as u32;
        sum = sum.wrapping_add(d32);
        i = i + 32;
    }
    while n - i >= 8
        invariant
            i <= n,
            n == data@.len(),
            (init_sum as nat) + spec_csum_bytes(data@, 0) <= 0xffff_ffffnat ==>
                (sum as nat) + spec_csum_bytes(data@, i as int) == (init_sum as nat) + spec_csum_bytes(data@, 0),
        decreases n - i,
    {
        let c = &data[i..i + 8];
        let x0 = vfs::vops::u64_from_be([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
        let s0 = swar_u64_sum_4be(x0);
        proof {
            lemma_u64_be_csum_8(data@, i as int, x0);
        }
        let d32 = ((s0 >> 32u64) + (s0 & 0xffff_ffffu64)) as u32;
        sum = sum.wrapping_add(d32);
        i = i + 8;
    }
    while n - i >= 2
        invariant
            i <= n,
            n == data@.len(),
            (init_sum as nat) + spec_csum_bytes(data@, 0) <= 0xffff_ffffnat ==>
                (sum as nat) + spec_csum_bytes(data@, i as int) == (init_sum as nat) + spec_csum_bytes(data@, 0),
        decreases n - i,
    {
        let b0 = data[i];
        let b1 = data[i + 1];
        let word = ((b0 as u32) << 8) | (b1 as u32);
        proof {
            assert((((b0 as u32) << 8u32) | (b1 as u32)) as nat == (b0 as nat) * 256 + (b1 as nat))
                by (bit_vector)
                requires b0 <= 255u8, b1 <= 255u8;
        }
        sum = sum.wrapping_add(word);
        i = i + 2;
    }
    if i < n {
        let last = data[i];
        let tail = (last as u32) << 8;
        proof {
            assert(((last as u32) << 8u32) as nat == (last as nat) * 256)
                by (bit_vector)
                requires last <= 255u8;
        }
        sum = sum.wrapping_add(tail);
    }
    sum
}

pub closed spec fn spec_fold_step(s: nat) -> nat {
    (s / 65536) + (s % 65536)
}

pub open spec fn spec_csum_fold(sum: u32) -> u16 {
    let s1 = (sum as nat) / 65536 + (sum as nat) % 65536;
    let s2 = s1 / 65536 + s1 % 65536;
    !(s2 as u16)
}

proof fn lemma_fold_step_mod(s: nat)
    requires
        s > 0xffff,
        s <= 0xffff_ffff,
    ensures
        spec_fold_step(s) < s,
        spec_fold_step(s) <= 0x1_fffe,
        spec_fold_step(s) >= 1,
        (s as int - spec_fold_step(s) as int) % 0xffff == 0,
{
    let hi = s / 65536;
    let lo = s % 65536;
    assert(s == hi * 65536 + lo);
    assert(hi >= 1 && hi <= 0xffff);
    assert(lo <= 0xffff);
    assert(s - spec_fold_step(s) == hi * 0xffff);
    assert((hi * 0xffff) % 0xffff == 0) by (nonlinear_arith)
        requires hi >= 1;
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn csum_fold(orig: u32) -> (res: u16)
    ensures
        orig == 0u32 ==> res == 0xffffu16,
        orig > 0u32 ==> (((!(res) as u32) as int) >= 1 && ((!(res) as u32) as int) <= 0xffff && (((orig as int) - ((!(res) as u32) as int)) % 0xffff) == 0),
        (orig > 0u32 && (orig as int) % 0xffff == 0) <==> res == 0u16,
{
    let mut sum: u32 = orig;
    while (sum >> 16) != 0
        invariant
            orig == 0u32 ==> sum == 0u32,
            orig > 0u32 ==> (sum >= 1u32 && (((orig as int) - (sum as int)) % 0xffff) == 0),
        decreases sum,
    {
        let lo = sum & 0xffff;
        let hi = sum >> 16;
        proof {
            assert(lo == sum % 65536u32 && hi == sum / 65536u32) by (bit_vector)
                requires lo == (sum & 0xffffu32), hi == (sum >> 16u32);
            lemma_fold_step_mod(sum as nat);
            assert((((orig as int) - (sum as int)) % 0xffff) == 0 && (((sum as int) - ((lo + hi) as int)) % 0xffff) == 0
                ==> (((orig as int) - ((lo + hi) as int)) % 0xffff) == 0) by (nonlinear_arith);
        }
        sum = lo + hi;
    }
    proof {
        assert((sum >> 16u32) == 0u32 ==> sum <= 0xffffu32) by (bit_vector);
        if orig > 0u32 {
            assert(1 <= sum <= 0xffffu32);
        }
    }
    #[verifier::truncate]
    let s16 = sum as u16;
    let res = !s16;
    proof {
        assert((!res) == s16) by (bit_vector) requires res == !s16;
        if orig > 0u32 {
            if (orig as int) % 0xffff == 0 {
                assert((sum as int) % 0xffff == 0 && sum == 0xffffu32) by (nonlinear_arith)
                    requires
                        1u32 <= sum && sum <= 0xffffu32,
                        (orig as int) % 0xffff == 0,
                        (((orig as int) - (sum as int)) % 0xffff) == 0;
                assert(s16 == 0xffffu16);
                assert(res == 0u16) by (bit_vector) requires s16 == 0xffffu16, res == !s16;
            }
            if res == 0u16 {
                assert(s16 == 0xffffu16 && sum == 0xffffu32) by (bit_vector)
                    requires sum <= 0xffffu32, s16 == (sum as u16), (!s16) == 0u16;
                assert((orig as int) % 0xffff == 0) by (nonlinear_arith)
                    requires sum == 0xffffu32, (((orig as int) - (sum as int)) % 0xffff) == 0;
            }
        } else {
            assert(res == 0xffffu16) by (bit_vector) requires s16 == 0u16, res == !s16;
        }
    }
    res
}

/// Prove that adding the RFC 1071 checksum `c = csum_fold(sum)` back into `sum`
/// yields `csum_fold(sum + c as u32) == 0`.
pub fn check_rfc1071_roundtrip(sum: u32) -> (ok: bool)
    requires
        sum <= 0xffff_0000u32,
    ensures
        ok,
{
    let c = csum_fold(sum);
    let total = sum + (c as u32);
    proof {
        let f16 = !c;
        assert((c as u32) + (f16 as u32) == 0xffffu32) by (bit_vector)
            requires f16 == !c;
        let f = f16 as int;
        if sum == 0u32 {
            assert(total == 0xffffu32);
        } else {
            assert(total >= 1u32);
            assert((((sum as int) + (c as int)) % 0xffff) == 0) by (nonlinear_arith)
                requires
                    (((sum as int) - f) % 0xffff) == 0,
                    (c as int) + f == 0xffff;
        }
    }
    let check = csum_fold(total);
    check == 0u16
}

/// The TCP/UDP pseudo-header sum: IPv4's for a v4-mapped destination,
/// IPv6's (csum_ipv6_magic()) otherwise.
pub fn pseudo(src: Addr, dst: Addr, proto: u8, len: usize) -> (res: u32)
{
    if inet::is_v4(dst) {
        let s = inet::v4_of(src) as u64;
        let d = inet::v4_of(dst) as u64;
        let p = proto as u64;
        let l = len as u64;
        proof {
            assert((s >> 16u64) <= 0xffffu64 && (s & 0xffffu64) <= 0xffffu64) by (bit_vector)
                requires s <= 0xffff_ffffu64;
            assert((d >> 16u64) <= 0xffffu64 && (d & 0xffffu64) <= 0xffffu64) by (bit_vector)
                requires d <= 0xffff_ffffu64;
            assert((l >> 32u64) <= 0xffff_ffffu64 && (l & 0xffff_ffffu64) <= 0xffff_ffffu64) by (bit_vector);
        }
        let acc = (s >> 16) + (s & 0xffff) + (d >> 16) + (d & 0xffff) + p + (l >> 32) + (l & 0xffff_ffffu64);
        if l <= 0xffff_ffffu64 && acc <= 0xffff_ffffu64 {
            return acc as u32;
        }
        let b0 = acc & 0xffff;
        let b1 = (acc >> 16) & 0xffff;
        let b2 = (acc >> 32) & 0xffff;
        let b3 = acc >> 48;
        proof {
            assert(b0 <= 0xffffu64 && b1 <= 0xffffu64 && b2 <= 0xffffu64 && b3 <= 0xffffu64) by (bit_vector)
                requires b0 == (acc & 0xffffu64), b1 == ((acc >> 16u64) & 0xffffu64),
                         b2 == ((acc >> 32u64) & 0xffffu64), b3 == (acc >> 48u64);
        }
        let s1 = b0 + b1 + b2 + b3;
        proof {
            assert((s1 & 0xffffu64) <= 0xffffu64 && (s1 >> 16u64) <= 0xffffu64) by (bit_vector)
                requires s1 <= 4u64 * 0xffffu64;
        }
        let s2 = (s1 & 0xffff) + (s1 >> 16);
        return s2 as u32;
    }
    let mut sum: u32 = 0;
    let mut k: usize = 0;
    while k < 8
        invariant
            k <= 8,
            sum <= (k as u32) * 0x1_fffeu32,
        decreases 8 - k,
    {
        let sh = ((7 - k) * 16) as u128;
        let ws128 = (src >> sh) & 0xffffu128;
        let wd128 = (dst >> sh) & 0xffffu128;
        proof {
            assert(ws128 <= 0xffffu128 && wd128 <= 0xffffu128) by (bit_vector)
                requires ws128 == ((src >> sh) & 0xffffu128), wd128 == ((dst >> sh) & 0xffffu128);
        }
        let ws = ws128 as u32;
        let wd = wd128 as u32;
        sum = sum + ws + wd;
        k = k + 1;
    }
    #[verifier::truncate]
    let len32 = len as u32;
    proof {
        assert((len32 >> 16u32) <= 0xffffu32 && (len32 & 0xffffu32) <= 0xffffu32) by (bit_vector);
    }
    sum + (len32 >> 16) + (len32 & 0xffff) + (proto as u32)
}

pub fn parse_eth_type(f: &[u8]) -> (res: Option<u16>)
    ensures
        res.is_some() <==> f@.len() >= ETH_HLEN,
        res.is_some() ==> res.unwrap() == spec_ip_be16(f@[12], f@[13]),
{
    if f.len() < ETH_HLEN {
        return None;
    }
    Some(ip_be16(f, 12))
}

pub fn strip_vlan_tag(f: &[u8]) -> (res: Option<(u16, u16, Vec<u8>)>)
    ensures
        res.is_some() <==> ({
            f@.len() >= 18 && ({
                let et = spec_ip_be16(f@[12], f@[13]);
                et == ETH_P_8021Q || et == ETH_P_8021AD
            })
        }),
        res.is_some() ==> ({
            let (et, vid, u) = res.unwrap();
            (et == ETH_P_8021Q || et == ETH_P_8021AD)
                && vid <= 0x0fffu16
                && u@.len() == f@.len() - 4
                && u@.len() >= ETH_HLEN
                && u@.subrange(0, 12) =~= f@.subrange(0, 12)
                && u@.subrange(12, u@.len() as int) =~= f@.subrange(16, f@.len() as int)
        }),
{
    if f.len() < 18 {
        return None;
    }
    let et = ip_be16(f, 12);
    if et != ETH_P_8021Q && et != ETH_P_8021AD {
        return None;
    }
    let vid = ip_be16(f, 14) & 0x0fff;
    proof {
        let _x = spec_ip_be16(f@[14], f@[15]);
        assert((_x & 0x0fffu16) <= 0x0fffu16) by (bit_vector);
    }
    let mut untagged = Vec::with_capacity(f.len() - 4);
    let mut j: usize = 0;
    while j < 12
        invariant
            j <= 12,
            f@.len() >= 18,
            untagged@.len() == j,
            forall|m: int| 0 <= m < j ==> untagged@[m] == f@[m],
        decreases 12 - j,
    {
        untagged.push(f[j]);
        j = j + 1;
    }
    let mut k: usize = 16;
    while k < f.len()
        invariant
            16 <= k <= f@.len(),
            untagged@.len() == 12 + (k - 16),
            forall|m: int| 0 <= m < 12 ==> untagged@[m] == f@[m],
            forall|m: int| 16 <= m < k ==> untagged@[12 + (m - 16)] == f@[m],
        decreases f@.len() - k,
    {
        untagged.push(f[k]);
        k = k + 1;
    }
    proof {
        assert(untagged@.subrange(0, 12) =~= f@.subrange(0, 12));
        assert(untagged@.subrange(12, untagged@.len() as int) =~= f@.subrange(16, f@.len() as int));
    }
    Some((et, vid, untagged))
}

pub fn push_vlan_tag(f: &[u8], proto: u16, vid: u16) -> (res: Option<Vec<u8>>)
    ensures
        res.is_some() <==> (f@.len() >= ETH_HLEN && f@.len() <= usize::MAX - 4),
        res.is_some() ==> ({
            let t = res.unwrap();
            t@.len() == f@.len() + 4
                && t@.len() >= 18
                && spec_ip_be16(t@[12], t@[13]) == proto
                && (spec_ip_be16(t@[14], t@[15]) & 0x0fffu16) == (vid & 0x0fffu16)
                && t@.subrange(0, 12) =~= f@.subrange(0, 12)
                && t@.subrange(16, t@.len() as int) =~= f@.subrange(12, f@.len() as int)
        }),
{
    let n = f.len();
    if n < ETH_HLEN || n > usize::MAX - 4 {
        return None;
    }
    let v_tag = vid & 0x0fff;
    #[verifier::truncate] let p0 = (proto >> 8) as u8;
    #[verifier::truncate] let p1 = (proto & 0xff) as u8;
    #[verifier::truncate] let v0 = (v_tag >> 8) as u8;
    #[verifier::truncate] let v1 = (v_tag & 0xff) as u8;
    let mut tagged = Vec::with_capacity(n + 4);
    let mut j: usize = 0;
    while j < 12
        invariant
            j <= 12,
            n >= 14,
            n == f@.len(),
            tagged@.len() == j,
            forall|m: int| 0 <= m < j ==> tagged@[m] == f@[m],
        decreases 12 - j,
    {
        tagged.push(f[j]);
        j = j + 1;
    }
    tagged.push(p0);
    tagged.push(p1);
    tagged.push(v0);
    tagged.push(v1);
    let mut k: usize = 12;
    while k < n
        invariant
            12 <= k <= n,
            n == f@.len(),
            tagged@.len() == 16 + (k - 12),
            forall|m: int| 0 <= m < 12 ==> tagged@[m] == f@[m],
            tagged@[12] == p0 && tagged@[13] == p1 && tagged@[14] == v0 && tagged@[15] == v1,
            forall|m: int| 12 <= m < k ==> tagged@[16 + (m - 12)] == f@[m],
        decreases n - k,
    {
        tagged.push(f[k]);
        k = k + 1;
    }
    proof {
        assert(spec_ip_be16(p0, p1) == proto) by (bit_vector)
            requires p0 == ((proto >> 8u16) as u8), p1 == ((proto & 0xffu16) as u8);
        assert(spec_ip_be16(v0, v1) == v_tag) by (bit_vector)
            requires v0 == ((v_tag >> 8u16) as u8), v1 == ((v_tag & 0xffu16) as u8);
        assert((v_tag & 0x0fffu16) == (vid & 0x0fffu16)) by (bit_vector)
            requires v_tag == (vid & 0x0fffu16);
        assert(tagged@.subrange(0, 12) =~= f@.subrange(0, 12));
        assert(tagged@.subrange(16, tagged@.len() as int) =~= f@.subrange(12, f@.len() as int));
    }
    Some(tagged)
}

pub fn loop_frame(p: &[u8]) -> (res: Vec<u8>)
    requires
        p@.len() <= usize::MAX - ETH_HLEN,
    ensures
        res@.len() == ETH_HLEN + p@.len(),
        res@.len() >= ETH_HLEN,
        spec_ip_be16(res@[12], res@[13]) == ETH_P_IP || spec_ip_be16(res@[12], res@[13]) == ETH_P_IPV6,
        res@.subrange(ETH_HLEN as int, res@.len() as int) =~= p@,
{
    let n = p.len();
    let is_v6 = n > 0 && (p[0] >> 4) == 6;
    let ty: u16 = if is_v6 { ETH_P_IPV6 } else { ETH_P_IP };
    #[verifier::truncate] let t0 = (ty >> 8) as u8;
    #[verifier::truncate] let t1 = (ty & 0xff) as u8;
    let mut f = Vec::with_capacity(ETH_HLEN + n);
    let mut z: usize = 0;
    while z < 12
        invariant
            z <= 12,
            f@.len() == z,
        decreases 12 - z,
    {
        f.push(0u8);
        z = z + 1;
    }
    f.push(t0);
    f.push(t1);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == p@.len(),
            f@.len() == 14 + k,
            f@[12] == t0 && f@[13] == t1,
            forall|m: int| 0 <= m < k ==> f@[14 + m] == p@[m],
        decreases n - k,
    {
        f.push(p[k]);
        k = k + 1;
    }
    proof {
        assert(spec_ip_be16(t0, t1) == ty) by (bit_vector)
            requires t0 == ((ty >> 8u16) as u8), t1 == ((ty & 0xffu16) as u8);
        assert(f@.subrange(14, f@.len() as int) =~= p@);
    }
    f
}

pub open spec fn spec_eth_pad_rem(len: nat) -> int {
    if len < 60 { 60 - len } else { 0 }
}

pub fn eth_frame_bytes(dst: [u8; 6], src: [u8; 6], ethertype: u16, payload: &[u8]) -> (res: Vec<u8>)
    requires
        payload@.len() <= usize::MAX - 60usize,
    ensures
        res@.len() >= 60,
        res@.len() == (if ETH_HLEN + payload@.len() < 60 { 60 } else { ETH_HLEN + payload@.len() }),
        spec_ip_be16(res@[12], res@[13]) == ethertype,
{
    let n = payload.len();
    let total = if ETH_HLEN + n < 60 { 60 } else { ETH_HLEN + n };
    let mut f = Vec::with_capacity(total);
    let mut j: usize = 0;
    while j < 6
        invariant
            j <= 6,
            f@.len() == j,
        decreases 6 - j,
    {
        f.push(dst[j]);
        j = j + 1;
    }
    j = 0;
    while j < 6
        invariant
            j <= 6,
            f@.len() == 6 + j,
        decreases 6 - j,
    {
        f.push(src[j]);
        j = j + 1;
    }
    #[verifier::truncate] let e0 = (ethertype >> 8) as u8;
    #[verifier::truncate] let e1 = (ethertype & 0xff) as u8;
    f.push(e0);
    f.push(e1);
    vfs::vops::vec_extend_from_slice(&mut f, payload);
    while f.len() < 60
        invariant
            f@.len() >= 14 + n,
            f@[12] == e0 && f@[13] == e1,
            14 + n < 60 ==> f@.len() <= 60,
            14 + n >= 60 ==> f@.len() == 14 + n,
        decreases spec_eth_pad_rem(f@.len()),
    {
        f.push(0u8);
    }
    proof {
        assert(spec_ip_be16(e0, e1) == ethertype) by (bit_vector)
            requires e0 == ((ethertype >> 8u16) as u8), e1 == ((ethertype & 0xffu16) as u8);
    }
    f
}

#[derive(Clone, Copy)]
pub struct Ipv4Hdr {
    pub ihl: usize,
    pub tot_len: usize,
    pub id: u16,
    pub frag: u16,
    pub ttl: u8,
    pub proto: u8,
    pub src: u32,
    pub dst: u32,
}

pub fn parse_ipv4_hdr(p: &[u8]) -> (res: Option<Ipv4Hdr>)
    ensures
        res.is_some() ==> ({
            let h = res.unwrap();
            p@.len() >= 20
                && (p@[0] >> 4u8) == 4u8
                && h.ihl >= 20
                && h.ihl <= 60
                && h.ihl % 4 == 0
                && h.ihl <= h.tot_len
                && h.tot_len <= p@.len()
                && h.tot_len <= 65535
        }),
{
    let n = p.len();
    if n < 20 {
        return None;
    }
    if (p[0] >> 4) != 4 {
        return None;
    }
    let b0 = p[0];
    proof {
        assert((b0 & 15u8) <= 15u8) by (bit_vector);
    }
    let ihl = ((b0 & 15) as usize) * 4;
    let tot = ip_be16(p, 2) as usize;
    if ihl < 20 || tot < ihl || tot > n {
        return None;
    }
    let id = ip_be16(p, 4);
    let frag = ip_be16(p, 6);
    let ttl = p[8];
    let proto = p[9];
    let src = ip_be32(p, 12);
    let dst = ip_be32(p, 16);
    Some(Ipv4Hdr { ihl, tot_len: tot, id, frag, ttl, proto, src, dst })
}

pub fn build_ipv4_pkt(
    tos: u8,
    id: u16,
    frag_val: u16,
    ttl: u8,
    proto: u8,
    src: u32,
    dst: u32,
    payload: &[u8],
) -> (res: Vec<u8>)
    requires
        20 + payload@.len() <= 65535,
    ensures
        res@.len() == 20 + payload@.len(),
        res@.len() <= 65535,
        res@[0] == 0x45u8,
        res@[9] == proto,
        spec_ip_be16(res@[2], res@[3]) == (20 + payload@.len()) as u16,
        res@.subrange(20, res@.len() as int) =~= payload@,
{
    let n = payload.len();
    let tot = (20 + n) as u16;
    #[verifier::truncate] let t0 = (tot >> 8) as u8;
    #[verifier::truncate] let t1 = (tot & 0xff) as u8;
    #[verifier::truncate] let id0 = (id >> 8) as u8;
    #[verifier::truncate] let id1 = (id & 0xff) as u8;
    #[verifier::truncate] let f0 = (frag_val >> 8) as u8;
    #[verifier::truncate] let f1 = (frag_val & 0xff) as u8;
    #[verifier::truncate] let s0 = (src >> 24) as u8;
    #[verifier::truncate] let s1 = ((src >> 16) & 0xff) as u8;
    #[verifier::truncate] let s2 = ((src >> 8) & 0xff) as u8;
    #[verifier::truncate] let s3 = (src & 0xff) as u8;
    #[verifier::truncate] let d0 = (dst >> 24) as u8;
    #[verifier::truncate] let d1 = ((dst >> 16) & 0xff) as u8;
    #[verifier::truncate] let d2 = ((dst >> 8) & 0xff) as u8;
    #[verifier::truncate] let d3 = (dst & 0xff) as u8;
    let mut p = Vec::with_capacity(20 + n);
    p.push(0x45); p.push(tos); p.push(t0); p.push(t1);
    p.push(id0); p.push(id1); p.push(f0); p.push(f1);
    p.push(ttl); p.push(proto); p.push(0); p.push(0);
    p.push(s0); p.push(s1); p.push(s2); p.push(s3);
    p.push(d0); p.push(d1); p.push(d2); p.push(d3);
    let sum = csum_add(0, &p);
    let c = csum_fold(sum);
    #[verifier::truncate] let c0 = (c >> 8) as u8;
    #[verifier::truncate] let c1 = (c & 0xff) as u8;
    p[10] = c0;
    p[11] = c1;
    vfs::vops::vec_extend_from_slice(&mut p, payload);
    proof {
        assert(spec_ip_be16(t0, t1) == tot) by (bit_vector)
            requires t0 == ((tot >> 8u16) as u8), t1 == ((tot & 0xffu16) as u8);
        assert(p@.subrange(20, p@.len() as int) =~= payload@);
    }
    p
}

pub fn ipv4_frag_step(off: usize, max_frag: usize, total_len: usize) -> (res: (usize, u16))
    requires
        off < total_len,
        total_len <= 65535,
        max_frag >= 8,
        off % 8 == 0,
        max_frag % 8 == 0,
    ensures
        ({
            let (end, frag_val) = res;
            off < end && end <= total_len
                && (end < total_len ==> end % 8 == 0)
                && (((frag_val & 0x1fffu16) as usize) == off / 8)
        }),
{
    let rem = total_len - off;
    let step = if max_frag < rem { max_frag } else { rem };
    let end = off + step;
    let more = end < total_len;
    #[verifier::truncate]
    let off8 = (off / 8) as u16;
    let frag_val = off8 | if more { 0x2000u16 } else { 0u16 };
    proof {
        assert((off / 8) <= 0x1fff);
        assert((((off8) | if more { 0x2000u16 } else { 0u16 }) & 0x1fffu16) == off8) by (bit_vector)
            requires off8 <= 0x1fffu16;
        if end < total_len {
            assert(end == off + max_frag);
            assert((off + max_frag) % 8 == 0) by (nonlinear_arith)
                requires off % 8 == 0, max_frag % 8 == 0;
        }
    }
    (end, frag_val)
}

pub fn frag_piece_bounds(o: usize, d_len: usize, total: usize) -> (res: Option<(usize, usize)>)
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

pub fn parse_icmp_quoted_ports(q: &[u8]) -> (res: Option<(usize, u32, u16, u16, u8)>)
    ensures
        res.is_some() ==> ({
            let (ihl, qdst, _sp, _dp, _proto) = res.unwrap();
            q@.len() >= 24 && ihl >= 20 && ihl + 4 <= q@.len() && (q@[0] >> 4u8) == 4u8
        }),
{
    let n = q.len();
    if n < 20 || (q[0] >> 4) != 4 {
        return None;
    }
    let ihl = ((q[0] & 15) as usize) * 4;
    if ihl < 20 || ihl > n || n - ihl < 4 {
        return None;
    }
    let qdst = ip_be32(q, 16);
    let sport = ip_be16(q, ihl);
    let dport = ip_be16(q, ihl + 2);
    let proto = q[9];
    Some((ihl, qdst, sport, dport, proto))
}

fn clone_bytes(s: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == s@.len(),
        out@ =~= s@,
{
    let mut v = Vec::with_capacity(s.len());
    v.extend_from_slice(s);
    v
}

fn ip_be128(b: &[u8], off: usize) -> u128
    requires
        off <= usize::MAX - 16,
        off + 16 <= b@.len(),
{
    let mut acc: u128 = 0;
    let mut k: usize = 0;
    while k < 16
        invariant
            0 <= k <= 16,
            off <= usize::MAX - 16,
            off + 16 <= b@.len(),
        decreases 16 - k,
    {
        acc = (acc << 8) | (b[off + k] as u128);
        k += 1;
    }
    acc
}

fn ip_put_be16(v: &mut Vec<u8>, off: usize, val: u16)
    requires
        off <= usize::MAX - 2,
        off + 2 <= old(v)@.len(),
    ensures
        final(v)@.len() == old(v)@.len(),
{
    #[verifier::truncate]
    let hi = (val >> 8) as u8;
    #[verifier::truncate]
    let lo = (val & 0xff) as u8;
    v[off] = hi;
    v[off + 1] = lo;
}

fn ip_put_be32(v: &mut Vec<u8>, off: usize, val: u32)
    requires
        off <= usize::MAX - 4,
        off + 4 <= old(v)@.len(),
    ensures
        final(v)@.len() == old(v)@.len(),
{
    #[verifier::truncate]
    let b0 = (val >> 24) as u8;
    #[verifier::truncate]
    let b1 = ((val >> 16) & 0xff) as u8;
    #[verifier::truncate]
    let b2 = ((val >> 8) & 0xff) as u8;
    #[verifier::truncate]
    let b3 = (val & 0xff) as u8;
    v[off] = b0;
    v[off + 1] = b1;
    v[off + 2] = b2;
    v[off + 3] = b3;
}

/// Software GSO segmentation for an Ethernet+IPv4+TCP frame into segments of at most `mss` TCP payload bytes.
pub fn gso_segment_tcp4(frame: &[u8], mss: usize) -> Vec<Vec<u8>> {
    if mss == 0 || frame.len() < 54 || frame[12] != 0x08 || frame[13] != 0x00 {
        return alloc::vec![clone_bytes(frame)];
    }
    let ip = &frame[14..];
    let Some(h) = parse_ipv4_hdr(ip) else {
        return alloc::vec![clone_bytes(frame)];
    };
    if h.proto != PROTO_TCP || h.ihl + 20 > h.tot_len || h.tot_len > ip.len() {
        return alloc::vec![clone_bytes(frame)];
    }
    let tcp_off = 14 + h.ihl;
    let doff = ((frame[tcp_off + 12] >> 4) as usize) * 4;
    if doff < 20 || doff > 60 || h.ihl > 60 || h.ihl + doff > h.tot_len || h.tot_len > (u16::MAX as usize) {
        return alloc::vec![clone_bytes(frame)];
    }
    let hdr_total = tcp_off + doff;
    let payload_len = (14 + h.tot_len) - hdr_total;
    if payload_len <= mss {
        return alloc::vec![clone_bytes(frame)];
    }
    let base_seq = ip_be32(frame, tcp_off + 4);
    let base_flags = frame[tcp_off + 13];
    let mut out = Vec::new();
    let mut off: usize = 0;
    let mut chunk_idx: u16 = 0;
    while off < payload_len
        invariant
            0 <= off <= payload_len <= 65535,
            20 <= h.ihl <= 60,
            20 <= doff <= 60,
            tcp_off == 14 + h.ihl,
            hdr_total == tcp_off + doff <= 134,
            hdr_total + payload_len <= frame@.len(),
            mss > 0,
        decreases payload_len - off,
    {
        let rem = payload_len - off;
        let step = if rem < mss { rem } else { mss };
        let is_last = off + step == payload_len;
        let seg_ip_len = h.ihl + doff + step;
        if seg_ip_len > (u16::MAX as usize) {
            break;
        }
        let mut seg = Vec::with_capacity(14 + seg_ip_len);
        seg.extend_from_slice(&frame[..hdr_total]);
        seg.extend_from_slice(&frame[hdr_total + off..hdr_total + off + step]);
        ip_put_be16(&mut seg, 14 + 2, seg_ip_len as u16);
        ip_put_be16(&mut seg, 14 + 4, h.id.wrapping_add(chunk_idx));
        ip_put_be16(&mut seg, 14 + 10, 0);
        let ip_c = csum_fold(csum_add(0, &seg[14..14 + h.ihl]));
        ip_put_be16(&mut seg, 14 + 10, ip_c);
        ip_put_be32(&mut seg, tcp_off + 4, base_seq.wrapping_add(off as u32));
        if !is_last {
            seg[tcp_off + 13] = base_flags & !0x09u8; // clear FIN and PSH on non-final slices
        }
        ip_put_be16(&mut seg, tcp_off + 16, 0);
        let psum = pseudo(inet::v4(h.src), inet::v4(h.dst), PROTO_TCP, doff + step);
        let tcp_c = csum_fold(csum_add(psum, &seg[tcp_off..14 + seg_ip_len]));
        ip_put_be16(&mut seg, tcp_off + 16, tcp_c);
        out.push(seg);
        off += step;
        chunk_idx = chunk_idx.wrapping_add(1);
    }
    if out.is_empty() { alloc::vec![clone_bytes(frame)] } else { out }
}

/// Software GSO segmentation for an Ethernet+IPv6+TCP frame into segments of at most `mss` TCP payload bytes.
pub fn gso_segment_tcp6(frame: &[u8], mss: usize) -> Vec<Vec<u8>> {
    if mss == 0 || frame.len() < 74 || frame[12] != 0x86 || frame[13] != 0xdd {
        return alloc::vec![clone_bytes(frame)];
    }
    let ip = &frame[14..];
    if (ip[0] >> 4) != 6 || ip[6] != PROTO_TCP {
        return alloc::vec![clone_bytes(frame)];
    }
    let plen = ip_be16(ip, 4) as usize;
    if 40 + plen > ip.len() || plen < 20 || plen > (u16::MAX as usize) {
        return alloc::vec![clone_bytes(frame)];
    }
    let tcp_off = 14 + 40;
    let doff = ((frame[tcp_off + 12] >> 4) as usize) * 4;
    if doff < 20 || doff > 60 || doff > plen {
        return alloc::vec![clone_bytes(frame)];
    }
    let hdr_total = tcp_off + doff;
    let payload_len = plen - doff;
    if payload_len <= mss {
        return alloc::vec![clone_bytes(frame)];
    }
    let src6 = ip_be128(ip, 8);
    let dst6 = ip_be128(ip, 24);
    let base_seq = ip_be32(frame, tcp_off + 4);
    let base_flags = frame[tcp_off + 13];
    let mut out = Vec::new();
    let mut off: usize = 0;
    while off < payload_len
        invariant
            0 <= off <= payload_len <= 65535,
            20 <= doff <= 60,
            tcp_off == 54,
            hdr_total == tcp_off + doff <= 114,
            hdr_total + payload_len <= frame@.len(),
            mss > 0,
        decreases payload_len - off,
    {
        let rem = payload_len - off;
        let step = if rem < mss { rem } else { mss };
        let is_last = off + step == payload_len;
        let seg_plen = doff + step;
        if seg_plen > (u16::MAX as usize) {
            break;
        }
        let mut seg = Vec::with_capacity(hdr_total + step);
        seg.extend_from_slice(&frame[..hdr_total]);
        seg.extend_from_slice(&frame[hdr_total + off..hdr_total + off + step]);
        ip_put_be16(&mut seg, 14 + 4, seg_plen as u16);
        ip_put_be32(&mut seg, tcp_off + 4, base_seq.wrapping_add(off as u32));
        if !is_last {
            seg[tcp_off + 13] = base_flags & !0x09u8;
        }
        ip_put_be16(&mut seg, tcp_off + 16, 0);
        let psum = pseudo(src6, dst6, PROTO_TCP, seg_plen);
        let tcp_c = csum_fold(csum_add(psum, &seg[tcp_off..hdr_total + step]));
        ip_put_be16(&mut seg, tcp_off + 16, tcp_c);
        out.push(seg);
        off += step;
    }
    if out.is_empty() { alloc::vec![clone_bytes(frame)] } else { out }
}

/// Software GRO coalescing: merges two contiguous in-order IPv4 TCP Ethernet frames up to `max_len`.
pub fn gro_merge_eth(pkt_a: &[u8], pkt_b: &[u8], max_len: usize) -> Option<Vec<u8>> {
    if pkt_a.len() < 54 || pkt_b.len() < 54 {
        return None;
    }
    if pkt_a[12] != 0x08 || pkt_a[13] != 0x00 || pkt_b[12] != 0x08 || pkt_b[13] != 0x00 {
        return None;
    }
    let ha = parse_ipv4_hdr(&pkt_a[14..])?;
    let hb = parse_ipv4_hdr(&pkt_b[14..])?;
    if ha.ihl != 20 || hb.ihl != 20 || ha.proto != PROTO_TCP || hb.proto != PROTO_TCP {
        return None;
    }
    if (ha.frag & 0x3fff) != 0 || (hb.frag & 0x3fff) != 0 {
        return None;
    }
    if ha.src != hb.src || ha.dst != hb.dst || pkt_a[15] != pkt_b[15] || ha.ttl != hb.ttl {
        return None;
    }
    if ha.tot_len > (u16::MAX as usize) || hb.tot_len > (u16::MAX as usize) {
        return None;
    }
    if 14 + ha.tot_len > pkt_a.len() || 14 + hb.tot_len > pkt_b.len() {
        return None;
    }
    let tcpoff = 34usize;
    let da = ((pkt_a[tcpoff + 12] >> 4) as usize) * 4;
    let db = ((pkt_b[tcpoff + 12] >> 4) as usize) * 4;
    if da < 20 || da > 60 || db != da || 20 + da > ha.tot_len || 20 + db > hb.tot_len {
        return None;
    }
    let fa = pkt_a[tcpoff + 13];
    let fb = pkt_b[tcpoff + 13];
    // Do not coalesce SYN, RST, or FIN segments on the left, nor SYN/RST on the right.
    if (fa & 0x07) != 0 || (fb & 0x06) != 0 {
        return None;
    }
    if ip_be16(pkt_a, tcpoff) != ip_be16(pkt_b, tcpoff)
        || ip_be16(pkt_a, tcpoff + 2) != ip_be16(pkt_b, tcpoff + 2)
    {
        return None;
    }
    let pay_a = ha.tot_len - 20 - da;
    let pay_b = hb.tot_len - 20 - db;
    if pay_a == 0 || pay_b == 0 {
        return None;
    }
    let seq_a = ip_be32(pkt_a, tcpoff + 4);
    let seq_b = ip_be32(pkt_b, tcpoff + 4);
    if seq_a.wrapping_add(pay_a as u32) != seq_b {
        return None;
    }
    if pay_b > (u16::MAX as usize) - ha.tot_len || 14 + ha.tot_len + pay_b > max_len {
        return None;
    }
    let new_tot = ha.tot_len + pay_b;
    let mut merged = Vec::with_capacity(14 + new_tot);
    merged.extend_from_slice(&pkt_a[..14 + ha.tot_len]);
    merged.extend_from_slice(&pkt_b[tcpoff + db..14 + hb.tot_len]);
    ip_put_be16(&mut merged, 14 + 2, new_tot as u16);
    ip_put_be16(&mut merged, 14 + 10, 0);
    let ipc = csum_fold(csum_add(0, &merged[14..34]));
    ip_put_be16(&mut merged, 14 + 10, ipc);
    merged[tcpoff + 13] = fa | (fb & 0x19); // carry ACK/PSH/FIN from tail
    ip_put_be32(&mut merged, tcpoff + 8, ip_be32(pkt_b, tcpoff + 8));
    ip_put_be16(&mut merged, tcpoff + 14, ip_be16(pkt_b, tcpoff + 14));
    ip_put_be16(&mut merged, tcpoff + 16, 0);
    let psum = pseudo(inet::v4(ha.src), inet::v4(ha.dst), PROTO_TCP, new_tot - 20);
    let tcpc = csum_fold(csum_add(psum, &merged[tcpoff..14 + new_tot]));
    ip_put_be16(&mut merged, tcpoff + 16, tcpc);
    Some(merged)
}

// ---- Tunnels (IPIP / SIT / GRE), IGMPv3, NUD & PMTU helpers ---------------------------

pub fn build_gre_hdr(okey: u32, flags: u16, inner_ethertype: u16) -> Vec<u8> {
    let has_key = (flags & 0x2000) != 0;
    let mut out = Vec::with_capacity(if has_key { 8 } else { 4 });
    let wf = if has_key { 0x2000u16 } else { 0u16 };
    out.push((wf >> 8) as u8);
    out.push((wf & 0xff) as u8);
    out.push((inner_ethertype >> 8) as u8);
    out.push((inner_ethertype & 0xff) as u8);
    if has_key {
        out.push((okey >> 24) as u8);
        out.push(((okey >> 16) & 0xff) as u8);
        out.push(((okey >> 8) & 0xff) as u8);
        out.push((okey & 0xff) as u8);
    }
    out
}

pub fn parse_gre_hdr(pkt: &[u8]) -> Option<(u16, u32, usize)> {
    if pkt.len() < 4 {
        return None;
    }
    let flags = ip_be16(pkt, 0);
    // Reject unsupported routing/version flags (`flags & 0x0ff7` aside from C/K/S)
    if (flags & 0x0007) != 0 || (flags & 0x4000) != 0 {
        return None;
    }
    let et = ip_be16(pkt, 2);
    let mut off: usize = 4;
    if (flags & 0x8000) != 0 {
        if off + 4 > pkt.len() {
            return None;
        }
        if csum_fold(csum_add(0, pkt)) != 0 {
            return None;
        }
        off += 4;
    }
    let mut key: u32 = 0;
    if (flags & 0x2000) != 0 {
        if off + 4 > pkt.len() {
            return None;
        }
        key = ip_be32(pkt, off);
        off += 4;
    }
    if (flags & 0x1000) != 0 {
        if off + 4 > pkt.len() {
            return None;
        }
        off += 4;
    }
    Some((et, key, off))
}

pub fn build_igmpv3_report(group: u32, rec_type: u8, srcs: &[u32]) -> Vec<u8> {
    let nsrc: usize = if srcs.len() > 64 { 64 } else { srcs.len() };
    let mut m = Vec::with_capacity(16 + nsrc * 4);
    m.push(0x22u8); // IGMPv3 Membership Report
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(0u8);
    m.push(1u8); // 1 group record
    m.push(rec_type);
    m.push(0u8); // aux data len
    m.push(0u8);
    #[verifier::truncate]
    let ns_lo = nsrc as u8;
    m.push(ns_lo);
    m.push((group >> 24) as u8);
    m.push(((group >> 16) & 0xff) as u8);
    m.push(((group >> 8) & 0xff) as u8);
    m.push((group & 0xff) as u8);
    let mut i: usize = 0;
    while i < nsrc
        invariant
            0 <= i <= nsrc <= srcs@.len(),
            nsrc <= 64,
            m@.len() == 16 + i * 4,
        decreases nsrc - i,
    {
        let s = srcs[i];
        m.push((s >> 24) as u8);
        m.push(((s >> 16) & 0xff) as u8);
        m.push(((s >> 8) & 0xff) as u8);
        m.push((s & 0xff) as u8);
        i += 1;
    }
    let c = csum_fold(csum_add(0, &m));
    m[2] = (c >> 8) as u8;
    m[3] = (c & 0xff) as u8;
    m
}

pub fn parse_igmp_query(pkt: &[u8]) -> Option<(u32, u8)> {
    if pkt.len() < 8 || pkt[0] != 0x11 || csum_fold(csum_add(0, pkt)) != 0 {
        return None;
    }
    let grp = ip_be32(pkt, 4);
    let qqi = if pkt.len() >= 12 { pkt[11] } else { 125 };
    Some((grp, qqi))
}

pub fn nud_is_valid(state: u16) -> bool {
    (state & (NUD_REACHABLE | NUD_STALE | NUD_DELAY | NUD_PROBE | NUD_PERMANENT)) != 0
}

pub fn nud_on_send(state: u16, now_ns: u64, delay_probe_ns: u64) -> (u16, u64) {
    if state == NUD_STALE {
        let next = if now_ns <= u64::MAX - delay_probe_ns { now_ns + delay_probe_ns } else { u64::MAX };
        (NUD_DELAY, next)
    } else {
        (state, 0)
    }
}

/// Returns `(new_state, new_tries, new_next, action)`: 0=none, 1=solicit, 2=failed_unreach, 3=gc_remove.
pub fn nud_on_timer(
    state: u16,
    tries: u8,
    now_ns: u64,
    retrans_ns: u64,
    gc_stale_ns: u64,
) -> (u16, u8, u64, u8) {
    if (state & (NUD_PERMANENT | NUD_NOARP)) != 0 {
        return (state, tries, now_ns, 0);
    }
    let next_retrans = if now_ns <= u64::MAX - retrans_ns { now_ns + retrans_ns } else { u64::MAX };
    let next_stale = if now_ns <= u64::MAX - gc_stale_ns { now_ns + gc_stale_ns } else { u64::MAX };
    if state == NUD_INCOMPLETE {
        if tries < 3 {
            return (NUD_INCOMPLETE, tries + 1, next_retrans, 1);
        }
        let fail_keep = if now_ns <= u64::MAX - 5_000_000_000u64 { now_ns + 5_000_000_000u64 } else { u64::MAX };
        return (NUD_FAILED, tries, fail_keep, 2);
    }
    if state == NUD_REACHABLE {
        return (NUD_STALE, 0, next_stale, 0);
    }
    if state == NUD_STALE {
        return (NUD_STALE, 0, now_ns, 3);
    }
    if state == NUD_DELAY {
        return (NUD_PROBE, 1, next_retrans, 1);
    }
    if state == NUD_PROBE {
        if tries < 3 {
            return (NUD_PROBE, tries + 1, next_retrans, 1);
        }
        let fail_keep = if now_ns <= u64::MAX - 5_000_000_000u64 { now_ns + 5_000_000_000u64 } else { u64::MAX };
        return (NUD_FAILED, tries, fail_keep, 2);
    }
    if state == NUD_FAILED {
        return (NUD_FAILED, tries, now_ns, 3);
    }
    (state, tries, now_ns, 0)
}

pub fn pmtu_effective(base_mtu: u32, cached_mtu: u32, min_mtu: u32) -> u32 {
    let m = if cached_mtu > 0 && cached_mtu < base_mtu { cached_mtu } else { base_mtu };
    if m < min_mtu { min_mtu } else { m }
}

pub fn xorshift64_step(rng: u64, now: u64) -> u64 {
    let mut x = rng ^ now.wrapping_mul(0x517c_c1b7_2722_0a95u64);
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    x.wrapping_mul(0x2545_f491_4f6c_dd1du64)
}

pub fn echo_ipv4_rr(opts: &[u8]) -> Vec<u8> {
    let mut o = 0usize;
    let n = opts.len();
    while o < n
        invariant
            o <= n,
            n == opts@.len(),
        decreases n - o,
    {
        let kind = opts[o];
        if kind == 0 { break; }
        if kind == 1 { o = o + 1; continue; }
        if n - o < 2 { break; }
        let olen = opts[o + 1] as usize;
        if olen < 2 || olen > n - o { break; }
        if (kind == 7 && olen >= 7) || (kind == 68 && olen >= 4) {
            let take = if olen > 40 { 40 } else { olen };
            let mut out = Vec::new();
            let mut j = 0usize;
            while j < take
                invariant
                    j <= take,
                    take <= n - o,
                    n == opts@.len(),
                    out@.len() == j,
                decreases take - j,
            {
                out.push(opts[o + j]);
                j = j + 1;
            }
            while out.len() % 4 != 0 && out.len() < 40
                invariant out@.len() <= 40,
                decreases 40 - out@.len(),
            {
                out.push(0);
            }
            return out;
        }
        o = o + olen;
    }
    Vec::new()
}

/// Bridge MLD snooping validation (`ipv6_mc_check_mld`):
/// Returns `-1` for parse/semantic error, `0` if non-MLD ICMPv6, `1` for MLD query, `2` for report, `3` for Done.
pub fn mld_snoop_validate(src6: u128, dst6: u128, hlim: u8, has_hbh_ra: bool, icmp6: &[u8]) -> i8 {
    if icmp6.len() < 4 {
        return 0;
    }
    let ty = icmp6[0];
    if ty != 130u8 && ty != 131u8 && ty != 132u8 && ty != 143u8 {
        return 0;
    }
    if hlim != 1u8 || !has_hbh_ra {
        return -1;
    }
    // RFC 2710 / 3810 / Linux ipv6_mc_check_mld(): source MUST be link-local (or :: only when permissible, never global).
    let src_ll = (src6 >> 118u32) == 0x3fau128;
    let src_unspec = src6 == 0u128;
    if !src_ll && !(src_unspec && ty != 130u8) {
        return -1;
    }
    if ty == 130u8 {
        if icmp6.len() < 24 {
            return -1;
        }
        let grp = ip_be128(icmp6, 8);
        // General query (`grp == 0`) to `::` or unicast destination is invalid; must target multicast.
        if (dst6 >> 120u32) != 0xffu128 {
            return -1;
        }
        if grp != 0u128 && (grp >> 120u32) != 0xffu128 {
            return -1;
        }
        return 1;
    }
    if ty == 131u8 {
        if icmp6.len() < 24 {
            return -1;
        }
        return 2;
    }
    if ty == 132u8 {
        if icmp6.len() < 24 {
            return -1;
        }
        return 3;
    }
    // MLDv2 Report (type 143)
    if icmp6.len() < 8 {
        return -1;
    }
    2
}

fn ip_copy_bytes(pkt: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(pkt.len());
    let mut i: usize = 0;
    while i < pkt.len()
        invariant i <= pkt@.len() && v@.len() == i,
        decreases pkt@.len() - i,
    {
        v.push(pkt[i]);
        i += 1;
    }
    v
}

fn gso_put_be16(out: &mut Vec<u8>, off: usize, val: u16)
    requires
        off + 1 < old(out)@.len(),
        old(out)@.len() <= 65535usize,
    ensures
        final(out)@.len() == old(out)@.len(),
{
    let v0 = (val >> 8u16) & 0xffu16;
    let v1 = val & 0xffu16;
    proof {
        assert(v0 <= 0xffu16 && v1 <= 0xffu16) by (bit_vector)
            requires v0 == ((val >> 8u16) & 0xffu16), v1 == (val & 0xffu16);
    }
    out[off] = v0 as u8;
    out[off + 1] = v1 as u8;
}

/// Software GSO segmentation for a single IPv4+TCP packet (`pay_len > mss`).
/// Returns `Vec<Vec<u8>>` containing complete IPv4 packets ready for TX.
pub fn gso_segment_ipv4_tcp(pkt: &[u8], mss: usize) -> Vec<Vec<u8>> {
    let mut segs = Vec::new();
    let Some(h) = parse_ipv4_hdr(pkt) else {
        segs.push(ip_copy_bytes(pkt));
        return segs;
    };
    if h.proto != PROTO_TCP || mss == 0 || h.ihl < 20 || h.ihl > 60 || h.ihl > h.tot_len || h.tot_len > pkt.len() || h.tot_len > 65535usize || h.tot_len <= h.ihl + 20 {
        segs.push(ip_copy_bytes(pkt));
        return segs;
    }
    let l4 = &pkt[h.ihl..h.tot_len];
    let thlen = ((l4[12] >> 4) as usize) * 4usize;
    if thlen < 20 || thlen > l4.len() {
        segs.push(ip_copy_bytes(pkt));
        return segs;
    }
    let pay = &l4[thlen..];
    if pay.len() <= mss {
        segs.push(ip_copy_bytes(pkt));
        return segs;
    }
    let seq0 = ((l4[4] as u32) << 24u32) | ((l4[5] as u32) << 16u32) | ((l4[6] as u32) << 8u32) | (l4[7] as u32);
    let mut off: usize = 0;
    let mut seg_idx: u16 = 0;
    while off < pay.len()
        invariant
            off <= pay@.len(),
            mss > 0,
            20 <= h.ihl <= 60,
            h.ihl <= pkt@.len(),
            20 <= thlen <= l4@.len(),
            h.ihl + thlen + pay@.len() == h.tot_len <= pkt@.len(),
            h.tot_len <= 65535usize,
            pay@.len() <= 65535usize,
        decreases pay@.len() - off,
    {
        let rem = pay.len() - off;
        let clen = if rem < mss { rem } else { mss };
        let last = off + clen == pay.len();
        let tot = h.ihl + thlen + clen;
        let mut out = Vec::with_capacity(tot);
        let mut k: usize = 0;
        while k < h.ihl
            invariant k <= h.ihl <= pkt@.len() && out@.len() == k,
            decreases h.ihl - k,
        {
            out.push(pkt[k]);
            k += 1;
        }
        k = 0;
        while k < thlen
            invariant k <= thlen <= l4@.len() && out@.len() == h.ihl + k,
            decreases thlen - k,
        {
            out.push(l4[k]);
            k += 1;
        }
        k = 0;
        while k < clen
            invariant k <= clen && off + clen <= pay@.len() <= 65535usize && out@.len() == h.ihl + thlen + k,
            decreases clen - k,
        {
            out.push(pay[off + k]);
            k += 1;
        }
        proof {
            assert(out@.len() == tot && tot >= h.ihl + thlen && thlen >= 20 && 20 <= h.ihl <= 60 && tot <= 65535usize);
        }
        gso_put_be16(&mut out, 2, tot as u16);
        let nid = h.id.wrapping_add(seg_idx);
        gso_put_be16(&mut out, 4, nid);
        gso_put_be16(&mut out, 10, 0);
        let ic = csum_fold(csum_add(0, &out[..h.ihl]));
        gso_put_be16(&mut out, 10, ic);
        let nseq = seq0.wrapping_add(off as u32);
        let s_hi = (nseq >> 16u32) & 0xffffu32;
        let s_lo = nseq & 0xffffu32;
        proof {
            assert(s_hi <= 0xffffu32 && s_lo <= 0xffffu32) by (bit_vector)
                requires s_hi == ((nseq >> 16u32) & 0xffffu32), s_lo == (nseq & 0xffffu32);
        }
        gso_put_be16(&mut out, h.ihl + 4, s_hi as u16);
        gso_put_be16(&mut out, h.ihl + 6, s_lo as u16);
        if !last {
            let tf = out[h.ihl + 13] & !0x09u8;
            out[h.ihl + 13] = tf;
        }
        gso_put_be16(&mut out, h.ihl + 16, 0);
        let tc = csum_fold(csum_add(pseudo(inet::v4(h.src), inet::v4(h.dst), PROTO_TCP, thlen + clen), &out[h.ihl..tot]));
        gso_put_be16(&mut out, h.ihl + 16, tc);
        segs.push(out);
        off += clen;
        seg_idx = seg_idx.wrapping_add(1u16);
    }
    segs
}

/// Software GSO segmentation for a single IPv4+UDP datagram into multiple UDP datagrams (`udp_gso_segment`).
pub fn gso_segment_ipv4_udp(pkt: &[u8], gso_size: usize) -> Vec<Vec<u8>> {
    let mut segs = Vec::new();
    let Some(h) = parse_ipv4_hdr(pkt) else {
        segs.push(ip_copy_bytes(pkt));
        return segs;
    };
    if h.proto != PROTO_UDP || gso_size == 0 || h.ihl < 20 || h.ihl > 60 || h.tot_len > pkt.len() || h.tot_len > 65535usize || h.tot_len <= h.ihl + 8 {
        segs.push(ip_copy_bytes(pkt));
        return segs;
    }
    let pay = &pkt[h.ihl + 8..h.tot_len];
    if pay.len() <= gso_size {
        segs.push(ip_copy_bytes(pkt));
        return segs;
    }
    let mut off: usize = 0;
    let mut seg_idx: u16 = 0;
    while off < pay.len()
        invariant
            off <= pay@.len(),
            gso_size > 0,
            20 <= h.ihl <= 60,
            h.ihl + 8 <= h.tot_len,
            h.ihl + 8 + pay@.len() == h.tot_len <= pkt@.len(),
            h.tot_len <= 65535usize,
            pay@.len() <= 65535usize,
        decreases pay@.len() - off,
    {
        let rem = pay.len() - off;
        let clen = if rem < gso_size { rem } else { gso_size };
        let tot = h.ihl + 8 + clen;
        let ulen = 8 + clen;
        let mut out = Vec::with_capacity(tot);
        let mut k: usize = 0;
        while k < h.ihl + 8
            invariant k <= h.ihl + 8 <= pkt@.len() && 20 <= h.ihl <= 60 && out@.len() == k,
            decreases h.ihl + 8 - k,
        {
            out.push(pkt[k]);
            k += 1;
        }
        k = 0;
        while k < clen
            invariant k <= clen && off + clen <= pay@.len() <= 65535usize && out@.len() == h.ihl + 8 + k,
            decreases clen - k,
        {
            out.push(pay[off + k]);
            k += 1;
        }
        proof {
            assert(out@.len() == tot && tot >= h.ihl + 8 && 20 <= h.ihl <= 60 && tot <= 65535usize && ulen <= 65535usize);
        }
        gso_put_be16(&mut out, 2, tot as u16);
        let nid = h.id.wrapping_add(seg_idx);
        gso_put_be16(&mut out, 4, nid);
        gso_put_be16(&mut out, 10, 0);
        let ic = csum_fold(csum_add(0, &out[..h.ihl]));
        gso_put_be16(&mut out, 10, ic);
        gso_put_be16(&mut out, h.ihl + 4, ulen as u16);
        gso_put_be16(&mut out, h.ihl + 6, 0);
        let uc = csum_fold(csum_add(pseudo(inet::v4(h.src), inet::v4(h.dst), PROTO_UDP, ulen), &out[h.ihl..tot]));
        let uc = if uc == 0 { 0xffffu16 } else { uc };
        gso_put_be16(&mut out, h.ihl + 6, uc);
        segs.push(out);
        off += clen;
        seg_idx = seg_idx.wrapping_add(1u16);
    }
    segs
}

} // verus!
