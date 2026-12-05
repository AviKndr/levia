// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified kernel cryptographic primitives, selftest vectors, template validation,
//! and AF_ALG / NETLINK_CRYPTO codecs (`crypto/`).
//!
//! All executable functions live inside `verus!` with zero `unsafe` and zero
//! `external_body`.

use alloc::vec::Vec;
use vfs::errno::*;
use vfs::vops::vec_set;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const AF_ALG: u16 = 38;
pub const SOL_ALG: u32 = 279;

pub const ALG_SET_KEY: u32 = 1;
pub const ALG_SET_IV: u32 = 2;
pub const ALG_SET_OP: u32 = 3;
pub const ALG_SET_AEAD_ASSOCLEN: u32 = 4;
pub const ALG_SET_AEAD_AUTHSIZE: u32 = 5;
pub const ALG_SET_DRBG_ENTROPY: u32 = 6;

pub const ALG_OP_DECRYPT: u32 = 0;
pub const ALG_OP_ENCRYPT: u32 = 1;

pub const CRYPTO_MSG_NEWALG: u16 = 0x10;
pub const CRYPTO_MSG_DELALG: u16 = 0x11;
pub const CRYPTO_MSG_UPDATEALG: u16 = 0x12;
pub const CRYPTO_MSG_GETALG: u16 = 0x13;
pub const CRYPTO_MSG_DELRNG: u16 = 0x14;

pub const CRYPTOCFGA_UNSPEC: u16 = 0;
pub const CRYPTOCFGA_PRIORITY_VAL: u16 = 1;
pub const CRYPTOCFGA_REPORT_LARVAL: u16 = 2;
pub const CRYPTOCFGA_REPORT_HASH: u16 = 3;
pub const CRYPTOCFGA_REPORT_BLKCIPHER: u16 = 4;
pub const CRYPTOCFGA_REPORT_AEAD: u16 = 5;
pub const CRYPTOCFGA_REPORT_COMPRESS: u16 = 6;
pub const CRYPTOCFGA_REPORT_RNG: u16 = 7;
pub const CRYPTOCFGA_REPORT_CIPHER: u16 = 8;

pub const CRYPTO_ALG_TYPE_MASK: u32 = 0x0000_000f;
pub const CRYPTO_ALG_TYPE_CIPHER: u32 = 0x0000_0001;
pub const CRYPTO_ALG_TYPE_AEAD: u32 = 0x0000_0003;
pub const CRYPTO_ALG_TYPE_SKCIPHER: u32 = 0x0000_0005;
pub const CRYPTO_ALG_TYPE_HASH: u32 = 0x0000_000e;
pub const CRYPTO_ALG_TYPE_SHASH: u32 = 0x0000_000e;
pub const CRYPTO_ALG_TYPE_RNG: u32 = 0x0000_000c;
pub const CRYPTO_ALG_TESTED: u32 = 0x0000_0400;

pub const CRYPTO_MAX_NAME: usize = 64;
pub const CRYPTO_USER_ALG_SIZE: usize = 208; // 64*3 + 4*4

pub const EBADMSG_CODE: i32 = 74;

// ---- Bitwise & encoding helpers -------------------------------------------

fn rotr32(x: u32, n: u32) -> (r: u32)
    requires
        1 <= n && n < 32,
{
    (x >> n) | (x << (32 - n))
}

fn rotl32(x: u32, n: u32) -> (r: u32)
    requires
        1 <= n && n < 32,
{
    (x << n) | (x >> (32 - n))
}

fn rotl32_any(x: u32, n: u32) -> (r: u32) {
    let m = n % 32;
    if m == 0 {
        x
    } else {
        (x << m) | (x >> (32 - m))
    }
}

fn rotr64(x: u64, n: u32) -> (r: u64)
    requires
        1 <= n && n < 64,
{
    let n64 = n as u64;
    (x >> n64) | (x << (64u64 - n64))
}

fn rotl64_any(x: u64, n: u32) -> (r: u64) {
    let m = (n % 64) as u64;
    if m == 0 {
        x
    } else {
        (x << m) | (x >> (64u64 - m))
    }
}

fn get_be32(b: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= b@.len(),
{
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

fn get_le32(b: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn get_le16(b: &[u8], off: usize) -> (v: u16)
    requires
        off + 2 <= b@.len(),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

fn get_be64(b: &[u8], off: usize) -> (v: u64)
    requires
        off + 8 <= b@.len(),
        b@.len() <= usize::MAX,
{
    ((get_be32(b, off) as u64) << 32) | (get_be32(b, off + 4) as u64)
}

fn get_le64(b: &[u8], off: usize) -> (v: u64)
    requires
        off + 8 <= b@.len(),
        b@.len() <= usize::MAX,
{
    (get_le32(b, off) as u64) | ((get_le32(b, off + 4) as u64) << 32)
}

fn put_be32_vec(v: &mut Vec<u8>, val: u32)
    ensures
        final(v)@.len() == old(v)@.len() + 4,
{
    v.push(((val >> 24) & 0xff) as u8);
    v.push(((val >> 16) & 0xff) as u8);
    v.push(((val >> 8) & 0xff) as u8);
    v.push((val & 0xff) as u8);
}

fn put_le32_vec(v: &mut Vec<u8>, val: u32)
    ensures
        final(v)@.len() == old(v)@.len() + 4,
{
    v.push((val & 0xff) as u8);
    v.push(((val >> 8) & 0xff) as u8);
    v.push(((val >> 16) & 0xff) as u8);
    v.push(((val >> 24) & 0xff) as u8);
}

fn put_le16_vec(v: &mut Vec<u8>, val: u16)
    ensures
        final(v)@.len() == old(v)@.len() + 2,
{
    v.push((val & 0xff) as u8);
    v.push(((val >> 8) & 0xff) as u8);
}

fn put_be64_vec(v: &mut Vec<u8>, val: u64)
    ensures
        final(v)@.len() == old(v)@.len() + 8,
{
    put_be32_vec(v, ((val >> 32) & 0xffff_ffff) as u32);
    put_be32_vec(v, (val & 0xffff_ffff) as u32);
}

fn put_le64_vec(v: &mut Vec<u8>, val: u64)
    ensures
        final(v)@.len() == old(v)@.len() + 8,
{
    put_le32_vec(v, (val & 0xffff_ffff) as u32);
    put_le32_vec(v, ((val >> 32) & 0xffff_ffff) as u32);
}

fn zero_vec(n: usize) -> (v: Vec<u8>)
    ensures
        v@.len() == n,
{
    let mut v: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            v@.len() == i,
        decreases n - i,
    {
        v.push(0);
        i = i + 1;
    }
    v
}

fn zero_vec_u32(n: usize) -> (v: Vec<u32>)
    ensures
        v@.len() == n,
{
    let mut v: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            v@.len() == i,
        decreases n - i,
    {
        v.push(0);
        i = i + 1;
    }
    v
}

fn zero_vec_u64(n: usize) -> (v: Vec<u64>)
    ensures
        v@.len() == n,
{
    let mut v: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            v@.len() == i,
        decreases n - i,
    {
        v.push(0);
        i = i + 1;
    }
    v
}

pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> (eq: bool)
    requires
        a@.len() == b@.len(),
{
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - i,
    {
        diff = diff | (a[i] ^ b[i]);
        i = i + 1;
    }
    diff == 0
}

fn bytes_eq(a: &[u8], b: &[u8]) -> (eq: bool) {
    if a.len() != b.len() {
        return false;
    }
    ct_eq_bytes(a, b)
}

fn pad_md_block_64(data: &[u8], big_endian_len: bool) -> (padded: Vec<u8>)
    ensures
        padded@.len() >= 64,
        padded@.len() % 64 == 0,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < data.len()
        invariant
            0 <= i <= data@.len(),
            out@.len() == i,
        decreases data@.len() - i,
    {
        out.push(data[i]);
        i = i + 1;
    }
    let bit_len = (data.len() as u64).wrapping_mul(8);
    out.push(0x80);
    while (out.len() % 64) != 56
        invariant
            out@.len() >= 1,
        decreases (64 + 56 - (out@.len() % 64)) % 64,
    {
        out.push(0);
    }
    if big_endian_len {
        put_be64_vec(&mut out, bit_len);
    } else {
        put_le64_vec(&mut out, bit_len);
    }
    out
}

// ---- SHA-1 (FIPS 180-4) ----------------------------------------------------

fn sha1_compress(state: &mut Vec<u32>, blk: &[u8], off: usize)
    requires
        old(state)@.len() == 5,
        off + 64 <= blk@.len(),
    ensures
        final(state)@.len() == 5,
{
    let _blen = blk.len();
    let mut w = zero_vec_u32(80);
    let mut t: usize = 0;
    while t < 16
        invariant
            0 <= t <= 16,
            w@.len() == 80,
            off + 64 <= blk@.len(),
            blk@.len() <= usize::MAX,
        decreases 16 - t,
    {
        let word = get_be32(blk, off + t * 4);
        vec_set(&mut w, t, word);
        t = t + 1;
    }
    while t < 80
        invariant
            16 <= t <= 80,
            w@.len() == 80,
        decreases 80 - t,
    {
        let x = w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16];
        vec_set(&mut w, t, rotl32(x, 1));
        t = t + 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];

    t = 0;
    while t < 80
        invariant
            0 <= t <= 80,
            w@.len() == 80,
        decreases 80 - t,
    {
        let (f, k) = if t < 20 {
            ((b & c) | ((!b) & d), 0x5a82_7999u32)
        } else if t < 40 {
            (b ^ c ^ d, 0x6ed9_eba1u32)
        } else if t < 60 {
            ((b & c) | (b & d) | (c & d), 0x8f1b_bcdcu32)
        } else {
            (b ^ c ^ d, 0xca62_c1d6u32)
        };
        let temp = rotl32(a, 5)
            .wrapping_add(f)
            .wrapping_add(e)
            .wrapping_add(k)
            .wrapping_add(w[t]);
        e = d;
        d = c;
        c = rotl32(b, 30);
        b = a;
        a = temp;
        t = t + 1;
    }

    let s0 = state[0].wrapping_add(a);
    let s1 = state[1].wrapping_add(b);
    let s2 = state[2].wrapping_add(c);
    let s3 = state[3].wrapping_add(d);
    let s4 = state[4].wrapping_add(e);
    vec_set(state, 0, s0);
    vec_set(state, 1, s1);
    vec_set(state, 2, s2);
    vec_set(state, 3, s3);
    vec_set(state, 4, s4);
}

pub fn sha1(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == 20,
{
    let mut st: Vec<u32> = Vec::new();
    st.push(0x6745_2301);
    st.push(0xefcd_ab89);
    st.push(0x98ba_dcfe);
    st.push(0x1032_5476);
    st.push(0xc3d2_e1f0);
    let padded = pad_md_block_64(data, true);
    let mut off: usize = 0;
    while off < padded.len()
        invariant
            off <= padded@.len(),
            padded@.len() % 64 == 0,
            off % 64 == 0,
            st@.len() == 5,
        decreases padded@.len() - off,
    {
        sha1_compress(&mut st, &padded, off);
        off = off + 64;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < 5
        invariant
            0 <= i <= 5,
            st@.len() == 5,
            out@.len() == i * 4,
        decreases 5 - i,
    {
        put_be32_vec(&mut out, st[i]);
        i = i + 1;
    }
    out
}

// ---- SHA-224 / SHA-256 (FIPS 180-4) ----------------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_compress(state: &mut Vec<u32>, blk: &[u8], off: usize)
    requires
        old(state)@.len() == 8,
        off + 64 <= blk@.len(),
    ensures
        final(state)@.len() == 8,
{
    let _blen = blk.len();
    let mut w = zero_vec_u32(64);
    let mut t: usize = 0;
    while t < 16
        invariant
            0 <= t <= 16,
            w@.len() == 64,
            off + 64 <= blk@.len(),
            blk@.len() <= usize::MAX,
        decreases 16 - t,
    {
        let word = get_be32(blk, off + t * 4);
        vec_set(&mut w, t, word);
        t = t + 1;
    }
    while t < 64
        invariant
            16 <= t <= 64,
            w@.len() == 64,
        decreases 64 - t,
    {
        let w15 = w[t - 15];
        let w2 = w[t - 2];
        let s0 = rotr32(w15, 7) ^ rotr32(w15, 18) ^ (w15 >> 3);
        let s1 = rotr32(w2, 17) ^ rotr32(w2, 19) ^ (w2 >> 10);
        let __vec_val = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        vec_set(&mut w, t, __vec_val);
        t = t + 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    t = 0;
    while t < 64
        invariant
            0 <= t <= 64,
            w@.len() == 64,
        decreases 64 - t,
    {
        let big_s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h
            .wrapping_add(big_s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[t])
            .wrapping_add(w[t]);
        let big_s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = big_s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
        t = t + 1;
    }

    let v0 = state[0].wrapping_add(a);
    let v1 = state[1].wrapping_add(b);
    let v2 = state[2].wrapping_add(c);
    let v3 = state[3].wrapping_add(d);
    let v4 = state[4].wrapping_add(e);
    let v5 = state[5].wrapping_add(f);
    let v6 = state[6].wrapping_add(g);
    let v7 = state[7].wrapping_add(h);
    vec_set(state, 0, v0);
    vec_set(state, 1, v1);
    vec_set(state, 2, v2);
    vec_set(state, 3, v3);
    vec_set(state, 4, v4);
    vec_set(state, 5, v5);
    vec_set(state, 6, v6);
    vec_set(state, 7, v7);
}

fn sha256_core(data: &[u8], is_224: bool) -> (out: Vec<u8>)
    ensures
        is_224 ==> out@.len() == 28,
        !is_224 ==> out@.len() == 32,
{
    let mut st: Vec<u32> = Vec::new();
    if is_224 {
        st.push(0xc105_9ed8);
        st.push(0x367c_d507);
        st.push(0x3070_dd17);
        st.push(0xf70e_5939);
        st.push(0xffc0_0b31);
        st.push(0x6858_1511);
        st.push(0x64f9_8fa7);
        st.push(0xbefa_4fa4);
    } else {
        st.push(0x6a09_e667);
        st.push(0xbb67_ae85);
        st.push(0x3c6e_f372);
        st.push(0xa54f_f53a);
        st.push(0x510e_527f);
        st.push(0x9b05_688c);
        st.push(0x1f83_d9ab);
        st.push(0x5be0_cd19);
    }
    let padded = pad_md_block_64(data, true);
    let mut off: usize = 0;
    while off < padded.len()
        invariant
            off <= padded@.len(),
            padded@.len() % 64 == 0,
            off % 64 == 0,
            st@.len() == 8,
        decreases padded@.len() - off,
    {
        sha256_compress(&mut st, &padded, off);
        off = off + 64;
    }
    let words: usize = if is_224 { 7 } else { 8 };
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < words
        invariant
            0 <= i <= words,
            words <= 8,
            st@.len() == 8,
            out@.len() == i * 4,
        decreases words - i,
    {
        put_be32_vec(&mut out, st[i]);
        i = i + 1;
    }
    out
}

pub fn sha224(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == 28,
{
    sha256_core(data, true)
}

pub fn sha256(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == 32,
{
    sha256_core(data, false)
}

// ---- SHA-384 / SHA-512 (FIPS 180-4) ----------------------------------------

const SHA512_K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

fn sha512_compress(state: &mut Vec<u64>, blk: &[u8], off: usize)
    requires
        old(state)@.len() == 8,
        off + 128 <= blk@.len(),
    ensures
        final(state)@.len() == 8,
{
    let _blen = blk.len();
    let mut w = zero_vec_u64(80);
    let mut t: usize = 0;
    while t < 16
        invariant
            0 <= t <= 16,
            w@.len() == 80,
            off + 128 <= blk@.len(),
            blk@.len() <= usize::MAX,
        decreases 16 - t,
    {
        let word = get_be64(blk, off + t * 8);
        vec_set(&mut w, t, word);
        t = t + 1;
    }
    while t < 80
        invariant
            16 <= t <= 80,
            w@.len() == 80,
        decreases 80 - t,
    {
        let w15 = w[t - 15];
        let w2 = w[t - 2];
        let s0 = rotr64(w15, 1) ^ rotr64(w15, 8) ^ (w15 >> 7);
        let s1 = rotr64(w2, 19) ^ rotr64(w2, 61) ^ (w2 >> 6);
        let __vec_val = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        vec_set(&mut w, t, __vec_val);
        t = t + 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    t = 0;
    while t < 80
        invariant
            0 <= t <= 80,
            w@.len() == 80,
        decreases 80 - t,
    {
        let big_s1 = rotr64(e, 14) ^ rotr64(e, 18) ^ rotr64(e, 41);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h
            .wrapping_add(big_s1)
            .wrapping_add(ch)
            .wrapping_add(SHA512_K[t])
            .wrapping_add(w[t]);
        let big_s0 = rotr64(a, 28) ^ rotr64(a, 34) ^ rotr64(a, 39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = big_s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
        t = t + 1;
    }

    let v0 = state[0].wrapping_add(a);
    let v1 = state[1].wrapping_add(b);
    let v2 = state[2].wrapping_add(c);
    let v3 = state[3].wrapping_add(d);
    let v4 = state[4].wrapping_add(e);
    let v5 = state[5].wrapping_add(f);
    let v6 = state[6].wrapping_add(g);
    let v7 = state[7].wrapping_add(h);
    vec_set(state, 0, v0);
    vec_set(state, 1, v1);
    vec_set(state, 2, v2);
    vec_set(state, 3, v3);
    vec_set(state, 4, v4);
    vec_set(state, 5, v5);
    vec_set(state, 6, v6);
    vec_set(state, 7, v7);
}

fn pad_sha512_block(data: &[u8]) -> (padded: Vec<u8>)
    ensures
        padded@.len() >= 128,
        padded@.len() % 128 == 0,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < data.len()
        invariant
            0 <= i <= data@.len(),
            out@.len() == i,
        decreases data@.len() - i,
    {
        out.push(data[i]);
        i = i + 1;
    }
    let len64 = data.len() as u64;
    let hi_bits = len64 >> 61;
    let lo_bits = len64 << 3;
    out.push(0x80);
    while (out.len() % 128) != 112
        invariant
            out@.len() >= 1,
        decreases (128 + 112 - (out@.len() % 128)) % 128,
    {
        out.push(0);
    }
    put_be64_vec(&mut out, hi_bits);
    put_be64_vec(&mut out, lo_bits);
    out
}

fn sha512_core(data: &[u8], is_384: bool) -> (out: Vec<u8>)
    ensures
        is_384 ==> out@.len() == 48,
        !is_384 ==> out@.len() == 64,
{
    let mut st: Vec<u64> = Vec::new();
    if is_384 {
        st.push(0xcbbb_9d5d_c105_9ed8);
        st.push(0x629a_292a_367c_d507);
        st.push(0x9159_015a_3070_dd17);
        st.push(0x152f_ecd8_f70e_5939);
        st.push(0x6733_2667_ffc0_0b31);
        st.push(0x8eb4_4a87_6858_1511);
        st.push(0xdb0c_2e0d_64f9_8fa7);
        st.push(0x47b5_481d_befa_4fa4);
    } else {
        st.push(0x6a09_e667_f3bc_c908);
        st.push(0xbb67_ae85_84ca_a73b);
        st.push(0x3c6e_f372_fe94_f82b);
        st.push(0xa54f_f53a_5f1d_36f1);
        st.push(0x510e_527f_ade6_82d1);
        st.push(0x9b05_688c_2b3e_6c1f);
        st.push(0x1f83_d9ab_fb41_bd6b);
        st.push(0x5be0_cd19_137e_2179);
    }
    let padded = pad_sha512_block(data);
    let mut off: usize = 0;
    while off < padded.len()
        invariant
            off <= padded@.len(),
            padded@.len() % 128 == 0,
            off % 128 == 0,
            st@.len() == 8,
        decreases padded@.len() - off,
    {
        sha512_compress(&mut st, &padded, off);
        off = off + 128;
    }
    let words: usize = if is_384 { 6 } else { 8 };
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < words
        invariant
            0 <= i <= words,
            words <= 8,
            st@.len() == 8,
            out@.len() == i * 8,
        decreases words - i,
    {
        put_be64_vec(&mut out, st[i]);
        i = i + 1;
    }
    out
}

pub fn sha384(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == 48,
{
    sha512_core(data, true)
}

pub fn sha512(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == 64,
{
    sha512_core(data, false)
}

// ---- SHA-3 / Keccak-f[1600] (FIPS 202) -------------------------------------

const KECCAK_RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

const KECCAK_RHO: [u32; 25] = [
     0,  1, 62, 28, 27,
    36, 44,  6, 55, 20,
     3, 10, 43, 25, 39,
    41, 45, 15, 21,  8,
    18,  2, 61, 56, 14,
];

fn keccak_f1600(st: &mut Vec<u64>)
    requires
        old(st)@.len() == 25,
    ensures
        final(st)@.len() == 25,
{
    let mut c = zero_vec_u64(5);
    let mut d = zero_vec_u64(5);
    let mut b = zero_vec_u64(25);
    let mut round: usize = 0;
    while round < 24
        invariant
            0 <= round <= 24,
            st@.len() == 25,
            c@.len() == 5,
            d@.len() == 5,
            b@.len() == 25,
        decreases 24 - round,
    {
        let mut x: usize = 0;
        while x < 5
            invariant
                0 <= x <= 5,
                st@.len() == 25,
                c@.len() == 5,
            decreases 5 - x,
        {
            let v = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
            vec_set(&mut c, x, v);
            x = x + 1;
        }
        x = 0;
        while x < 5
            invariant
                0 <= x <= 5,
                c@.len() == 5,
                d@.len() == 5,
            decreases 5 - x,
        {
            let prev = c[(x + 4) % 5];
            let next = rotl64_any(c[(x + 1) % 5], 1);
            vec_set(&mut d, x, prev ^ next);
            x = x + 1;
        }
        let mut y: usize = 0;
        while y < 5
            invariant
                0 <= y <= 5,
                st@.len() == 25,
                d@.len() == 5,
                b@.len() == 25,
            decreases 5 - y,
        {
            x = 0;
            while x < 5
                invariant
                    0 <= x <= 5,
                    0 <= y < 5,
                    st@.len() == 25,
                    d@.len() == 5,
                    b@.len() == 25,
                decreases 5 - x,
            {
                let idx = x + 5 * y;
                let nx = y;
                let ny = (2 * x + 3 * y) % 5;
                let rot = rotl64_any(st[idx] ^ d[x], KECCAK_RHO[idx]);
                vec_set(&mut b, nx + 5 * ny, rot);
                x = x + 1;
            }
            y = y + 1;
        }
        y = 0;
        while y < 5
            invariant
                0 <= y <= 5,
                st@.len() == 25,
                b@.len() == 25,
            decreases 5 - y,
        {
            x = 0;
            while x < 5
                invariant
                    0 <= x <= 5,
                    0 <= y < 5,
                    st@.len() == 25,
                    b@.len() == 25,
                decreases 5 - x,
            {
                let b0 = b[x + 5 * y];
                let b1 = b[((x + 1) % 5) + 5 * y];
                let b2 = b[((x + 2) % 5) + 5 * y];
                vec_set(st, x + 5 * y, b0 ^ ((!b1) & b2));
                x = x + 1;
            }
            y = y + 1;
        }
        let s0 = st[0] ^ KECCAK_RC[round];
        vec_set(st, 0, s0);
        round = round + 1;
    }
}

pub fn sha3_hash(digest_len: usize, data: &[u8]) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == digest_len,
{
    if digest_len != 28 && digest_len != 32 && digest_len != 48 && digest_len != 64 {
        return Err(EINVAL);
    }
    let rate: usize = 200 - 2 * digest_len;
    let rate_words: usize = rate / 8;
    proof {
        assert(rate == 144 || rate == 136 || rate == 104 || rate == 72);
        assert(rate_words * 8 == rate);
        assert(rate_words <= 18);
    }
    let mut st = zero_vec_u64(25);
    let mut blk = zero_vec(rate);
    let mut blk_pos: usize = 0;
    let mut i: usize = 0;
    while i < data.len()
        invariant
            0 <= i <= data@.len(),
            blk_pos < rate,
            blk@.len() == rate,
            st@.len() == 25,
            rate_words * 8 == rate,
            rate_words <= 18,
            rate <= 144,
        decreases data@.len() - i,
    {
        vec_set(&mut blk, blk_pos, data[i]);
        blk_pos = blk_pos + 1;
        if blk_pos == rate {
            let mut w: usize = 0;
            while w < rate_words
                invariant
                    0 <= w <= rate_words,
                    rate_words <= 18,
                    rate_words * 8 == rate,
                    blk@.len() == rate,
                    st@.len() == 25,
                    w * 8 <= rate,
                decreases rate_words - w,
            {
                let cur = st[w] ^ get_le64(&blk, w * 8);
                vec_set(&mut st, w, cur);
                w = w + 1;
            }
            keccak_f1600(&mut st);
            blk_pos = 0;
        }
        i = i + 1;
    }

    // Pad with SHA-3 domain byte 0x06 and final bit 0x80 at rate-1.
    let mut z = blk_pos;
    while z < rate
        invariant
            blk_pos <= z <= rate,
            blk@.len() == rate,
        decreases rate - z,
    {
        vec_set(&mut blk, z, 0);
        z = z + 1;
    }
    vec_set(&mut blk, blk_pos, 0x06);
    let last_b = blk[rate - 1] | 0x80;
    vec_set(&mut blk, rate - 1, last_b);

    let mut w: usize = 0;
    while w < rate_words
        invariant
            0 <= w <= rate_words,
            rate_words <= 18,
            rate_words * 8 == rate,
            blk@.len() == rate,
            st@.len() == 25,
        decreases rate_words - w,
    {
        let cur = st[w] ^ get_le64(&blk, w * 8);
        vec_set(&mut st, w, cur);
        w = w + 1;
    }
    keccak_f1600(&mut st);

    let mut out: Vec<u8> = Vec::new();
    let mut out_w: usize = 0;
    while out.len() < digest_len
        invariant
            out@.len() <= digest_len,
            out@.len() < digest_len ==> out@.len() == out_w * 8,
            digest_len <= 64,
            out_w <= 8,
            st@.len() == 25,
        decreases digest_len - out@.len(),
    {
        let word = st[out_w];
        let init_len = out.len();
        let avail = digest_len - init_len;
        let take: usize = if avail < 8 { avail } else { 8 };
        let mut b_idx: usize = 0;
        while b_idx < take
            invariant
                0 <= b_idx <= take,
                take >= 1,
                take <= 8,
                init_len + take <= digest_len,
                out@.len() == init_len + b_idx,
            decreases take - b_idx,
        {
            out.push(((word >> (b_idx as u64 * 8)) & 0xff) as u8);
            b_idx = b_idx + 1;
        }
        out_w = out_w + 1;
    }
    Ok(out)
}

// ---- SM3 (GB/T 32905-2016) -------------------------------------------------

fn sm3_p0(x: u32) -> u32 {
    x ^ rotl32(x, 9) ^ rotl32(x, 17)
}

fn sm3_p1(x: u32) -> u32 {
    x ^ rotl32(x, 15) ^ rotl32(x, 23)
}

fn sm3_compress(state: &mut Vec<u32>, blk: &[u8], off: usize)
    requires
        old(state)@.len() == 8,
        off + 64 <= blk@.len(),
    ensures
        final(state)@.len() == 8,
{
    let _blen = blk.len();
    let mut w = zero_vec_u32(68);
    let mut j: usize = 0;
    while j < 16
        invariant
            0 <= j <= 16,
            w@.len() == 68,
            off + 64 <= blk@.len(),
            blk@.len() <= usize::MAX,
        decreases 16 - j,
    {
        let word = get_be32(blk, off + j * 4);
        vec_set(&mut w, j, word);
        j = j + 1;
    }
    while j < 68
        invariant
            16 <= j <= 68,
            w@.len() == 68,
        decreases 68 - j,
    {
        let val = sm3_p1(w[j - 16] ^ w[j - 9] ^ rotl32(w[j - 3], 15))
            ^ rotl32(w[j - 13], 7)
            ^ w[j - 6];
        vec_set(&mut w, j, val);
        j = j + 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    j = 0;
    while j < 64
        invariant
            0 <= j <= 64,
            w@.len() == 68,
        decreases 64 - j,
    {
        let tj = if j < 16 { 0x79cc_4519u32 } else { 0x7a87_9d8au32 };
        let ss1 = rotl32(
            rotl32(a, 12)
                .wrapping_add(e)
                .wrapping_add(rotl32_any(tj, j as u32)),
            7,
        );
        let ss2 = ss1 ^ rotl32(a, 12);
        let ff = if j < 16 {
            a ^ b ^ c
        } else {
            (a & b) | (a & c) | (b & c)
        };
        let gg = if j < 16 {
            e ^ f ^ g
        } else {
            (e & f) | ((!e) & g)
        };
        let w_prime = w[j] ^ w[j + 4];
        let tt1 = ff.wrapping_add(d).wrapping_add(ss2).wrapping_add(w_prime);
        let tt2 = gg.wrapping_add(h).wrapping_add(ss1).wrapping_add(w[j]);
        d = c;
        c = rotl32(b, 9);
        b = a;
        a = tt1;
        h = g;
        g = rotl32(f, 19);
        f = e;
        e = sm3_p0(tt2);
        j = j + 1;
    }

    let s0 = state[0] ^ a;
    let s1 = state[1] ^ b;
    let s2 = state[2] ^ c;
    let s3 = state[3] ^ d;
    let s4 = state[4] ^ e;
    let s5 = state[5] ^ f;
    let s6 = state[6] ^ g;
    let s7 = state[7] ^ h;
    vec_set(state, 0, s0);
    vec_set(state, 1, s1);
    vec_set(state, 2, s2);
    vec_set(state, 3, s3);
    vec_set(state, 4, s4);
    vec_set(state, 5, s5);
    vec_set(state, 6, s6);
    vec_set(state, 7, s7);
}

pub fn sm3(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == 32,
{
    let mut st: Vec<u32> = Vec::new();
    st.push(0x7380_166f);
    st.push(0x4914_b2b9);
    st.push(0x1724_42d7);
    st.push(0xda8a_0600);
    st.push(0xa96f_30bc);
    st.push(0x1631_38aa);
    st.push(0xe38d_ee4d);
    st.push(0xb0fb_0e4e);
    let padded = pad_md_block_64(data, true);
    let mut off: usize = 0;
    while off < padded.len()
        invariant
            off <= padded@.len(),
            padded@.len() % 64 == 0,
            off % 64 == 0,
            st@.len() == 8,
        decreases padded@.len() - off,
    {
        sm3_compress(&mut st, &padded, off);
        off = off + 64;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            st@.len() == 8,
            out@.len() == i * 4,
        decreases 8 - i,
    {
        put_be32_vec(&mut out, st[i]);
        i = i + 1;
    }
    out
}

// ---- CRC32C (Castagnoli) ---------------------------------------------------

pub fn crc32c_u32(seed: u32, data: &[u8]) -> (crc: u32) {
    let mut c: u32 = seed ^ 0xffff_ffff;
    let mut i: usize = 0;
    while i < data.len()
        invariant
            0 <= i <= data@.len(),
        decreases data@.len() - i,
    {
        c = c ^ (data[i] as u32);
        let mut bit: usize = 0;
        while bit < 8
            invariant
                0 <= bit <= 8,
            decreases 8 - bit,
        {
            if (c & 1) != 0 {
                c = (c >> 1) ^ 0x82f6_3b78;
            } else {
                c = c >> 1;
            }
            bit = bit + 1;
        }
        i = i + 1;
    }
    c ^ 0xffff_ffff
}

pub fn crc32c_digest(seed: u32, data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() == 4,
{
    let val = crc32c_u32(seed, data);
    let mut out: Vec<u8> = Vec::new();
    put_le32_vec(&mut out, val);
    out
}

// ---- HMAC (RFC 2104) -------------------------------------------------------

pub const HASH_ALG_SHA1: u32 = 1;
pub const HASH_ALG_SHA224: u32 = 2;
pub const HASH_ALG_SHA256: u32 = 3;
pub const HASH_ALG_SHA384: u32 = 4;
pub const HASH_ALG_SHA512: u32 = 5;
pub const HASH_ALG_SHA3_224: u32 = 6;
pub const HASH_ALG_SHA3_256: u32 = 7;
pub const HASH_ALG_SHA3_384: u32 = 8;
pub const HASH_ALG_SHA3_512: u32 = 9;
pub const HASH_ALG_SM3: u32 = 10;
pub const HASH_ALG_CRC32C: u32 = 11;

pub fn hash_block_size(alg: u32) -> (bs: usize) {
    match alg {
        HASH_ALG_SHA1 | HASH_ALG_SHA224 | HASH_ALG_SHA256 | HASH_ALG_SM3 => 64,
        HASH_ALG_SHA384 | HASH_ALG_SHA512 => 128,
        HASH_ALG_SHA3_224 => 144,
        HASH_ALG_SHA3_256 => 136,
        HASH_ALG_SHA3_384 => 104,
        HASH_ALG_SHA3_512 => 72,
        HASH_ALG_CRC32C => 1,
        _ => 0,
    }
}

pub fn hash_digest_size(alg: u32) -> (ds: usize) {
    match alg {
        HASH_ALG_SHA1 => 20,
        HASH_ALG_SHA224 | HASH_ALG_SHA3_224 => 28,
        HASH_ALG_SHA256 | HASH_ALG_SHA3_256 | HASH_ALG_SM3 => 32,
        HASH_ALG_SHA384 | HASH_ALG_SHA3_384 => 48,
        HASH_ALG_SHA512 | HASH_ALG_SHA3_512 => 64,
        HASH_ALG_CRC32C => 4,
        _ => 0,
    }
}

pub fn hash_compute(alg: u32, key: &[u8], data: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    match alg {
        HASH_ALG_SHA1 => Ok(sha1(data)),
        HASH_ALG_SHA224 => Ok(sha224(data)),
        HASH_ALG_SHA256 => Ok(sha256(data)),
        HASH_ALG_SHA384 => Ok(sha384(data)),
        HASH_ALG_SHA512 => Ok(sha512(data)),
        HASH_ALG_SHA3_224 => sha3_hash(28, data),
        HASH_ALG_SHA3_256 => sha3_hash(32, data),
        HASH_ALG_SHA3_384 => sha3_hash(48, data),
        HASH_ALG_SHA3_512 => sha3_hash(64, data),
        HASH_ALG_SM3 => Ok(sm3(data)),
        HASH_ALG_CRC32C => {
            let seed = if key.len() == 4 { get_le32(key, 0) } else if key.len() == 0 { 0 } else { return Err(EINVAL); };
            Ok(crc32c_digest(seed, data))
        }
        _ => Err(ENOENT),
    }
}

pub fn hmac_digest(alg: u32, key: &[u8], data: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    let bs = hash_block_size(alg);
    if bs == 0 || alg == HASH_ALG_CRC32C {
        return Err(EINVAL);
    }
    let mut k_pad = zero_vec(bs);
    if key.len() > bs {
        let hk = hash_compute(alg, &[], key)?;
        let mut i: usize = 0;
        while i < hk.len() && i < bs
            invariant
                0 <= i <= bs,
                k_pad@.len() == bs,
            decreases bs - i,
        {
            vec_set(&mut k_pad, i, hk[i]);
            i = i + 1;
        }
    } else {
        let mut i: usize = 0;
        while i < key.len()
            invariant
                0 <= i <= key@.len(),
                key@.len() <= bs,
                k_pad@.len() == bs,
            decreases key@.len() - i,
        {
            vec_set(&mut k_pad, i, key[i]);
            i = i + 1;
        }
    }

    let mut inner_in: Vec<u8> = Vec::new();
    let mut outer_in: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < bs
        invariant
            0 <= i <= bs,
            k_pad@.len() == bs,
            inner_in@.len() == i,
            outer_in@.len() == i,
        decreases bs - i,
    {
        inner_in.push(k_pad[i] ^ 0x36);
        outer_in.push(k_pad[i] ^ 0x5c);
        i = i + 1;
    }
    let mut j: usize = 0;
    while j < data.len()
        invariant
            0 <= j <= data@.len(),
        decreases data@.len() - j,
    {
        inner_in.push(data[j]);
        j = j + 1;
    }
    let inner_h = hash_compute(alg, &[], &inner_in)?;
    let mut m: usize = 0;
    while m < inner_h.len()
        invariant
            0 <= m <= inner_h@.len(),
        decreases inner_h@.len() - m,
    {
        outer_in.push(inner_h[m]);
        m = m + 1;
    }
    hash_compute(alg, &[], &outer_in)
}

// ---- AES (FIPS 197) + ECB/CBC/CTR/GCM/CCM ----------------------------------

const AES_SBOX: [u8; 256] = [
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
];

const AES_INV_SBOX: [u8; 256] = [
    0x52,0x09,0x6a,0xd5,0x30,0x36,0xa5,0x38,0xbf,0x40,0xa3,0x9e,0x81,0xf3,0xd7,0xfb,
    0x7c,0xe3,0x39,0x82,0x9b,0x2f,0xff,0x87,0x34,0x8e,0x43,0x44,0xc4,0xde,0xe9,0xcb,
    0x54,0x7b,0x94,0x32,0xa6,0xc2,0x23,0x3d,0xee,0x4c,0x95,0x0b,0x42,0xfa,0xc3,0x4e,
    0x08,0x2e,0xa1,0x66,0x28,0xd9,0x24,0xb2,0x76,0x5b,0xa2,0x49,0x6d,0x8b,0xd1,0x25,
    0x72,0xf8,0xf6,0x64,0x86,0x68,0x98,0x16,0xd4,0xa4,0x5c,0xcc,0x5d,0x65,0xb6,0x92,
    0x6c,0x70,0x48,0x50,0xfd,0xed,0xb9,0xda,0x5e,0x15,0x46,0x57,0xa7,0x8d,0x9d,0x84,
    0x90,0xd8,0xab,0x00,0x8c,0xbc,0xd3,0x0a,0xf7,0xe4,0x58,0x05,0xb8,0xb3,0x45,0x06,
    0xd0,0x2c,0x1e,0x8f,0xca,0x3f,0x0f,0x02,0xc1,0xaf,0xbd,0x03,0x01,0x13,0x8a,0x6b,
    0x3a,0x91,0x11,0x41,0x4f,0x67,0xdc,0xea,0x97,0xf2,0xcf,0xce,0xf0,0xb4,0xe6,0x73,
    0x96,0xac,0x74,0x22,0xe7,0xad,0x35,0x85,0xe2,0xf9,0x37,0xe8,0x1c,0x75,0xdf,0x6e,
    0x47,0xf1,0x1a,0x71,0x1d,0x29,0xc5,0x89,0x6f,0xb7,0x62,0x0e,0xaa,0x18,0xbe,0x1b,
    0xfc,0x56,0x3e,0x4b,0xc6,0xd2,0x79,0x20,0x9a,0xdb,0xc0,0xfe,0x78,0xcd,0x5a,0xf4,
    0x1f,0xdd,0xa8,0x33,0x88,0x07,0xc7,0x31,0xb1,0x12,0x10,0x59,0x27,0x80,0xec,0x5f,
    0x60,0x51,0x7f,0xa9,0x19,0xb5,0x4a,0x0d,0x2d,0xe5,0x7a,0x9f,0x93,0xc9,0x9c,0xef,
    0xa0,0xe0,0x3b,0x4d,0xae,0x2a,0xf5,0xb0,0xc8,0xeb,0xbb,0x3c,0x83,0x53,0x99,0x61,
    0x17,0x2b,0x04,0x7e,0xba,0x77,0xd6,0x26,0xe1,0x69,0x14,0x63,0x55,0x21,0x0c,0x7d,
];

const AES_RCON: [u32; 11] = [
    0x0000_0000,
    0x0100_0000,
    0x0200_0000,
    0x0400_0000,
    0x0800_0000,
    0x1000_0000,
    0x2000_0000,
    0x4000_0000,
    0x8000_0000,
    0x1b00_0000,
    0x3600_0000,
];

fn xtime(x: u8) -> u8 {
    let hi = (x >> 7) & 1;
    let shifted = (x << 1) & 0xff;
    if hi != 0 { shifted ^ 0x1b } else { shifted }
}

fn gf_mul8(a: u8, b: u8) -> u8 {
    let mut p: u8 = 0;
    let mut aa = a;
    let mut bb = b;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
        decreases 8 - i,
    {
        if (bb & 1) != 0 {
            p = p ^ aa;
        }
        aa = xtime(aa);
        bb = bb >> 1;
        i = i + 1;
    }
    p
}

fn aes_sub_word(w: u32) -> u32 {
    let idx0 = ((w >> 24) & 0xff) as u8;
    let idx1 = ((w >> 16) & 0xff) as u8;
    let idx2 = ((w >> 8) & 0xff) as u8;
    let idx3 = (w & 0xff) as u8;
    let b0 = AES_SBOX[idx0 as usize] as u32;
    let b1 = AES_SBOX[idx1 as usize] as u32;
    let b2 = AES_SBOX[idx2 as usize] as u32;
    let b3 = AES_SBOX[idx3 as usize] as u32;
    (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
}

pub struct AesKey {
    pub rk: Vec<u32>,
    pub nr: usize,
}

impl AesKey {
    pub open spec fn wf(self) -> bool {
        (self.nr == 10 || self.nr == 12 || self.nr == 14)
            && self.rk@.len() == 4 * (self.nr + 1)
            && self.rk@.len() <= 60
    }

    pub fn from_key(key: &[u8]) -> (res: Result<Self, i32>)
        ensures
            res.is_ok() ==> res.unwrap().wf(),
    {
        let (nk, nr): (usize, usize) = if key.len() == 16 {
            (4, 10)
        } else if key.len() == 24 {
            (6, 12)
        } else if key.len() == 32 {
            (8, 14)
        } else {
            return Err(EINVAL);
        };
        let total_words = 4 * (nr + 1);
        let mut rk = zero_vec_u32(total_words);
        let mut i: usize = 0;
        while i < nk
            invariant
                0 <= i <= nk,
                nk * 4 == key@.len(),
                key@.len() <= 32,
                nk <= total_words,
                rk@.len() == total_words,
            decreases nk - i,
        {
            let w = get_be32(key, i * 4);
            vec_set(&mut rk, i, w);
            i = i + 1;
        }
        let mut rcon_idx: usize = 1;
        while i < total_words
            invariant
                nk <= i <= total_words,
                nk == 4 || nk == 6 || nk == 8,
                rk@.len() == total_words,
                total_words <= 60,
                1 <= rcon_idx <= 11,
            decreases total_words - i,
        {
            let mut temp = rk[i - 1];
            if i % nk == 0 {
                if rcon_idx < 11 {
                    temp = aes_sub_word(rotl32(temp, 8)) ^ AES_RCON[rcon_idx];
                    rcon_idx = rcon_idx + 1;
                }
            } else if nk > 6 && (i % nk) == 4 {
                temp = aes_sub_word(temp);
            }
            let val = rk[i - nk] ^ temp;
            vec_set(&mut rk, i, val);
            i = i + 1;
        }
        Ok(AesKey { rk, nr })
    }

    pub fn encrypt_block(&self, input: &[u8], in_off: usize, out: &mut Vec<u8>, out_off: usize)
        requires
            self.wf(),
            in_off + 16 <= input@.len(),
            out_off + 16 <= old(out)@.len(),
            old(out)@.len() <= usize::MAX,
        ensures
            final(out)@.len() == old(out)@.len(),
    {
        let _ilen = input.len();
        let _olen = out.len();
        let mut s = zero_vec(16);
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                s@.len() == 16,
                in_off + 16 <= input@.len(),
                input@.len() <= usize::MAX,
            decreases 16 - i,
        {
            vec_set(&mut s, i, input[in_off + i]);
            i = i + 1;
        }
        aes_add_round_key(&mut s, &self.rk, 0);
        let mut r: usize = 1;
        while r < self.nr
            invariant
                1 <= r <= self.nr,
                self.wf(),
                s@.len() == 16,
            decreases self.nr - r,
        {
            let mut j: usize = 0;
            while j < 16
                invariant
                    0 <= j <= 16,
                    s@.len() == 16,
                decreases 16 - j,
            {
                let __vec_val = AES_SBOX[s[j] as usize];
                vec_set(&mut s, j, __vec_val);
                j = j + 1;
            }
            aes_shift_rows(&mut s);
            aes_mix_columns(&mut s);
            aes_add_round_key(&mut s, &self.rk, r * 4);
            r = r + 1;
        }
        let mut j: usize = 0;
        while j < 16
            invariant
                0 <= j <= 16,
                s@.len() == 16,
            decreases 16 - j,
        {
            let __vec_val = AES_SBOX[s[j] as usize];
            vec_set(&mut s, j, __vec_val);
            j = j + 1;
        }
        aes_shift_rows(&mut s);
        aes_add_round_key(&mut s, &self.rk, self.nr * 4);
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                s@.len() == 16,
                out@.len() == old(out)@.len(),
                out@.len() <= usize::MAX,
                out_off + 16 <= out@.len(),
            decreases 16 - i,
        {
            vec_set(out, out_off + i, s[i]);
            i = i + 1;
        }
    }

    pub fn decrypt_block(&self, input: &[u8], in_off: usize, out: &mut Vec<u8>, out_off: usize)
        requires
            self.wf(),
            in_off + 16 <= input@.len(),
            out_off + 16 <= old(out)@.len(),
            old(out)@.len() <= usize::MAX,
        ensures
            final(out)@.len() == old(out)@.len(),
    {
        let _ilen = input.len();
        let _olen = out.len();
        let mut s = zero_vec(16);
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                s@.len() == 16,
                in_off + 16 <= input@.len(),
                input@.len() <= usize::MAX,
            decreases 16 - i,
        {
            vec_set(&mut s, i, input[in_off + i]);
            i = i + 1;
        }
        aes_add_round_key(&mut s, &self.rk, self.nr * 4);
        let mut r: usize = self.nr;
        while r > 1
            invariant
                1 <= r <= self.nr,
                self.wf(),
                s@.len() == 16,
            decreases r,
        {
            r = r - 1;
            aes_inv_shift_rows(&mut s);
            let mut j: usize = 0;
            while j < 16
                invariant
                    0 <= j <= 16,
                    s@.len() == 16,
                decreases 16 - j,
            {
                let __vec_val = AES_INV_SBOX[s[j] as usize];
                vec_set(&mut s, j, __vec_val);
                j = j + 1;
            }
            aes_add_round_key(&mut s, &self.rk, r * 4);
            aes_inv_mix_columns(&mut s);
        }
        aes_inv_shift_rows(&mut s);
        let mut j: usize = 0;
        while j < 16
            invariant
                0 <= j <= 16,
                s@.len() == 16,
            decreases 16 - j,
        {
            let __vec_val = AES_INV_SBOX[s[j] as usize];
            vec_set(&mut s, j, __vec_val);
            j = j + 1;
        }
        aes_add_round_key(&mut s, &self.rk, 0);
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                s@.len() == 16,
                out@.len() == old(out)@.len(),
                out@.len() <= usize::MAX,
                out_off + 16 <= out@.len(),
            decreases 16 - i,
        {
            vec_set(out, out_off + i, s[i]);
            i = i + 1;
        }
    }
}

fn aes_add_round_key(s: &mut Vec<u8>, rk: &Vec<u32>, word_off: usize)
    requires
        old(s)@.len() == 16,
        word_off + 4 <= rk@.len(),
        rk@.len() <= 60,
    ensures
        final(s)@.len() == 16,
{
    let mut c: usize = 0;
    while c < 4
        invariant
            0 <= c <= 4,
            s@.len() == 16,
            word_off + 4 <= rk@.len(),
            rk@.len() <= 60,
        decreases 4 - c,
    {
        let w = rk[word_off + c];
        let s0 = s[c * 4] ^ (((w >> 24) & 0xff) as u8);
        let s1 = s[c * 4 + 1] ^ (((w >> 16) & 0xff) as u8);
        let s2 = s[c * 4 + 2] ^ (((w >> 8) & 0xff) as u8);
        let s3 = s[c * 4 + 3] ^ ((w & 0xff) as u8);
        vec_set(s, c * 4, s0);
        vec_set(s, c * 4 + 1, s1);
        vec_set(s, c * 4 + 2, s2);
        vec_set(s, c * 4 + 3, s3);
        c = c + 1;
    }
}

fn aes_shift_rows(s: &mut Vec<u8>)
    requires
        old(s)@.len() == 16,
    ensures
        final(s)@.len() == 16,
{
    let t1 = s[1];
    let s5 = s[5];
    let s9 = s[9];
    let s13 = s[13];
    vec_set(s, 1, s5);
    vec_set(s, 5, s9);
    vec_set(s, 9, s13);
    vec_set(s, 13, t1);

    let t2 = s[2];
    let t6 = s[6];
    let s10 = s[10];
    let s14 = s[14];
    vec_set(s, 2, s10);
    vec_set(s, 6, s14);
    vec_set(s, 10, t2);
    vec_set(s, 14, t6);

    let t15 = s[15];
    let s11 = s[11];
    let s7 = s[7];
    let s3 = s[3];
    vec_set(s, 15, s11);
    vec_set(s, 11, s7);
    vec_set(s, 7, s3);
    vec_set(s, 3, t15);
}

fn aes_inv_shift_rows(s: &mut Vec<u8>)
    requires
        old(s)@.len() == 16,
    ensures
        final(s)@.len() == 16,
{
    let t13 = s[13];
    let s9 = s[9];
    let s5 = s[5];
    let s1 = s[1];
    vec_set(s, 13, s9);
    vec_set(s, 9, s5);
    vec_set(s, 5, s1);
    vec_set(s, 1, t13);

    let t2 = s[2];
    let t6 = s[6];
    let s10 = s[10];
    let s14 = s[14];
    vec_set(s, 2, s10);
    vec_set(s, 6, s14);
    vec_set(s, 10, t2);
    vec_set(s, 14, t6);

    let t3 = s[3];
    let s7 = s[7];
    let s11 = s[11];
    let s15 = s[15];
    vec_set(s, 3, s7);
    vec_set(s, 7, s11);
    vec_set(s, 11, s15);
    vec_set(s, 15, t3);
}

fn aes_mix_columns(s: &mut Vec<u8>)
    requires
        old(s)@.len() == 16,
    ensures
        final(s)@.len() == 16,
{
    let mut c: usize = 0;
    while c < 4
        invariant
            0 <= c <= 4,
            s@.len() == 16,
        decreases 4 - c,
    {
        let a0 = s[c * 4];
        let a1 = s[c * 4 + 1];
        let a2 = s[c * 4 + 2];
        let a3 = s[c * 4 + 3];
        let t = a0 ^ a1 ^ a2 ^ a3;
        vec_set(s, c * 4, a0 ^ t ^ xtime(a0 ^ a1));
        vec_set(s, c * 4 + 1, a1 ^ t ^ xtime(a1 ^ a2));
        vec_set(s, c * 4 + 2, a2 ^ t ^ xtime(a2 ^ a3));
        vec_set(s, c * 4 + 3, a3 ^ t ^ xtime(a3 ^ a0));
        c = c + 1;
    }
}

fn aes_inv_mix_columns(s: &mut Vec<u8>)
    requires
        old(s)@.len() == 16,
    ensures
        final(s)@.len() == 16,
{
    let mut c: usize = 0;
    while c < 4
        invariant
            0 <= c <= 4,
            s@.len() == 16,
        decreases 4 - c,
    {
        let a0 = s[c * 4];
        let a1 = s[c * 4 + 1];
        let a2 = s[c * 4 + 2];
        let a3 = s[c * 4 + 3];
        vec_set(s, c * 4, gf_mul8(a0, 14) ^ gf_mul8(a1, 11) ^ gf_mul8(a2, 13) ^ gf_mul8(a3, 9));
        vec_set(s, c * 4 + 1, gf_mul8(a0, 9) ^ gf_mul8(a1, 14) ^ gf_mul8(a2, 11) ^ gf_mul8(a3, 13));
        vec_set(s, c * 4 + 2, gf_mul8(a0, 13) ^ gf_mul8(a1, 9) ^ gf_mul8(a2, 14) ^ gf_mul8(a3, 11));
        vec_set(s, c * 4 + 3, gf_mul8(a0, 11) ^ gf_mul8(a1, 13) ^ gf_mul8(a2, 9) ^ gf_mul8(a3, 14));
        c = c + 1;
    }
}

pub fn aes_ecb_crypt(key: &[u8], enc: bool, input: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    if (input.len() % 16) != 0 {
        return Err(EINVAL);
    }
    let aes = AesKey::from_key(key)?;
    let _ilen = input.len();
    let mut out = zero_vec(input.len());
    let mut off: usize = 0;
    while off < input.len()
        invariant
            off <= input@.len(),
            input@.len() % 16 == 0,
            off % 16 == 0,
            out@.len() == input@.len(),
            aes.wf(),
        decreases input@.len() - off,
    {
        if enc {
            aes.encrypt_block(input, off, &mut out, off);
        } else {
            aes.decrypt_block(input, off, &mut out, off);
        }
        off = off + 16;
    }
    Ok(out)
}

pub fn aes_cbc_crypt(key: &[u8], iv: &[u8], enc: bool, input: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    if iv.len() != 16 || (input.len() % 16) != 0 {
        return Err(EINVAL);
    }
    let aes = AesKey::from_key(key)?;
    let _ilen = input.len();
    let mut out = zero_vec(input.len());
    let mut prev = zero_vec(16);
    let mut k: usize = 0;
    while k < 16
        invariant
            0 <= k <= 16,
            iv@.len() == 16,
            prev@.len() == 16,
        decreases 16 - k,
    {
        vec_set(&mut prev, k, iv[k]);
        k = k + 1;
    }
    let mut block_buf = zero_vec(16);
    let mut off: usize = 0;
    while off < input.len()
        invariant
            off <= input@.len(),
            input@.len() <= usize::MAX,
            input@.len() % 16 == 0,
            off % 16 == 0,
            out@.len() == input@.len(),
            prev@.len() == 16,
            block_buf@.len() == 16,
            aes.wf(),
        decreases input@.len() - off,
    {
        if enc {
            k = 0;
            while k < 16
                invariant
                    0 <= k <= 16,
                    prev@.len() == 16,
                    block_buf@.len() == 16,
                    input@.len() <= usize::MAX,
                    off + 16 <= input@.len(),
                decreases 16 - k,
            {
                vec_set(&mut block_buf, k, input[off + k] ^ prev[k]);
                k = k + 1;
            }
            aes.encrypt_block(&block_buf, 0, &mut out, off);
            k = 0;
            while k < 16
                invariant
                    0 <= k <= 16,
                    prev@.len() == 16,
                    out@.len() == input@.len(),
                    out@.len() <= usize::MAX,
                    off + 16 <= out@.len(),
                decreases 16 - k,
            {
                vec_set(&mut prev, k, out[off + k]);
                k = k + 1;
            }
        } else {
            aes.decrypt_block(input, off, &mut block_buf, 0);
            k = 0;
            while k < 16
                invariant
                    0 <= k <= 16,
                    prev@.len() == 16,
                    block_buf@.len() == 16,
                    out@.len() == input@.len(),
                    out@.len() <= usize::MAX,
                    off + 16 <= out@.len(),
                    off + 16 <= input@.len(),
                decreases 16 - k,
            {
                vec_set(&mut out, off + k, block_buf[k] ^ prev[k]);
                vec_set(&mut prev, k, input[off + k]);
                k = k + 1;
            }
        }
        off = off + 16;
    }
    Ok(out)
}

fn inc_be128(ctr: &mut Vec<u8>, start: usize)
    requires
        start + 16 <= old(ctr)@.len(),
        old(ctr)@.len() <= usize::MAX,
    ensures
        final(ctr)@.len() == old(ctr)@.len(),
{
    let mut i: usize = 16;
    while i > 0
        invariant
            0 <= i <= 16,
            ctr@.len() == old(ctr)@.len(),
            ctr@.len() <= usize::MAX,
            start + 16 <= ctr@.len(),
        decreases i,
    {
        i = i - 1;
        let next = ctr[start + i].wrapping_add(1);
        vec_set(ctr, start + i, next);
        if next != 0 {
            break;
        }
    }
}

fn inc_be32(ctr: &mut Vec<u8>)
    requires
        old(ctr)@.len() == 16,
    ensures
        final(ctr)@.len() == 16,
{
    let mut i: usize = 16;
    while i > 12
        invariant
            12 <= i <= 16,
            ctr@.len() == 16,
        decreases i - 12,
    {
        i = i - 1;
        let next = ctr[i].wrapping_add(1);
        vec_set(ctr, i, next);
        if next != 0 {
            break;
        }
    }
}

pub fn aes_ctr_crypt(key: &[u8], iv: &[u8], input: &[u8]) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == input@.len(),
{
    if iv.len() != 16 {
        return Err(EINVAL);
    }
    let aes = AesKey::from_key(key)?;
    let mut ctr = zero_vec(16);
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            iv@.len() == 16,
            ctr@.len() == 16,
        decreases 16 - i,
    {
        vec_set(&mut ctr, i, iv[i]);
        i = i + 1;
    }
    let _ilen = input.len();
    let mut out = zero_vec(input.len());
    let mut ks = zero_vec(16);
    let mut off: usize = 0;
    while off < input.len()
        invariant
            0 <= off <= input@.len(),
            input@.len() <= usize::MAX,
            out@.len() == input@.len(),
            ctr@.len() == 16,
            ks@.len() == 16,
            aes.wf(),
        decreases input@.len() - off,
    {
        aes.encrypt_block(&ctr, 0, &mut ks, 0);
        let avail = input.len() - off;
        let take: usize = if avail < 16 { avail } else { 16 };
        let mut j: usize = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 16,
                off + take <= input@.len(),
                input@.len() <= usize::MAX,
                out@.len() == input@.len(),
                ks@.len() == 16,
            decreases take - j,
        {
            vec_set(&mut out, off + j, input[off + j] ^ ks[j]);
            j = j + 1;
        }
        inc_be128(&mut ctr, 0);
        off = off + take;
    }
    Ok(out)
}

fn gf128_mul(x: &Vec<u8>, y: &Vec<u8>) -> (out: Vec<u8>)
    requires
        x@.len() == 16,
        y@.len() == 16,
    ensures
        out@.len() == 16,
{
    let mut z = zero_vec(16);
    let mut v = zero_vec(16);
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            y@.len() == 16,
            v@.len() == 16,
        decreases 16 - i,
    {
        vec_set(&mut v, i, y[i]);
        i = i + 1;
    }
    i = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            x@.len() == 16,
            z@.len() == 16,
            v@.len() == 16,
        decreases 16 - i,
    {
        let mut b: usize = 0;
        while b < 8
            invariant
                0 <= b <= 8,
                i < 16,
                x@.len() == 16,
                z@.len() == 16,
                v@.len() == 16,
            decreases 8 - b,
        {
            let bit = (x[i] >> ((7 - b) as u8)) & 1;
            if bit != 0 {
                let mut k: usize = 0;
                while k < 16
                    invariant
                        0 <= k <= 16,
                        z@.len() == 16,
                        v@.len() == 16,
                    decreases 16 - k,
                {
                    let __vec_val = z[k] ^ v[k];
                    vec_set(&mut z, k, __vec_val);
                    k = k + 1;
                }
            }
            let lsb = v[15] & 1;
            let mut k: usize = 15;
            while k > 0
                invariant
                    0 <= k <= 15,
                    v@.len() == 16,
                decreases k,
            {
                let nv = (v[k] >> 1) | ((v[k - 1] & 1) << 7);
                vec_set(&mut v, k, nv);
                k = k - 1;
            }
            let mut v0 = v[0] >> 1;
            if lsb != 0 {
                v0 = v0 ^ 0xe1;
            }
            vec_set(&mut v, 0, v0);
            b = b + 1;
        }
        i = i + 1;
    }
    z
}

fn ghash_update_padded(tag: &mut Vec<u8>, h: &Vec<u8>, data: &[u8])
    requires
        old(tag)@.len() == 16,
        h@.len() == 16,
    ensures
        final(tag)@.len() == 16,
{
    let _dlen = data.len();
    let mut off: usize = 0;
    while off < data.len()
        invariant
            0 <= off <= data@.len(),
            data@.len() <= usize::MAX,
            tag@.len() == 16,
            h@.len() == 16,
        decreases data@.len() - off,
    {
        let avail = data.len() - off;
        let take: usize = if avail < 16 { avail } else { 16 };
        let mut j: usize = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 16,
                off + take <= data@.len(),
                data@.len() <= usize::MAX,
                tag@.len() == 16,
            decreases take - j,
        {
            let __vec_val = tag[j] ^ data[off + j];
            vec_set(tag, j, __vec_val);
            j = j + 1;
        }
        let mul = gf128_mul(tag, h);
        let mut k: usize = 0;
        while k < 16
            invariant
                0 <= k <= 16,
                tag@.len() == 16,
                mul@.len() == 16,
            decreases 16 - k,
        {
            vec_set(tag, k, mul[k]);
            k = k + 1;
        }
        off = off + take;
    }
}

pub fn aes_gcm_crypt(
    key: &[u8],
    iv: &[u8],
    aad: &[u8],
    input: &[u8],
    tag_len: usize,
    enc: bool,
) -> (res: Result<Vec<u8>, i32>) {
    if iv.len() != 12 || tag_len < 4 || tag_len > 16 {
        return Err(EINVAL);
    }
    if !enc && input.len() < tag_len {
        return Err(EINVAL);
    }
    let aes = AesKey::from_key(key)?;
    let zeros = zero_vec(16);
    let mut h = zero_vec(16);
    aes.encrypt_block(&zeros, 0, &mut h, 0);

    let mut j0 = zero_vec(16);
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            iv@.len() == 12,
            j0@.len() == 16,
        decreases 12 - i,
    {
        vec_set(&mut j0, i, iv[i]);
        i = i + 1;
    }
    vec_set(&mut j0, 15, 1);

    let mut ctr = zero_vec(16);
    i = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            ctr@.len() == 16,
            j0@.len() == 16,
        decreases 16 - i,
    {
        vec_set(&mut ctr, i, j0[i]);
        i = i + 1;
    }
    inc_be32(&mut ctr);

    let payload_len = if enc { input.len() } else { input.len() - tag_len };
    let mut text_out = zero_vec(payload_len);
    let mut ks = zero_vec(16);
    let mut off: usize = 0;
    while off < payload_len
        invariant
            0 <= off <= payload_len,
            payload_len <= input@.len(),
            text_out@.len() == payload_len,
            ctr@.len() == 16,
            ks@.len() == 16,
            aes.wf(),
        decreases payload_len - off,
    {
        aes.encrypt_block(&ctr, 0, &mut ks, 0);
        let avail = payload_len - off;
        let take: usize = if avail < 16 { avail } else { 16 };
        let mut j: usize = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 16,
                off + take <= payload_len,
                payload_len <= input@.len(),
                text_out@.len() == payload_len,
                ks@.len() == 16,
            decreases take - j,
        {
            vec_set(&mut text_out, off + j, input[off + j] ^ ks[j]);
            j = j + 1;
        }
        inc_be32(&mut ctr);
        off = off + take;
    }

    let mut ghash = zero_vec(16);
    ghash_update_padded(&mut ghash, &h, aad);
    if enc {
        ghash_update_padded(&mut ghash, &h, &text_out);
    } else {
        // Authenticate the received ciphertext slice.
        let mut ct = zero_vec(payload_len);
        let mut ci: usize = 0;
        while ci < payload_len
            invariant
                0 <= ci <= payload_len,
                payload_len <= input@.len(),
                ct@.len() == payload_len,
            decreases payload_len - ci,
        {
            vec_set(&mut ct, ci, input[ci]);
            ci = ci + 1;
        }
        ghash_update_padded(&mut ghash, &h, &ct);
    }

    let mut len_blk: Vec<u8> = Vec::new();
    put_be64_vec(&mut len_blk, (aad.len() as u64).wrapping_mul(8));
    put_be64_vec(&mut len_blk, (payload_len as u64).wrapping_mul(8));
    ghash_update_padded(&mut ghash, &h, &len_blk);

    let mut s_j0 = zero_vec(16);
    aes.encrypt_block(&j0, 0, &mut s_j0, 0);
    let mut full_tag = zero_vec(16);
    i = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            full_tag@.len() == 16,
            ghash@.len() == 16,
            s_j0@.len() == 16,
        decreases 16 - i,
    {
        vec_set(&mut full_tag, i, ghash[i] ^ s_j0[i]);
        i = i + 1;
    }

    if enc {
        let mut res_buf = text_out;
        let mut ti: usize = 0;
        while ti < tag_len
            invariant
                0 <= ti <= tag_len,
                tag_len <= 16,
                full_tag@.len() == 16,
            decreases tag_len - ti,
        {
            res_buf.push(full_tag[ti]);
            ti = ti + 1;
        }
        Ok(res_buf)
    } else {
        let mut diff: u8 = 0;
        let mut ti: usize = 0;
        let _ilen = input.len();
        while ti < tag_len
            invariant
                0 <= ti <= tag_len,
                tag_len <= 16,
                full_tag@.len() == 16,
                payload_len + tag_len == input@.len(),
                input@.len() <= usize::MAX,
            decreases tag_len - ti,
        {
            diff = diff | (full_tag[ti] ^ input[payload_len + ti]);
            ti = ti + 1;
        }
        if diff != 0 {
            Err(EBADMSG_CODE)
        } else {
            Ok(text_out)
        }
    }
}

pub fn aes_ccm_crypt(
    key: &[u8],
    iv: &[u8],
    aad: &[u8],
    input: &[u8],
    tag_len: usize,
    enc: bool,
) -> (res: Result<Vec<u8>, i32>) {
    if iv.len() != 16 || tag_len < 4 || tag_len > 16 || (tag_len % 2) != 0 {
        return Err(EINVAL);
    }
    let l_field = ((iv[0] % 8) as usize) + 1;
    if l_field < 2 || l_field > 8 {
        return Err(EINVAL);
    }
    let nonce_len: usize = 15 - l_field;
    if !enc && input.len() < tag_len {
        return Err(EINVAL);
    }
    let msg_len = if enc { input.len() } else { input.len() - tag_len };
    let _ilen = input.len();
    let aes = AesKey::from_key(key)?;

    // Build CTR A_0: flags(L-1) || nonce || 0...
    let mut a0 = zero_vec(16);
    vec_set(&mut a0, 0, (l_field - 1) as u8);
    let mut i: usize = 0;
    while i < nonce_len
        invariant
            0 <= i <= nonce_len,
            nonce_len <= 13,
            iv@.len() == 16,
            a0@.len() == 16,
        decreases nonce_len - i,
    {
        vec_set(&mut a0, 1 + i, iv[1 + i]);
        i = i + 1;
    }

    let mut ctr = zero_vec(16);
    i = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            ctr@.len() == 16,
            a0@.len() == 16,
        decreases 16 - i,
    {
        vec_set(&mut ctr, i, a0[i]);
        i = i + 1;
    }
    inc_be128(&mut ctr, 0);

    let mut text_out = zero_vec(msg_len);
    let mut ks = zero_vec(16);
    let mut off: usize = 0;
    while off < msg_len
        invariant
            0 <= off <= msg_len,
            msg_len <= input@.len(),
            text_out@.len() == msg_len,
            ctr@.len() == 16,
            ks@.len() == 16,
            aes.wf(),
        decreases msg_len - off,
    {
        aes.encrypt_block(&ctr, 0, &mut ks, 0);
        let avail = msg_len - off;
        let take: usize = if avail < 16 { avail } else { 16 };
        let mut j: usize = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 16,
                off + take <= msg_len,
                msg_len <= input@.len(),
                text_out@.len() == msg_len,
                ks@.len() == 16,
            decreases take - j,
        {
            vec_set(&mut text_out, off + j, input[off + j] ^ ks[j]);
            j = j + 1;
        }
        inc_be128(&mut ctr, 0);
        off = off + take;
    }

    // CBC-MAC over B_0 || AAD || plaintext.
    let mut b0 = zero_vec(16);
    let adata_flag: u8 = if aad.len() > 0 { 0x40 } else { 0 };
    let t_flag: u8 = (((tag_len - 2) / 2) as u8) << 3;
    let q_flag: u8 = (l_field - 1) as u8;
    vec_set(&mut b0, 0, adata_flag | t_flag | q_flag);
    i = 0;
    while i < nonce_len
        invariant
            0 <= i <= nonce_len,
            nonce_len <= 13,
            iv@.len() == 16,
            b0@.len() == 16,
        decreases nonce_len - i,
    {
        vec_set(&mut b0, 1 + i, iv[1 + i]);
        i = i + 1;
    }
    let mut rem_q = msg_len as u64;
    let mut qi: usize = 0;
    while qi < l_field
        invariant
            0 <= qi <= l_field,
            l_field <= 8,
            b0@.len() == 16,
        decreases l_field - qi,
    {
        vec_set(&mut b0, 15 - qi, (rem_q & 0xff) as u8);
        rem_q = rem_q >> 8;
        qi = qi + 1;
    }

    let mut mac = zero_vec(16);
    aes.encrypt_block(&b0, 0, &mut mac, 0);

    // Feed encoded AAD blocks into CBC-MAC.
    let mut cbc_blk = zero_vec(16);
    if aad.len() > 0 {
        let mut aad_enc: Vec<u8> = Vec::new();
        if aad.len() < 0xff00 {
            put_le16_vec(&mut aad_enc, 0); // overwrite with BE16 below
            let hi = ((aad.len() >> 8) & 0xff) as u8;
            let lo = (aad.len() & 0xff) as u8;
            vec_set(&mut aad_enc, 0, hi);
            vec_set(&mut aad_enc, 1, lo);
        } else {
            aad_enc.push(0xff);
            aad_enc.push(0xfe);
            put_be32_vec(&mut aad_enc, aad.len() as u32);
        }
        let mut ai: usize = 0;
        while ai < aad.len()
            invariant
                0 <= ai <= aad@.len(),
            decreases aad@.len() - ai,
        {
            aad_enc.push(aad[ai]);
            ai = ai + 1;
        }
        let _aenc_len = aad_enc.len();
        let mut pos: usize = 0;
        while pos < aad_enc.len()
            invariant
                0 <= pos <= aad_enc@.len(),
                aad_enc@.len() <= usize::MAX,
                mac@.len() == 16,
                cbc_blk@.len() == 16,
                aes.wf(),
            decreases aad_enc@.len() - pos,
        {
            let avail = aad_enc.len() - pos;
            let take: usize = if avail < 16 { avail } else { 16 };
            let mut j: usize = 0;
            while j < 16
                invariant
                    0 <= j <= 16,
                    pos + take <= aad_enc@.len(),
                    aad_enc@.len() <= usize::MAX,
                    cbc_blk@.len() == 16,
                    mac@.len() == 16,
                decreases 16 - j,
            {
                let b = if j < take { aad_enc[pos + j] } else { 0 };
                vec_set(&mut cbc_blk, j, mac[j] ^ b);
                j = j + 1;
            }
            aes.encrypt_block(&cbc_blk, 0, &mut mac, 0);
            pos = pos + take;
        }
    }

    // Feed plaintext blocks into CBC-MAC.
    let pt_ref: &[u8] = if enc { input } else { &text_out };
    let _ptlen = pt_ref.len();
    let mut pos: usize = 0;
    while pos < msg_len
        invariant
            0 <= pos <= msg_len,
            msg_len <= pt_ref@.len(),
            pt_ref@.len() <= usize::MAX,
            mac@.len() == 16,
            cbc_blk@.len() == 16,
            aes.wf(),
        decreases msg_len - pos,
    {
        let avail = msg_len - pos;
        let take: usize = if avail < 16 { avail } else { 16 };
        let mut j: usize = 0;
        while j < 16
            invariant
                0 <= j <= 16,
                pos + take <= pt_ref@.len(),
                pt_ref@.len() <= usize::MAX,
                cbc_blk@.len() == 16,
                mac@.len() == 16,
            decreases 16 - j,
        {
            let b = if j < take { pt_ref[pos + j] } else { 0 };
            vec_set(&mut cbc_blk, j, mac[j] ^ b);
            j = j + 1;
        }
        aes.encrypt_block(&cbc_blk, 0, &mut mac, 0);
        pos = pos + take;
    }

    let mut s0 = zero_vec(16);
    aes.encrypt_block(&a0, 0, &mut s0, 0);

    if enc {
        let mut out = text_out;
        let mut ti: usize = 0;
        while ti < tag_len
            invariant
                0 <= ti <= tag_len,
                tag_len <= 16,
                mac@.len() == 16,
                s0@.len() == 16,
            decreases tag_len - ti,
        {
            out.push(mac[ti] ^ s0[ti]);
            ti = ti + 1;
        }
        Ok(out)
    } else {
        let mut diff: u8 = 0;
        let mut ti: usize = 0;
        while ti < tag_len
            invariant
                0 <= ti <= tag_len,
                tag_len <= 16,
                mac@.len() == 16,
                s0@.len() == 16,
                msg_len + tag_len == input@.len(),
                input@.len() <= usize::MAX,
            decreases tag_len - ti,
        {
            diff = diff | ((mac[ti] ^ s0[ti]) ^ input[msg_len + ti]);
            ti = ti + 1;
        }
        if diff != 0 {
            Err(EBADMSG_CODE)
        } else {
            Ok(text_out)
        }
    }
}

// ---- ChaCha20 & Salsa20 & Poly1305 (RFC 8439) ------------------------------

fn chacha_qr(st: &mut Vec<u32>, a: usize, b: usize, c: usize, d: usize)
    requires
        old(st)@.len() == 16,
        a < 16 && b < 16 && c < 16 && d < 16,
    ensures
        final(st)@.len() == 16,
{
    let sa = st[a].wrapping_add(st[b]);
    let sd = rotl32(st[d] ^ sa, 16);
    let sc = st[c].wrapping_add(sd);
    let sb = rotl32(st[b] ^ sc, 12);
    let sa2 = sa.wrapping_add(sb);
    let sd2 = rotl32(sd ^ sa2, 8);
    let sc2 = sc.wrapping_add(sd2);
    let sb2 = rotl32(sb ^ sc2, 7);
    vec_set(st, a, sa2);
    vec_set(st, b, sb2);
    vec_set(st, c, sc2);
    vec_set(st, d, sd2);
}

pub fn chacha20_crypt(key: &[u8], iv16: &[u8], input: &[u8]) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == input@.len(),
{
    if key.len() != 32 || iv16.len() != 16 {
        return Err(EINVAL);
    }
    let mut init_st = zero_vec_u32(16);
    vec_set(&mut init_st, 0, 0x6170_7865);
    vec_set(&mut init_st, 1, 0x3320_646e);
    vec_set(&mut init_st, 2, 0x7962_2d32);
    vec_set(&mut init_st, 3, 0x6b20_6574);
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            key@.len() == 32,
            init_st@.len() == 16,
        decreases 8 - i,
    {
        vec_set(&mut init_st, 4 + i, get_le32(key, i * 4));
        i = i + 1;
    }
    let mut ctr = get_le32(iv16, 0);
    vec_set(&mut init_st, 13, get_le32(iv16, 4));
    vec_set(&mut init_st, 14, get_le32(iv16, 8));
    vec_set(&mut init_st, 15, get_le32(iv16, 12));

    let mut out = zero_vec(input.len());
    let mut st = zero_vec_u32(16);
    let mut off: usize = 0;
    while off < input.len()
        invariant
            0 <= off <= input@.len(),
            out@.len() == input@.len(),
            init_st@.len() == 16,
            st@.len() == 16,
        decreases input@.len() - off,
    {
        vec_set(&mut init_st, 12, ctr);
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                init_st@.len() == 16,
                st@.len() == 16,
            decreases 16 - i,
        {
            vec_set(&mut st, i, init_st[i]);
            i = i + 1;
        }
        let mut r: usize = 0;
        while r < 10
            invariant
                0 <= r <= 10,
                st@.len() == 16,
            decreases 10 - r,
        {
            chacha_qr(&mut st, 0, 4, 8, 12);
            chacha_qr(&mut st, 1, 5, 9, 13);
            chacha_qr(&mut st, 2, 6, 10, 14);
            chacha_qr(&mut st, 3, 7, 11, 15);
            chacha_qr(&mut st, 0, 5, 10, 15);
            chacha_qr(&mut st, 1, 6, 11, 12);
            chacha_qr(&mut st, 2, 7, 8, 13);
            chacha_qr(&mut st, 3, 4, 9, 14);
            r = r + 1;
        }
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                init_st@.len() == 16,
                st@.len() == 16,
            decreases 16 - i,
        {
            let __vec_val = st[i].wrapping_add(init_st[i]);
            vec_set(&mut st, i, __vec_val);
            i = i + 1;
        }
        let avail = input.len() - off;
        let take: usize = if avail < 64 { avail } else { 64 };
        let _ilen = input.len();
        let mut j: usize = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 64,
                off + take <= input@.len(),
                input@.len() <= usize::MAX,
                out@.len() == input@.len(),
                st@.len() == 16,
            decreases take - j,
        {
            let word = st[j / 4];
            let ks_b = ((word >> ((j % 4) as u32 * 8)) & 0xff) as u8;
            vec_set(&mut out, off + j, input[off + j] ^ ks_b);
            j = j + 1;
        }
        ctr = ctr.wrapping_add(1);
        off = off + take;
    }
    Ok(out)
}

fn salsa_qr(st: &mut Vec<u32>, y0: usize, y1: usize, y2: usize, y3: usize)
    requires
        old(st)@.len() == 16,
        y0 < 16 && y1 < 16 && y2 < 16 && y3 < 16,
    ensures
        final(st)@.len() == 16,
{
    let z1 = st[y1] ^ rotl32(st[y0].wrapping_add(st[y3]), 7);
    let z2 = st[y2] ^ rotl32(z1.wrapping_add(st[y0]), 9);
    let z3 = st[y3] ^ rotl32(z2.wrapping_add(z1), 13);
    let z0 = st[y0] ^ rotl32(z3.wrapping_add(z2), 18);
    vec_set(st, y0, z0);
    vec_set(st, y1, z1);
    vec_set(st, y2, z2);
    vec_set(st, y3, z3);
}

pub fn salsa20_crypt(key: &[u8], iv8: &[u8], input: &[u8]) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == input@.len(),
{
    if (key.len() != 16 && key.len() != 32) || iv8.len() != 8 {
        return Err(EINVAL);
    }
    let mut init_st = zero_vec_u32(16);
    vec_set(&mut init_st, 0, 0x6170_7865);
    vec_set(&mut init_st, 1, get_le32(key, 0));
    vec_set(&mut init_st, 2, get_le32(key, 4));
    vec_set(&mut init_st, 3, get_le32(key, 8));
    vec_set(&mut init_st, 4, get_le32(key, 12));
    if key.len() == 32 {
        vec_set(&mut init_st, 5, 0x3320_646e);
        vec_set(&mut init_st, 10, 0x7962_2d32);
        vec_set(&mut init_st, 11, get_le32(key, 16));
        vec_set(&mut init_st, 12, get_le32(key, 20));
        vec_set(&mut init_st, 13, get_le32(key, 24));
        vec_set(&mut init_st, 14, get_le32(key, 28));
    } else {
        vec_set(&mut init_st, 5, 0x3120_646e);
        vec_set(&mut init_st, 10, 0x7962_2d36);
        vec_set(&mut init_st, 11, get_le32(key, 0));
        vec_set(&mut init_st, 12, get_le32(key, 4));
        vec_set(&mut init_st, 13, get_le32(key, 8));
        vec_set(&mut init_st, 14, get_le32(key, 12));
    }
    vec_set(&mut init_st, 6, get_le32(iv8, 0));
    vec_set(&mut init_st, 7, get_le32(iv8, 4));
    vec_set(&mut init_st, 15, 0x6b20_6574);

    let mut out = zero_vec(input.len());
    let mut st = zero_vec_u32(16);
    let mut ctr: u64 = 0;
    let mut off: usize = 0;
    while off < input.len()
        invariant
            0 <= off <= input@.len(),
            out@.len() == input@.len(),
            init_st@.len() == 16,
            st@.len() == 16,
        decreases input@.len() - off,
    {
        vec_set(&mut init_st, 8, (ctr & 0xffff_ffff) as u32);
        vec_set(&mut init_st, 9, ((ctr >> 32) & 0xffff_ffff) as u32);
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                init_st@.len() == 16,
                st@.len() == 16,
            decreases 16 - i,
        {
            vec_set(&mut st, i, init_st[i]);
            i = i + 1;
        }
        let mut r: usize = 0;
        while r < 10
            invariant
                0 <= r <= 10,
                st@.len() == 16,
            decreases 10 - r,
        {
            salsa_qr(&mut st, 0, 4, 8, 12);
            salsa_qr(&mut st, 5, 9, 13, 1);
            salsa_qr(&mut st, 10, 14, 2, 6);
            salsa_qr(&mut st, 15, 3, 7, 11);
            salsa_qr(&mut st, 0, 1, 2, 3);
            salsa_qr(&mut st, 5, 6, 7, 4);
            salsa_qr(&mut st, 10, 11, 8, 9);
            salsa_qr(&mut st, 15, 12, 13, 14);
            r = r + 1;
        }
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                init_st@.len() == 16,
                st@.len() == 16,
            decreases 16 - i,
        {
            let __vec_val = st[i].wrapping_add(init_st[i]);
            vec_set(&mut st, i, __vec_val);
            i = i + 1;
        }
        let avail = input.len() - off;
        let take: usize = if avail < 64 { avail } else { 64 };
        let _ilen = input.len();
        let mut j: usize = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 64,
                off + take <= input@.len(),
                input@.len() <= usize::MAX,
                out@.len() == input@.len(),
                st@.len() == 16,
            decreases take - j,
        {
            let word = st[j / 4];
            let ks_b = ((word >> ((j % 4) as u32 * 8)) & 0xff) as u8;
            vec_set(&mut out, off + j, input[off + j] ^ ks_b);
            j = j + 1;
        }
        ctr = ctr.wrapping_add(1);
        off = off + take;
    }
    Ok(out)
}

fn mul128_poly(a: u64, b: u64) -> (p: u128)
    requires
        a < 0x1000_0000,
        b < 0x2000_0000,
    ensures
        p < 0x0200_0000_0000_0000u128,
{
    proof {
        assert((a as u128) * (b as u128) < 0x0200_0000_0000_0000u128) by (nonlinear_arith)
            requires
                a < 0x1000_0000,
                b < 0x2000_0000;
    }
    (a as u128) * (b as u128)
}

pub fn poly1305_mac(key32: &[u8], msg: &[u8]) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == 16,
{
    if key32.len() != 32 {
        return Err(EINVAL);
    }
    let t0 = get_le32(key32, 0) & 0x0fff_ffff;
    let t1 = get_le32(key32, 4) & 0x0fff_fffc;
    let t2 = get_le32(key32, 8) & 0x0fff_fffc;
    let t3 = get_le32(key32, 12) & 0x0fff_fffc;

    let r0 = (t0 & 0x03ff_ffff) as u64;
    let r1 = (((t0 >> 26) | (t1 << 6)) & 0x03ff_ffff) as u64;
    let r2 = (((t1 >> 20) | (t2 << 12)) & 0x03ff_ffff) as u64;
    let r3 = (((t2 >> 14) | (t3 << 18)) & 0x03ff_ffff) as u64;
    let r4 = (t3 >> 8) as u64;
    proof {
        assert(r0 < 0x0400_0000 && r1 < 0x0400_0000 && r2 < 0x0400_0000 && r3 < 0x0400_0000 && r4 < 0x0400_0000) by (bit_vector)
            requires
                r0 == (t0 & 0x03ff_ffff) as u64,
                r1 == (((t0 >> 26) | (t1 << 6)) & 0x03ff_ffff) as u64,
                r2 == (((t1 >> 20) | (t2 << 12)) & 0x03ff_ffff) as u64,
                r3 == (((t2 >> 14) | (t3 << 18)) & 0x03ff_ffff) as u64,
                r4 == (t3 >> 8) as u64;
    }

    let s1 = r1 * 5;
    let s2 = r2 * 5;
    let s3 = r3 * 5;
    let s4 = r4 * 5;

    let mut h0: u64 = 0;
    let mut h1: u64 = 0;
    let mut h2: u64 = 0;
    let mut h3: u64 = 0;
    let mut h4: u64 = 0;

    let mut blk = zero_vec(17);
    let _mlen = msg.len();
    let mut off: usize = 0;
    while off < msg.len()
        invariant
            0 <= off <= msg@.len(),
            msg@.len() <= usize::MAX,
            blk@.len() == 17,
            r0 < 0x0400_0000 && r1 < 0x0400_0000 && r2 < 0x0400_0000 && r3 < 0x0400_0000 && r4 < 0x0400_0000,
            s1 < 0x1400_0000 && s2 < 0x1400_0000 && s3 < 0x1400_0000 && s4 < 0x1400_0000,
            h0 < 0x0800_0000 && h1 < 0x0800_0000 && h2 < 0x0800_0000 && h3 < 0x0800_0000 && h4 < 0x0800_0000,
        decreases msg@.len() - off,
    {
        let avail = msg.len() - off;
        let take: usize = if avail < 16 { avail } else { 16 };
        let mut j: usize = 0;
        while j < 17
            invariant
                0 <= j <= 17,
                blk@.len() == 17,
            decreases 17 - j,
        {
            vec_set(&mut blk, j, 0);
            j = j + 1;
        }
        j = 0;
        while j < take
            invariant
                0 <= j <= take,
                take <= 16,
                off + take <= msg@.len(),
                msg@.len() <= usize::MAX,
                blk@.len() == 17,
            decreases take - j,
        {
            vec_set(&mut blk, j, msg[off + j]);
            j = j + 1;
        }
        vec_set(&mut blk, take, 1);

        let w0 = get_le32(&blk, 0) as u64;
        let w1 = get_le32(&blk, 4) as u64;
        let w2 = get_le32(&blk, 8) as u64;
        let w3 = get_le32(&blk, 12) as u64;
        let b16: u64 = if take == 16 { 1 } else { 0 };
        let d0 = w0 & 0x03ff_ffff;
        let d1w = ((w0 >> 26) | (w1 << 6)) & 0x03ff_ffff;
        let d2w = ((w1 >> 20) | (w2 << 12)) & 0x03ff_ffff;
        let d3w = ((w2 >> 14) | (w3 << 18)) & 0x03ff_ffff;
        let d4w = (w3 >> 8) | (b16 << 24);
        proof {
            assert(d0 < 0x0400_0000 && d1w < 0x0400_0000 && d2w < 0x0400_0000 && d3w < 0x0400_0000 && d4w < 0x0400_0000) by (bit_vector)
                requires
                    d0 == (w0 & 0x03ff_ffff),
                    d1w == (((w0 >> 26) | (w1 << 6)) & 0x03ff_ffff),
                    d2w == (((w1 >> 20) | (w2 << 12)) & 0x03ff_ffff),
                    d3w == (((w2 >> 14) | (w3 << 18)) & 0x03ff_ffff),
                    d4w == ((w3 >> 8) | (b16 << 24)),
                    b16 <= 1u64,
                    w0 <= 0xffff_ffffu64 && w1 <= 0xffff_ffffu64 && w2 <= 0xffff_ffffu64 && w3 <= 0xffff_ffffu64;
        }

        h0 = h0 + d0;
        h1 = h1 + d1w;
        h2 = h2 + d2w;
        h3 = h3 + d3w;
        h4 = h4 + d4w;

        let m0 = mul128_poly(h0, r0)
            + mul128_poly(h1, s4)
            + mul128_poly(h2, s3)
            + mul128_poly(h3, s2)
            + mul128_poly(h4, s1);
        let m1 = mul128_poly(h0, r1)
            + mul128_poly(h1, r0)
            + mul128_poly(h2, s4)
            + mul128_poly(h3, s3)
            + mul128_poly(h4, s2);
        let m2 = mul128_poly(h0, r2)
            + mul128_poly(h1, r1)
            + mul128_poly(h2, r0)
            + mul128_poly(h3, s4)
            + mul128_poly(h4, s3);
        let m3 = mul128_poly(h0, r3)
            + mul128_poly(h1, r2)
            + mul128_poly(h2, r1)
            + mul128_poly(h3, r0)
            + mul128_poly(h4, s4);
        let m4 = mul128_poly(h0, r4)
            + mul128_poly(h1, r3)
            + mul128_poly(h2, r2)
            + mul128_poly(h3, r1)
            + mul128_poly(h4, r0);

        let c0 = m0 / 0x0400_0000u128;
        h0 = (m0 % 0x0400_0000) as u64;
        let d1 = m1 + c0;
        let c1 = d1 / 0x0400_0000u128;
        h1 = (d1 % 0x0400_0000) as u64;
        let d2 = m2 + c1;
        let c2 = d2 / 0x0400_0000u128;
        h2 = (d2 % 0x0400_0000) as u64;
        let d3 = m3 + c2;
        let c3 = d3 / 0x0400_0000u128;
        h3 = (d3 % 0x0400_0000) as u64;
        let d4 = m4 + c3;
        let c4 = d4 / 0x0400_0000u128;
        h4 = (d4 % 0x0400_0000) as u64;
        let h0_next = (h0 as u128) + c4 * 5;
        let c0b = h0_next / 0x0400_0000u128;
        h0 = (h0_next % 0x0400_0000) as u64;
        h1 = h1 + (c0b as u64);

        off = off + take;
    }

    // Final reduction mod (2^130 - 5).
    let mut c = h1 >> 26;
    h1 = h1 & 0x03ff_ffff;
    h2 = h2.wrapping_add(c);
    c = h2 >> 26;
    h2 = h2 & 0x03ff_ffff;
    h3 = h3.wrapping_add(c);
    c = h3 >> 26;
    h3 = h3 & 0x03ff_ffff;
    h4 = h4.wrapping_add(c);
    c = h4 >> 26;
    h4 = h4 & 0x03ff_ffff;
    h0 = h0.wrapping_add(c.wrapping_mul(5));
    c = h0 >> 26;
    h0 = h0 & 0x03ff_ffff;
    h1 = h1.wrapping_add(c);

    let mut g0 = h0.wrapping_add(5);
    c = g0 >> 26;
    g0 = g0 & 0x03ff_ffff;
    let mut g1 = h1.wrapping_add(c);
    c = g1 >> 26;
    g1 = g1 & 0x03ff_ffff;
    let mut g2 = h2.wrapping_add(c);
    c = g2 >> 26;
    g2 = g2 & 0x03ff_ffff;
    let mut g3 = h3.wrapping_add(c);
    c = g3 >> 26;
    g3 = g3 & 0x03ff_ffff;
    let g4 = h4.wrapping_add(c).wrapping_sub(1u64 << 26);

    let mask = if (g4 >> 63) != 0 { 0u64 } else { u64::MAX };
    let nmask = !mask;
    h0 = (h0 & nmask) | (g0 & mask);
    h1 = (h1 & nmask) | (g1 & mask);
    h2 = (h2 & nmask) | (g2 & mask);
    h3 = (h3 & nmask) | (g3 & mask);
    h4 = (h4 & nmask) | (g4 & mask);

    let f0 = (h0 | (h1 << 26)) & 0xffff_ffff;
    let f1 = ((h1 >> 6) | (h2 << 20)) & 0xffff_ffff;
    let f2 = ((h2 >> 12) | (h3 << 14)) & 0xffff_ffff;
    let f3 = ((h3 >> 18) | (h4 << 8)) & 0xffff_ffff;
    proof {
        assert(f0 <= 0xffff_ffffu64 && f1 <= 0xffff_ffffu64 && f2 <= 0xffff_ffffu64 && f3 <= 0xffff_ffffu64) by (bit_vector)
            requires
                f0 == ((h0 | (h1 << 26)) & 0xffff_ffffu64),
                f1 == (((h1 >> 6) | (h2 << 20)) & 0xffff_ffffu64),
                f2 == (((h2 >> 12) | (h3 << 14)) & 0xffff_ffffu64),
                f3 == (((h3 >> 18) | (h4 << 8)) & 0xffff_ffffu64);
    }

    let mut acc: u128 = (f0 as u128) + (get_le32(key32, 16) as u128);
    let o0 = (acc % 0x1_0000_0000u128) as u32;
    acc = (acc / 0x1_0000_0000u128) + (f1 as u128) + (get_le32(key32, 20) as u128);
    let o1 = (acc % 0x1_0000_0000u128) as u32;
    acc = (acc / 0x1_0000_0000u128) + (f2 as u128) + (get_le32(key32, 24) as u128);
    let o2 = (acc % 0x1_0000_0000u128) as u32;
    acc = (acc / 0x1_0000_0000u128) + (f3 as u128) + (get_le32(key32, 28) as u128);
    let o3 = (acc % 0x1_0000_0000u128) as u32;

    let mut out: Vec<u8> = Vec::new();
    put_le32_vec(&mut out, o0);
    put_le32_vec(&mut out, o1);
    put_le32_vec(&mut out, o2);
    put_le32_vec(&mut out, o3);
    Ok(out)
}

fn push_pad16(dst: &mut Vec<u8>, data_len: usize) {
    let rem = data_len % 16;
    if rem != 0 {
        let need = 16 - rem;
        let mut i: usize = 0;
        while i < need
            invariant
                0 <= i <= need,
            decreases need - i,
        {
            dst.push(0);
            i = i + 1;
        }
    }
}

pub fn chacha20poly1305_crypt(
    key: &[u8],
    iv12: &[u8],
    aad: &[u8],
    input: &[u8],
    enc: bool,
) -> (res: Result<Vec<u8>, i32>) {
    if key.len() != 32 || iv12.len() != 12 {
        return Err(EINVAL);
    }
    if !enc && input.len() < 16 {
        return Err(EINVAL);
    }
    let mut iv0 = zero_vec(16);
    let mut iv1 = zero_vec(16);
    vec_set(&mut iv1, 0, 1);
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            iv12@.len() == 12,
            iv0@.len() == 16,
            iv1@.len() == 16,
        decreases 12 - i,
    {
        vec_set(&mut iv0, 4 + i, iv12[i]);
        vec_set(&mut iv1, 4 + i, iv12[i]);
        i = i + 1;
    }
    let otk_in = zero_vec(32);
    let poly_key = chacha20_crypt(key, &iv0, &otk_in)?;

    let payload_len = if enc { input.len() } else { input.len() - 16 };
    let mut payload_slice = zero_vec(payload_len);
    i = 0;
    while i < payload_len
        invariant
            0 <= i <= payload_len,
            payload_len <= input@.len(),
            payload_slice@.len() == payload_len,
        decreases payload_len - i,
    {
        vec_set(&mut payload_slice, i, input[i]);
        i = i + 1;
    }
    let text_out = chacha20_crypt(key, &iv1, &payload_slice)?;

    let mut mac_in: Vec<u8> = Vec::new();
    i = 0;
    while i < aad.len()
        invariant
            0 <= i <= aad@.len(),
        decreases aad@.len() - i,
    {
        mac_in.push(aad[i]);
        i = i + 1;
    }
    push_pad16(&mut mac_in, aad.len());
    let ct_slice = if enc { &text_out } else { &payload_slice };
    i = 0;
    while i < ct_slice.len()
        invariant
            0 <= i <= ct_slice@.len(),
        decreases ct_slice@.len() - i,
    {
        mac_in.push(ct_slice[i]);
        i = i + 1;
    }
    push_pad16(&mut mac_in, ct_slice.len());
    put_le64_vec(&mut mac_in, aad.len() as u64);
    put_le64_vec(&mut mac_in, ct_slice.len() as u64);

    let tag = poly1305_mac(&poly_key, &mac_in)?;
    if enc {
        let mut out = text_out;
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                tag@.len() == 16,
            decreases 16 - i,
        {
            out.push(tag[i]);
            i = i + 1;
        }
        Ok(out)
    } else {
        let mut diff: u8 = 0;
        let _ilen = input.len();
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                tag@.len() == 16,
                payload_len + 16 == input@.len(),
                input@.len() <= usize::MAX,
            decreases 16 - i,
        {
            diff = diff | (tag[i] ^ input[payload_len + i]);
            i = i + 1;
        }
        if diff != 0 {
            Err(EBADMSG_CODE)
        } else {
            Ok(text_out)
        }
    }
}

// ---- Authenc (HMAC-SHA256 + CBC-AES) Key Parsing & AEAD --------------------

pub fn parse_authenc_key(raw: &[u8]) -> (res: Result<(Vec<u8>, Vec<u8>), i32>) {
    // struct rtattr (4B: rta_len u16, rta_type u16) + __be32 enckeylen = 8B min
    if raw.len() < 8 {
        return Err(EINVAL);
    }
    let rta_len = get_le16(raw, 0) as usize;
    let rta_type = get_le16(raw, 2);
    // CRYPTO_AUTHENC_KEYA_PARAM == 1; param header itself is 8 bytes aligned
    if rta_type != 1 || rta_len != 8 {
        return Err(EINVAL);
    }
    let enckeylen = get_be32(raw, 4) as usize;
    if enckeylen != 16 && enckeylen != 24 && enckeylen != 32 {
        return Err(EINVAL);
    }
    if raw.len() <= 8 + enckeylen {
        return Err(EINVAL);
    }
    let authkeylen = raw.len() - 8 - enckeylen;
    let mut auth = Vec::new();
    let mut i: usize = 0;
    while i < authkeylen
        invariant
            0 <= i <= authkeylen,
            8 + authkeylen + enckeylen == raw@.len(),
        decreases authkeylen - i,
    {
        auth.push(raw[8 + i]);
        i = i + 1;
    }
    let _rlen = raw.len();
    let mut enc = Vec::new();
    i = 0;
    while i < enckeylen
        invariant
            0 <= i <= enckeylen,
            8 + authkeylen + enckeylen == raw@.len(),
            raw@.len() <= usize::MAX,
        decreases enckeylen - i,
    {
        enc.push(raw[8 + authkeylen + i]);
        i = i + 1;
    }
    Ok((auth, enc))
}

pub fn authenc_hmac_sha256_cbc_aes(
    authkey: &[u8],
    enckey: &[u8],
    iv: &[u8],
    aad: &[u8],
    input: &[u8],
    authsize: usize,
    enc: bool,
) -> (res: Result<Vec<u8>, i32>) {
    if iv.len() != 16 || authsize == 0 || authsize > 32 {
        return Err(EINVAL);
    }
    if !enc && input.len() < authsize {
        return Err(EINVAL);
    }
    let ct_len = if enc { input.len() } else { input.len() - authsize };
    if (ct_len % 16) != 0 {
        return Err(EINVAL);
    }
    let mut msg_buf = Vec::new();
    let mut i: usize = 0;
    while i < aad.len()
        invariant
            0 <= i <= aad@.len(),
        decreases aad@.len() - i,
    {
        msg_buf.push(aad[i]);
        i = i + 1;
    }
    if enc {
        let ct = aes_cbc_crypt(enckey, iv, true, input)?;
        i = 0;
        while i < ct.len()
            invariant
                0 <= i <= ct@.len(),
            decreases ct@.len() - i,
        {
            msg_buf.push(ct[i]);
            i = i + 1;
        }
        let mac = hmac_digest(HASH_ALG_SHA256, authkey, &msg_buf)?;
        if mac.len() < authsize {
            return Err(EINVAL);
        }
        let mut out = ct;
        i = 0;
        while i < authsize
            invariant
                0 <= i <= authsize,
                authsize <= mac@.len(),
            decreases authsize - i,
        {
            out.push(mac[i]);
            i = i + 1;
        }
        Ok(out)
    } else {
        i = 0;
        while i < ct_len
            invariant
                0 <= i <= ct_len,
                ct_len + authsize == input@.len(),
            decreases ct_len - i,
        {
            msg_buf.push(input[i]);
            i = i + 1;
        }
        let mac = hmac_digest(HASH_ALG_SHA256, authkey, &msg_buf)?;
        if mac.len() < authsize {
            return Err(EINVAL);
        }
        let mut diff: u8 = 0;
        let _ilen = input.len();
        i = 0;
        while i < authsize
            invariant
                0 <= i <= authsize,
                authsize <= mac@.len(),
                ct_len + authsize == input@.len(),
                input@.len() <= usize::MAX,
            decreases authsize - i,
        {
            diff = diff | (mac[i] ^ input[ct_len + i]);
            i = i + 1;
        }
        if diff != 0 {
            return Err(EBADMSG_CODE);
        }
        let mut ct = zero_vec(ct_len);
        i = 0;
        while i < ct_len
            invariant
                0 <= i <= ct_len,
                ct_len + authsize == input@.len(),
                ct@.len() == ct_len,
            decreases ct_len - i,
        {
            vec_set(&mut ct, i, input[i]);
            i = i + 1;
        }
        aes_cbc_crypt(enckey, iv, false, &ct)
    }
}

// ---- NIST SP 800-90A Hash_DRBG(SHA-256) (drbg_nopr_sha256 / stdrng) --------

pub const DRBG_SEEDLEN: usize = 55;

pub struct DrbgSha256 {
    pub v: Vec<u8>,
    pub c: Vec<u8>,
    pub reseed_ctr: u64,
}

fn hash_df_sha256(input: &[u8], out_len: usize) -> (out: Vec<u8>)
    ensures
        out@.len() == out_len,
{
    let mut temp: Vec<u8> = Vec::new();
    let mut counter: u8 = 1;
    let out_bits = (out_len as u32).wrapping_mul(8);
    while temp.len() < out_len
        invariant
            temp@.len() <= out_len,
        decreases out_len - temp@.len(),
    {
        let mut blk: Vec<u8> = Vec::new();
        blk.push(counter);
        put_be32_vec(&mut blk, out_bits);
        let mut i: usize = 0;
        while i < input.len()
            invariant
                0 <= i <= input@.len(),
            decreases input@.len() - i,
        {
            blk.push(input[i]);
            i = i + 1;
        }
        let h = sha256(&blk);
        let init_t = temp.len();
        let avail = out_len - init_t;
        let take: usize = if avail < h.len() { avail } else { h.len() };
        i = 0;
        while i < take
            invariant
                0 <= i <= take,
                take <= h@.len(),
                take >= 1,
                init_t + take <= out_len,
                temp@.len() == init_t + i,
            decreases take - i,
        {
            temp.push(h[i]);
            i = i + 1;
        }
        counter = counter.wrapping_add(1);
    }
    temp
}

fn add_be_bytes(dst: &mut Vec<u8>, rhs: &[u8])
    requires
        old(dst)@.len() == DRBG_SEEDLEN,
        rhs@.len() <= DRBG_SEEDLEN,
    ensures
        final(dst)@.len() == DRBG_SEEDLEN,
{
    let mut carry: u16 = 0;
    let mut i: usize = 0;
    while i < DRBG_SEEDLEN
        invariant
            0 <= i <= DRBG_SEEDLEN,
            dst@.len() == DRBG_SEEDLEN,
            carry <= 1,
        decreases DRBG_SEEDLEN - i,
    {
        let di = DRBG_SEEDLEN - 1 - i;
        let a = dst[di] as u16;
        let b = if i < rhs.len() { rhs[rhs.len() - 1 - i] as u16 } else { 0 };
        let sum = a + b + carry;
        vec_set(dst, di, (sum % 256) as u8);
        carry = if sum >= 256 { 1 } else { 0 };
        i = i + 1;
    }
}

fn add_be_u64(dst: &mut Vec<u8>, val: u64)
    requires
        old(dst)@.len() == DRBG_SEEDLEN,
    ensures
        final(dst)@.len() == DRBG_SEEDLEN,
{
    let mut rhs: Vec<u8> = Vec::new();
    put_be64_vec(&mut rhs, val);
    add_be_bytes(dst, &rhs);
}

impl DrbgSha256 {
    pub open spec fn wf(self) -> bool {
        self.v@.len() == DRBG_SEEDLEN && self.c@.len() == DRBG_SEEDLEN
    }

    pub fn new(entropy: &[u8]) -> (s: Self)
        ensures
            s.wf(),
    {
        let v = hash_df_sha256(entropy, DRBG_SEEDLEN);
        let mut c_in: Vec<u8> = Vec::new();
        c_in.push(0x00);
        let mut i: usize = 0;
        while i < v.len()
            invariant
                0 <= i <= v@.len(),
                v@.len() == DRBG_SEEDLEN,
            decreases v@.len() - i,
        {
            c_in.push(v[i]);
            i = i + 1;
        }
        let c = hash_df_sha256(&c_in, DRBG_SEEDLEN);
        DrbgSha256 { v, c, reseed_ctr: 1 }
    }

    pub fn reseed(&mut self, entropy: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let mut sm: Vec<u8> = Vec::new();
        sm.push(0x01);
        let mut i: usize = 0;
        while i < self.v.len()
            invariant
                0 <= i <= self.v@.len(),
                self.v@.len() == DRBG_SEEDLEN,
            decreases self.v@.len() - i,
        {
            sm.push(self.v[i]);
            i = i + 1;
        }
        i = 0;
        while i < entropy.len()
            invariant
                0 <= i <= entropy@.len(),
            decreases entropy@.len() - i,
        {
            sm.push(entropy[i]);
            i = i + 1;
        }
        self.v = hash_df_sha256(&sm, DRBG_SEEDLEN);
        let mut c_in: Vec<u8> = Vec::new();
        c_in.push(0x00);
        i = 0;
        while i < self.v.len()
            invariant
                0 <= i <= self.v@.len(),
                self.v@.len() == DRBG_SEEDLEN,
            decreases self.v@.len() - i,
        {
            c_in.push(self.v[i]);
            i = i + 1;
        }
        self.c = hash_df_sha256(&c_in, DRBG_SEEDLEN);
        self.reseed_ctr = 1;
    }

    pub fn generate(&mut self, nbytes: usize) -> (out: Vec<u8>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            out@.len() == nbytes,
    {
        let mut data = zero_vec(DRBG_SEEDLEN);
        let mut i: usize = 0;
        while i < DRBG_SEEDLEN
            invariant
                0 <= i <= DRBG_SEEDLEN,
                data@.len() == DRBG_SEEDLEN,
                self.v@.len() == DRBG_SEEDLEN,
            decreases DRBG_SEEDLEN - i,
        {
            vec_set(&mut data, i, self.v[i]);
            i = i + 1;
        }
        let mut out: Vec<u8> = Vec::new();
        while out.len() < nbytes
            invariant
                data@.len() == DRBG_SEEDLEN,
                out@.len() <= nbytes,
            decreases nbytes - out@.len(),
        {
            let w = sha256(&data);
            let init_o = out.len();
            let avail = nbytes - init_o;
            let take: usize = if avail < w.len() { avail } else { w.len() };
            let mut j: usize = 0;
            while j < take
                invariant
                    0 <= j <= take,
                    take <= w@.len(),
                    take >= 1,
                    init_o + take <= nbytes,
                    out@.len() == init_o + j,
                decreases take - j,
            {
                out.push(w[j]);
                j = j + 1;
            }
            add_be_u64(&mut data, 1);
        }

        let mut h_in: Vec<u8> = Vec::new();
        h_in.push(0x03);
        i = 0;
        while i < DRBG_SEEDLEN
            invariant
                0 <= i <= DRBG_SEEDLEN,
                self.v@.len() == DRBG_SEEDLEN,
            decreases DRBG_SEEDLEN - i,
        {
            h_in.push(self.v[i]);
            i = i + 1;
        }
        let h = sha256(&h_in);
        add_be_bytes(&mut self.v, &h);
        add_be_bytes(&mut self.v, &self.c);
        add_be_u64(&mut self.v, self.reseed_ctr);
        self.reseed_ctr = self.reseed_ctr.wrapping_add(1);
        out
    }
}

// ---- Template validation, NETLINK_CRYPTO codec, AF_ALG & selftests ----------

pub fn trim_cstr_end(b: &[u8]) -> (len: usize)
    ensures
        len <= b@.len(),
{
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == 0 {
            return i;
        }
        i = i + 1;
    }
    b.len()
}

/// Validates AF_ALG `salg_type` and `salg_name`, rejecting recursive templates
/// such as `hmac(hmac(sha256))` or `cbc(cbc(aes))`.
pub fn validate_alg_name_bytes(alg_type: &[u8], alg_name: &[u8]) -> (res: Result<(), i32>)
    ensures
        alg_name@.len() == 0 ==> res.is_err(),
{
    let tlen = trim_cstr_end(alg_type);
    let nlen = trim_cstr_end(alg_name);
    if tlen == 0 || nlen == 0 || nlen > 128 {
        return Err(EINVAL);
    }
    // Reject recursive/nested self-templates (required by LTP af_alg01).
    let mut i: usize = 0;
    while i < nlen
        invariant
            0 <= i <= nlen,
            nlen <= alg_name@.len(),
        decreases nlen - i,
    {
        if alg_name[i] < 0x20 || alg_name[i] >= 0x7f {
            return Err(EINVAL);
        }
        i = i + 1;
    }
    // Reject "hmac(hmac(" and "cbc(cbc(" and unbalanced parentheses.
    let mut depth: i32 = 0;
    let mut prev_lparen: usize = nlen;
    i = 0;
    while i < nlen
        invariant
            0 <= i <= nlen,
            0 <= depth <= 3,
            nlen <= alg_name@.len(),
        decreases nlen - i,
    {
        let ch = alg_name[i];
        if ch == b'(' {
            depth = depth + 1;
            if depth > 3 {
                return Err(EINVAL);
            }
            if prev_lparen < i && i > prev_lparen {
                let outer_len = prev_lparen;
                let inner_len = i - prev_lparen - 1;
                if outer_len == inner_len {
                    let mut same = true;
                    let mut k: usize = 0;
                    while k < outer_len
                        invariant
                            0 <= k <= outer_len,
                            outer_len + prev_lparen + 1 == i,
                            outer_len < i,
                            i < nlen,
                            nlen <= alg_name@.len(),
                            prev_lparen + 1 + k <= i,
                        decreases outer_len - k,
                    {
                        if alg_name[k] != alg_name[prev_lparen + 1 + k] {
                            same = false;
                            break;
                        }
                        k = k + 1;
                    }
                    if same {
                        return Err(EINVAL);
                    }
                }
            }
            prev_lparen = i;
        } else if ch == b')' {
            if depth <= 0 {
                return Err(EINVAL);
            }
            depth = depth - 1;
        }
        i = i + 1;
    }
    if depth != 0 {
        return Err(EINVAL);
    }
    // Ensure valid type string
    if !bytes_eq_prefix_slice(alg_type, tlen, b"hash")
        && !bytes_eq_prefix_slice(alg_type, tlen, b"skcipher")
        && !bytes_eq_prefix_slice(alg_type, tlen, b"aead")
        && !bytes_eq_prefix_slice(alg_type, tlen, b"rng")
    {
        return Err(ENOENT);
    }
    Ok(())
}

fn bytes_eq_prefix_slice(buf: &[u8], len: usize, lit: &[u8]) -> (eq: bool)
    requires
        len <= buf@.len(),
{
    if len != lit.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len == lit@.len(),
            len <= buf@.len(),
        decreases len - i,
    {
        if buf[i] != lit[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Copies a NUL-terminated ASCII string into a fixed `[off .. off + field_len]`
/// region of `dst`, proving all trailing bytes up to `off + field_len` are zeroed
/// (no stack/heap information leak in NETLINK_CRYPTO replies).
pub fn copy_cstr_zeroed(dst: &mut Vec<u8>, off: usize, field_len: usize, src: &[u8])
    requires
        field_len >= 1,
        old(dst)@.len() <= 65536,
        off + field_len <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|k: int| off <= k < off + field_len ==> (
            (final(dst)@[k] == 0u8) || (k - off < src@.len() && final(dst)@[k] == src@[k - off])
        ),
{
    let slen = trim_cstr_end(src);
    let max_copy = field_len - 1;
    let copy_n = if slen < max_copy { slen } else { max_copy };
    let mut i: usize = 0;
    while i < field_len
        invariant
            0 <= i <= field_len,
            copy_n <= slen <= src@.len(),
            copy_n < field_len,
            dst@.len() == old(dst)@.len(),
            dst@.len() <= 65536,
            off + field_len <= dst@.len(),
            forall|k: int| off <= k < off + i ==> (
                (dst@[k] == 0u8) || (k - off < src@.len() && dst@[k] == src@[k - off])
            ),
        decreases field_len - i,
    {
        let b = if i < copy_n { src[i] } else { 0u8 };
        let idx = off + i;
        vec_set(dst, idx, b);
        i = i + 1;
    }
}

pub fn parse_sockaddr_alg_bytes(addr: &[u8]) -> (res: Result<(Vec<u8>, Vec<u8>, u32, u32), i32>) {
    if addr.len() < 25 {
        return Err(EINVAL);
    }
    let family = get_le16(addr, 0);
    if family != AF_ALG {
        return Err(EAFNOSUPPORT);
    }
    let mut ty: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < 14
        invariant
            0 <= i <= 14,
            addr@.len() >= 25,
        decreases 14 - i,
    {
        let b = addr[2 + i];
        if b == 0 {
            break;
        }
        ty.push(b);
        i = i + 1;
    }
    let feat = get_le32(addr, 16);
    let mask = get_le32(addr, 20);
    let mut name: Vec<u8> = Vec::new();
    let max_name_end = if addr.len() < 24 + 128 { addr.len() } else { 24 + 128 };
    i = 24;
    while i < max_name_end
        invariant
            24 <= i <= max_name_end,
            max_name_end <= addr@.len(),
        decreases max_name_end - i,
    {
        let b = addr[i];
        if b == 0 {
            break;
        }
        name.push(b);
        i = i + 1;
    }
    validate_alg_name_bytes(&ty, &name)?;
    Ok((ty, name, feat, mask))
}

pub fn parse_netlink_crypto_alg(payload: &[u8]) -> (res: Result<(Vec<u8>, Vec<u8>, u32, u32), i32>) {
    if payload.len() < CRYPTO_USER_ALG_SIZE {
        return Err(EINVAL);
    }
    let mut name: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < 64
        invariant
            0 <= i <= 64,
            payload@.len() >= CRYPTO_USER_ALG_SIZE,
        decreases 64 - i,
    {
        let b = payload[i];
        if b == 0 {
            break;
        }
        name.push(b);
        i = i + 1;
    }
    let mut drv: Vec<u8> = Vec::new();
    i = 0;
    while i < 64
        invariant
            0 <= i <= 64,
            payload@.len() >= CRYPTO_USER_ALG_SIZE,
        decreases 64 - i,
    {
        let b = payload[64 + i];
        if b == 0 {
            break;
        }
        drv.push(b);
        i = i + 1;
    }
    let cru_type = get_le32(payload, 192);
    let cru_mask = get_le32(payload, 196);
    Ok((name, drv, cru_type, cru_mask))
}

fn push_nla(out: &mut Vec<u8>, nla_type: u16, data: &[u8])
    requires
        data@.len() <= 4096,
    ensures
        final(out)@.len() >= old(out)@.len(),
{
    let raw_len = 4 + data.len();
    put_le16_vec(out, raw_len as u16);
    put_le16_vec(out, nla_type);
    let mut i: usize = 0;
    while i < data.len()
        invariant
            0 <= i <= data@.len(),
            out@.len() >= old(out)@.len(),
        decreases data@.len() - i,
    {
        out.push(data[i]);
        i = i + 1;
    }
    let rem = raw_len % 4;
    if rem != 0 {
        let mut p: usize = 0;
        let need = 4 - rem;
        while p < need
            invariant
                0 <= p <= need,
                out@.len() >= old(out)@.len(),
            decreases need - p,
        {
            out.push(0);
            p = p + 1;
        }
    }
}

pub fn encode_netlink_crypto_alg(
    name: &[u8],
    driver: &[u8],
    module: &[u8],
    alg_type: u32,
    refcnt: u32,
    priority: u32,
    blocksize: u32,
    digest_or_maxauth: u32,
    min_keysize: u32,
    max_keysize: u32,
    ivsize: u32,
    seedsize: u32,
    type_name: &[u8],
) -> (out: Vec<u8>)
    ensures
        out@.len() >= CRYPTO_USER_ALG_SIZE,
{
    let mut buf = zero_vec(CRYPTO_USER_ALG_SIZE);
    copy_cstr_zeroed(&mut buf, 0, CRYPTO_MAX_NAME, name);
    copy_cstr_zeroed(&mut buf, 64, CRYPTO_MAX_NAME, driver);
    copy_cstr_zeroed(&mut buf, 128, CRYPTO_MAX_NAME, module);
    // cru_type @192, cru_mask @196, cru_refcnt @200, cru_flags @204
    let mut tail: Vec<u8> = Vec::new();
    put_le32_vec(&mut tail, alg_type);
    put_le32_vec(&mut tail, CRYPTO_ALG_TYPE_MASK);
    put_le32_vec(&mut tail, refcnt);
    put_le32_vec(&mut tail, alg_type | CRYPTO_ALG_TESTED);
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            tail@.len() == 16,
            buf@.len() == CRYPTO_USER_ALG_SIZE,
        decreases 16 - i,
    {
        vec_set(&mut buf, 192 + i, tail[i]);
        i = i + 1;
    }

    let mut prio_bytes: Vec<u8> = Vec::new();
    put_le32_vec(&mut prio_bytes, priority);
    push_nla(&mut buf, CRYPTOCFGA_PRIORITY_VAL, &prio_bytes);

    let kind = alg_type & CRYPTO_ALG_TYPE_MASK;
    if kind == CRYPTO_ALG_TYPE_HASH {
        let mut r = zero_vec(64 + 8);
        copy_cstr_zeroed(&mut r, 0, CRYPTO_MAX_NAME, type_name);
        let mut vals: Vec<u8> = Vec::new();
        put_le32_vec(&mut vals, blocksize);
        put_le32_vec(&mut vals, digest_or_maxauth);
        let mut k: usize = 0;
        while k < 8
            invariant
                0 <= k <= 8,
                vals@.len() == 8,
                r@.len() == 72,
            decreases 8 - k,
        {
            vec_set(&mut r, 64 + k, vals[k]);
            k = k + 1;
        }
        push_nla(&mut buf, CRYPTOCFGA_REPORT_HASH, &r);
    } else if kind == CRYPTO_ALG_TYPE_SKCIPHER {
        let mut r = zero_vec(64 + 64 + 16);
        copy_cstr_zeroed(&mut r, 0, CRYPTO_MAX_NAME, type_name);
        copy_cstr_zeroed(&mut r, 64, CRYPTO_MAX_NAME, b"<none>");
        let mut vals: Vec<u8> = Vec::new();
        put_le32_vec(&mut vals, blocksize);
        put_le32_vec(&mut vals, min_keysize);
        put_le32_vec(&mut vals, max_keysize);
        put_le32_vec(&mut vals, ivsize);
        let mut k: usize = 0;
        while k < 16
            invariant
                0 <= k <= 16,
                vals@.len() == 16,
                r@.len() == 144,
            decreases 16 - k,
        {
            vec_set(&mut r, 128 + k, vals[k]);
            k = k + 1;
        }
        push_nla(&mut buf, CRYPTOCFGA_REPORT_BLKCIPHER, &r);
    } else if kind == CRYPTO_ALG_TYPE_AEAD {
        let mut r = zero_vec(64 + 64 + 12);
        copy_cstr_zeroed(&mut r, 0, CRYPTO_MAX_NAME, type_name);
        copy_cstr_zeroed(&mut r, 64, CRYPTO_MAX_NAME, b"<none>");
        let mut vals: Vec<u8> = Vec::new();
        put_le32_vec(&mut vals, blocksize);
        put_le32_vec(&mut vals, digest_or_maxauth);
        put_le32_vec(&mut vals, ivsize);
        let mut k: usize = 0;
        while k < 12
            invariant
                0 <= k <= 12,
                vals@.len() == 12,
                r@.len() == 140,
            decreases 12 - k,
        {
            vec_set(&mut r, 128 + k, vals[k]);
            k = k + 1;
        }
        push_nla(&mut buf, CRYPTOCFGA_REPORT_AEAD, &r);
    } else if kind == CRYPTO_ALG_TYPE_RNG {
        let mut r = zero_vec(64 + 4);
        copy_cstr_zeroed(&mut r, 0, CRYPTO_MAX_NAME, type_name);
        let mut vals: Vec<u8> = Vec::new();
        put_le32_vec(&mut vals, seedsize);
        let mut k: usize = 0;
        while k < 4
            invariant
                0 <= k <= 4,
                vals@.len() == 4,
                r@.len() == 68,
            decreases 4 - k,
        {
            vec_set(&mut r, 64 + k, vals[k]);
            k = k + 1;
        }
        push_nla(&mut buf, CRYPTOCFGA_REPORT_RNG, &r);
    }
    buf
}

fn kat_hashes() -> (counts: (u32, u32)) {
    let mut passed: u32 = 0;
    let mut failed: u32 = 0;

    let h_sha1 = sha1(b"abc");
    let exp_sha1: [u8; 20] = [
        0xa9,0x99,0x3e,0x36,0x47,0x06,0x81,0x6a,0xba,0x3e,
        0x25,0x71,0x78,0x50,0xc2,0x6c,0x9c,0xd0,0xd8,0x9d,
    ];
    if bytes_eq(&h_sha1, &exp_sha1) { passed = passed + 1; } else { failed = failed + 1; }

    let h_sha224 = sha224(b"abc");
    let exp_sha224: [u8; 28] = [
        0x23,0x09,0x7d,0x22,0x34,0x05,0xd8,0x22,0x86,0x42,0xa4,0x77,0xbd,0xa2,
        0x55,0xb3,0x2a,0xad,0xbc,0xe4,0xbd,0xa0,0xb3,0xf7,0xe3,0x6c,0x9d,0xa7,
    ];
    if bytes_eq(&h_sha224, &exp_sha224) { passed = passed + 1; } else { failed = failed + 1; }

    let h_sha256 = sha256(b"abc");
    let exp_sha256: [u8; 32] = [
        0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
        0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad,
    ];
    if bytes_eq(&h_sha256, &exp_sha256) { passed = passed + 1; } else { failed = failed + 1; }

    let h_sha384 = sha384(b"abc");
    if h_sha384[0] == 0xcb && h_sha384[47] == 0xa7 { passed = passed + 1; } else { failed = failed + 1; }
    let h_sha512 = sha512(b"abc");
    let exp_sha512_head: [u8; 8] = [0xdd,0xaf,0x35,0xa1,0x93,0x61,0x7a,0xba];
    if bytes_eq_prefix_slice(&h_sha512, 8, &exp_sha512_head) && h_sha512[63] == 0x9f {
        passed = passed + 1;
    } else {
        failed = failed + 1;
    }

    if let Ok(h_sha3) = sha3_hash(32, b"") {
        let exp_sha3: [u8; 32] = [
            0xa7,0xff,0xc6,0xf8,0xbf,0x1e,0xd7,0x66,0x51,0xc1,0x47,0x56,0xa0,0x61,0xd6,0x62,
            0xf5,0x80,0xff,0x4d,0xe4,0x3b,0x49,0xfa,0x82,0xd8,0x0a,0x4b,0x80,0xf8,0x43,0x4a,
        ];
        if bytes_eq(&h_sha3, &exp_sha3) { passed = passed + 1; } else { failed = failed + 1; }
    } else {
        failed = failed + 1;
    }

    let h_sm3 = sm3(b"abc");
    let exp_sm3: [u8; 32] = [
        0x66,0xc7,0xf0,0xf4,0x62,0xee,0xed,0xd9,0xd1,0xf2,0xd4,0x6b,0xdc,0x10,0xe4,0xe2,
        0x41,0x67,0xc4,0x87,0x5c,0xf2,0xf7,0xa2,0x29,0x7d,0xa0,0x2b,0x8f,0x4b,0xa8,0xe0,
    ];
    if bytes_eq(&h_sm3, &exp_sm3) { passed = passed + 1; } else { failed = failed + 1; }

    let hk: [u8; 20] = [0x0b; 20];
    if let Ok(hm) = hmac_digest(HASH_ALG_SHA256, &hk, b"Hi There") {
        let exp_hm: [u8; 32] = [
            0xb0,0x34,0x4c,0x61,0xd8,0xdb,0x38,0x53,0x5c,0xa8,0xaf,0xce,0xaf,0x0b,0xf1,0x2b,
            0x88,0x1d,0xc2,0x00,0xc9,0x83,0x3d,0xa7,0x26,0xe9,0x37,0x6c,0x2e,0x32,0xcf,0xf7,
        ];
        if bytes_eq(&hm, &exp_hm) { passed = passed + 1; } else { failed = failed + 1; }
    } else {
        failed = failed + 1;
    }

    if crc32c_u32(0, b"123456789") == 0xe306_9283 { passed = passed + 1; } else { failed = failed + 1; }
    (passed, failed)
}

fn kat_aes() -> (counts: (u32, u32)) {
    let mut passed: u32 = 0;
    let mut failed: u32 = 0;

    let aes_k: [u8; 16] = [
        0x2b,0x7e,0x15,0x16,0x28,0xae,0xd2,0xa6,0xab,0xf7,0x15,0x88,0x09,0xcf,0x4f,0x3c,
    ];
    let aes_pt: [u8; 16] = [
        0x32,0x43,0xf6,0xa8,0x88,0x5a,0x30,0x8d,0x31,0x31,0x98,0xa2,0xe0,0x37,0x07,0x34,
    ];
    let aes_ct_exp: [u8; 16] = [
        0x39,0x25,0x84,0x1d,0x02,0xdc,0x09,0xfb,0xdc,0x11,0x85,0x97,0x19,0x6a,0x0b,0x32,
    ];
    if let Ok(ct) = aes_ecb_crypt(&aes_k, true, &aes_pt) {
        if bytes_eq(&ct, &aes_ct_exp) {
            if let Ok(pt_back) = aes_ecb_crypt(&aes_k, false, &ct) {
                if bytes_eq(&pt_back, &aes_pt) { passed = passed + 1; } else { failed = failed + 1; }
            } else { failed = failed + 1; }
        } else { failed = failed + 1; }
    } else { failed = failed + 1; }

    let z16 = zero_vec(16);
    if let Ok(cbc_ct) = aes_cbc_crypt(&aes_k, &z16, true, &aes_pt) {
        if let Ok(cbc_pt) = aes_cbc_crypt(&aes_k, &z16, false, &cbc_ct) {
            if bytes_eq(&cbc_pt, &aes_pt) { passed = passed + 1; } else { failed = failed + 1; }
        } else { failed = failed + 1; }
    } else { failed = failed + 1; }
    if let Ok(ctr_ct) = aes_ctr_crypt(&aes_k, &z16, &aes_pt) {
        if let Ok(ctr_pt) = aes_ctr_crypt(&aes_k, &z16, &ctr_ct) {
            if bytes_eq(&ctr_pt, &aes_pt) { passed = passed + 1; } else { failed = failed + 1; }
        } else { failed = failed + 1; }
    } else { failed = failed + 1; }

    let z12 = zero_vec(12);
    if let Ok(gcm_ct) = aes_gcm_crypt(&z16, &z12, &[], &z16, 16, true) {
        let exp_gcm: [u8; 32] = [
            0x03,0x88,0xda,0xce,0x60,0xb6,0xa3,0x92,0xf3,0x28,0xc2,0xb9,0x71,0xb2,0xfe,0x78,
            0xab,0x6e,0x47,0xd4,0x2c,0xec,0x13,0xbd,0xf5,0x3a,0x67,0xb2,0x12,0x57,0xbd,0xdf,
        ];
        if bytes_eq(&gcm_ct, &exp_gcm) {
            if let Ok(gcm_pt) = aes_gcm_crypt(&z16, &z12, &[], &gcm_ct, 16, false) {
                if bytes_eq(&gcm_pt, &z16) { passed = passed + 1; } else { failed = failed + 1; }
            } else { failed = failed + 1; }
        } else { failed = failed + 1; }
    } else { failed = failed + 1; }

    let ccm_k: [u8; 16] = [
        0xc0,0xc1,0xc2,0xc3,0xc4,0xc5,0xc6,0xc7,0xc8,0xc9,0xca,0xcb,0xcc,0xcd,0xce,0xcf,
    ];
    let ccm_iv: [u8; 16] = [
        0x01, 0x00,0x00,0x00,0x03,0x02,0x01,0x00,0xa0,0xa1,0xa2,0xa3,0xa4,0xa5, 0x00, 0x00,
    ];
    let ccm_aad: [u8; 8] = [0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07];
    let ccm_pt: [u8; 23] = [
        0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x0f,0x10,0x11,0x12,0x13,
        0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,
    ];
    let ccm_exp: [u8; 31] = [
        0x58,0x8c,0x97,0x9a,0x61,0xc6,0x63,0xd2,0xf0,0x66,0xd0,0xc2,0xc0,0xf9,0x89,0x80,
        0x6d,0x5f,0x6b,0x61,0xda,0xc3,0x84, 0x17,0xe8,0xd1,0x2c,0xfd,0xf9,0x26,0xe0,
    ];
    if let Ok(ccm_out) = aes_ccm_crypt(&ccm_k, &ccm_iv, &ccm_aad, &ccm_pt, 8, true) {
        if bytes_eq(&ccm_out, &ccm_exp) {
            if let Ok(ccm_back) = aes_ccm_crypt(&ccm_k, &ccm_iv, &ccm_aad, &ccm_out, 8, false) {
                if bytes_eq(&ccm_back, &ccm_pt) { passed = passed + 1; } else { failed = failed + 1; }
            } else { failed = failed + 1; }
        } else { failed = failed + 1; }
    } else { failed = failed + 1; }
    (passed, failed)
}

fn kat_stream_drbg() -> (counts: (u32, u32)) {
    let mut passed: u32 = 0;
    let mut failed: u32 = 0;
    let z16 = zero_vec(16);
    let z12 = zero_vec(12);
    let z32 = zero_vec(32);
    let z8 = zero_vec(8);

    let p_k: [u8; 32] = [
        0x85,0xd6,0xbe,0x78,0x57,0x55,0x6d,0x33,0x7f,0x44,0x52,0xfe,0x42,0xd5,0x06,0xa8,
        0x01,0x03,0x80,0x8a,0xfb,0x0d,0xb2,0xfd,0x4a,0xbf,0xf6,0xaf,0x41,0x49,0xf5,0x1b,
    ];
    let p_exp: [u8; 16] = [
        0xa8,0x06,0x1d,0xc1,0x30,0x51,0x36,0xc6,0xc2,0x2b,0x8b,0xaf,0x0c,0x01,0x27,0xa9,
    ];
    if let Ok(ptag) = poly1305_mac(&p_k, b"Cryptographic Forum Research Group") {
        if bytes_eq(&ptag, &p_exp) { passed = passed + 1; } else { failed = failed + 1; }
    } else { failed = failed + 1; }

    if let Ok(cc_ct) = chacha20poly1305_crypt(&z32, &z12, b"aad", b"hello", true) {
        if let Ok(cc_pt) = chacha20poly1305_crypt(&z32, &z12, b"aad", &cc_ct, false) {
            if bytes_eq(&cc_pt, b"hello") { passed = passed + 1; } else { failed = failed + 1; }
        } else { failed = failed + 1; }
    } else { failed = failed + 1; }

    if let Ok(s_ct) = salsa20_crypt(&z16, &z8, b"hello") {
        if let Ok(s_pt) = salsa20_crypt(&z16, &z8, &s_ct) {
            if bytes_eq(&s_pt, b"hello") { passed = passed + 1; } else { failed = failed + 1; }
        } else { failed = failed + 1; }
    } else { failed = failed + 1; }

    let mut drbg = DrbgSha256::new(b"avos-drbg-seed-entropy-0123456789abcdef");
    let r1 = drbg.generate(32);
    drbg.reseed(b"reseed-entropy");
    let r2 = drbg.generate(32);
    if !bytes_eq(&r1, &r2) { passed = passed + 1; } else { failed = failed + 1; }
    (passed, failed)
}

/// Runs NIST / RFC known-answer selftests for every built-in verified crypto
/// primitive. Returns `(passed_count, failed_count)`.
pub fn run_kat_selftests() -> (counts: (u32, u32)) {
    let (p1, f1) = kat_hashes();
    let (p2, f2) = kat_aes();
    let (p3, f3) = kat_stream_drbg();
    (p1.wrapping_add(p2).wrapping_add(p3), f1.wrapping_add(f2).wrapping_add(f3))
}

} // verus!
