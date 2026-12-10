use alloc::string::String;
use alloc::vec::Vec;
use vfs::vops::{bytes_eq, push_dec_u64, vec_extend_from_slice, vec_from_slice, vec_set, vec_zeroed};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ============================================================================
// IPsec / XFRM Protocol, Mode, Policy, Netlink & Attribute Constants
// ============================================================================

pub const IPPROTO_IPIP: u8 = 4;
pub const IPPROTO_TCP: u8 = 6;
pub const IPPROTO_UDP: u8 = 17;
pub const IPPROTO_IPV6: u8 = 41;
pub const IPPROTO_ESP: u8 = 50;
pub const IPPROTO_AH: u8 = 51;
pub const IPPROTO_ICMP: u8 = 1;
pub const IPPROTO_ICMPV6: u8 = 58;
pub const IPPROTO_COMP: u8 = 108;

pub const XFRM_MODE_TRANSPORT: u8 = 0;
pub const XFRM_MODE_TUNNEL: u8 = 1;
pub const XFRM_MODE_ROUTEOPTIMIZATION: u8 = 2;
pub const XFRM_MODE_IN_TRIGGER: u8 = 3;
pub const XFRM_MODE_BEET: u8 = 4;

pub const XFRM_POLICY_IN: u8 = 0;
pub const XFRM_POLICY_OUT: u8 = 1;
pub const XFRM_POLICY_FWD: u8 = 2;

pub const XFRM_POLICY_ALLOW: u8 = 0;
pub const XFRM_POLICY_BLOCK: u8 = 1;

pub const XFRM_STATE_ESN: u8 = 128;

pub const AF_UNSPEC: u16 = 0;
pub const AF_INET: u16 = 2;
pub const AF_INET6: u16 = 10;

pub const NETLINK_XFRM: u16 = 6;
pub const NLMSG_NOOP: u16 = 1;
pub const NLMSG_ERROR: u16 = 2;
pub const NLMSG_DONE: u16 = 3;
pub const NLMSG_HDRLEN: usize = 16;

pub const NLM_F_REQUEST: u16 = 1;
pub const NLM_F_MULTI: u16 = 2;
pub const NLM_F_ACK: u16 = 4;
pub const NLM_F_DUMP: u16 = 0x300;
pub const NLM_F_REPLACE: u16 = 0x100;
pub const NLM_F_EXCL: u16 = 0x200;
pub const NLM_F_CREATE: u16 = 0x400;

pub const XFRM_MSG_NEWSA: u16 = 16;
pub const XFRM_MSG_DELSA: u16 = 17;
pub const XFRM_MSG_GETSA: u16 = 18;
pub const XFRM_MSG_NEWPOLICY: u16 = 19;
pub const XFRM_MSG_DELPOLICY: u16 = 20;
pub const XFRM_MSG_GETPOLICY: u16 = 21;
pub const XFRM_MSG_ALLOCSPI: u16 = 22;
pub const XFRM_MSG_ACQUIRE: u16 = 23;
pub const XFRM_MSG_EXPIRE: u16 = 24;
pub const XFRM_MSG_UPDPOLICY: u16 = 25;
pub const XFRM_MSG_UPDSA: u16 = 26;
pub const XFRM_MSG_POLEXPIRE: u16 = 27;
pub const XFRM_MSG_FLUSHSA: u16 = 28;
pub const XFRM_MSG_FLUSHPOLICY: u16 = 29;
pub const XFRM_MSG_NEWAE: u16 = 30;
pub const XFRM_MSG_GETAE: u16 = 31;

pub const XFRMA_UNSPEC: u16 = 0;
pub const XFRMA_ALG_AUTH: u16 = 1;
pub const XFRMA_ALG_CRYPT: u16 = 2;
pub const XFRMA_ALG_COMP: u16 = 3;
pub const XFRMA_ENCAP: u16 = 4;
pub const XFRMA_TMPL: u16 = 5;
pub const XFRMA_SA: u16 = 6;
pub const XFRMA_POLICY: u16 = 7;
pub const XFRMA_SEC_CTX: u16 = 8;
pub const XFRMA_LTIME_VAL: u16 = 9;
pub const XFRMA_REPLAY_VAL: u16 = 10;
pub const XFRMA_REPLAY_THRESH: u16 = 11;
pub const XFRMA_ETIMER_THRESH: u16 = 12;
pub const XFRMA_SRCADDR: u16 = 13;
pub const XFRMA_COADDR: u16 = 14;
pub const XFRMA_LASTUSED: u16 = 15;
pub const XFRMA_POLICY_TYPE: u16 = 16;
pub const XFRMA_MIGRATE: u16 = 17;
pub const XFRMA_ALG_AEAD: u16 = 18;
pub const XFRMA_KMADDRESS: u16 = 19;
pub const XFRMA_ALG_AUTH_TRUNC: u16 = 20;
pub const XFRMA_MARK: u16 = 21;
pub const XFRMA_TFCPAD: u16 = 22;
pub const XFRMA_REPLAY_ESN_VAL: u16 = 23;

pub const XFRM_USERSA_INFO_LEN: usize = 224;
pub const XFRM_USERSA_ID_LEN: usize = 24;
pub const XFRM_USERPOLICY_INFO_LEN: usize = 168;
pub const XFRM_USERPOLICY_ID_LEN: usize = 64;
pub const XFRM_USER_TMPL_LEN: usize = 64;
pub const XFRM_USERSPI_INFO_LEN: usize = 232;
pub const XFRM_AEVENT_ID_LEN: usize = 48;
pub const XFRM_REPLAY_STATE_LEN: usize = 12;
pub const XFRM_SELECTOR_LEN: usize = 56;
pub const XFRM_LIFETIME_CFG_LEN: usize = 64;
pub const XFRM_LIFETIME_CUR_LEN: usize = 32;

pub const EPERM: i32 = 1;
pub const ENOENT: i32 = 2;
pub const ESRCH: i32 = 3;
pub const EEXIST: i32 = 17;
pub const EINVAL: i32 = 22;
pub const ERANGE: i32 = 34;
pub const EPROTO: i32 = 71;
pub const EBADMSG: i32 = 74;
pub const EOPNOTSUPP: i32 = 95;
pub const ENOBUFS: i32 = 105;

// ============================================================================
// Pure Integer & Byte Codec Helpers
// ============================================================================

#[verifier::truncate]
pub(crate) fn u32_to_u8(v: u32) -> u8 {
    v as u8
}

#[verifier::truncate]
pub(crate) fn u64_to_u8(v: u64) -> u8 {
    v as u8
}

#[verifier::truncate]
pub(crate) fn u64_to_u32(v: u64) -> u32 {
    v as u32
}

#[verifier::truncate]
pub(crate) fn usize_to_u8(v: usize) -> u8 {
    v as u8
}

#[verifier::truncate]
pub(crate) fn usize_to_u16(v: usize) -> u16 {
    v as u16
}

#[verifier::truncate]
pub(crate) fn usize_to_u32(v: usize) -> u32 {
    v as u32
}

pub(crate) fn read_le_u16(b: &[u8], off: usize) -> (res: u16)
    requires off + 2 <= b.len()
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

pub(crate) fn read_be_u16(b: &[u8], off: usize) -> (res: u16)
    requires off + 2 <= b.len()
{
    ((b[off] as u16) << 8) | (b[off + 1] as u16)
}

pub(crate) fn read_le_u32(b: &[u8], off: usize) -> (res: u32)
    requires off + 4 <= b.len()
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub(crate) fn read_be_u32(b: &[u8], off: usize) -> (res: u32)
    requires off + 4 <= b.len()
{
    ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32)
}

pub(crate) fn read_le_i32(b: &[u8], off: usize) -> i32
    requires off + 4 <= b.len()
{
    read_le_u32(b, off) as i32
}

pub(crate) fn read_le_u64(b: &[u8], off: usize) -> u64
    requires off + 8 <= b.len()
{
    let lo = read_le_u32(b, off) as u64;
    let hi = read_le_u32(b, off + 4) as u64;
    lo | (hi << 32)
}

pub(crate) fn read_be_u64(b: &[u8], off: usize) -> u64
    requires off + 8 <= b.len()
{
    let hi = read_be_u32(b, off) as u64;
    let lo = read_be_u32(b, off + 4) as u64;
    (hi << 32) | lo
}

pub(crate) fn push_le_u16(out: &mut Vec<u8>, v: u16)
    ensures final(out)@.len() == old(out)@.len() + 2
{
    out.push(u32_to_u8((v & 0xff) as u32));
    out.push(u32_to_u8(((v >> 8) & 0xff) as u32));
}

pub(crate) fn push_be_u16(out: &mut Vec<u8>, v: u16)
    ensures final(out)@.len() == old(out)@.len() + 2
{
    out.push(u32_to_u8(((v >> 8) & 0xff) as u32));
    out.push(u32_to_u8((v & 0xff) as u32));
}

pub(crate) fn push_le_u32(out: &mut Vec<u8>, v: u32)
    ensures final(out)@.len() == old(out)@.len() + 4
{
    out.push(u32_to_u8(v & 0xff));
    out.push(u32_to_u8((v >> 8) & 0xff));
    out.push(u32_to_u8((v >> 16) & 0xff));
    out.push(u32_to_u8((v >> 24) & 0xff));
}

pub(crate) fn push_be_u32(out: &mut Vec<u8>, v: u32)
    ensures final(out)@.len() == old(out)@.len() + 4
{
    out.push(u32_to_u8((v >> 24) & 0xff));
    out.push(u32_to_u8((v >> 16) & 0xff));
    out.push(u32_to_u8((v >> 8) & 0xff));
    out.push(u32_to_u8(v & 0xff));
}

pub(crate) fn push_le_i32(out: &mut Vec<u8>, v: i32) {
    push_le_u32(out, v as u32);
}

pub(crate) fn vec_zeroed_u32(n: usize) -> (res: Vec<u32>)
    ensures res.len() == n
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant out.len() == i, i <= n
        decreases n - i
    {
        out.push(0u32);
        i += 1;
    }
    out
}

pub(crate) fn push_le_u64(out: &mut Vec<u8>, v: u64)
    ensures final(out)@.len() == old(out)@.len() + 8
{
    push_le_u32(out, u64_to_u32(v & 0xffff_ffffu64));
    push_le_u32(out, u64_to_u32((v >> 32) & 0xffff_ffffu64));
}

pub(crate) fn push_be_u64(out: &mut Vec<u8>, v: u64)
    ensures final(out)@.len() == old(out)@.len() + 8
{
    push_be_u32(out, u64_to_u32((v >> 32) & 0xffff_ffffu64));
    push_be_u32(out, u64_to_u32(v & 0xffff_ffffu64));
}

pub(crate) fn push_zeros(out: &mut Vec<u8>, count: usize) {
    let mut i: usize = 0;
    while i < count
        decreases count - i
    {
        out.push(0);
        i += 1;
    }
}

pub(crate) fn read_arr16(b: &[u8], off: usize) -> (res: [u8; 16])
    requires off + 16 <= b.len()
{
    [
        b[off], b[off + 1], b[off + 2], b[off + 3],
        b[off + 4], b[off + 5], b[off + 6], b[off + 7],
        b[off + 8], b[off + 9], b[off + 10], b[off + 11],
        b[off + 12], b[off + 13], b[off + 14], b[off + 15],
    ]
}

pub(crate) fn push_arr16(out: &mut Vec<u8>, a: &[u8; 16]) {
    let mut i: usize = 0;
    while i < 16
        decreases 16 - i
    {
        out.push(a[i]);
        i += 1;
    }
}

pub(crate) fn v4_to_16(a: [u8; 4]) -> [u8; 16] {
    [a[0], a[1], a[2], a[3], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}

pub(crate) fn arr16_to_v4(a: &[u8; 16]) -> [u8; 4] {
    [a[0], a[1], a[2], a[3]]
}

pub(crate) fn arr16_is_zero(a: &[u8; 16]) -> bool {
    let mut i: usize = 0;
    while i < 16
        decreases 16 - i
    {
        if a[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn arr16_eq(a: &[u8; 16], b: &[u8; 16], family: u16) -> bool {
    let n: usize = if family == AF_INET { 4 } else { 16 };
    let mut i: usize = 0;
    while i < n
        invariant n <= 16, i <= n
        decreases n - i
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn extract_cstr(b: &[u8], max_len: usize) -> Vec<u8>
    requires max_len <= b.len()
{
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < max_len
        invariant max_len <= b.len(), i <= max_len
        decreases max_len - i
    {
        if b[i] == 0 {
            break;
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

pub(crate) fn push_fixed64(out: &mut Vec<u8>, name: &[u8]) {
    let n = if name.len() < 63 { name.len() } else { 63 };
    let mut i: usize = 0;
    while i < n
        invariant n <= name.len(), n < 64, i <= n
        decreases n - i
    {
        out.push(name[i]);
        i += 1;
    }
    push_zeros(out, 64 - n);
}

pub(crate) fn ct_eq(a: &[u8], b: &[u8]) -> (res: bool)
    ensures res <==> (a@ == b@)
{
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a.len(),
            a.len() == b.len(),
            diff == 0u8 <==> (forall|j: int| 0 <= j < i ==> a[j] == b[j]),
        decreases a.len() - i
    {
        let ai = a[i];
        let bi = b[i];
        let xr = ai ^ bi;
        proof {
            assert((ai ^ bi == 0u8) <==> (ai == bi)) by (bit_vector);
            assert(((diff | xr) == 0u8) <==> (diff == 0u8 && xr == 0u8)) by (bit_vector);
        }
        diff = diff | xr;
        i += 1;
    }
    let ok = diff == 0;
    proof {
        assert(ok <==> a@ =~= b@);
    }
    ok
}

fn align4_len(n: usize) -> (out: usize)
    requires n <= usize::MAX - 3
    ensures out >= n, out <= n + 3
{
    let rem = n % 4;
    if rem == 0 {
        n
    } else {
        n + (4 - rem)
    }
}

fn ipv4_hdr_checksum(hdr: &[u8]) -> u16
    requires hdr.len() >= 20
{
    let mut sum: u32 = 0;
    let mut i: usize = 0;
    while i + 1 < 20
        invariant hdr.len() >= 20, i <= 20
        decreases 20 - i
    {
        let w = if i == 10 { 0u32 } else { read_be_u16(hdr, i) as u32 };
        sum = sum.wrapping_add(w);
        i += 2;
    }
    let mut k: usize = 0;
    while k < 4
        decreases 4 - k
    {
        sum = (sum & 0xffff).wrapping_add(sum >> 16);
        k += 1;
    }
    !(u32_to_u8((sum >> 8) & 0xff) as u16 * 256 + (u32_to_u8(sum & 0xff) as u16))
}

// ============================================================================
// Pure-Rust Cryptographic Primitives (Verified, Zero Unsafe / External Body)
// ============================================================================

pub(crate) fn sha1_digest(data: &[u8]) -> (res: Vec<u8>)
    ensures res.len() == 20
{
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = vec_from_slice(data);
    msg.push(0x80u8);
    let rem = msg.len() % 64;
    let zeros = if rem <= 56 { 56 - rem } else { 120 - rem };
    push_zeros(&mut msg, zeros);
    push_be_u64(&mut msg, bit_len);

    let mut h0: u32 = 0x6745_2301;
    let mut h1: u32 = 0xefcd_ab89;
    let mut h2: u32 = 0x98ba_dcfe;
    let mut h3: u32 = 0x1032_5476;
    let mut h4: u32 = 0xc3d2_e1f0;

    let mut off: usize = 0;
    while msg.len() - off >= 64
        invariant off <= msg.len()
        decreases msg.len() - off
    {
        let mut w = vec_zeroed_u32(80);
        let mut i: usize = 0;
        while i < 16
            invariant
                w.len() == 80,
                off + 64 <= msg.len(),
                i <= 16,
            decreases 16 - i
        {
            let word = read_be_u32(msg.as_slice(), off + i * 4);
            vec_set(&mut w, i, word);
            i += 1;
        }
        while i < 80
            invariant
                w.len() == 80,
                16 <= i <= 80,
            decreases 80 - i
        {
            let val = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
            vec_set(&mut w, i, val);
            i += 1;
        }

        let mut a = h0;
        let mut b = h1;
        let mut c = h2;
        let mut d = h3;
        let mut e = h4;

        let mut t: usize = 0;
        while t < 80
            invariant
                w.len() == 80,
                t <= 80,
            decreases 80 - t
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
            let temp = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(w[t]);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = temp;
            t += 1;
        }

        h0 = h0.wrapping_add(a);
        h1 = h1.wrapping_add(b);
        h2 = h2.wrapping_add(c);
        h3 = h3.wrapping_add(d);
        h4 = h4.wrapping_add(e);
        off += 64;
    }

    let mut out = Vec::new();
    push_be_u32(&mut out, h0);
    push_be_u32(&mut out, h1);
    push_be_u32(&mut out, h2);
    push_be_u32(&mut out, h3);
    push_be_u32(&mut out, h4);
    out
}

pub(crate) fn sha256_k(i: usize) -> u32
    requires i < 64
{
    match i {
        0 => 0x428a_2f98, 1 => 0x7137_4491, 2 => 0xb5c0_fbcf, 3 => 0xe9b5_dba5,
        4 => 0x3956_c25b, 5 => 0x59f1_11f1, 6 => 0x923f_82a4, 7 => 0xab1c_5ed5,
        8 => 0xd807_aa98, 9 => 0x1283_5b01, 10 => 0x2431_85be, 11 => 0x550c_7dc3,
        12 => 0x72be_5d74, 13 => 0x80de_b1fe, 14 => 0x9bdc_06a7, 15 => 0xc19b_f174,
        16 => 0xe49b_69c1, 17 => 0xefbe_4786, 18 => 0x0fc1_9dc6, 19 => 0x240c_a1cc,
        20 => 0x2de9_2c6f, 21 => 0x4a74_84aa, 22 => 0x5cb0_a9dc, 23 => 0x76f9_88da,
        24 => 0x983e_5152, 25 => 0xa831_c66d, 26 => 0xb003_27c8, 27 => 0xbf59_7fc7,
        28 => 0xc6e0_0bf3, 29 => 0xd5a7_9147, 30 => 0x06ca_6351, 31 => 0x1429_2967,
        32 => 0x27b7_0a85, 33 => 0x2e1b_2138, 34 => 0x4d2c_6dfc, 35 => 0x5338_0d13,
        36 => 0x650a_7354, 37 => 0x766a_0abb, 38 => 0x81c2_c92e, 39 => 0x9272_2c85,
        40 => 0xa2bf_e8a1, 41 => 0xa81a_664b, 42 => 0xc24b_8b70, 43 => 0xc76c_51a3,
        44 => 0xd192_e819, 45 => 0xd699_0624, 46 => 0xf40e_3585, 47 => 0x106a_a070,
        48 => 0x19a4_c116, 49 => 0x1e37_6c08, 50 => 0x2748_774c, 51 => 0x34b0_bcb5,
        52 => 0x391c_0cb3, 53 => 0x4ed8_aa4a, 54 => 0x5b9c_ca4f, 55 => 0x682e_6ff3,
        56 => 0x748f_82ee, 57 => 0x78a5_636f, 58 => 0x84c8_7814, 59 => 0x8cc7_0208,
        60 => 0x90be_fffa, 61 => 0xa450_6ceb, 62 => 0xbef9_a3f7, _ => 0xc671_78f2,
    }
}

pub(crate) fn sha256_digest(data: &[u8]) -> (res: Vec<u8>)
    ensures res.len() == 32
{
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = vec_from_slice(data);
    msg.push(0x80u8);
    let rem = msg.len() % 64;
    let zeros = if rem <= 56 { 56 - rem } else { 120 - rem };
    push_zeros(&mut msg, zeros);
    push_be_u64(&mut msg, bit_len);

    let mut h0: u32 = 0x6a09_e667;
    let mut h1: u32 = 0xbb67_ae85;
    let mut h2: u32 = 0x3c6e_f372;
    let mut h3: u32 = 0xa54f_f53a;
    let mut h4: u32 = 0x510e_527f;
    let mut h5: u32 = 0x9b05_688c;
    let mut h6: u32 = 0x1f83_d9ab;
    let mut h7: u32 = 0x5be0_cd19;

    let mut off: usize = 0;
    while msg.len() - off >= 64
        invariant off <= msg.len()
        decreases msg.len() - off
    {
        let mut w = vec_zeroed_u32(64);
        let mut i: usize = 0;
        while i < 16
            invariant
                w.len() == 64,
                off + 64 <= msg.len(),
                i <= 16,
            decreases 16 - i
        {
            let word = read_be_u32(msg.as_slice(), off + i * 4);
            vec_set(&mut w, i, word);
            i += 1;
        }
        while i < 64
            invariant
                w.len() == 64,
                16 <= i <= 64,
            decreases 64 - i
        {
            let w15 = w[i - 15];
            let w2 = w[i - 2];
            let s0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3);
            let s1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10);
            let val = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
            vec_set(&mut w, i, val);
            i += 1;
        }

        let mut a = h0;
        let mut b = h1;
        let mut c = h2;
        let mut d = h3;
        let mut e = h4;
        let mut f = h5;
        let mut g = h6;
        let mut h = h7;

        let mut t: usize = 0;
        while t < 64
            invariant
                w.len() == 64,
                t <= 64,
            decreases 64 - t
        {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(sha256_k(t))
                .wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
            t += 1;
        }

        h0 = h0.wrapping_add(a);
        h1 = h1.wrapping_add(b);
        h2 = h2.wrapping_add(c);
        h3 = h3.wrapping_add(d);
        h4 = h4.wrapping_add(e);
        h5 = h5.wrapping_add(f);
        h6 = h6.wrapping_add(g);
        h7 = h7.wrapping_add(h);
        off += 64;
    }

    let mut out = Vec::new();
    push_be_u32(&mut out, h0);
    push_be_u32(&mut out, h1);
    push_be_u32(&mut out, h2);
    push_be_u32(&mut out, h3);
    push_be_u32(&mut out, h4);
    push_be_u32(&mut out, h5);
    push_be_u32(&mut out, h6);
    push_be_u32(&mut out, h7);
    out
}

pub(crate) fn hmac_sha1(key: &[u8], data: &[u8]) -> (res: Vec<u8>)
    ensures res.len() == 20
{
    let k_norm = if key.len() > 64 { sha1_digest(key) } else { vec_from_slice(key) };
    let mut k_block = vec_zeroed(64);
    let n = if k_norm.len() < 64 { k_norm.len() } else { 64 };
    let mut i: usize = 0;
    while i < n
        invariant k_block.len() == 64, i <= n, n <= k_norm.len(), n <= 64
        decreases n - i
    {
        vec_set(&mut k_block, i, k_norm[i]);
        i += 1;
    }

    let mut inner = Vec::new();
    let mut j: usize = 0;
    while j < 64
        invariant k_block.len() == 64, j <= 64
        decreases 64 - j
    {
        inner.push(k_block[j] ^ 0x36u8);
        j += 1;
    }
    vec_extend_from_slice(&mut inner, data);
    let inner_hash = sha1_digest(inner.as_slice());

    let mut outer = Vec::new();
    let mut m: usize = 0;
    while m < 64
        invariant k_block.len() == 64, m <= 64
        decreases 64 - m
    {
        outer.push(k_block[m] ^ 0x5cu8);
        m += 1;
    }
    vec_extend_from_slice(&mut outer, inner_hash.as_slice());
    sha1_digest(outer.as_slice())
}

pub(crate) fn hmac_sha256(key: &[u8], data: &[u8]) -> (res: Vec<u8>)
    ensures res.len() == 32
{
    let k_norm = if key.len() > 64 { sha256_digest(key) } else { vec_from_slice(key) };
    let mut k_block = vec_zeroed(64);
    let n = if k_norm.len() < 64 { k_norm.len() } else { 64 };
    let mut i: usize = 0;
    while i < n
        invariant k_block.len() == 64, i <= n, n <= k_norm.len(), n <= 64
        decreases n - i
    {
        vec_set(&mut k_block, i, k_norm[i]);
        i += 1;
    }

    let mut inner = Vec::new();
    let mut j: usize = 0;
    while j < 64
        invariant k_block.len() == 64, j <= 64
        decreases 64 - j
    {
        inner.push(k_block[j] ^ 0x36u8);
        j += 1;
    }
    vec_extend_from_slice(&mut inner, data);
    let inner_hash = sha256_digest(inner.as_slice());

    let mut outer = Vec::new();
    let mut m: usize = 0;
    while m < 64
        invariant k_block.len() == 64, m <= 64
        decreases 64 - m
    {
        outer.push(k_block[m] ^ 0x5cu8);
        m += 1;
    }
    vec_extend_from_slice(&mut outer, inner_hash.as_slice());
    sha256_digest(outer.as_slice())
}

// AES FIPS 197 lookup tables & block operations
pub(crate) fn aes_sbox(x: u8) -> u8 {
    match x {
        0x00 => 0x63, 0x01 => 0x7c, 0x02 => 0x77, 0x03 => 0x7b, 0x04 => 0xf2, 0x05 => 0x6b, 0x06 => 0x6f, 0x07 => 0xc5,
        0x08 => 0x30, 0x09 => 0x01, 0x0a => 0x67, 0x0b => 0x2b, 0x0c => 0xfe, 0x0d => 0xd7, 0x0e => 0xab, 0x0f => 0x76,
        0x10 => 0xca, 0x11 => 0x82, 0x12 => 0xc9, 0x13 => 0x7d, 0x14 => 0xfa, 0x15 => 0x59, 0x16 => 0x47, 0x17 => 0xf0,
        0x18 => 0xad, 0x19 => 0xd4, 0x1a => 0xa2, 0x1b => 0xaf, 0x1c => 0x9c, 0x1d => 0xa4, 0x1e => 0x72, 0x1f => 0xc0,
        0x20 => 0xb7, 0x21 => 0xfd, 0x22 => 0x93, 0x23 => 0x26, 0x24 => 0x36, 0x25 => 0x3f, 0x26 => 0xf7, 0x27 => 0xcc,
        0x28 => 0x34, 0x29 => 0xa5, 0x2a => 0xe5, 0x2b => 0xf1, 0x2c => 0x71, 0x2d => 0xd8, 0x2e => 0x31, 0x2f => 0x15,
        0x30 => 0x04, 0x31 => 0xc7, 0x32 => 0x23, 0x33 => 0xc3, 0x34 => 0x18, 0x35 => 0x96, 0x36 => 0x05, 0x37 => 0x9a,
        0x38 => 0x07, 0x39 => 0x12, 0x3a => 0x80, 0x3b => 0xe2, 0x3c => 0xeb, 0x3d => 0x27, 0x3e => 0xb2, 0x3f => 0x75,
        0x40 => 0x09, 0x41 => 0x83, 0x42 => 0x2c, 0x43 => 0x1a, 0x44 => 0x1b, 0x45 => 0x6e, 0x46 => 0x5a, 0x47 => 0xa0,
        0x48 => 0x52, 0x49 => 0x3b, 0x4a => 0xd6, 0x4b => 0xb3, 0x4c => 0x29, 0x4d => 0xe3, 0x4e => 0x2f, 0x4f => 0x84,
        0x50 => 0x53, 0x51 => 0xd1, 0x52 => 0x00, 0x53 => 0xed, 0x54 => 0x20, 0x55 => 0xfc, 0x56 => 0xb1, 0x57 => 0x5b,
        0x58 => 0x6a, 0x59 => 0xcb, 0x5a => 0xbe, 0x5b => 0x39, 0x5c => 0x4a, 0x5d => 0x4c, 0x5e => 0x58, 0x5f => 0xcf,
        0x60 => 0xd0, 0x61 => 0xef, 0x62 => 0xaa, 0x63 => 0xfb, 0x64 => 0x43, 0x65 => 0x4d, 0x66 => 0x33, 0x67 => 0x85,
        0x68 => 0x45, 0x69 => 0xf9, 0x6a => 0x02, 0x6b => 0x7f, 0x6c => 0x50, 0x6d => 0x3c, 0x6e => 0x9f, 0x6f => 0xa8,
        0x70 => 0x51, 0x71 => 0xa3, 0x72 => 0x40, 0x73 => 0x8f, 0x74 => 0x92, 0x75 => 0x9d, 0x76 => 0x38, 0x77 => 0xf5,
        0x78 => 0xbc, 0x79 => 0xb6, 0x7a => 0xda, 0x7b => 0x21, 0x7c => 0x10, 0x7d => 0xff, 0x7e => 0xf3, 0x7f => 0xd2,
        0x80 => 0xcd, 0x81 => 0x0c, 0x82 => 0x13, 0x83 => 0xec, 0x84 => 0x5f, 0x85 => 0x97, 0x86 => 0x44, 0x87 => 0x17,
        0x88 => 0xc4, 0x89 => 0xa7, 0x8a => 0x7e, 0x8b => 0x3d, 0x8c => 0x64, 0x8d => 0x5d, 0x8e => 0x19, 0x8f => 0x73,
        0x90 => 0x60, 0x91 => 0x81, 0x92 => 0x4f, 0x93 => 0xdc, 0x94 => 0x22, 0x95 => 0x2a, 0x96 => 0x90, 0x97 => 0x88,
        0x98 => 0x46, 0x99 => 0xee, 0x9a => 0xb8, 0x9b => 0x14, 0x9c => 0xde, 0x9d => 0x5e, 0x9e => 0x0b, 0x9f => 0xdb,
        0xa0 => 0xe0, 0xa1 => 0x32, 0xa2 => 0x3a, 0xa3 => 0x0a, 0xa4 => 0x49, 0xa5 => 0x06, 0xa6 => 0x24, 0xa7 => 0x5c,
        0xa8 => 0xc2, 0xa9 => 0xd3, 0xaa => 0xac, 0xab => 0x62, 0xac => 0x91, 0xad => 0x95, 0xae => 0xe4, 0xaf => 0x79,
        0xb0 => 0xe7, 0xb1 => 0xc8, 0xb2 => 0x37, 0xb3 => 0x6d, 0xb4 => 0x8d, 0xb5 => 0xd5, 0xb6 => 0x4e, 0xb7 => 0xa9,
        0xb8 => 0x6c, 0xb9 => 0x56, 0xba => 0xf4, 0xbb => 0xea, 0xbc => 0x65, 0xbd => 0x7a, 0xbe => 0xae, 0xbf => 0x08,
        0xc0 => 0xba, 0xc1 => 0x78, 0xc2 => 0x25, 0xc3 => 0x2e, 0xc4 => 0x1c, 0xc5 => 0xa6, 0xc6 => 0xb4, 0xc7 => 0xc6,
        0xc8 => 0xe8, 0xc9 => 0xdd, 0xca => 0x74, 0xcb => 0x1f, 0xcc => 0x4b, 0xcd => 0xbd, 0xce => 0x8b, 0xcf => 0x8a,
        0xd0 => 0x70, 0xd1 => 0x3e, 0xd2 => 0xb5, 0xd3 => 0x66, 0xd4 => 0x48, 0xd5 => 0x03, 0xd6 => 0xf6, 0xd7 => 0x0e,
        0xd8 => 0x61, 0xd9 => 0x35, 0xda => 0x57, 0xdb => 0xb9, 0xdc => 0x86, 0xdd => 0xc1, 0xde => 0x1d, 0xdf => 0x9e,
        0xe0 => 0xe1, 0xe1 => 0xf8, 0xe2 => 0x98, 0xe3 => 0x11, 0xe4 => 0x69, 0xe5 => 0xd9, 0xe6 => 0x8e, 0xe7 => 0x94,
        0xe8 => 0x9b, 0xe9 => 0x1e, 0xea => 0x87, 0xeb => 0xe9, 0xec => 0xce, 0xed => 0x55, 0xee => 0x28, 0xef => 0xdf,
        0xf0 => 0x8c, 0xf1 => 0xa1, 0xf2 => 0x89, 0xf3 => 0x0d, 0xf4 => 0xbf, 0xf5 => 0xe6, 0xf6 => 0x42, 0xf7 => 0x68,
        0xf8 => 0x41, 0xf9 => 0x99, 0xfa => 0x2d, 0xfb => 0x0f, 0xfc => 0xb0, 0xfd => 0x54, 0xfe => 0xbb, 0xff => 0x16,
    }
}

pub(crate) fn aes_inv_sbox(x: u8) -> u8 {
    match x {
        0x00 => 0x52, 0x01 => 0x09, 0x02 => 0x6a, 0x03 => 0xd5, 0x04 => 0x30, 0x05 => 0x36, 0x06 => 0xa5, 0x07 => 0x38,
        0x08 => 0xbf, 0x09 => 0x40, 0x0a => 0xa3, 0x0b => 0x9e, 0x0c => 0x81, 0x0d => 0xf3, 0x0e => 0xd7, 0x0f => 0xfb,
        0x10 => 0x7c, 0x11 => 0xe3, 0x12 => 0x39, 0x13 => 0x82, 0x14 => 0x9b, 0x15 => 0x2f, 0x16 => 0xff, 0x17 => 0x87,
        0x18 => 0x34, 0x19 => 0x8e, 0x1a => 0x43, 0x1b => 0x44, 0x1c => 0xc4, 0x1d => 0xde, 0x1e => 0xe9, 0x1f => 0xcb,
        0x20 => 0x54, 0x21 => 0x7b, 0x22 => 0x94, 0x23 => 0x32, 0x24 => 0xa6, 0x25 => 0xc2, 0x26 => 0x23, 0x27 => 0x3d,
        0x28 => 0xee, 0x29 => 0x4c, 0x2a => 0x95, 0x2b => 0x0b, 0x2c => 0x42, 0x2d => 0xfa, 0x2e => 0xc3, 0x2f => 0x4e,
        0x30 => 0x08, 0x31 => 0x2e, 0x32 => 0xa1, 0x33 => 0x66, 0x34 => 0x28, 0x35 => 0xd9, 0x36 => 0x24, 0x37 => 0xb2,
        0x38 => 0x76, 0x39 => 0x5b, 0x3a => 0xa2, 0x3b => 0x49, 0x3c => 0x6d, 0x3d => 0x8b, 0x3e => 0xd1, 0x3f => 0x25,
        0x40 => 0x72, 0x41 => 0xf8, 0x42 => 0xf6, 0x43 => 0x64, 0x44 => 0x86, 0x45 => 0x68, 0x46 => 0x98, 0x47 => 0x16,
        0x48 => 0xd4, 0x49 => 0xa4, 0x4a => 0x5c, 0x4b => 0xcc, 0x4c => 0x5d, 0x4d => 0x65, 0x4e => 0xb6, 0x4f => 0x92,
        0x50 => 0x6c, 0x51 => 0x70, 0x52 => 0x48, 0x53 => 0x50, 0x54 => 0xfd, 0x55 => 0xed, 0x56 => 0xb9, 0x57 => 0xda,
        0x58 => 0x5e, 0x59 => 0x15, 0x5a => 0x46, 0x5b => 0x57, 0x5c => 0xa7, 0x5d => 0x8d, 0x5e => 0x9d, 0x5f => 0x84,
        0x60 => 0x90, 0x61 => 0xd8, 0x62 => 0xab, 0x63 => 0x00, 0x64 => 0x8c, 0x65 => 0xbc, 0x66 => 0xd3, 0x67 => 0x0a,
        0x68 => 0xf7, 0x69 => 0xe4, 0x6a => 0x58, 0x6b => 0x05, 0x6c => 0xb8, 0x6d => 0xb3, 0x6e => 0x45, 0x6f => 0x06,
        0x70 => 0xd0, 0x71 => 0x2c, 0x72 => 0x1e, 0x73 => 0x8f, 0x74 => 0xca, 0x75 => 0x3f, 0x76 => 0x0f, 0x77 => 0x02,
        0x78 => 0xc1, 0x79 => 0xaf, 0x7a => 0xbd, 0x7b => 0x03, 0x7c => 0x01, 0x7d => 0x13, 0x7e => 0x8a, 0x7f => 0x6b,
        0x80 => 0x3a, 0x81 => 0x91, 0x82 => 0x11, 0x83 => 0x41, 0x84 => 0x4f, 0x85 => 0x67, 0x86 => 0xdc, 0x87 => 0xea,
        0x88 => 0x97, 0x89 => 0xf2, 0x8a => 0xcf, 0x8b => 0xce, 0x8c => 0xf0, 0x8d => 0xb4, 0x8e => 0xe6, 0x8f => 0x73,
        0x90 => 0x96, 0x91 => 0xac, 0x92 => 0x74, 0x93 => 0x22, 0x94 => 0xe7, 0x95 => 0xad, 0x96 => 0x35, 0x97 => 0x85,
        0x98 => 0xe2, 0x99 => 0xf9, 0x9a => 0x37, 0x9b => 0xe8, 0x9c => 0x1c, 0x9d => 0x75, 0x9e => 0xdf, 0x9f => 0x6e,
        0xa0 => 0x47, 0xa1 => 0xf1, 0xa2 => 0x1a, 0xa3 => 0x71, 0xa4 => 0x1d, 0xa5 => 0x29, 0xa6 => 0xc5, 0xa7 => 0x89,
        0xa8 => 0x6f, 0xa9 => 0xb7, 0xaa => 0x62, 0xab => 0x0e, 0xac => 0xaa, 0xad => 0x18, 0xae => 0xbe, 0xaf => 0x1b,
        0xb0 => 0xfc, 0xb1 => 0x56, 0xb2 => 0x3e, 0xb3 => 0x4b, 0xb4 => 0xc6, 0xb5 => 0xd2, 0xb6 => 0x79, 0xb7 => 0x20,
        0xb8 => 0x9a, 0xb9 => 0xdb, 0xba => 0xc0, 0xbb => 0xfe, 0xbc => 0x78, 0xbd => 0xcd, 0xbe => 0x5a, 0xbf => 0xf4,
        0xc0 => 0x1f, 0xc1 => 0xdd, 0xc2 => 0xa8, 0xc3 => 0x33, 0xc4 => 0x88, 0xc5 => 0x07, 0xc6 => 0xc7, 0xc7 => 0x31,
        0xc8 => 0xb1, 0xc9 => 0x12, 0xca => 0x10, 0xcb => 0x59, 0xcc => 0x27, 0xcd => 0x80, 0xce => 0xec, 0xcf => 0x5f,
        0xd0 => 0x60, 0xd1 => 0x51, 0xd2 => 0x7f, 0xd3 => 0xa9, 0xd4 => 0x19, 0xd5 => 0xb5, 0xd6 => 0x4a, 0xd7 => 0x0d,
        0xd8 => 0x2d, 0xd9 => 0xe5, 0xda => 0x7a, 0xdb => 0x9f, 0xdc => 0x93, 0xdd => 0xc9, 0xde => 0x9c, 0xdf => 0xef,
        0xe0 => 0xa0, 0xe1 => 0xe0, 0xe2 => 0x3b, 0xe3 => 0x4d, 0xe4 => 0xae, 0xe5 => 0x2a, 0xe6 => 0xf5, 0xe7 => 0xb0,
        0xe8 => 0xc8, 0xe9 => 0xeb, 0xea => 0xbb, 0xeb => 0x3c, 0xec => 0x83, 0xed => 0x53, 0xee => 0x99, 0xef => 0x61,
        0xf0 => 0x17, 0xf1 => 0x2b, 0xf2 => 0x04, 0xf3 => 0x7e, 0xf4 => 0xba, 0xf5 => 0x77, 0xf6 => 0xd6, 0xf7 => 0x26,
        0xf8 => 0xe1, 0xf9 => 0x69, 0xfa => 0x14, 0xfb => 0x63, 0xfc => 0x55, 0xfd => 0x21, 0xfe => 0x0c, 0xff => 0x7d,
    }
}

pub(crate) fn aes_sub_word(w: u32) -> u32 {
    let b0 = aes_sbox(u32_to_u8((w >> 24) & 0xff)) as u32;
    let b1 = aes_sbox(u32_to_u8((w >> 16) & 0xff)) as u32;
    let b2 = aes_sbox(u32_to_u8((w >> 8) & 0xff)) as u32;
    let b3 = aes_sbox(u32_to_u8(w & 0xff)) as u32;
    (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
}

pub(crate) fn aes_inv_sub_word(w: u32) -> u32 {
    let b0 = aes_inv_sbox(u32_to_u8((w >> 24) & 0xff)) as u32;
    let b1 = aes_inv_sbox(u32_to_u8((w >> 16) & 0xff)) as u32;
    let b2 = aes_inv_sbox(u32_to_u8((w >> 8) & 0xff)) as u32;
    let b3 = aes_inv_sbox(u32_to_u8(w & 0xff)) as u32;
    (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
}

pub(crate) fn aes_rcon(i: usize) -> u32 {
    match i {
        1 => 0x0100_0000,
        2 => 0x0200_0000,
        3 => 0x0400_0000,
        4 => 0x0800_0000,
        5 => 0x1000_0000,
        6 => 0x2000_0000,
        7 => 0x4000_0000,
        8 => 0x8000_0000,
        9 => 0x1b00_0000,
        _ => 0x3600_0000,
    }
}

pub(crate) fn aes_key_expand(key: &[u8]) -> (res: Option<(Vec<u32>, usize)>)
    ensures
        res.is_some() ==> ({
            let (rk, nr) = res.unwrap();
            1 <= nr && nr <= 14 && rk.len() >= 4 * (nr + 1)
        }),
{
    let nk: usize = match key.len() {
        16 => 4,
        24 => 6,
        32 => 8,
        _ => return None,
    };
    let nr: usize = nk + 6;
    let total_words: usize = 4 * (nr + 1);
    let mut w = vec_zeroed_u32(total_words);
    let mut i: usize = 0;
    while i < nk
        invariant w.len() == total_words, i <= nk, nk <= total_words, nk * 4 == key.len()
        decreases nk - i
    {
        let word = read_be_u32(key, i * 4);
        vec_set(&mut w, i, word);
        i += 1;
    }
    while i < total_words
        invariant w.len() == total_words, nk <= i <= total_words, nk >= 4
        decreases total_words - i
    {
        let mut temp = w[i - 1];
        if (i % nk) == 0 {
            temp = aes_sub_word(temp.rotate_left(8)) ^ aes_rcon(i / nk);
        } else if nk > 6 && (i % nk) == 4 {
            temp = aes_sub_word(temp);
        }
        let next = w[i - nk] ^ temp;
        vec_set(&mut w, i, next);
        i += 1;
    }
    Some((w, nr))
}

pub(crate) fn aes_xtime(b: u8) -> u8 {
    let hi = (b & 0x80u8) != 0u8;
    let sh = b << 1;
    if hi { sh ^ 0x1bu8 } else { sh }
}

pub(crate) fn aes_gf_mul(a: u8, b: u8) -> u8 {
    let mut p: u8 = 0;
    let mut aa = a;
    let mut bb = b;
    let mut i: usize = 0;
    while i < 8
        decreases 8 - i
    {
        if (bb & 1u8) != 0u8 {
            p = p ^ aa;
        }
        aa = aes_xtime(aa);
        bb = bb >> 1;
        i += 1;
    }
    p
}

pub(crate) fn aes_mix_col(c: u32) -> u32 {
    let s0 = u32_to_u8((c >> 24) & 0xff);
    let s1 = u32_to_u8((c >> 16) & 0xff);
    let s2 = u32_to_u8((c >> 8) & 0xff);
    let s3 = u32_to_u8(c & 0xff);
    let r0 = aes_gf_mul(2, s0) ^ aes_gf_mul(3, s1) ^ s2 ^ s3;
    let r1 = s0 ^ aes_gf_mul(2, s1) ^ aes_gf_mul(3, s2) ^ s3;
    let r2 = s0 ^ s1 ^ aes_gf_mul(2, s2) ^ aes_gf_mul(3, s3);
    let r3 = aes_gf_mul(3, s0) ^ s1 ^ s2 ^ aes_gf_mul(2, s3);
    ((r0 as u32) << 24) | ((r1 as u32) << 16) | ((r2 as u32) << 8) | (r3 as u32)
}

pub(crate) fn aes_inv_mix_col(c: u32) -> u32 {
    let s0 = u32_to_u8((c >> 24) & 0xff);
    let s1 = u32_to_u8((c >> 16) & 0xff);
    let s2 = u32_to_u8((c >> 8) & 0xff);
    let s3 = u32_to_u8(c & 0xff);
    let r0 = aes_gf_mul(0x0e, s0) ^ aes_gf_mul(0x0b, s1) ^ aes_gf_mul(0x0d, s2) ^ aes_gf_mul(0x09, s3);
    let r1 = aes_gf_mul(0x09, s0) ^ aes_gf_mul(0x0e, s1) ^ aes_gf_mul(0x0b, s2) ^ aes_gf_mul(0x0d, s3);
    let r2 = aes_gf_mul(0x0d, s0) ^ aes_gf_mul(0x09, s1) ^ aes_gf_mul(0x0e, s2) ^ aes_gf_mul(0x0b, s3);
    let r3 = aes_gf_mul(0x0b, s0) ^ aes_gf_mul(0x0d, s1) ^ aes_gf_mul(0x09, s2) ^ aes_gf_mul(0x0e, s3);
    ((r0 as u32) << 24) | ((r1 as u32) << 16) | ((r2 as u32) << 8) | (r3 as u32)
}

pub(crate) fn aes_shift_rows(c0: u32, c1: u32, c2: u32, c3: u32) -> (u32, u32, u32, u32) {
    let r0 = (c0 & 0xff00_0000) | (c1 & 0x00ff_0000) | (c2 & 0x0000_ff00) | (c3 & 0x0000_00ff);
    let r1 = (c1 & 0xff00_0000) | (c2 & 0x00ff_0000) | (c3 & 0x0000_ff00) | (c0 & 0x0000_00ff);
    let r2 = (c2 & 0xff00_0000) | (c3 & 0x00ff_0000) | (c0 & 0x0000_ff00) | (c1 & 0x0000_00ff);
    let r3 = (c3 & 0xff00_0000) | (c0 & 0x00ff_0000) | (c1 & 0x0000_ff00) | (c2 & 0x0000_00ff);
    (r0, r1, r2, r3)
}

pub(crate) fn aes_inv_shift_rows(c0: u32, c1: u32, c2: u32, c3: u32) -> (u32, u32, u32, u32) {
    let r0 = (c0 & 0xff00_0000) | (c3 & 0x00ff_0000) | (c2 & 0x0000_ff00) | (c1 & 0x0000_00ff);
    let r1 = (c1 & 0xff00_0000) | (c0 & 0x00ff_0000) | (c3 & 0x0000_ff00) | (c2 & 0x0000_00ff);
    let r2 = (c2 & 0xff00_0000) | (c1 & 0x00ff_0000) | (c0 & 0x0000_ff00) | (c3 & 0x0000_00ff);
    let r3 = (c3 & 0xff00_0000) | (c2 & 0x00ff_0000) | (c1 & 0x0000_ff00) | (c0 & 0x0000_00ff);
    (r0, r1, r2, r3)
}

pub(crate) fn aes_encrypt_block(rk: &[u32], nr: usize, blk: &[u8]) -> (res: Vec<u8>)
    requires
        rk.len() >= 4 * (nr + 1),
        nr >= 1,
        blk.len() >= 16,
    ensures res.len() == 16
{
    let mut c0 = read_be_u32(blk, 0) ^ rk[0];
    let mut c1 = read_be_u32(blk, 4) ^ rk[1];
    let mut c2 = read_be_u32(blk, 8) ^ rk[2];
    let mut c3 = read_be_u32(blk, 12) ^ rk[3];

    let mut r: usize = 1;
    while r < nr
        invariant 1 <= r <= nr, rk.len() >= 4 * (nr + 1)
        decreases nr - r
    {
        c0 = aes_sub_word(c0);
        c1 = aes_sub_word(c1);
        c2 = aes_sub_word(c2);
        c3 = aes_sub_word(c3);
        let (s0, s1, s2, s3) = aes_shift_rows(c0, c1, c2, c3);
        c0 = aes_mix_col(s0) ^ rk[r * 4];
        c1 = aes_mix_col(s1) ^ rk[r * 4 + 1];
        c2 = aes_mix_col(s2) ^ rk[r * 4 + 2];
        c3 = aes_mix_col(s3) ^ rk[r * 4 + 3];
        r += 1;
    }

    c0 = aes_sub_word(c0);
    c1 = aes_sub_word(c1);
    c2 = aes_sub_word(c2);
    c3 = aes_sub_word(c3);
    let (f0, f1, f2, f3) = aes_shift_rows(c0, c1, c2, c3);
    c0 = f0 ^ rk[nr * 4];
    c1 = f1 ^ rk[nr * 4 + 1];
    c2 = f2 ^ rk[nr * 4 + 2];
    c3 = f3 ^ rk[nr * 4 + 3];

    let mut out = Vec::new();
    push_be_u32(&mut out, c0);
    push_be_u32(&mut out, c1);
    push_be_u32(&mut out, c2);
    push_be_u32(&mut out, c3);
    out
}

pub(crate) fn aes_decrypt_block(rk: &[u32], nr: usize, blk: &[u8]) -> (res: Vec<u8>)
    requires
        rk.len() >= 4 * (nr + 1),
        nr >= 1,
        blk.len() >= 16,
    ensures res.len() == 16
{
    let mut c0 = read_be_u32(blk, 0) ^ rk[nr * 4];
    let mut c1 = read_be_u32(blk, 4) ^ rk[nr * 4 + 1];
    let mut c2 = read_be_u32(blk, 8) ^ rk[nr * 4 + 2];
    let mut c3 = read_be_u32(blk, 12) ^ rk[nr * 4 + 3];

    let mut r: usize = nr - 1;
    while r >= 1
        invariant r < nr, rk.len() >= 4 * (nr + 1)
        decreases r
    {
        let (s0, s1, s2, s3) = aes_inv_shift_rows(c0, c1, c2, c3);
        c0 = aes_inv_sub_word(s0) ^ rk[r * 4];
        c1 = aes_inv_sub_word(s1) ^ rk[r * 4 + 1];
        c2 = aes_inv_sub_word(s2) ^ rk[r * 4 + 2];
        c3 = aes_inv_sub_word(s3) ^ rk[r * 4 + 3];
        c0 = aes_inv_mix_col(c0);
        c1 = aes_inv_mix_col(c1);
        c2 = aes_inv_mix_col(c2);
        c3 = aes_inv_mix_col(c3);
        r -= 1;
    }

    let (f0, f1, f2, f3) = aes_inv_shift_rows(c0, c1, c2, c3);
    c0 = aes_inv_sub_word(f0) ^ rk[0];
    c1 = aes_inv_sub_word(f1) ^ rk[1];
    c2 = aes_inv_sub_word(f2) ^ rk[2];
    c3 = aes_inv_sub_word(f3) ^ rk[3];

    let mut out = Vec::new();
    push_be_u32(&mut out, c0);
    push_be_u32(&mut out, c1);
    push_be_u32(&mut out, c2);
    push_be_u32(&mut out, c3);
    out
}

pub(crate) fn aes_cbc_encrypt(key: &[u8], iv: &[u8], pt: &[u8]) -> Option<Vec<u8>> {
    if iv.len() != 16 || (pt.len() % 16) != 0 {
        return None;
    }
    let (rk, nr) = match aes_key_expand(key) {
        Some(v) => v,
        None => return None,
    };
    let mut prev = vec_from_slice(iv);
    let mut out = Vec::new();
    let mut off: usize = 0;
    while pt.len() - off >= 16
        invariant prev.len() == 16, rk.len() >= 4 * (nr + 1), 1 <= nr <= 14, off <= pt.len()
        decreases pt.len() - off
    {
        let mut xblk = Vec::new();
        let mut i: usize = 0;
        while i < 16
            invariant prev.len() == 16, pt.len() - off >= 16, i <= 16, xblk.len() == i
            decreases 16 - i
        {
            xblk.push(pt[off + i] ^ prev[i]);
            i += 1;
        }
        let enc = aes_encrypt_block(rk.as_slice(), nr, xblk.as_slice());
        vec_extend_from_slice(&mut out, enc.as_slice());
        prev = enc;
        off += 16;
    }
    Some(out)
}

pub(crate) fn aes_cbc_decrypt(key: &[u8], iv: &[u8], ct: &[u8]) -> Option<Vec<u8>> {
    if iv.len() != 16 || (ct.len() % 16) != 0 {
        return None;
    }
    let (rk, nr) = match aes_key_expand(key) {
        Some(v) => v,
        None => return None,
    };
    let mut prev = vec_from_slice(iv);
    let mut out = Vec::new();
    let mut off: usize = 0;
    while ct.len() - off >= 16
        invariant prev.len() == 16, rk.len() >= 4 * (nr + 1), 1 <= nr <= 14, off <= ct.len()
        decreases ct.len() - off
    {
        let blk = &ct[off..off + 16];
        let dec = aes_decrypt_block(rk.as_slice(), nr, blk);
        let mut i: usize = 0;
        while i < 16
            invariant prev.len() == 16, dec.len() == 16, i <= 16
            decreases 16 - i
        {
            out.push(dec[i] ^ prev[i]);
            i += 1;
        }
        prev = vec_from_slice(blk);
        off += 16;
    }
    Some(out)
}

pub(crate) fn gf128_mul(x: &[u8], y: &[u8]) -> (res: Vec<u8>)
    requires x.len() >= 16, y.len() >= 16
    ensures res.len() == 16
{
    let mut z_hi: u64 = 0;
    let mut z_lo: u64 = 0;
    let mut v_hi = read_be_u64(y, 0);
    let mut v_lo = read_be_u64(y, 8);

    let mut bi: usize = 0;
    while bi < 16
        invariant x.len() >= 16, y.len() >= 16, bi <= 16
        decreases 16 - bi
    {
        let byte = x[bi];
        let mut bit: usize = 0;
        while bit < 8
            invariant bit <= 8
            decreases 8 - bit
        {
            let shift = 7 - bit;
            if ((byte >> shift) & 1u8) != 0u8 {
                z_hi = z_hi ^ v_hi;
                z_lo = z_lo ^ v_lo;
            }
            let lsb = (v_lo & 1u64) != 0u64;
            v_lo = (v_lo >> 1) | ((v_hi & 1u64) << 63);
            v_hi = v_hi >> 1;
            if lsb {
                v_hi = v_hi ^ 0xe100_0000_0000_0000u64;
            }
            bit += 1;
        }
        bi += 1;
    }

    let mut out = Vec::new();
    push_be_u64(&mut out, z_hi);
    push_be_u64(&mut out, z_lo);
    out
}

pub(crate) fn ghash_update_padded(h: &[u8], y_in: &[u8], data: &[u8]) -> (res: Vec<u8>)
    requires h.len() >= 16, y_in.len() >= 16
    ensures res.len() == 16
{
    let mut y = vec_from_slice(&y_in[0..16]);
    let mut off: usize = 0;
    while off < data.len()
        invariant y.len() == 16, h.len() >= 16, off <= data.len()
        decreases data.len() - off
    {
        let rem = data.len() - off;
        let take = if rem >= 16 { 16 } else { rem };
        let mut blk = Vec::new();
        let mut i: usize = 0;
        while i < 16
            invariant y.len() == 16, off + take <= data.len(), i <= 16, blk.len() == i
            decreases 16 - i
        {
            let db = if i < take { data[off + i] } else { 0u8 };
            blk.push(y[i] ^ db);
            i += 1;
        }
        y = gf128_mul(blk.as_slice(), h);
        off += take;
    }
    y
}

pub(crate) fn gcm_inc32(ctr: &[u8]) -> (res: Vec<u8>)
    requires ctr.len() == 16
    ensures res.len() == 16
{
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < 12
        invariant i <= 12, out.len() == i, ctr.len() == 16
        decreases 12 - i
    {
        out.push(ctr[i]);
        i += 1;
    }
    let c = read_be_u32(ctr, 12).wrapping_add(1);
    push_be_u32(&mut out, c);
    out
}

pub(crate) fn gcm_crypt_ctr(rk: &[u32], nr: usize, icb: &[u8], input: &[u8]) -> Vec<u8>
    requires
        rk.len() >= 4 * (nr + 1),
        nr >= 1,
        icb.len() == 16,
{
    let mut cb = vec_from_slice(icb);
    let mut out = Vec::new();
    let mut off: usize = 0;
    while off < input.len()
        invariant cb.len() == 16, rk.len() >= 4 * (nr + 1), nr >= 1, off <= input.len()
        decreases input.len() - off
    {
        let rem = input.len() - off;
        let take = if rem >= 16 { 16 } else { rem };
        let ks = aes_encrypt_block(rk, nr, cb.as_slice());
        let mut i: usize = 0;
        while i < take
            invariant ks.len() == 16, off + take <= input.len(), i <= take, take <= 16
            decreases take - i
        {
            out.push(input[off + i] ^ ks[i]);
            i += 1;
        }
        cb = gcm_inc32(cb.as_slice());
        off += take;
    }
    out
}

pub(crate) fn gcm_compute_tag(
    rk: &[u32],
    nr: usize,
    j0: &[u8],
    h: &[u8],
    aad: &[u8],
    ct: &[u8],
) -> (res: Vec<u8>)
    requires
        rk.len() >= 4 * (nr + 1),
        nr >= 1,
        j0.len() == 16,
        h.len() == 16,
    ensures res.len() == 16
{
    let zero16 = vec_zeroed(16);
    let s1 = ghash_update_padded(h, zero16.as_slice(), aad);
    let s2 = ghash_update_padded(h, s1.as_slice(), ct);
    let mut len_blk = Vec::new();
    push_be_u64(&mut len_blk, (aad.len() as u64).wrapping_mul(8));
    push_be_u64(&mut len_blk, (ct.len() as u64).wrapping_mul(8));
    let mut s_x = Vec::new();
    let mut i: usize = 0;
    while i < 16
        invariant s2.len() == 16, len_blk.len() == 16, i <= 16, s_x.len() == i
        decreases 16 - i
    {
        s_x.push(s2[i] ^ len_blk[i]);
        i += 1;
    }
    let s_fin = gf128_mul(s_x.as_slice(), h);
    let ej0 = aes_encrypt_block(rk, nr, j0);
    let mut tag = Vec::new();
    let mut j: usize = 0;
    while j < 16
        invariant s_fin.len() == 16, ej0.len() == 16, j <= 16, tag.len() == j
        decreases 16 - j
    {
        tag.push(s_fin[j] ^ ej0[j]);
        j += 1;
    }
    tag
}

pub(crate) fn aes_gcm_encrypt(
    key: &[u8],
    nonce12: &[u8],
    aad: &[u8],
    pt: &[u8],
    icv_len: usize,
) -> Option<(Vec<u8>, Vec<u8>)> {
    if nonce12.len() != 12 || (icv_len != 8 && icv_len != 12 && icv_len != 16) {
        return None;
    }
    let (rk, nr) = match aes_key_expand(key) {
        Some(v) => v,
        None => return None,
    };
    let zero16 = vec_zeroed(16);
    let h = aes_encrypt_block(rk.as_slice(), nr, zero16.as_slice());
    let mut j0 = vec_from_slice(nonce12);
    push_be_u32(&mut j0, 1);
    let icb = gcm_inc32(j0.as_slice());
    let ct = gcm_crypt_ctr(rk.as_slice(), nr, icb.as_slice(), pt);
    let full_tag = gcm_compute_tag(rk.as_slice(), nr, j0.as_slice(), h.as_slice(), aad, ct.as_slice());
    let mut tag = Vec::new();
    let mut i: usize = 0;
    while i < icv_len
        invariant full_tag.len() == 16, icv_len <= 16, i <= icv_len
        decreases icv_len - i
    {
        tag.push(full_tag[i]);
        i += 1;
    }
    Some((ct, tag))
}

pub(crate) fn aes_gcm_decrypt(
    key: &[u8],
    nonce12: &[u8],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8],
) -> Option<Vec<u8>> {
    let icv_len = tag.len();
    if nonce12.len() != 12 || (icv_len != 8 && icv_len != 12 && icv_len != 16) {
        return None;
    }
    let (rk, nr) = match aes_key_expand(key) {
        Some(v) => v,
        None => return None,
    };
    let zero16 = vec_zeroed(16);
    let h = aes_encrypt_block(rk.as_slice(), nr, zero16.as_slice());
    let mut j0 = vec_from_slice(nonce12);
    push_be_u32(&mut j0, 1);
    let full_tag = gcm_compute_tag(rk.as_slice(), nr, j0.as_slice(), h.as_slice(), aad, ct);
    if !ct_eq(&full_tag[0..icv_len], tag) {
        return None;
    }
    let icb = gcm_inc32(j0.as_slice());
    Some(gcm_crypt_ctr(rk.as_slice(), nr, icb.as_slice(), ct))
}

// ============================================================================
// ReplayWindow (RFC 4303 64-bit Sliding Anti-Replay Window with Verus Proof)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ReplayWindow {
    pub top: u64,
    pub bitmap: u64,
    pub window: u64,
}

proof fn lemma_bit_test(bmp: u64, diff: u64)
    requires diff < 64
    ensures (((bmp >> diff) & 1u64) != 0u64) <==> ((bmp & (1u64 << diff)) != 0u64)
{
    assert((((bmp >> diff) & 1u64) != 0u64) <==> ((bmp & (1u64 << diff)) != 0u64)) by (bit_vector)
        requires diff < 64;
}

proof fn lemma_bit_set(bmp: u64, diff: u64)
    requires diff < 64
    ensures (((bmp | (1u64 << diff)) >> diff) & 1u64) != 0u64
{
    assert((((bmp | (1u64 << diff)) >> diff) & 1u64) != 0u64) by (bit_vector)
        requires diff < 64;
}

proof fn lemma_shift_set_zero(bmp: u64, diff: u64)
    requires diff < 64
    ensures ((((bmp << diff) | 1u64) >> 0u64) & 1u64) != 0u64
{
    assert(((((bmp << diff) | 1u64) >> 0u64) & 1u64) != 0u64) by (bit_vector)
        requires diff < 64;
}

impl ReplayWindow {
    pub open spec fn wf(&self) -> bool {
        self.window >= 1 && self.window <= 64
    }

    pub open spec fn contains(&self, seq: u64) -> bool {
        seq > 0
            && seq <= self.top
            && self.top - seq < self.window
            && ((self.bitmap >> ((self.top - seq) as u64)) & 1u64) != 0u64
    }

    pub open spec fn would_accept(&self, seq: u64) -> bool {
        if seq == 0 {
            false
        } else if seq > self.top {
            true
        } else if seq + self.window <= self.top {
            false
        } else {
            !self.contains(seq)
        }
    }

    pub fn new(window_size: u64) -> (res: Self)
        ensures res.wf(), res.top == 0, res.bitmap == 0
    {
        let w = if window_size == 0 || window_size > 64 { 64 } else { window_size };
        ReplayWindow { top: 0, bitmap: 0, window: w }
    }

    pub fn can_accept(&self, seq: u64) -> (res: bool)
        requires self.wf()
        ensures res <==> self.would_accept(seq)
    {
        if seq == 0 {
            return false;
        }
        if seq > self.top {
            return true;
        }
        let diff = self.top - seq;
        if diff >= self.window {
            return false;
        }
        let bit_pos = diff;
        let mask = 1u64 << bit_pos;
        let seen = (self.bitmap & mask) != 0;
        proof {
            lemma_bit_test(self.bitmap, diff);
        }
        !seen
    }

    pub fn check_and_update(&mut self, seq: u64) -> (res: bool)
        requires old(self).wf()
        ensures
            final(self).wf(),
            res <==> old(self).would_accept(seq),
            seq == 0 ==> (!res && *final(self) == *old(self)),
            (seq <= old(self).top && seq + old(self).window <= old(self).top) ==> (!res && *final(self) == *old(self)),
            (seq > 0 && seq <= old(self).top && seq + old(self).window > old(self).top && old(self).contains(seq))
                ==> (!res && *final(self) == *old(self)),
            seq > old(self).top ==> (res && final(self).top == seq && final(self).contains(seq)),
            res ==> final(self).contains(seq),
    {
        if seq == 0 {
            return false;
        }
        if seq > self.top {
            let diff = seq - self.top;
            if diff >= self.window {
                self.bitmap = 1u64;
                proof {
                    assert(((1u64 >> 0u64) & 1u64) != 0u64) by (bit_vector);
                }
            } else {
                let old_bmp = self.bitmap;
                let shifted = old_bmp << diff;
                self.bitmap = shifted | 1u64;
                proof {
                    lemma_shift_set_zero(old_bmp, diff);
                }
            }
            self.top = seq;
            return true;
        }

        let diff = self.top - seq;
        if diff >= self.window {
            return false;
        }
        let mask = 1u64 << diff;
        proof {
            lemma_bit_test(self.bitmap, diff);
        }
        if (self.bitmap & mask) != 0 {
            return false;
        }
        let old_bmp = self.bitmap;
        self.bitmap = old_bmp | mask;
        proof {
            lemma_bit_set(old_bmp, diff);
        }
        true
    }
}

// ============================================================================
// XFRM Data Structures (Selector, SA, Policy, Template, Stats, SAD, SPD)
// ============================================================================

#[derive(Clone, PartialEq, Eq)]
pub struct XfrmSelector {
    pub daddr: [u8; 16],
    pub saddr: [u8; 16],
    pub dport: u16,
    pub dport_mask: u16,
    pub sport: u16,
    pub sport_mask: u16,
    pub family: u16,
    pub prefixlen_d: u8,
    pub prefixlen_s: u8,
    pub proto: u8,
    pub ifindex: i32,
    pub user: u32,
}

impl XfrmSelector {
    pub fn zero() -> Self {
        XfrmSelector {
            daddr: [0u8; 16],
            saddr: [0u8; 16],
            dport: 0,
            dport_mask: 0,
            sport: 0,
            sport_mask: 0,
            family: 0,
            prefixlen_d: 0,
            prefixlen_s: 0,
            proto: 0,
            ifindex: 0,
            user: 0,
        }
    }

    pub(crate) fn addr_prefix_match(pat: &[u8; 16], plen: u8, addr: &[u8; 16], family: u16) -> bool {
        let max_bits: usize = if family == AF_INET { 32 } else { 128 };
        let pbits = plen as usize;
        let bits = if pbits > max_bits { max_bits } else { pbits };
        let full_bytes = bits / 8;
        let rem_bits = bits % 8;
        let mut i: usize = 0;
        while i < full_bytes
            invariant i <= full_bytes, full_bytes <= 16
            decreases full_bytes - i
        {
            if pat[i] != addr[i] {
                return false;
            }
            i += 1;
        }
        if rem_bits > 0 && full_bytes < 16 {
            let shift = 8usize - rem_bits;
            let mask = u32_to_u8((0xffu32 << shift) & 0xffu32);
            if (pat[full_bytes] & mask) != (addr[full_bytes] & mask) {
                return false;
            }
        }
        true
    }

    pub fn matches(
        &self,
        family: u16,
        src: &[u8; 16],
        dst: &[u8; 16],
        proto: u8,
        sport: u16,
        dport: u16,
    ) -> bool {
        if self.family != 0 && self.family != family {
            return false;
        }
        if !Self::addr_prefix_match(&self.saddr, self.prefixlen_s, src, family) {
            return false;
        }
        if !Self::addr_prefix_match(&self.daddr, self.prefixlen_d, dst, family) {
            return false;
        }
        if self.proto != 0 && self.proto != proto {
            return false;
        }
        if (sport & self.sport_mask) != (self.sport & self.sport_mask) {
            return false;
        }
        if (dport & self.dport_mask) != (self.dport & self.dport_mask) {
            return false;
        }
        true
    }

    pub(crate) fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() < XFRM_SELECTOR_LEN {
            return None;
        }
        Some(XfrmSelector {
            daddr: read_arr16(b, 0),
            saddr: read_arr16(b, 16),
            dport: read_be_u16(b, 32),
            dport_mask: read_be_u16(b, 34),
            sport: read_be_u16(b, 36),
            sport_mask: read_be_u16(b, 38),
            family: read_le_u16(b, 40),
            prefixlen_d: b[42],
            prefixlen_s: b[43],
            proto: b[44],
            ifindex: read_le_i32(b, 48),
            user: read_le_u32(b, 52),
        })
    }

    pub(crate) fn encode(&self, out: &mut Vec<u8>) {
        push_arr16(out, &self.daddr);
        push_arr16(out, &self.saddr);
        push_be_u16(out, self.dport);
        push_be_u16(out, self.dport_mask);
        push_be_u16(out, self.sport);
        push_be_u16(out, self.sport_mask);
        push_le_u16(out, self.family);
        out.push(self.prefixlen_d);
        out.push(self.prefixlen_s);
        out.push(self.proto);
        push_zeros(out, 3);
        push_le_i32(out, self.ifindex);
        push_le_u32(out, self.user);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct XfrmLifetimeCfg {
    pub soft_byte_limit: u64,
    pub hard_byte_limit: u64,
    pub soft_packet_limit: u64,
    pub hard_packet_limit: u64,
    pub soft_add_expires_seconds: u64,
    pub hard_add_expires_seconds: u64,
    pub soft_use_expires_seconds: u64,
    pub hard_use_expires_seconds: u64,
}

impl XfrmLifetimeCfg {
    pub(crate) fn unlimited() -> Self {
        XfrmLifetimeCfg {
            soft_byte_limit: u64::MAX,
            hard_byte_limit: u64::MAX,
            soft_packet_limit: u64::MAX,
            hard_packet_limit: u64::MAX,
            soft_add_expires_seconds: 0,
            hard_add_expires_seconds: 0,
            soft_use_expires_seconds: 0,
            hard_use_expires_seconds: 0,
        }
    }

    pub(crate) fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() < XFRM_LIFETIME_CFG_LEN {
            return None;
        }
        Some(XfrmLifetimeCfg {
            soft_byte_limit: read_le_u64(b, 0),
            hard_byte_limit: read_le_u64(b, 8),
            soft_packet_limit: read_le_u64(b, 16),
            hard_packet_limit: read_le_u64(b, 24),
            soft_add_expires_seconds: read_le_u64(b, 32),
            hard_add_expires_seconds: read_le_u64(b, 40),
            soft_use_expires_seconds: read_le_u64(b, 48),
            hard_use_expires_seconds: read_le_u64(b, 56),
        })
    }

    pub(crate) fn encode(&self, out: &mut Vec<u8>) {
        push_le_u64(out, self.soft_byte_limit);
        push_le_u64(out, self.hard_byte_limit);
        push_le_u64(out, self.soft_packet_limit);
        push_le_u64(out, self.hard_packet_limit);
        push_le_u64(out, self.soft_add_expires_seconds);
        push_le_u64(out, self.hard_add_expires_seconds);
        push_le_u64(out, self.soft_use_expires_seconds);
        push_le_u64(out, self.hard_use_expires_seconds);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct XfrmLifetimeCur {
    pub bytes: u64,
    pub packets: u64,
    pub add_time: u64,
    pub use_time: u64,
}

impl XfrmLifetimeCur {
    pub(crate) fn zero() -> Self {
        XfrmLifetimeCur { bytes: 0, packets: 0, add_time: 0, use_time: 0 }
    }

    pub(crate) fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() < XFRM_LIFETIME_CUR_LEN {
            return None;
        }
        Some(XfrmLifetimeCur {
            bytes: read_le_u64(b, 0),
            packets: read_le_u64(b, 8),
            add_time: read_le_u64(b, 16),
            use_time: read_le_u64(b, 24),
        })
    }

    pub(crate) fn encode(&self, out: &mut Vec<u8>) {
        push_le_u64(out, self.bytes);
        push_le_u64(out, self.packets);
        push_le_u64(out, self.add_time);
        push_le_u64(out, self.use_time);
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct XfrmAlgoSpec {
    pub alg_name: Vec<u8>,
    pub key: Vec<u8>,
    pub extra_bits: u32,
}

impl XfrmAlgoSpec {
    pub fn new(name: &[u8], key: &[u8], extra_bits: u32) -> Self {
        XfrmAlgoSpec {
            alg_name: vec_from_slice(name),
            key: vec_from_slice(key),
            extra_bits,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct XfrmState {
    pub sel: XfrmSelector,
    pub daddr: [u8; 16],
    pub saddr: [u8; 16],
    pub spi: u32,
    pub proto: u8,
    pub family: u16,
    pub mode: u8,
    pub reqid: u32,
    pub seq: u32,
    pub flags: u8,
    pub replay_window_cfg: u8,
    pub lft: XfrmLifetimeCfg,
    pub curlft: XfrmLifetimeCur,
    pub auth: Option<XfrmAlgoSpec>,
    pub crypt: Option<XfrmAlgoSpec>,
    pub aead: Option<XfrmAlgoSpec>,
    pub comp: Option<XfrmAlgoSpec>,
    pub oseq: u32,
    pub oseq_hi: u32,
    pub replay: ReplayWindow,
    pub replay_failures: u32,
    pub integrity_failed: u32,
    pub iv_counter: u64,
    pub iv_salt: [u8; 16],
    pub encap_type: u16,
    pub encap_sport: u16,
    pub encap_dport: u16,
}

impl XfrmState {
    pub open spec fn wf(&self) -> bool {
        self.replay.wf()
    }

    pub fn new(
        family: u16,
        saddr: [u8; 16],
        daddr: [u8; 16],
        spi: u32,
        proto: u8,
        mode: u8,
        reqid: u32,
    ) -> (res: Self)
        ensures res.wf()
    {
        XfrmState {
            sel: XfrmSelector::zero(),
            daddr,
            saddr,
            spi,
            proto,
            family,
            mode,
            reqid,
            seq: 0,
            flags: 0,
            replay_window_cfg: 64,
            lft: XfrmLifetimeCfg::unlimited(),
            curlft: XfrmLifetimeCur::zero(),
            auth: None,
            crypt: None,
            aead: None,
            comp: None,
            oseq: 0,
            oseq_hi: 0,
            replay: ReplayWindow::new(64),
            replay_failures: 0,
            integrity_failed: 0,
            iv_counter: 1,
            iv_salt: [0u8; 16],
            encap_type: 0,
            encap_sport: 0,
            encap_dport: 0,
        }
    }

    pub(crate) fn id_matches(&self, family: u16, daddr: &[u8; 16], spi: u32, proto: u8) -> bool {
        if self.proto != proto || self.spi != spi {
            return false;
        }
        if family != 0 && self.family != 0 && self.family != family {
            return false;
        }
        let fam = if family != 0 { family } else { self.family };
        arr16_eq(&self.daddr, daddr, fam)
    }

    pub(crate) fn check_hard_limit(&self, added_bytes: u64) -> bool {
        if self.lft.hard_packet_limit != u64::MAX && self.curlft.packets >= self.lft.hard_packet_limit {
            return false;
        }
        if self.lft.hard_byte_limit != u64::MAX
            && self.curlft.bytes.saturating_add(added_bytes) > self.lft.hard_byte_limit
        {
            return false;
        }
        true
    }

    pub(crate) fn account_packet(&mut self, bytes: u64)
        requires old(self).wf()
        ensures final(self).wf()
    {
        self.curlft.packets = self.curlft.packets.saturating_add(1);
        self.curlft.bytes = self.curlft.bytes.saturating_add(bytes);
    }

    pub(crate) fn next_iv(&mut self, len: usize) -> (res: Vec<u8>)
        requires old(self).wf()
        ensures res.len() == len, final(self).wf()
    {
        let c = self.iv_counter;
        self.iv_counter = self.iv_counter.saturating_add(1);
        let mut seed = Vec::new();
        let mut si: usize = 0;
        while si < 16
            invariant si <= 16
            decreases 16 - si
        {
            seed.push(self.iv_salt[si]);
            si += 1;
        }
        push_be_u32(&mut seed, self.spi);
        if len > 8 {
            push_be_u32(&mut seed, u64_to_u32((c >> 32) & 0xffff_ffffu64));
            push_be_u32(&mut seed, u64_to_u32(c & 0xffff_ffffu64));
        }
        let digest = sha256_digest(seed.as_slice());
        let mut out = Vec::new();
        let mut i: usize = 0;
        while i < len
            invariant out.len() == i, i <= len
            decreases len - i
        {
            let db = if digest.len() > 0 { digest[i % digest.len()] } else { 0u8 };
            let b = if len <= 8 {
                let shift = (7usize - (i % 8usize)) * 8usize;
                u64_to_u8((c >> shift) & 0xffu64) ^ db
            } else {
                db ^ u64_to_u8((c >> ((i % 8usize) * 8usize)) & 0xffu64)
            };
            out.push(b);
            i += 1;
        }
        out
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct XfrmTmpl {
    pub daddr: [u8; 16],
    pub saddr: [u8; 16],
    pub spi: u32,
    pub proto: u8,
    pub family: u16,
    pub reqid: u32,
    pub mode: u8,
    pub share: u8,
    pub optional: u8,
    pub aalgos: u32,
    pub ealgos: u32,
    pub calgos: u32,
}

impl XfrmTmpl {
    pub(crate) fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() < XFRM_USER_TMPL_LEN {
            return None;
        }
        Some(XfrmTmpl {
            daddr: read_arr16(b, 0),
            spi: read_be_u32(b, 16),
            proto: b[20],
            family: read_le_u16(b, 24),
            saddr: read_arr16(b, 28),
            reqid: read_le_u32(b, 44),
            mode: b[48],
            share: b[49],
            optional: b[50],
            aalgos: read_le_u32(b, 52),
            ealgos: read_le_u32(b, 56),
            calgos: read_le_u32(b, 60),
        })
    }

    pub(crate) fn encode(&self, out: &mut Vec<u8>) {
        push_arr16(out, &self.daddr);
        push_be_u32(out, self.spi);
        out.push(self.proto);
        push_zeros(out, 3);
        push_le_u16(out, self.family);
        push_zeros(out, 2);
        push_arr16(out, &self.saddr);
        push_le_u32(out, self.reqid);
        out.push(self.mode);
        out.push(self.share);
        out.push(self.optional);
        out.push(0);
        push_le_u32(out, self.aalgos);
        push_le_u32(out, self.ealgos);
        push_le_u32(out, self.calgos);
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct XfrmPolicy {
    pub sel: XfrmSelector,
    pub lft: XfrmLifetimeCfg,
    pub curlft: XfrmLifetimeCur,
    pub priority: u32,
    pub index: u32,
    pub dir: u8,
    pub action: u8,
    pub flags: u8,
    pub share: u8,
    pub tmpls: Vec<XfrmTmpl>,
}

impl XfrmPolicy {
    pub fn new(sel: XfrmSelector, dir: u8, action: u8, priority: u32, index: u32) -> Self {
        XfrmPolicy {
            sel,
            lft: XfrmLifetimeCfg::unlimited(),
            curlft: XfrmLifetimeCur::zero(),
            priority,
            index,
            dir,
            action,
            flags: 0,
            share: 0,
            tmpls: Vec::new(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct XfrmStats {
    pub xfrm_in_error: u64,
    pub xfrm_in_buffer_error: u64,
    pub xfrm_in_hdr_error: u64,
    pub xfrm_in_no_states: u64,
    pub xfrm_in_state_proto_error: u64,
    pub xfrm_in_state_mode_error: u64,
    pub xfrm_in_state_seq_error: u64,
    pub xfrm_in_state_expired: u64,
    pub xfrm_in_state_mismatch: u64,
    pub xfrm_in_state_invalid: u64,
    pub xfrm_in_tmpl_mismatch: u64,
    pub xfrm_in_no_pols: u64,
    pub xfrm_in_pol_block: u64,
    pub xfrm_in_pol_error: u64,
    pub xfrm_out_error: u64,
    pub xfrm_out_bundle_gen_error: u64,
    pub xfrm_out_bundle_check_error: u64,
    pub xfrm_out_no_states: u64,
    pub xfrm_out_state_proto_error: u64,
    pub xfrm_out_state_mode_error: u64,
    pub xfrm_out_state_seq_error: u64,
    pub xfrm_out_state_expired: u64,
    pub xfrm_out_pol_block: u64,
    pub xfrm_out_pol_dead: u64,
    pub xfrm_out_pol_error: u64,
    pub xfrm_fwd_hdr_error: u64,
}

impl XfrmStats {
    pub fn zero() -> Self {
        XfrmStats {
            xfrm_in_error: 0,
            xfrm_in_buffer_error: 0,
            xfrm_in_hdr_error: 0,
            xfrm_in_no_states: 0,
            xfrm_in_state_proto_error: 0,
            xfrm_in_state_mode_error: 0,
            xfrm_in_state_seq_error: 0,
            xfrm_in_state_expired: 0,
            xfrm_in_state_mismatch: 0,
            xfrm_in_state_invalid: 0,
            xfrm_in_tmpl_mismatch: 0,
            xfrm_in_no_pols: 0,
            xfrm_in_pol_block: 0,
            xfrm_in_pol_error: 0,
            xfrm_out_error: 0,
            xfrm_out_bundle_gen_error: 0,
            xfrm_out_bundle_check_error: 0,
            xfrm_out_no_states: 0,
            xfrm_out_state_proto_error: 0,
            xfrm_out_state_mode_error: 0,
            xfrm_out_state_seq_error: 0,
            xfrm_out_state_expired: 0,
            xfrm_out_pol_block: 0,
            xfrm_out_pol_dead: 0,
            xfrm_out_pol_error: 0,
            xfrm_fwd_hdr_error: 0,
        }
    }

    pub fn format_proc_stat(&self) -> String {
        let mut s = String::new();
        push_stat_line(&mut s, "XfrmInError", self.xfrm_in_error);
        push_stat_line(&mut s, "XfrmInBufferError", self.xfrm_in_buffer_error);
        push_stat_line(&mut s, "XfrmInHdrError", self.xfrm_in_hdr_error);
        push_stat_line(&mut s, "XfrmInNoStates", self.xfrm_in_no_states);
        push_stat_line(&mut s, "XfrmInStateProtoError", self.xfrm_in_state_proto_error);
        push_stat_line(&mut s, "XfrmInStateModeError", self.xfrm_in_state_mode_error);
        push_stat_line(&mut s, "XfrmInStateSeqError", self.xfrm_in_state_seq_error);
        push_stat_line(&mut s, "XfrmInStateExpired", self.xfrm_in_state_expired);
        push_stat_line(&mut s, "XfrmInStateMismatch", self.xfrm_in_state_mismatch);
        push_stat_line(&mut s, "XfrmInStateInvalid", self.xfrm_in_state_invalid);
        push_stat_line(&mut s, "XfrmInTmplMismatch", self.xfrm_in_tmpl_mismatch);
        push_stat_line(&mut s, "XfrmInNoPols", self.xfrm_in_no_pols);
        push_stat_line(&mut s, "XfrmInPolBlock", self.xfrm_in_pol_block);
        push_stat_line(&mut s, "XfrmInPolError", self.xfrm_in_pol_error);
        push_stat_line(&mut s, "XfrmOutError", self.xfrm_out_error);
        push_stat_line(&mut s, "XfrmOutBundleGenError", self.xfrm_out_bundle_gen_error);
        push_stat_line(&mut s, "XfrmOutBundleCheckError", self.xfrm_out_bundle_check_error);
        push_stat_line(&mut s, "XfrmOutNoStates", self.xfrm_out_no_states);
        push_stat_line(&mut s, "XfrmOutStateProtoError", self.xfrm_out_state_proto_error);
        push_stat_line(&mut s, "XfrmOutStateModeError", self.xfrm_out_state_mode_error);
        push_stat_line(&mut s, "XfrmOutStateSeqError", self.xfrm_out_state_seq_error);
        push_stat_line(&mut s, "XfrmOutStateExpired", self.xfrm_out_state_expired);
        push_stat_line(&mut s, "XfrmOutPolBlock", self.xfrm_out_pol_block);
        push_stat_line(&mut s, "XfrmOutPolDead", self.xfrm_out_pol_dead);
        push_stat_line(&mut s, "XfrmOutPolError", self.xfrm_out_pol_error);
        push_stat_line(&mut s, "XfrmFwdHdrError", self.xfrm_fwd_hdr_error);
        s
    }
}

fn push_stat_line(s: &mut String, label: &str, val: u64) {
    s.push_str(label);
    let len = label.len();
    let pad = if len < 24 { 24 - len } else { 1 };
    let mut i: usize = 0;
    while i < pad
        decreases pad - i
    {
        s.push(' ');
        i += 1;
    }
    s.push('\t');
    push_dec_u64(s, val);
    s.push('\n');
}

#[derive(Clone, PartialEq, Eq)]
pub struct SadTable {
    pub states: Vec<XfrmState>,
}

impl SadTable {
    pub open spec fn wf(&self) -> bool {
        forall|i: int| 0 <= i < self.states.len() ==> self.states[i].wf()
    }

    pub fn new() -> (res: Self)
        ensures res.wf()
    {
        SadTable { states: Vec::new() }
    }

    pub(crate) fn find_index(&self, family: u16, daddr: &[u8; 16], spi: u32, proto: u8) -> (res: Option<usize>)
        ensures res.is_some() ==> res.unwrap() < self.states.len()
    {
        let mut i: usize = 0;
        while i < self.states.len()
            invariant i <= self.states.len()
            decreases self.states.len() - i
        {
            if self.states[i].id_matches(family, daddr, spi, proto) {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn insert(&mut self, sa: XfrmState, replace: bool) -> (res: i32)
        requires old(self).wf(), sa.wf()
        ensures final(self).wf()
    {
        match self.find_index(sa.family, &sa.daddr, sa.spi, sa.proto) {
            Some(idx) => {
                if !replace {
                    return -EEXIST;
                }
                vec_set(&mut self.states, idx, sa);
                0
            }
            None => {
                self.states.push(sa);
                0
            }
        }
    }

    pub fn delete(&mut self, family: u16, daddr: &[u8; 16], spi: u32, proto: u8) -> (res: i32)
        requires old(self).wf()
        ensures final(self).wf()
    {
        match self.find_index(family, daddr, spi, proto) {
            Some(idx) => {
                self.states.remove(idx);
                0
            }
            None => -ESRCH,
        }
    }

    pub fn flush(&mut self, proto: u8)
        requires old(self).wf()
        ensures final(self).wf()
    {
        if proto == 0 {
            self.states.clear();
            return;
        }
        let mut kept: Vec<XfrmState> = Vec::new();
        let mut i: usize = 0;
        while i < self.states.len()
            invariant
                i <= self.states.len(),
                forall|j: int| 0 <= j < self.states.len() ==> self.states[j].wf(),
                forall|j: int| 0 <= j < kept.len() ==> kept[j].wf(),
            decreases self.states.len() - i
        {
            if self.states[i].proto != proto {
                kept.push(self.states[i].clone());
            }
            i += 1;
        }
        self.states = kept;
    }

    pub(crate) fn find_out_index(
        &self,
        family: u16,
        tmpl: &XfrmTmpl,
        pkt_src: &[u8; 16],
        pkt_dst: &[u8; 16],
    ) -> (res: Option<usize>)
        ensures res.is_some() ==> res.unwrap() < self.states.len()
    {
        let mut i: usize = 0;
        while i < self.states.len()
            invariant i <= self.states.len()
            decreases self.states.len() - i
        {
            let sa = &self.states[i];
            if sa.proto != tmpl.proto {
                i += 1;
                continue;
            }
            if sa.mode != tmpl.mode {
                i += 1;
                continue;
            }
            if tmpl.reqid != 0 && sa.reqid != tmpl.reqid {
                i += 1;
                continue;
            }
            if tmpl.spi != 0 && sa.spi != tmpl.spi {
                i += 1;
                continue;
            }
            let fam = if tmpl.family != 0 { tmpl.family } else { family };
            if sa.family != 0 && fam != 0 && sa.family != fam {
                i += 1;
                continue;
            }
            let target_dst = if tmpl.mode == XFRM_MODE_TUNNEL && !arr16_is_zero(&tmpl.daddr) {
                &tmpl.daddr
            } else if !arr16_is_zero(&tmpl.daddr) {
                &tmpl.daddr
            } else {
                pkt_dst
            };
            if !arr16_eq(&sa.daddr, target_dst, fam) {
                i += 1;
                continue;
            }
            if tmpl.mode == XFRM_MODE_TUNNEL && !arr16_is_zero(&tmpl.saddr) {
                if !arr16_eq(&sa.saddr, &tmpl.saddr, fam) {
                    i += 1;
                    continue;
                }
            } else if !arr16_is_zero(&sa.saddr) && !arr16_is_zero(pkt_src) {
                if tmpl.mode == XFRM_MODE_TRANSPORT && !arr16_eq(&sa.saddr, pkt_src, fam) {
                    i += 1;
                    continue;
                }
            }
            return Some(i);
        }
        None
    }

    pub(crate) fn find_comp_in_index(&self, family: u16, daddr: &[u8; 16], cpi: u16) -> (res: Option<usize>)
        ensures res.is_some() ==> res.unwrap() < self.states.len()
    {
        let mut i: usize = 0;
        while i < self.states.len()
            invariant i <= self.states.len()
            decreases self.states.len() - i
        {
            let sa = &self.states[i];
            if sa.proto == IPPROTO_COMP
                && (sa.spi & 0xffff) == (cpi as u32)
                && (sa.family == 0 || sa.family == family)
                && arr16_eq(&sa.daddr, daddr, family)
            {
                return Some(i);
            }
            i += 1;
        }
        None
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct SpdTable {
    pub policies: Vec<XfrmPolicy>,
    pub next_index: u32,
}

impl SpdTable {
    pub fn new() -> Self {
        SpdTable { policies: Vec::new(), next_index: 8 }
    }

    fn alloc_index(&mut self, dir: u8) -> u32 {
        let base = self.next_index;
        self.next_index = self.next_index.wrapping_add(8);
        (base & !7u32) | ((dir as u32) & 7u32)
    }

    pub(crate) fn find_by_sel_dir(&self, sel: &XfrmSelector, dir: u8) -> (res: Option<usize>)
        ensures res.is_some() ==> res.unwrap() < self.policies.len()
    {
        let mut i: usize = 0;
        while i < self.policies.len()
            invariant i <= self.policies.len()
            decreases self.policies.len() - i
        {
            if self.policies[i].dir == dir && self.policies[i].sel == *sel {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub(crate) fn find_by_index(&self, index: u32, dir: u8) -> (res: Option<usize>)
        ensures res.is_some() ==> res.unwrap() < self.policies.len()
    {
        let mut i: usize = 0;
        while i < self.policies.len()
            invariant i <= self.policies.len()
            decreases self.policies.len() - i
        {
            if self.policies[i].index == index && self.policies[i].dir == dir {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn insert(&mut self, mut pol: XfrmPolicy, replace: bool) -> i32 {
        if pol.dir > XFRM_POLICY_FWD {
            return -EINVAL;
        }
        if pol.index == 0 {
            pol.index = self.alloc_index(pol.dir);
        }
        match self.find_by_sel_dir(&pol.sel, pol.dir) {
            Some(idx) => {
                if !replace {
                    return -EEXIST;
                }
                let keep_idx = self.policies[idx].index;
                if pol.index == 0 {
                    pol.index = keep_idx;
                }
                vec_set(&mut self.policies, idx, pol);
                0
            }
            None => {
                self.policies.push(pol);
                0
            }
        }
    }

    pub fn delete(&mut self, sel: &XfrmSelector, index: u32, dir: u8) -> i32 {
        if dir > XFRM_POLICY_FWD {
            return -EINVAL;
        }
        let pos = if index != 0 {
            self.find_by_index(index, dir)
        } else {
            self.find_by_sel_dir(sel, dir)
        };
        match pos {
            Some(idx) => {
                self.policies.remove(idx);
                0
            }
            None => -ENOENT,
        }
    }

    pub fn flush(&mut self) {
        self.policies.clear();
    }

    pub(crate) fn match_policy(
        &self,
        dir: u8,
        family: u16,
        src: &[u8; 16],
        dst: &[u8; 16],
        proto: u8,
        sport: u16,
        dport: u16,
    ) -> (res: Option<usize>)
        ensures res.is_some() ==> res.unwrap() < self.policies.len()
    {
        let mut best: Option<usize> = None;
        let mut best_prio: u32 = u32::MAX;
        let mut i: usize = 0;
        while i < self.policies.len()
            invariant
                i <= self.policies.len(),
                best.is_some() ==> best.unwrap() < self.policies.len(),
            decreases self.policies.len() - i
        {
            let p = &self.policies[i];
            if p.dir == dir && p.sel.matches(family, src, dst, proto, sport, dport) {
                if best.is_none() || p.priority < best_prio {
                    best = Some(i);
                    best_prio = p.priority;
                }
            }
            i += 1;
        }
        best
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct XfrmEngine {
    pub sad: SadTable,
    pub spd: SpdTable,
    pub stats: XfrmStats,
    pub next_alloc_spi: u32,
}

impl XfrmEngine {
    pub open spec fn wf(&self) -> bool {
        self.sad.wf()
    }

    pub fn new() -> (res: Self)
        ensures res.wf()
    {
        XfrmEngine {
            sad: SadTable::new(),
            spd: SpdTable::new(),
            stats: XfrmStats::zero(),
            next_alloc_spi: 0x1000_0100,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.sad.states.len() == 0 && self.spd.policies.len() == 0
    }
}

// ============================================================================
// Pure Verified IPsec Transforms (ESP / AH / IPComp)
// ============================================================================

fn auth_icv_len(spec: &XfrmAlgoSpec) -> (res: usize)
    ensures res <= 32
{
    if bytes_eq(spec.alg_name.as_slice(), b"digest_null") || bytes_eq(spec.alg_name.as_slice(), b"cipher_null") {
        return 0;
    }
    if spec.extra_bits > 0 && (spec.extra_bits % 8) == 0 {
        let bytes = (spec.extra_bits / 8) as usize;
        if bytes <= 32 {
            return bytes;
        }
    }
    if bytes_eq(spec.alg_name.as_slice(), b"hmac(sha256)") {
        16
    } else if bytes_eq(spec.alg_name.as_slice(), b"hmac(sha1)") {
        12
    } else {
        0
    }
}

fn compute_auth_icv(spec: &XfrmAlgoSpec, data: &[u8]) -> Result<Vec<u8>, i32> {
    if bytes_eq(spec.alg_name.as_slice(), b"digest_null") {
        return Ok(Vec::new());
    }
    let icv_len = auth_icv_len(spec);
    if bytes_eq(spec.alg_name.as_slice(), b"hmac(sha256)") {
        let mac = hmac_sha256(spec.key.as_slice(), data);
        if icv_len > mac.len() {
            return Err(-EINVAL);
        }
        return Ok(vec_from_slice(&mac[0..icv_len]));
    }
    if bytes_eq(spec.alg_name.as_slice(), b"hmac(sha1)") {
        let mac = hmac_sha1(spec.key.as_slice(), data);
        if icv_len > mac.len() {
            return Err(-EINVAL);
        }
        return Ok(vec_from_slice(&mac[0..icv_len]));
    }
    Err(-EOPNOTSUPP)
}

fn validate_esp_padding(plain: &[u8]) -> (res: Result<(u8, usize), i32>)
    ensures res.is_ok() ==> res.unwrap().1 <= plain.len()
{
    if plain.len() < 2 {
        return Err(-EINVAL);
    }
    let pad_len = plain[plain.len() - 2] as usize;
    let next_hdr = plain[plain.len() - 1];
    if pad_len + 2 > plain.len() {
        return Err(-EINVAL);
    }
    if pad_len > 0 {
        let pad_start = plain.len() - 2 - pad_len;
        let mut seq_ok = true;
        let mut pkcs_ok = true;
        let mut i: usize = 0;
        while i < pad_len
            invariant pad_start + pad_len <= plain.len(), i <= pad_len
            decreases pad_len - i
        {
            let b = plain[pad_start + i];
            if b != usize_to_u8(i + 1) {
                seq_ok = false;
            }
            if b != usize_to_u8(pad_len) {
                pkcs_ok = false;
            }
            i += 1;
        }
        if !seq_ok && !pkcs_ok {
            return Err(-EINVAL);
        }
    }
    Ok((next_hdr, plain.len() - 2 - pad_len))
}

fn build_esp_padded(payload: &[u8], next_hdr: u8, block_align: usize) -> Vec<u8>
    requires block_align == 4 || block_align == 16
{
    let rem = ((payload.len() % block_align) + 2) % block_align;
    let pad_len = if rem == 0 { 0 } else { block_align - rem };
    let mut out = vec_from_slice(payload);
    let mut i: usize = 0;
    while i < pad_len
        decreases pad_len - i
    {
        out.push(usize_to_u8(i + 1));
        i += 1;
    }
    out.push(usize_to_u8(pad_len));
    out.push(next_hdr);
    out
}

pub fn xfrm_esp_encrypt(sa: &mut XfrmState, next_hdr: u8, payload: &[u8]) -> (res: Result<Vec<u8>, i32>)
    requires old(sa).wf()
    ensures final(sa).wf()
{
    if sa.proto != IPPROTO_ESP {
        return Err(-EINVAL);
    }
    let use_esn = (sa.flags & XFRM_STATE_ESN) != 0;
    if sa.iv_counter == u64::MAX {
        return Err(-ERANGE);
    }
    let (next_seq, next_seq_hi) = if use_esn {
        if sa.oseq == u32::MAX {
            if sa.oseq_hi == u32::MAX {
                return Err(-ERANGE);
            }
            (0u32, sa.oseq_hi + 1)
        } else {
            (sa.oseq + 1, sa.oseq_hi)
        }
    } else {
        if sa.oseq == u32::MAX {
            return Err(-ERANGE);
        }
        (sa.oseq + 1, 0u32)
    };
    if !sa.check_hard_limit(payload.len() as u64) {
        return Err(-ERANGE);
    }

    // AEAD: rfc4106(gcm(aes))
    if let Some(aead) = sa.aead.clone() {
        if !bytes_eq(aead.alg_name.as_slice(), b"rfc4106(gcm(aes))") {
            return Err(-EOPNOTSUPP);
        }
        if aead.key.len() != 20 && aead.key.len() != 28 && aead.key.len() != 36 {
            return Err(-EINVAL);
        }
        let aes_key_len = aead.key.len() - 4;
        let aes_key = &aead.key[0..aes_key_len];
        let salt = &aead.key[aes_key_len..aead.key.len()];
        let icv_len = if aead.extra_bits == 64 {
            8usize
        } else if aead.extra_bits == 96 {
            12usize
        } else if aead.extra_bits == 0 || aead.extra_bits == 128 {
            16usize
        } else {
            return Err(-EINVAL);
        };

        let explicit_iv = sa.next_iv(8);
        let mut nonce12 = vec_from_slice(salt);
        vec_extend_from_slice(&mut nonce12, explicit_iv.as_slice());

        let mut aad = Vec::new();
        push_be_u32(&mut aad, sa.spi);
        if use_esn {
            push_be_u32(&mut aad, next_seq_hi);
        }
        push_be_u32(&mut aad, next_seq);

        let padded = build_esp_padded(payload, next_hdr, 4);
        let (ct, tag) = match aes_gcm_encrypt(aes_key, nonce12.as_slice(), aad.as_slice(), padded.as_slice(), icv_len) {
            Some(pair) => pair,
            None => return Err(-EINVAL),
        };

        sa.oseq = next_seq;
        sa.oseq_hi = next_seq_hi;
        sa.account_packet(payload.len() as u64);

        let mut pkt = Vec::new();
        push_be_u32(&mut pkt, sa.spi);
        push_be_u32(&mut pkt, next_seq);
        vec_extend_from_slice(&mut pkt, explicit_iv.as_slice());
        vec_extend_from_slice(&mut pkt, ct.as_slice());
        vec_extend_from_slice(&mut pkt, tag.as_slice());
        return Ok(pkt);
    }

    let is_cbc_aes = match &sa.crypt {
        None => false,
        Some(c) => {
            if bytes_eq(c.alg_name.as_slice(), b"cbc(aes)") {
                true
            } else if bytes_eq(c.alg_name.as_slice(), b"ecb(cipher_null)") {
                false
            } else {
                return Err(-EOPNOTSUPP);
            }
        }
    };

    let mut pkt = Vec::new();
    push_be_u32(&mut pkt, sa.spi);
    push_be_u32(&mut pkt, next_seq);

    if is_cbc_aes {
        let crypt = match &sa.crypt {
            Some(c) => c.clone(),
            None => return Err(-EINVAL),
        };
        let iv = sa.next_iv(16);
        let padded = build_esp_padded(payload, next_hdr, 16);
        let ct = match aes_cbc_encrypt(crypt.key.as_slice(), iv.as_slice(), padded.as_slice()) {
            Some(v) => v,
            None => return Err(-EINVAL),
        };
        vec_extend_from_slice(&mut pkt, iv.as_slice());
        vec_extend_from_slice(&mut pkt, ct.as_slice());
    } else {
        let padded = build_esp_padded(payload, next_hdr, 4);
        vec_extend_from_slice(&mut pkt, padded.as_slice());
    }

    if let Some(auth) = sa.auth.clone() {
        let icv = if use_esn {
            let mut auth_in = pkt.clone();
            push_be_u32(&mut auth_in, next_seq_hi);
            match compute_auth_icv(&auth, auth_in.as_slice()) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        } else {
            match compute_auth_icv(&auth, pkt.as_slice()) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        };
        vec_extend_from_slice(&mut pkt, icv.as_slice());
    }

    sa.oseq = next_seq;
    sa.oseq_hi = next_seq_hi;
    sa.account_packet(payload.len() as u64);
    Ok(pkt)
}

pub fn xfrm_esp_decrypt(sa: &mut XfrmState, esp_pkt: &[u8]) -> (res: Result<(u8, Vec<u8>), i32>)
    requires old(sa).wf()
    ensures final(sa).wf()
{
    if sa.proto != IPPROTO_ESP || esp_pkt.len() < 8 {
        return Err(-EINVAL);
    }
    let spi = read_be_u32(esp_pkt, 0);
    if spi != sa.spi {
        return Err(-ENOENT);
    }
    let use_esn = (sa.flags & XFRM_STATE_ESN) != 0;
    let seq_lo = read_be_u32(esp_pkt, 4);
    let (seq, seq_hi) = if use_esn {
        let top_lo = u64_to_u32(sa.replay.top & 0xffff_ffffu64);
        let mut top_hi = u64_to_u32((sa.replay.top >> 32) & 0xffff_ffffu64);
        let w = if sa.replay.window > 64 { 64u32 } else { u64_to_u32(sa.replay.window) };
        if top_lo >= w {
            if seq_lo < top_lo && (top_lo - seq_lo) > 0x8000_0000u32 && top_hi < u32::MAX {
                top_hi += 1;
            }
        } else if seq_lo >= top_lo && (seq_lo - top_lo) > 0x8000_0000u32 && top_hi > 0 {
            top_hi -= 1;
        }
        (((top_hi as u64) << 32) | (seq_lo as u64), top_hi)
    } else {
        (seq_lo as u64, 0u32)
    };
    if !sa.replay.can_accept(seq) {
        sa.replay_failures = sa.replay_failures.saturating_add(1);
        return Err(-EPROTO);
    }
    if !sa.check_hard_limit(esp_pkt.len() as u64) {
        return Err(-ERANGE);
    }

    // AEAD: rfc4106(gcm(aes))
    if let Some(aead) = sa.aead.clone() {
        if !bytes_eq(aead.alg_name.as_slice(), b"rfc4106(gcm(aes))") {
            return Err(-EOPNOTSUPP);
        }
        if aead.key.len() != 20 && aead.key.len() != 28 && aead.key.len() != 36 {
            return Err(-EINVAL);
        }
        let icv_len = if aead.extra_bits == 64 {
            8usize
        } else if aead.extra_bits == 96 {
            12usize
        } else if aead.extra_bits == 0 || aead.extra_bits == 128 {
            16usize
        } else {
            return Err(-EINVAL);
        };
        if esp_pkt.len() < 8 + 8 + icv_len + 2 {
            return Err(-EINVAL);
        }
        let aes_key_len = aead.key.len() - 4;
        let aes_key = &aead.key[0..aes_key_len];
        let salt = &aead.key[aes_key_len..aead.key.len()];
        let explicit_iv = &esp_pkt[8..16];
        let mut nonce12 = vec_from_slice(salt);
        vec_extend_from_slice(&mut nonce12, explicit_iv);

        let ct_end = esp_pkt.len() - icv_len;
        let ct = &esp_pkt[16..ct_end];
        let tag = &esp_pkt[ct_end..esp_pkt.len()];
        let mut aad_esn = Vec::new();
        let aad: &[u8] = if use_esn {
            push_be_u32(&mut aad_esn, spi);
            push_be_u32(&mut aad_esn, seq_hi);
            push_be_u32(&mut aad_esn, seq_lo);
            aad_esn.as_slice()
        } else {
            &esp_pkt[0..8]
        };

        let plain = match aes_gcm_decrypt(aes_key, nonce12.as_slice(), aad, ct, tag) {
            Some(v) => v,
            None => {
                sa.integrity_failed = sa.integrity_failed.saturating_add(1);
                return Err(-EBADMSG);
            }
        };
        let (next_hdr, body_len) = match validate_esp_padding(plain.as_slice()) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        let _accepted = sa.replay.check_and_update(seq);
        sa.account_packet(body_len as u64);
        return Ok((next_hdr, vec_from_slice(&plain[0..body_len])));
    }

    let icv_len = match &sa.auth {
        None => 0usize,
        Some(a) => auth_icv_len(a),
    };
    if esp_pkt.len() < 8 + icv_len {
        return Err(-EINVAL);
    }
    let auth_data_end = esp_pkt.len() - icv_len;
    if let Some(auth) = sa.auth.clone() {
        let expected = if use_esn {
            let mut auth_in = vec_from_slice(&esp_pkt[0..auth_data_end]);
            push_be_u32(&mut auth_in, seq_hi);
            match compute_auth_icv(&auth, auth_in.as_slice()) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        } else {
            match compute_auth_icv(&auth, &esp_pkt[0..auth_data_end]) {
                Ok(v) => v,
                Err(e) => return Err(e),
            }
        };
        let got = &esp_pkt[auth_data_end..esp_pkt.len()];
        if !ct_eq(expected.as_slice(), got) {
            sa.integrity_failed = sa.integrity_failed.saturating_add(1);
            return Err(-EBADMSG);
        }
    }

    let is_cbc_aes = match &sa.crypt {
        None => false,
        Some(c) => {
            if bytes_eq(c.alg_name.as_slice(), b"cbc(aes)") {
                true
            } else if bytes_eq(c.alg_name.as_slice(), b"ecb(cipher_null)") {
                false
            } else {
                return Err(-EOPNOTSUPP);
            }
        }
    };

    let plain = if is_cbc_aes {
        if auth_data_end < 8 + 16 + 16 {
            return Err(-EINVAL);
        }
        let crypt = match &sa.crypt {
            Some(c) => c.clone(),
            None => return Err(-EINVAL),
        };
        let iv = &esp_pkt[8..24];
        let ct = &esp_pkt[24..auth_data_end];
        match aes_cbc_decrypt(crypt.key.as_slice(), iv, ct) {
            Some(v) => v,
            None => return Err(-EINVAL),
        }
    } else {
        vec_from_slice(&esp_pkt[8..auth_data_end])
    };

    let (next_hdr, body_len) = match validate_esp_padding(plain.as_slice()) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let _accepted = sa.replay.check_and_update(seq);
    sa.account_packet(body_len as u64);
    Ok((next_hdr, vec_from_slice(&plain[0..body_len])))
}

pub fn xfrm_ah_sign(
    sa: &mut XfrmState,
    outer_hdr_immutable: &[u8],
    next_hdr: u8,
    payload: &[u8],
    family: u16,
) -> (res: Result<Vec<u8>, i32>)
    requires old(sa).wf()
    ensures final(sa).wf()
{
    if sa.proto != IPPROTO_AH {
        return Err(-EINVAL);
    }
    if sa.oseq == u32::MAX {
        return Err(-ERANGE);
    }
    let next_seq = sa.oseq + 1;
    if !sa.check_hard_limit(payload.len() as u64) {
        return Err(-ERANGE);
    }

    let auth = match &sa.auth {
        Some(a) => a.clone(),
        None => return Err(-EINVAL),
    };
    let icv_len = auth_icv_len(&auth);
    let align_unit: usize = if family == AF_INET6 { 8 } else { 4 };
    let raw_ah_len = 12usize + icv_len;
    let rem = raw_ah_len % align_unit;
    let padded_ah_len = if rem == 0 { raw_ah_len } else { raw_ah_len + (align_unit - rem) };
    let payload_len_field = usize_to_u8((padded_ah_len / 4) - 2);

    let mut to_sign = vec_from_slice(outer_hdr_immutable);
    to_sign.push(next_hdr);
    to_sign.push(payload_len_field);
    push_be_u16(&mut to_sign, 0);
    push_be_u32(&mut to_sign, sa.spi);
    push_be_u32(&mut to_sign, next_seq);
    push_zeros(&mut to_sign, padded_ah_len - 12);
    vec_extend_from_slice(&mut to_sign, payload);

    let icv = match compute_auth_icv(&auth, to_sign.as_slice()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if icv.len() > padded_ah_len - 12 {
        return Err(-EINVAL);
    }

    sa.oseq = next_seq;
    sa.account_packet(payload.len() as u64);

    let mut out = Vec::new();
    out.push(next_hdr);
    out.push(payload_len_field);
    push_be_u16(&mut out, 0);
    push_be_u32(&mut out, sa.spi);
    push_be_u32(&mut out, next_seq);
    vec_extend_from_slice(&mut out, icv.as_slice());
    push_zeros(&mut out, (padded_ah_len - 12) - icv.len());
    vec_extend_from_slice(&mut out, payload);
    Ok(out)
}

pub fn xfrm_ah_verify(
    sa: &mut XfrmState,
    outer_hdr_immutable: &[u8],
    ah_pkt: &[u8],
    _family: u16,
) -> (res: Result<(u8, Vec<u8>), i32>)
    requires old(sa).wf()
    ensures final(sa).wf()
{
    if sa.proto != IPPROTO_AH || ah_pkt.len() < 12 {
        return Err(-EINVAL);
    }
    let next_hdr = ah_pkt[0];
    let ah_len = ((ah_pkt[1] as usize) + 2) * 4;
    if ah_len < 12 || ah_len > ah_pkt.len() {
        return Err(-EINVAL);
    }
    let spi = read_be_u32(ah_pkt, 4);
    if spi != sa.spi {
        return Err(-ENOENT);
    }
    let seq = read_be_u32(ah_pkt, 8) as u64;
    if !sa.replay.can_accept(seq) {
        sa.replay_failures = sa.replay_failures.saturating_add(1);
        return Err(-EPROTO);
    }

    let auth = match &sa.auth {
        Some(a) => a.clone(),
        None => return Err(-EINVAL),
    };
    let icv_len = auth_icv_len(&auth);
    if 12 + icv_len > ah_len {
        return Err(-EINVAL);
    }

    let mut to_verify = vec_from_slice(outer_hdr_immutable);
    vec_extend_from_slice(&mut to_verify, &ah_pkt[0..12]);
    push_zeros(&mut to_verify, ah_len - 12);
    vec_extend_from_slice(&mut to_verify, &ah_pkt[ah_len..ah_pkt.len()]);

    let expected = match compute_auth_icv(&auth, to_verify.as_slice()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if !ct_eq(expected.as_slice(), &ah_pkt[12..12 + icv_len]) {
        sa.integrity_failed = sa.integrity_failed.saturating_add(1);
        return Err(-EBADMSG);
    }

    let _accepted = sa.replay.check_and_update(seq);
    let inner = vec_from_slice(&ah_pkt[ah_len..ah_pkt.len()]);
    sa.account_packet(inner.len() as u64);
    Ok((next_hdr, inner))
}

// RFC 3173 IPComp + RFC 1951 DEFLATE Stored Block framing
pub fn xfrm_comp_wrap(sa: &mut XfrmState, next_hdr: u8, payload: &[u8]) -> (res: Result<Vec<u8>, i32>)
    requires old(sa).wf()
    ensures final(sa).wf()
{
    if sa.proto != IPPROTO_COMP {
        return Err(-EINVAL);
    }
    if !sa.check_hard_limit(payload.len() as u64) {
        return Err(-ERANGE);
    }
    #[verifier::truncate]
    let cpi = (sa.spi & 0xffff) as u16;
    let mut out = Vec::new();
    out.push(next_hdr);
    out.push(0);
    push_be_u16(&mut out, cpi);

    if payload.len() == 0 {
        out.push(0x01u8);
        push_le_u16(&mut out, 0);
        push_le_u16(&mut out, 0xffff);
    } else {
        let mut off: usize = 0;
        while off < payload.len()
            invariant off <= payload.len()
            decreases payload.len() - off
        {
            let rem = payload.len() - off;
            let chunk = if rem > 65535 { 65535usize } else { rem };
            let bfinal: u8 = if off + chunk >= payload.len() { 0x01u8 } else { 0x00u8 };
            let clen = usize_to_u16(chunk);
            out.push(bfinal);
            push_le_u16(&mut out, clen);
            push_le_u16(&mut out, !clen);
            vec_extend_from_slice(&mut out, &payload[off..off + chunk]);
            off += chunk;
        }
    }

    sa.account_packet(payload.len() as u64);
    Ok(out)
}

pub fn xfrm_comp_unwrap(sa: &mut XfrmState, comp_pkt: &[u8]) -> (res: Result<(u8, Vec<u8>), i32>)
    requires old(sa).wf()
    ensures final(sa).wf()
{
    if sa.proto != IPPROTO_COMP || comp_pkt.len() < 4 {
        return Err(-EINVAL);
    }
    if comp_pkt[1] != 0 {
        return Err(-EINVAL);
    }
    let next_hdr = comp_pkt[0];
    let cpi = read_be_u16(comp_pkt, 2) as u32;
    if cpi != (sa.spi & 0xffff) {
        return Err(-ENOENT);
    }

    let mut pos: usize = 4;
    let mut out = Vec::new();
    let mut done = false;
    while pos < comp_pkt.len() && !done
        invariant 4 <= pos <= comp_pkt.len(), sa.wf()
        decreases comp_pkt.len() - pos
    {
        if comp_pkt.len() - pos < 5 {
            return Err(-EBADMSG);
        }
        let hdr = comp_pkt[pos];
        let btype = (hdr >> 1) & 0x03u8;
        if btype != 0 {
            return Err(-EOPNOTSUPP);
        }
        let bfinal = (hdr & 0x01u8) != 0;
        let len = read_le_u16(comp_pkt, pos + 1);
        let nlen = read_le_u16(comp_pkt, pos + 3);
        if (len ^ nlen) != 0xffffu16 {
            return Err(-EBADMSG);
        }
        let data_start = pos + 5;
        if (len as usize) > comp_pkt.len() - data_start {
            return Err(-EBADMSG);
        }
        let data_end = data_start + (len as usize);
        vec_extend_from_slice(&mut out, &comp_pkt[data_start..data_end]);
        pos = data_end;
        done = bfinal;
    }
    if !done {
        return Err(-EBADMSG);
    }

    sa.account_packet(out.len() as u64);
    Ok((next_hdr, out))
}

// ============================================================================
// IPv4 / IPv6 Engine Output & Input Processing
// ============================================================================

fn extract_ports(proto: u8, payload: &[u8]) -> (u16, u16) {
    if (proto == IPPROTO_TCP || proto == IPPROTO_UDP) && payload.len() >= 4 {
        (read_be_u16(payload, 0), read_be_u16(payload, 2))
    } else {
        (0, 0)
    }
}

fn build_immutable_v4_hdr(src: [u8; 4], dst: [u8; 4], proto: u8, payload_len: usize) -> Vec<u8> {
    let mut h = Vec::new();
    h.push(0x45u8);
    h.push(0u8);
    push_be_u16(&mut h, usize_to_u16(payload_len.wrapping_add(20)));
    push_be_u16(&mut h, 0);
    push_be_u16(&mut h, 0);
    h.push(0u8);
    h.push(proto);
    push_be_u16(&mut h, 0);
    vec_extend_from_slice(&mut h, &src);
    vec_extend_from_slice(&mut h, &dst);
    h
}

fn build_full_v4_hdr(src: [u8; 4], dst: [u8; 4], proto: u8, payload_len: usize) -> Vec<u8> {
    let mut h = Vec::new();
    h.push(0x45u8);
    h.push(0u8);
    push_be_u16(&mut h, usize_to_u16(payload_len.wrapping_add(20)));
    push_be_u16(&mut h, 0);
    push_be_u16(&mut h, 0x4000u16);
    h.push(64u8);
    h.push(proto);
    push_be_u16(&mut h, 0);
    vec_extend_from_slice(&mut h, &src);
    vec_extend_from_slice(&mut h, &dst);
    let csum = ipv4_hdr_checksum(h.as_slice());
    vec_set(&mut h, 10, u32_to_u8(((csum >> 8) & 0xff) as u32));
    vec_set(&mut h, 11, u32_to_u8((csum & 0xff) as u32));
    h
}

fn build_immutable_v6_hdr(src: [u8; 16], dst: [u8; 16], next_hdr: u8, payload_len: usize) -> Vec<u8> {
    let mut h = Vec::new();
    h.push(0x60u8);
    h.push(0u8);
    h.push(0u8);
    h.push(0u8);
    push_be_u16(&mut h, usize_to_u16(payload_len));
    h.push(next_hdr);
    h.push(0u8);
    push_arr16(&mut h, &src);
    push_arr16(&mut h, &dst);
    h
}

fn build_full_v6_hdr(src: [u8; 16], dst: [u8; 16], next_hdr: u8, payload_len: usize) -> Vec<u8> {
    let mut h = Vec::new();
    h.push(0x60u8);
    h.push(0u8);
    h.push(0u8);
    h.push(0u8);
    push_be_u16(&mut h, usize_to_u16(payload_len));
    h.push(next_hdr);
    h.push(64u8);
    push_arr16(&mut h, &src);
    push_arr16(&mut h, &dst);
    h
}

fn verify_in_policy_for_decapped(
    pol: &XfrmPolicy,
    used: &Vec<(u8, u8, u32, u32)>,
) -> bool {
    let mut ti: usize = 0;
    while ti < pol.tmpls.len()
        invariant ti <= pol.tmpls.len()
        decreases pol.tmpls.len() - ti
    {
        let t = &pol.tmpls[ti];
        if t.optional == 0 {
            let mut found = false;
            let mut ui: usize = 0;
            while ui < used.len()
                invariant ui <= used.len()
                decreases used.len() - ui
            {
                let (u_proto, u_mode, u_reqid, u_spi) = used[ui];
                if u_proto == t.proto
                    && u_mode == t.mode
                    && (t.reqid == 0 || u_reqid == t.reqid)
                    && (t.spi == 0 || u_spi == t.spi)
                {
                    found = true;
                    break;
                }
                ui += 1;
            }
            if !found {
                return false;
            }
        }
        ti += 1;
    }
    true
}

impl XfrmEngine {
    fn xfrm4_dir_pkt(
        &mut self,
        dir: u8,
        src: [u8; 4],
        dst: [u8; 4],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 4], [u8; 4], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        let src16 = v4_to_16(src);
        let dst16 = v4_to_16(dst);
        let (sport, dport) = extract_ports(proto, payload);
        let pidx = match self.spd.match_policy(dir, AF_INET, &src16, &dst16, proto, sport, dport) {
            Some(i) => i,
            None => return Ok(None),
        };
        let pol = self.spd.policies[pidx].clone();
        if pol.action == XFRM_POLICY_BLOCK {
            self.stats.xfrm_out_pol_block = self.stats.xfrm_out_pol_block.saturating_add(1);
            return Err(-EPERM);
        }
        if pol.tmpls.len() == 0 {
            return Ok(None);
        }

        let mut cur_src = src;
        let mut cur_dst = dst;
        let mut cur_proto = proto;
        let mut cur_payload = vec_from_slice(payload);

        let mut ti: usize = pol.tmpls.len();
        while ti > 0
            invariant self.wf(), ti <= pol.tmpls.len()
            decreases ti
        {
            ti -= 1;
            let tmpl = &pol.tmpls[ti];
            let cs16 = v4_to_16(cur_src);
            let cd16 = v4_to_16(cur_dst);
            let sidx = match self.sad.find_out_index(AF_INET, tmpl, &cs16, &cd16) {
                Some(i) => i,
                None => {
                    self.stats.xfrm_out_no_states = self.stats.xfrm_out_no_states.saturating_add(1);
                    return Err(-ENOENT);
                }
            };
            let mut sa = self.sad.states[sidx].clone();

            let (inner_next, inner_data, out_src, out_dst) = if sa.mode == XFRM_MODE_TUNNEL {
                let mut ip4 = build_full_v4_hdr(cur_src, cur_dst, cur_proto, cur_payload.len());
                vec_extend_from_slice(&mut ip4, cur_payload.as_slice());
                let os = if arr16_is_zero(&sa.saddr) { cur_src } else { arr16_to_v4(&sa.saddr) };
                let od = if arr16_is_zero(&sa.daddr) { cur_dst } else { arr16_to_v4(&sa.daddr) };
                (IPPROTO_IPIP, ip4, os, od)
            } else if sa.mode == XFRM_MODE_TRANSPORT {
                (cur_proto, cur_payload, cur_src, cur_dst)
            } else {
                self.stats.xfrm_out_state_mode_error = self.stats.xfrm_out_state_mode_error.saturating_add(1);
                return Err(-EINVAL);
            };

            let enc_res = if sa.proto == IPPROTO_ESP {
                xfrm_esp_encrypt(&mut sa, inner_next, inner_data.as_slice())
            } else if sa.proto == IPPROTO_AH {
                let icv_guess = match &sa.auth {
                    Some(a) => auth_icv_len(a),
                    None => 12,
                };
                let ah_total = ((12 + icv_guess + 3) / 4) * 4;
                let dummy_len = inner_data.len().saturating_add(ah_total);
                let imm = build_immutable_v4_hdr(out_src, out_dst, IPPROTO_AH, dummy_len);
                xfrm_ah_sign(&mut sa, imm.as_slice(), inner_next, inner_data.as_slice(), AF_INET)
            } else if sa.proto == IPPROTO_COMP {
                xfrm_comp_wrap(&mut sa, inner_next, inner_data.as_slice())
            } else {
                self.stats.xfrm_out_state_proto_error = self.stats.xfrm_out_state_proto_error.saturating_add(1);
                return Err(-EOPNOTSUPP);
            };

            let transformed = match enc_res {
                Ok(v) => v,
                Err(e) => {
                    if e == -ERANGE {
                        self.stats.xfrm_out_state_seq_error = self.stats.xfrm_out_state_seq_error.saturating_add(1);
                    } else {
                        self.stats.xfrm_out_error = self.stats.xfrm_out_error.saturating_add(1);
                    }
                    return Err(e);
                }
            };
            let next_p = sa.proto;
            vec_set(&mut self.sad.states, sidx, sa);
            cur_src = out_src;
            cur_dst = out_dst;
            cur_proto = next_p;
            cur_payload = transformed;
        }

        if pidx < self.spd.policies.len() {
            let mut p_upd = self.spd.policies[pidx].clone();
            p_upd.curlft.packets = p_upd.curlft.packets.saturating_add(1);
            p_upd.curlft.bytes = p_upd.curlft.bytes.saturating_add(cur_payload.len() as u64);
            vec_set(&mut self.spd.policies, pidx, p_upd);
        }

        Ok(Some((cur_proto, cur_src, cur_dst, cur_payload)))
    }

    pub fn xfrm4_output_pkt(
        &mut self,
        src: [u8; 4],
        dst: [u8; 4],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 4], [u8; 4], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        self.xfrm4_dir_pkt(XFRM_POLICY_OUT, src, dst, proto, payload)
    }

    pub fn xfrm4_forward_pkt(
        &mut self,
        src: [u8; 4],
        dst: [u8; 4],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 4], [u8; 4], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        self.xfrm4_dir_pkt(XFRM_POLICY_FWD, src, dst, proto, payload)
    }

    pub fn xfrm4_input_pkt(
        &mut self,
        src: [u8; 4],
        dst: [u8; 4],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 4], [u8; 4], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        let mut cur_src = src;
        let mut cur_dst = dst;
        let mut cur_proto = proto;
        let mut cur_payload = vec_from_slice(payload);
        let mut used: Vec<(u8, u8, u32, u32)> = Vec::new();

        let mut depth: usize = 0;
        while depth < 4 && (cur_proto == IPPROTO_ESP || cur_proto == IPPROTO_AH || cur_proto == IPPROTO_COMP)
            invariant self.wf()
            decreases 4 - depth
        {
            let dst16 = v4_to_16(cur_dst);
            let sidx = if cur_proto == IPPROTO_ESP {
                if cur_payload.len() < 8 {
                    self.stats.xfrm_in_hdr_error = self.stats.xfrm_in_hdr_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                let spi = read_be_u32(cur_payload.as_slice(), 0);
                self.sad.find_index(AF_INET, &dst16, spi, IPPROTO_ESP)
            } else if cur_proto == IPPROTO_AH {
                if cur_payload.len() < 12 {
                    self.stats.xfrm_in_hdr_error = self.stats.xfrm_in_hdr_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                let spi = read_be_u32(cur_payload.as_slice(), 4);
                self.sad.find_index(AF_INET, &dst16, spi, IPPROTO_AH)
            } else {
                if cur_payload.len() < 4 {
                    self.stats.xfrm_in_hdr_error = self.stats.xfrm_in_hdr_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                let cpi = read_be_u16(cur_payload.as_slice(), 2);
                self.sad.find_comp_in_index(AF_INET, &dst16, cpi)
            };

            let idx = match sidx {
                Some(i) => i,
                None => {
                    self.stats.xfrm_in_no_states = self.stats.xfrm_in_no_states.saturating_add(1);
                    return Err(-ENOENT);
                }
            };
            let mut sa = self.sad.states[idx].clone();
            let dec_res = if cur_proto == IPPROTO_ESP {
                xfrm_esp_decrypt(&mut sa, cur_payload.as_slice())
            } else if cur_proto == IPPROTO_AH {
                let imm = build_immutable_v4_hdr(cur_src, cur_dst, IPPROTO_AH, cur_payload.len());
                xfrm_ah_verify(&mut sa, imm.as_slice(), cur_payload.as_slice(), AF_INET)
            } else {
                xfrm_comp_unwrap(&mut sa, cur_payload.as_slice())
            };

            let (next_hdr, dec_data) = match dec_res {
                Ok(p) => p,
                Err(e) => {
                    vec_set(&mut self.sad.states, idx, sa);
                    if e == -EPROTO {
                        self.stats.xfrm_in_state_seq_error = self.stats.xfrm_in_state_seq_error.saturating_add(1);
                    } else if e == -EBADMSG {
                        self.stats.xfrm_in_state_invalid = self.stats.xfrm_in_state_invalid.saturating_add(1);
                    } else {
                        self.stats.xfrm_in_error = self.stats.xfrm_in_error.saturating_add(1);
                    }
                    return Err(e);
                }
            };

            used.push((sa.proto, sa.mode, sa.reqid, sa.spi));
            let sa_mode = sa.mode;
            vec_set(&mut self.sad.states, idx, sa);

            if sa_mode == XFRM_MODE_TUNNEL {
                if next_hdr != IPPROTO_IPIP || dec_data.len() < 20 {
                    self.stats.xfrm_in_state_mode_error = self.stats.xfrm_in_state_mode_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                let ihl = ((dec_data[0] & 0x0fu8) as usize) * 4;
                if ihl < 20 || ihl > dec_data.len() {
                    self.stats.xfrm_in_hdr_error = self.stats.xfrm_in_hdr_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                cur_proto = dec_data[9];
                cur_src = [dec_data[12], dec_data[13], dec_data[14], dec_data[15]];
                cur_dst = [dec_data[16], dec_data[17], dec_data[18], dec_data[19]];
                cur_payload = vec_from_slice(&dec_data[ihl..dec_data.len()]);
            } else if sa_mode == XFRM_MODE_TRANSPORT {
                cur_proto = next_hdr;
                cur_payload = dec_data;
            } else {
                self.stats.xfrm_in_state_mode_error = self.stats.xfrm_in_state_mode_error.saturating_add(1);
                return Err(-EINVAL);
            }
            depth += 1;
        }

        let s16 = v4_to_16(cur_src);
        let d16 = v4_to_16(cur_dst);
        let (sport, dport) = extract_ports(cur_proto, cur_payload.as_slice());
        match self.spd.match_policy(XFRM_POLICY_IN, AF_INET, &s16, &d16, cur_proto, sport, dport) {
            None => {
                if used.len() > 0 {
                    self.stats.xfrm_in_no_pols = self.stats.xfrm_in_no_pols.saturating_add(1);
                    return Err(-ENOENT);
                }
                Ok(None)
            }
            Some(pidx) => {
                let pol = &self.spd.policies[pidx];
                if pol.action == XFRM_POLICY_BLOCK {
                    self.stats.xfrm_in_pol_block = self.stats.xfrm_in_pol_block.saturating_add(1);
                    return Err(-EPERM);
                }
                if !verify_in_policy_for_decapped(pol, &used) {
                    self.stats.xfrm_in_tmpl_mismatch = self.stats.xfrm_in_tmpl_mismatch.saturating_add(1);
                    return Err(-EPERM);
                }
                if used.len() == 0 {
                    Ok(None)
                } else {
                    Ok(Some((cur_proto, cur_src, cur_dst, cur_payload)))
                }
            }
        }
    }

    fn xfrm6_dir_pkt(
        &mut self,
        dir: u8,
        src: [u8; 16],
        dst: [u8; 16],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 16], [u8; 16], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        let (sport, dport) = extract_ports(proto, payload);
        let pidx = match self.spd.match_policy(dir, AF_INET6, &src, &dst, proto, sport, dport) {
            Some(i) => i,
            None => return Ok(None),
        };
        let pol = self.spd.policies[pidx].clone();
        if pol.action == XFRM_POLICY_BLOCK {
            self.stats.xfrm_out_pol_block = self.stats.xfrm_out_pol_block.saturating_add(1);
            return Err(-EPERM);
        }
        if pol.tmpls.len() == 0 {
            return Ok(None);
        }

        let mut cur_src = src;
        let mut cur_dst = dst;
        let mut cur_proto = proto;
        let mut cur_payload = vec_from_slice(payload);

        let mut ti: usize = pol.tmpls.len();
        while ti > 0
            invariant self.wf(), ti <= pol.tmpls.len()
            decreases ti
        {
            ti -= 1;
            let tmpl = &pol.tmpls[ti];
            let sidx = match self.sad.find_out_index(AF_INET6, tmpl, &cur_src, &cur_dst) {
                Some(i) => i,
                None => {
                    self.stats.xfrm_out_no_states = self.stats.xfrm_out_no_states.saturating_add(1);
                    return Err(-ENOENT);
                }
            };
            let mut sa = self.sad.states[sidx].clone();

            let (inner_next, inner_data, out_src, out_dst) = if sa.mode == XFRM_MODE_TUNNEL {
                let mut ip6 = build_full_v6_hdr(cur_src, cur_dst, cur_proto, cur_payload.len());
                vec_extend_from_slice(&mut ip6, cur_payload.as_slice());
                let os = if arr16_is_zero(&sa.saddr) { cur_src } else { sa.saddr };
                let od = if arr16_is_zero(&sa.daddr) { cur_dst } else { sa.daddr };
                (IPPROTO_IPV6, ip6, os, od)
            } else if sa.mode == XFRM_MODE_TRANSPORT {
                (cur_proto, cur_payload, cur_src, cur_dst)
            } else {
                self.stats.xfrm_out_state_mode_error = self.stats.xfrm_out_state_mode_error.saturating_add(1);
                return Err(-EINVAL);
            };

            let enc_res = if sa.proto == IPPROTO_ESP {
                xfrm_esp_encrypt(&mut sa, inner_next, inner_data.as_slice())
            } else if sa.proto == IPPROTO_AH {
                let icv_guess = match &sa.auth {
                    Some(a) => auth_icv_len(a),
                    None => 12,
                };
                let ah_total = ((12 + icv_guess + 7) / 8) * 8;
                let imm = build_immutable_v6_hdr(out_src, out_dst, IPPROTO_AH, inner_data.len().saturating_add(ah_total));
                xfrm_ah_sign(&mut sa, imm.as_slice(), inner_next, inner_data.as_slice(), AF_INET6)
            } else if sa.proto == IPPROTO_COMP {
                xfrm_comp_wrap(&mut sa, inner_next, inner_data.as_slice())
            } else {
                self.stats.xfrm_out_state_proto_error = self.stats.xfrm_out_state_proto_error.saturating_add(1);
                return Err(-EOPNOTSUPP);
            };

            let transformed = match enc_res {
                Ok(v) => v,
                Err(e) => {
                    if e == -ERANGE {
                        self.stats.xfrm_out_state_seq_error = self.stats.xfrm_out_state_seq_error.saturating_add(1);
                    } else {
                        self.stats.xfrm_out_error = self.stats.xfrm_out_error.saturating_add(1);
                    }
                    return Err(e);
                }
            };
            let next_p = sa.proto;
            vec_set(&mut self.sad.states, sidx, sa);
            cur_src = out_src;
            cur_dst = out_dst;
            cur_proto = next_p;
            cur_payload = transformed;
        }

        if pidx < self.spd.policies.len() {
            let mut p_upd = self.spd.policies[pidx].clone();
            p_upd.curlft.packets = p_upd.curlft.packets.saturating_add(1);
            p_upd.curlft.bytes = p_upd.curlft.bytes.saturating_add(cur_payload.len() as u64);
            vec_set(&mut self.spd.policies, pidx, p_upd);
        }

        Ok(Some((cur_proto, cur_src, cur_dst, cur_payload)))
    }

    pub fn xfrm6_output_pkt(
        &mut self,
        src: [u8; 16],
        dst: [u8; 16],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 16], [u8; 16], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        self.xfrm6_dir_pkt(XFRM_POLICY_OUT, src, dst, proto, payload)
    }

    pub fn xfrm6_forward_pkt(
        &mut self,
        src: [u8; 16],
        dst: [u8; 16],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 16], [u8; 16], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        self.xfrm6_dir_pkt(XFRM_POLICY_FWD, src, dst, proto, payload)
    }

    pub fn xfrm6_input_pkt(
        &mut self,
        src: [u8; 16],
        dst: [u8; 16],
        proto: u8,
        payload: &[u8],
    ) -> (res: Result<Option<(u8, [u8; 16], [u8; 16], Vec<u8>)>, i32>)
        requires old(self).wf()
        ensures final(self).wf()
    {
        let mut cur_src = src;
        let mut cur_dst = dst;
        let mut cur_proto = proto;
        let mut cur_payload = vec_from_slice(payload);
        let mut used: Vec<(u8, u8, u32, u32)> = Vec::new();

        let mut depth: usize = 0;
        while depth < 4 && (cur_proto == IPPROTO_ESP || cur_proto == IPPROTO_AH || cur_proto == IPPROTO_COMP)
            invariant self.wf()
            decreases 4 - depth
        {
            let sidx = if cur_proto == IPPROTO_ESP {
                if cur_payload.len() < 8 {
                    self.stats.xfrm_in_hdr_error = self.stats.xfrm_in_hdr_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                let spi = read_be_u32(cur_payload.as_slice(), 0);
                self.sad.find_index(AF_INET6, &cur_dst, spi, IPPROTO_ESP)
            } else if cur_proto == IPPROTO_AH {
                if cur_payload.len() < 12 {
                    self.stats.xfrm_in_hdr_error = self.stats.xfrm_in_hdr_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                let spi = read_be_u32(cur_payload.as_slice(), 4);
                self.sad.find_index(AF_INET6, &cur_dst, spi, IPPROTO_AH)
            } else {
                if cur_payload.len() < 4 {
                    self.stats.xfrm_in_hdr_error = self.stats.xfrm_in_hdr_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                let cpi = read_be_u16(cur_payload.as_slice(), 2);
                self.sad.find_comp_in_index(AF_INET6, &cur_dst, cpi)
            };

            let idx = match sidx {
                Some(i) => i,
                None => {
                    self.stats.xfrm_in_no_states = self.stats.xfrm_in_no_states.saturating_add(1);
                    return Err(-ENOENT);
                }
            };
            let mut sa = self.sad.states[idx].clone();
            let dec_res = if cur_proto == IPPROTO_ESP {
                xfrm_esp_decrypt(&mut sa, cur_payload.as_slice())
            } else if cur_proto == IPPROTO_AH {
                let imm = build_immutable_v6_hdr(cur_src, cur_dst, IPPROTO_AH, cur_payload.len());
                xfrm_ah_verify(&mut sa, imm.as_slice(), cur_payload.as_slice(), AF_INET6)
            } else {
                xfrm_comp_unwrap(&mut sa, cur_payload.as_slice())
            };

            let (next_hdr, dec_data) = match dec_res {
                Ok(p) => p,
                Err(e) => {
                    vec_set(&mut self.sad.states, idx, sa);
                    if e == -EPROTO {
                        self.stats.xfrm_in_state_seq_error = self.stats.xfrm_in_state_seq_error.saturating_add(1);
                    } else if e == -EBADMSG {
                        self.stats.xfrm_in_state_invalid = self.stats.xfrm_in_state_invalid.saturating_add(1);
                    } else {
                        self.stats.xfrm_in_error = self.stats.xfrm_in_error.saturating_add(1);
                    }
                    return Err(e);
                }
            };

            used.push((sa.proto, sa.mode, sa.reqid, sa.spi));
            let sa_mode = sa.mode;
            vec_set(&mut self.sad.states, idx, sa);

            if sa_mode == XFRM_MODE_TUNNEL {
                if next_hdr != IPPROTO_IPV6 || dec_data.len() < 40 {
                    self.stats.xfrm_in_state_mode_error = self.stats.xfrm_in_state_mode_error.saturating_add(1);
                    return Err(-EINVAL);
                }
                cur_proto = dec_data[6];
                cur_src = read_arr16(dec_data.as_slice(), 8);
                cur_dst = read_arr16(dec_data.as_slice(), 24);
                cur_payload = vec_from_slice(&dec_data[40..dec_data.len()]);
            } else if sa_mode == XFRM_MODE_TRANSPORT {
                cur_proto = next_hdr;
                cur_payload = dec_data;
            } else {
                self.stats.xfrm_in_state_mode_error = self.stats.xfrm_in_state_mode_error.saturating_add(1);
                return Err(-EINVAL);
            }
            depth += 1;
        }

        let (sport, dport) = extract_ports(cur_proto, cur_payload.as_slice());
        match self.spd.match_policy(XFRM_POLICY_IN, AF_INET6, &cur_src, &cur_dst, cur_proto, sport, dport) {
            None => {
                if used.len() > 0 {
                    self.stats.xfrm_in_no_pols = self.stats.xfrm_in_no_pols.saturating_add(1);
                    return Err(-ENOENT);
                }
                Ok(None)
            }
            Some(pidx) => {
                let pol = &self.spd.policies[pidx];
                if pol.action == XFRM_POLICY_BLOCK {
                    self.stats.xfrm_in_pol_block = self.stats.xfrm_in_pol_block.saturating_add(1);
                    return Err(-EPERM);
                }
                if !verify_in_policy_for_decapped(pol, &used) {
                    self.stats.xfrm_in_tmpl_mismatch = self.stats.xfrm_in_tmpl_mismatch.saturating_add(1);
                    return Err(-EPERM);
                }
                if used.len() == 0 {
                    Ok(None)
                } else {
                    Ok(Some((cur_proto, cur_src, cur_dst, cur_payload)))
                }
            }
        }
    }
}

// ============================================================================
// NETLINK_XFRM Wire Parser, Attribute Codec & Reply Builder
// ============================================================================

fn wrap_nlmsg(msg_type: u16, flags: u16, seq: u32, pid: u32, body: &[u8]) -> Vec<u8> {
    let mut pkt = Vec::new();
    let total = usize_to_u32(NLMSG_HDRLEN.saturating_add(body.len()));
    push_le_u32(&mut pkt, total);
    push_le_u16(&mut pkt, msg_type);
    push_le_u16(&mut pkt, flags);
    push_le_u32(&mut pkt, seq);
    push_le_u32(&mut pkt, pid);
    vec_extend_from_slice(&mut pkt, body);
    pkt
}

fn wrap_nlmsg_done(seq: u32, pid: u32) -> Vec<u8> {
    let mut body = Vec::new();
    push_le_i32(&mut body, 0);
    wrap_nlmsg(NLMSG_DONE, NLM_F_MULTI, seq, pid, body.as_slice())
}

fn push_nlattr(out: &mut Vec<u8>, attr_type: u16, val: &[u8]) {
    let vlen = if val.len() > 65531 { 65531usize } else { val.len() };
    let total = 4 + vlen;
    let len = usize_to_u16(total);
    push_le_u16(out, len);
    push_le_u16(out, attr_type);
    vec_extend_from_slice(out, &val[0..vlen]);
    let padded = align4_len(total);
    let pad = padded - total;
    push_zeros(out, pad);
}

fn parse_usersa_info(payload: &[u8]) -> (res: Result<XfrmState, i32>)
    ensures res.is_ok() ==> res.unwrap().wf()
{
    if payload.len() < XFRM_USERSA_INFO_LEN {
        return Err(-EINVAL);
    }
    let sel = match XfrmSelector::from_bytes(&payload[0..XFRM_SELECTOR_LEN]) {
        Some(s) => s,
        None => return Err(-EINVAL),
    };
    let daddr = read_arr16(payload, 56);
    let spi = read_be_u32(payload, 72);
    let proto = payload[76];
    let saddr = read_arr16(payload, 80);
    let lft = match XfrmLifetimeCfg::from_bytes(&payload[96..160]) {
        Some(l) => l,
        None => return Err(-EINVAL),
    };
    let curlft = match XfrmLifetimeCur::from_bytes(&payload[160..192]) {
        Some(c) => c,
        None => return Err(-EINVAL),
    };
    let replay_failures = read_le_u32(payload, 196);
    let integrity_failed = read_le_u32(payload, 200);
    let seq = read_le_u32(payload, 204);
    let reqid = read_le_u32(payload, 208);
    let family = read_le_u16(payload, 212);
    let mode = payload[214];
    let replay_window_cfg = payload[215];
    let flags = payload[216];

    let rw = if replay_window_cfg == 0 || replay_window_cfg > 64 {
        64u64
    } else {
        replay_window_cfg as u64
    };
    let mut sa = XfrmState::new(family, saddr, daddr, spi, proto, mode, reqid);
    sa.sel = sel;
    sa.lft = lft;
    sa.curlft = curlft;
    sa.seq = seq;
    sa.flags = flags;
    sa.replay_window_cfg = replay_window_cfg;
    sa.replay = ReplayWindow::new(rw);
    sa.replay_failures = replay_failures;
    sa.integrity_failed = integrity_failed;

    let mut off: usize = XFRM_USERSA_INFO_LEN;
    while payload.len() - off >= 4
        invariant off <= payload.len(), sa.wf()
        decreases payload.len() - off
    {
        let nla_len = read_le_u16(payload, off) as usize;
        let nla_type = read_le_u16(payload, off + 2) & 0x3fffu16;
        if nla_len < 4 || nla_len > payload.len() - off {
            return Err(-EINVAL);
        }
        let val = &payload[off + 4..off + nla_len];
        if nla_type == XFRMA_ALG_CRYPT && val.len() >= 68 {
            let name = extract_cstr(val, 64);
            let kbits = read_le_u32(val, 64) as usize;
            let kbytes = (kbits + 7) / 8;
            if kbytes > val.len() - 68 {
                return Err(-EINVAL);
            }
            sa.crypt = Some(XfrmAlgoSpec::new(name.as_slice(), &val[68..68 + kbytes], 0));
        } else if nla_type == XFRMA_ALG_AUTH && val.len() >= 68 {
            let name = extract_cstr(val, 64);
            let kbits = read_le_u32(val, 64) as usize;
            let kbytes = (kbits + 7) / 8;
            if kbytes > val.len() - 68 {
                return Err(-EINVAL);
            }
            sa.auth = Some(XfrmAlgoSpec::new(name.as_slice(), &val[68..68 + kbytes], 0));
        } else if nla_type == XFRMA_ALG_AUTH_TRUNC && val.len() >= 72 {
            let name = extract_cstr(val, 64);
            let kbits = read_le_u32(val, 64) as usize;
            let tbits = read_le_u32(val, 68);
            let kbytes = (kbits + 7) / 8;
            if kbytes > val.len() - 72 {
                return Err(-EINVAL);
            }
            sa.auth = Some(XfrmAlgoSpec::new(name.as_slice(), &val[72..72 + kbytes], tbits));
        } else if nla_type == XFRMA_ALG_AEAD && val.len() >= 72 {
            let name = extract_cstr(val, 64);
            let kbits = read_le_u32(val, 64) as usize;
            let icv_bits = read_le_u32(val, 68);
            let kbytes = (kbits + 7) / 8;
            if kbytes > val.len() - 72 {
                return Err(-EINVAL);
            }
            sa.aead = Some(XfrmAlgoSpec::new(name.as_slice(), &val[72..72 + kbytes], icv_bits));
        } else if nla_type == XFRMA_ALG_COMP && val.len() >= 68 {
            let name = extract_cstr(val, 64);
            let kbits = read_le_u32(val, 64) as usize;
            let kbytes = (kbits + 7) / 8;
            if kbytes > val.len() - 68 {
                return Err(-EINVAL);
            }
            sa.comp = Some(XfrmAlgoSpec::new(name.as_slice(), &val[68..68 + kbytes], 0));
        } else if nla_type == XFRMA_REPLAY_VAL && val.len() >= XFRM_REPLAY_STATE_LEN {
            sa.oseq = read_le_u32(val, 0);
            sa.replay.top = read_le_u32(val, 4) as u64;
            sa.replay.bitmap = read_le_u32(val, 8) as u64;
        } else if nla_type == XFRMA_REPLAY_ESN_VAL && val.len() >= 24 {
            sa.oseq = read_le_u32(val, 4);
            let seq_lo = read_le_u32(val, 8) as u64;
            sa.oseq_hi = read_le_u32(val, 12);
            let seq_hi = read_le_u32(val, 16) as u64;
            sa.replay.top = (seq_hi << 32) | seq_lo;
        } else if nla_type == XFRMA_SRCADDR && val.len() >= 16 {
            sa.saddr = read_arr16(val, 0);
        } else if nla_type == XFRMA_ENCAP && val.len() >= 8 {
            sa.encap_type = read_le_u16(val, 0);
            sa.encap_sport = read_be_u16(val, 2);
            sa.encap_dport = read_be_u16(val, 4);
        }
        let step = align4_len(nla_len);
        if step > payload.len() - off {
            break;
        }
        off += step;
    }

    Ok(sa)
}

fn encode_usersa_info(sa: &XfrmState) -> Vec<u8> {
    let mut out = Vec::new();
    sa.sel.encode(&mut out);
    push_arr16(&mut out, &sa.daddr);
    push_be_u32(&mut out, sa.spi);
    out.push(sa.proto);
    push_zeros(&mut out, 3);
    push_arr16(&mut out, &sa.saddr);
    sa.lft.encode(&mut out);
    sa.curlft.encode(&mut out);
    push_le_u32(&mut out, sa.replay_window_cfg as u32);
    push_le_u32(&mut out, sa.replay_failures);
    push_le_u32(&mut out, sa.integrity_failed);
    push_le_u32(&mut out, sa.seq);
    push_le_u32(&mut out, sa.reqid);
    push_le_u16(&mut out, sa.family);
    out.push(sa.mode);
    out.push(sa.replay_window_cfg);
    out.push(sa.flags);
    push_zeros(&mut out, 7);

    if let Some(c) = &sa.crypt {
        let mut v = Vec::new();
        push_fixed64(&mut v, c.alg_name.as_slice());
        push_le_u32(&mut v, usize_to_u32(c.key.len()).saturating_mul(8));
        vec_extend_from_slice(&mut v, c.key.as_slice());
        push_nlattr(&mut out, XFRMA_ALG_CRYPT, v.as_slice());
    }
    if let Some(a) = &sa.auth {
        if a.extra_bits > 0 {
            let mut v = Vec::new();
            push_fixed64(&mut v, a.alg_name.as_slice());
            push_le_u32(&mut v, usize_to_u32(a.key.len()).saturating_mul(8));
            push_le_u32(&mut v, a.extra_bits);
            vec_extend_from_slice(&mut v, a.key.as_slice());
            push_nlattr(&mut out, XFRMA_ALG_AUTH_TRUNC, v.as_slice());
        } else {
            let mut v = Vec::new();
            push_fixed64(&mut v, a.alg_name.as_slice());
            push_le_u32(&mut v, usize_to_u32(a.key.len()).saturating_mul(8));
            vec_extend_from_slice(&mut v, a.key.as_slice());
            push_nlattr(&mut out, XFRMA_ALG_AUTH, v.as_slice());
        }
    }
    if let Some(ae) = &sa.aead {
        let mut v = Vec::new();
        push_fixed64(&mut v, ae.alg_name.as_slice());
        push_le_u32(&mut v, usize_to_u32(ae.key.len()).saturating_mul(8));
        push_le_u32(&mut v, ae.extra_bits);
        vec_extend_from_slice(&mut v, ae.key.as_slice());
        push_nlattr(&mut out, XFRMA_ALG_AEAD, v.as_slice());
    }
    if let Some(cp) = &sa.comp {
        let mut v = Vec::new();
        push_fixed64(&mut v, cp.alg_name.as_slice());
        push_le_u32(&mut v, usize_to_u32(cp.key.len()).saturating_mul(8));
        vec_extend_from_slice(&mut v, cp.key.as_slice());
        push_nlattr(&mut out, XFRMA_ALG_COMP, v.as_slice());
    }
    let mut rval = Vec::new();
    push_le_u32(&mut rval, sa.oseq);
    push_le_u32(&mut rval, u64_to_u32(sa.replay.top & 0xffff_ffffu64));
    push_le_u32(&mut rval, u64_to_u32(sa.replay.bitmap & 0xffff_ffffu64));
    push_nlattr(&mut out, XFRMA_REPLAY_VAL, rval.as_slice());

    out
}

fn parse_userpolicy_info(payload: &[u8]) -> Result<XfrmPolicy, i32> {
    if payload.len() < XFRM_USERPOLICY_INFO_LEN {
        return Err(-EINVAL);
    }
    let sel = match XfrmSelector::from_bytes(&payload[0..XFRM_SELECTOR_LEN]) {
        Some(s) => s,
        None => return Err(-EINVAL),
    };
    let lft = match XfrmLifetimeCfg::from_bytes(&payload[56..120]) {
        Some(l) => l,
        None => return Err(-EINVAL),
    };
    let curlft = match XfrmLifetimeCur::from_bytes(&payload[120..152]) {
        Some(c) => c,
        None => return Err(-EINVAL),
    };
    let priority = read_le_u32(payload, 152);
    let index = read_le_u32(payload, 156);
    let dir = payload[160];
    let action = payload[161];
    let flags = payload[162];
    let share = payload[163];

    let mut pol = XfrmPolicy {
        sel,
        lft,
        curlft,
        priority,
        index,
        dir,
        action,
        flags,
        share,
        tmpls: Vec::new(),
    };

    let mut off: usize = XFRM_USERPOLICY_INFO_LEN;
    while payload.len() - off >= 4
        invariant off <= payload.len()
        decreases payload.len() - off
    {
        let nla_len = read_le_u16(payload, off) as usize;
        let nla_type = read_le_u16(payload, off + 2) & 0x3fffu16;
        if nla_len < 4 || nla_len > payload.len() - off {
            return Err(-EINVAL);
        }
        let val = &payload[off + 4..off + nla_len];
        if nla_type == XFRMA_TMPL {
            let mut toff: usize = 0;
            while val.len() - toff >= XFRM_USER_TMPL_LEN
                invariant toff <= val.len()
                decreases val.len() - toff
            {
                if let Some(t) = XfrmTmpl::from_bytes(&val[toff..toff + XFRM_USER_TMPL_LEN]) {
                    pol.tmpls.push(t);
                }
                toff += XFRM_USER_TMPL_LEN;
            }
        }
        let step = align4_len(nla_len);
        if step > payload.len() - off {
            break;
        }
        off += step;
    }

    Ok(pol)
}

fn encode_userpolicy_info(pol: &XfrmPolicy) -> Vec<u8> {
    let mut out = Vec::new();
    pol.sel.encode(&mut out);
    pol.lft.encode(&mut out);
    pol.curlft.encode(&mut out);
    push_le_u32(&mut out, pol.priority);
    push_le_u32(&mut out, pol.index);
    out.push(pol.dir);
    out.push(pol.action);
    out.push(pol.flags);
    out.push(pol.share);
    push_zeros(&mut out, 4);

    if pol.tmpls.len() > 0 {
        let mut tbytes = Vec::new();
        let mut i: usize = 0;
        while i < pol.tmpls.len()
            invariant i <= pol.tmpls.len()
            decreases pol.tmpls.len() - i
        {
            pol.tmpls[i].encode(&mut tbytes);
            i += 1;
        }
        push_nlattr(&mut out, XFRMA_TMPL, tbytes.as_slice());
    }
    out
}

impl XfrmEngine {
    pub fn handle_netlink(
        &mut self,
        msg_type: u16,
        flags: u16,
        seq: u32,
        pid: u32,
        payload: &[u8],
        iv_salt: [u8; 16],
    ) -> (res: (Vec<Vec<u8>>, i32))
        requires old(self).wf()
        ensures final(self).wf()
    {
        if msg_type == XFRM_MSG_NEWSA || msg_type == XFRM_MSG_UPDSA {
            let mut sa = match parse_usersa_info(payload) {
                Ok(s) => s,
                Err(e) => return (Vec::new(), e),
            };
            sa.iv_salt = iv_salt;
            let replace = msg_type == XFRM_MSG_UPDSA || (flags & NLM_F_REPLACE) != 0;
            let rc = self.sad.insert(sa, replace);
            return (Vec::new(), rc);
        }

        if msg_type == XFRM_MSG_DELSA {
            if payload.len() < XFRM_USERSA_ID_LEN {
                return (Vec::new(), -EINVAL);
            }
            let daddr = read_arr16(payload, 0);
            let spi = read_be_u32(payload, 16);
            let family = read_le_u16(payload, 20);
            let proto = payload[22];
            let rc = self.sad.delete(family, &daddr, spi, proto);
            return (Vec::new(), rc);
        }

        if msg_type == XFRM_MSG_GETSA {
            let is_dump = (flags & NLM_F_DUMP) != 0 || payload.len() < XFRM_USERSA_ID_LEN;
            if is_dump {
                let mut msgs = Vec::new();
                let mut i: usize = 0;
                while i < self.sad.states.len()
                    invariant i <= self.sad.states.len(), self.wf()
                    decreases self.sad.states.len() - i
                {
                    let body = encode_usersa_info(&self.sad.states[i]);
                    msgs.push(wrap_nlmsg(XFRM_MSG_NEWSA, NLM_F_MULTI, seq, pid, body.as_slice()));
                    i += 1;
                }
                msgs.push(wrap_nlmsg_done(seq, pid));
                return (msgs, 0);
            }
            let daddr = read_arr16(payload, 0);
            let spi = read_be_u32(payload, 16);
            let family = read_le_u16(payload, 20);
            let proto = payload[22];
            match self.sad.find_index(family, &daddr, spi, proto) {
                Some(idx) => {
                    let body = encode_usersa_info(&self.sad.states[idx]);
                    let mut msgs = Vec::new();
                    msgs.push(wrap_nlmsg(XFRM_MSG_NEWSA, 0, seq, pid, body.as_slice()));
                    return (msgs, 0);
                }
                None => return (Vec::new(), -ESRCH),
            }
        }

        if msg_type == XFRM_MSG_FLUSHSA {
            let proto = if payload.len() >= 1 { payload[0] } else { 0u8 };
            self.sad.flush(proto);
            return (Vec::new(), 0);
        }

        if msg_type == XFRM_MSG_ALLOCSPI {
            if payload.len() < XFRM_USERSPI_INFO_LEN {
                return (Vec::new(), -EINVAL);
            }
            let mut sa = match parse_usersa_info(&payload[0..XFRM_USERSA_INFO_LEN]) {
                Ok(s) => s,
                Err(e) => return (Vec::new(), e),
            };
            let min_spi = read_le_u32(payload, 224);
            let max_spi = read_le_u32(payload, 228);
            let lo = if min_spi == 0 { 0x100u32 } else { min_spi };
            let hi = if max_spi < lo { u32::MAX } else { max_spi };
            let mut candidate = self.next_alloc_spi;
            if candidate < lo || candidate > hi {
                candidate = lo;
            }
            let mut attempts: usize = 0;
            while attempts < 256
                invariant sa.wf(), self.wf()
                decreases 256 - attempts
            {
                if self.sad.find_index(sa.family, &sa.daddr, candidate, sa.proto).is_none() {
                    break;
                }
                if candidate == hi {
                    candidate = lo;
                } else {
                    candidate = candidate.wrapping_add(1);
                }
                attempts += 1;
            }
            sa.spi = candidate;
            sa.iv_salt = iv_salt;
            self.next_alloc_spi = if candidate == hi { lo } else { candidate.wrapping_add(1) };
            let body = encode_usersa_info(&sa);
            let rc = self.sad.insert(sa, true);
            if rc != 0 {
                return (Vec::new(), rc);
            }
            let mut msgs = Vec::new();
            msgs.push(wrap_nlmsg(XFRM_MSG_NEWSA, 0, seq, pid, body.as_slice()));
            return (msgs, 0);
        }

        if msg_type == XFRM_MSG_NEWPOLICY || msg_type == XFRM_MSG_UPDPOLICY {
            let pol = match parse_userpolicy_info(payload) {
                Ok(p) => p,
                Err(e) => return (Vec::new(), e),
            };
            let replace = msg_type == XFRM_MSG_UPDPOLICY || (flags & NLM_F_REPLACE) != 0;
            let rc = self.spd.insert(pol, replace);
            return (Vec::new(), rc);
        }

        if msg_type == XFRM_MSG_DELPOLICY {
            if payload.len() < XFRM_USERPOLICY_ID_LEN {
                return (Vec::new(), -EINVAL);
            }
            let sel = match XfrmSelector::from_bytes(&payload[0..XFRM_SELECTOR_LEN]) {
                Some(s) => s,
                None => return (Vec::new(), -EINVAL),
            };
            let index = read_le_u32(payload, 56);
            let dir = payload[60];
            let rc = self.spd.delete(&sel, index, dir);
            return (Vec::new(), rc);
        }

        if msg_type == XFRM_MSG_GETPOLICY {
            let is_dump = (flags & NLM_F_DUMP) != 0 || payload.len() < XFRM_USERPOLICY_ID_LEN;
            if is_dump {
                let mut msgs = Vec::new();
                let mut i: usize = 0;
                while i < self.spd.policies.len()
                    invariant i <= self.spd.policies.len(), self.wf()
                    decreases self.spd.policies.len() - i
                {
                    let body = encode_userpolicy_info(&self.spd.policies[i]);
                    msgs.push(wrap_nlmsg(XFRM_MSG_NEWPOLICY, NLM_F_MULTI, seq, pid, body.as_slice()));
                    i += 1;
                }
                msgs.push(wrap_nlmsg_done(seq, pid));
                return (msgs, 0);
            }
            let sel = match XfrmSelector::from_bytes(&payload[0..XFRM_SELECTOR_LEN]) {
                Some(s) => s,
                None => return (Vec::new(), -EINVAL),
            };
            let index = read_le_u32(payload, 56);
            let dir = payload[60];
            let pos = if index != 0 {
                self.spd.find_by_index(index, dir)
            } else {
                self.spd.find_by_sel_dir(&sel, dir)
            };
            match pos {
                Some(idx) => {
                    let body = encode_userpolicy_info(&self.spd.policies[idx]);
                    let mut msgs = Vec::new();
                    msgs.push(wrap_nlmsg(XFRM_MSG_NEWPOLICY, 0, seq, pid, body.as_slice()));
                    return (msgs, 0);
                }
                None => return (Vec::new(), -ENOENT),
            }
        }

        if msg_type == XFRM_MSG_FLUSHPOLICY {
            self.spd.flush();
            return (Vec::new(), 0);
        }

        if msg_type == XFRM_MSG_NEWAE || msg_type == XFRM_MSG_GETAE {
            if payload.len() < XFRM_AEVENT_ID_LEN {
                return (Vec::new(), -EINVAL);
            }
            let daddr = read_arr16(payload, 0);
            let spi = read_be_u32(payload, 16);
            let family = read_le_u16(payload, 20);
            let proto = payload[22];
            let sidx = match self.sad.find_index(family, &daddr, spi, proto) {
                Some(i) => i,
                None => return (Vec::new(), -ESRCH),
            };
            let mut sa = self.sad.states[sidx].clone();
            if msg_type == XFRM_MSG_NEWAE {
                let mut off: usize = XFRM_AEVENT_ID_LEN;
                while payload.len() - off >= 4
                    invariant off <= payload.len(), sa.wf(), self.wf()
                    decreases payload.len() - off
                {
                    let nla_len = read_le_u16(payload, off) as usize;
                    let nla_type = read_le_u16(payload, off + 2) & 0x3fffu16;
                    if nla_len < 4 || nla_len > payload.len() - off {
                        return (Vec::new(), -EINVAL);
                    }
                    let val = &payload[off + 4..off + nla_len];
                    if nla_type == XFRMA_REPLAY_VAL && val.len() >= XFRM_REPLAY_STATE_LEN {
                        let new_oseq = read_le_u32(val, 0);
                        let new_top = read_le_u32(val, 4) as u64;
                        let new_bmp = read_le_u32(val, 8) as u64;
                        if sa.oseq_hi == 0 && new_oseq < sa.oseq {
                            return (Vec::new(), -EINVAL);
                        }
                        if new_top < sa.replay.top {
                            return (Vec::new(), -EINVAL);
                        }
                        sa.oseq = new_oseq;
                        sa.replay.top = new_top;
                        sa.replay.bitmap = new_bmp;
                    } else if nla_type == XFRMA_REPLAY_ESN_VAL && val.len() >= 24 {
                        let new_oseq = read_le_u32(val, 4);
                        let new_seq_lo = read_le_u32(val, 8) as u64;
                        let new_oseq_hi = read_le_u32(val, 12);
                        let new_seq_hi = read_le_u32(val, 16) as u64;
                        let old_out64 = ((sa.oseq_hi as u64) << 32) | (sa.oseq as u64);
                        let new_out64 = ((new_oseq_hi as u64) << 32) | (new_oseq as u64);
                        let new_top = (new_seq_hi << 32) | new_seq_lo;
                        if new_out64 < old_out64 || new_top < sa.replay.top {
                            return (Vec::new(), -EINVAL);
                        }
                        sa.oseq = new_oseq;
                        sa.oseq_hi = new_oseq_hi;
                        sa.replay.top = new_top;
                    } else if nla_type == XFRMA_LTIME_VAL && val.len() >= XFRM_LIFETIME_CUR_LEN {
                        if let Some(c) = XfrmLifetimeCur::from_bytes(val) {
                            sa.curlft = c;
                        }
                    }
                    let step = align4_len(nla_len);
                    if step > payload.len() - off {
                        break;
                    }
                    off += step;
                }
                vec_set(&mut self.sad.states, sidx, sa);
                return (Vec::new(), 0);
            } else {
                let mut body = vec_from_slice(&payload[0..XFRM_AEVENT_ID_LEN]);
                let mut rval = Vec::new();
                push_le_u32(&mut rval, sa.oseq);
                push_le_u32(&mut rval, u64_to_u32(sa.replay.top & 0xffff_ffffu64));
                push_le_u32(&mut rval, u64_to_u32(sa.replay.bitmap & 0xffff_ffffu64));
                push_nlattr(&mut body, XFRMA_REPLAY_VAL, rval.as_slice());
                let mut lval = Vec::new();
                sa.curlft.encode(&mut lval);
                push_nlattr(&mut body, XFRMA_LTIME_VAL, lval.as_slice());
                let mut msgs = Vec::new();
                msgs.push(wrap_nlmsg(XFRM_MSG_NEWAE, 0, seq, pid, body.as_slice()));
                return (msgs, 0);
            }
        }

        self.stats.xfrm_in_error = self.stats.xfrm_in_error.saturating_add(1);
        (Vec::new(), -EOPNOTSUPP)
    }
}

pub fn handle_xfrm_netlink(
    engine: &mut XfrmEngine,
    msg_type: u16,
    flags: u16,
    seq: u32,
    pid: u32,
    payload: &[u8],
    iv_salt: [u8; 16],
) -> (res: (Vec<Vec<u8>>, i32))
    requires old(engine).wf()
    ensures final(engine).wf()
{
    engine.handle_netlink(msg_type, flags, seq, pid, payload, iv_salt)
}

} // verus!
