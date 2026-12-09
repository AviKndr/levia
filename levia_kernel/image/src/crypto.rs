// SPDX-License-Identifier: Apache-2.0
//! Kernel Crypto API registry, boot KAT selftests, `/proc/crypto`,
//! `AF_ALG` sockets (`net/crypto/af_alg.c`), and `NETLINK_CRYPTO` (`crypto/crypto_user.c`).
//!
//! All underlying cryptographic transforms, template validation, and zero-leak
//! netlink serialization live in `image_sec::crypto` inside `verus!`.
extern crate alloc;

use crate::net::{Common, Socket, MSG_MORE, POLLERR, POLLIN, POLLOUT, SOCK_SEQPACKET};
use crate::process::File;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use image_net::sock::{ENOPROTOOPT, ENOTCONN, EPROTONOSUPPORT, ESOCKTNOSUPPORT};
use image_sec::crypto as sec;
use sync::hooks::AtomicBoolCell;
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{
    bytes_ends_with, bytes_eq, bytes_starts_with, bytes_trim, i32_to_le, push_dec_u64, slice_copy,
    str_eq, u16_to_le, u32_from_le, u32_to_be, u32_to_le, u64_to_be, u64_to_le,
    vec_extend_from_slice, vec_from_slice, vec_zeroed,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

exec static CRYPTO_REG_CLASS: LockClass = LockClass::new("crypto_reg");
exec static CRYPTO_SOCK_CLASS: LockClass = LockClass::new("af_alg_sock");
exec static CRYPTO_DRBG_CLASS: LockClass = LockClass::new("crypto_drbg");

const NLMSG_ERROR: u16 = 2;
const NLMSG_DONE: u16 = 3;
const NLM_F_MULTI: u16 = 0x0002;
const NLM_F_ACK: u16 = 0x0004;
const NLM_F_DUMP: u16 = 0x0300;

#[derive(Clone, Copy, PartialEq, Eq)]
enum AlgKind {
    Shash,
    Skcipher,
    Aead,
    Rng,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CipherOp {
    Hash(u32),
    Hmac(u32),
    AesEcb,
    AesCbc,
    AesCtr,
    ChaCha20,
    Salsa20,
    AesGcm,
    AesCcm,
    ChaCha20Poly1305,
    AuthencHmacSha256CbcAes,
    DrbgSha256,
}

#[derive(Clone)]
struct AlgEntry {
    name: String,
    driver: String,
    module: String,
    type_str: &'static str,
    kind: AlgKind,
    op: CipherOp,
    alg_type_flags: u32,
    priority: u32,
    refcnt: u32,
    selftest_ok: bool,
    internal: bool,
    blocksize: u32,
    digest_or_auth: u32,
    min_keysize: u32,
    max_keysize: u32,
    ivsize: u32,
    seedsize: u32,
    removable: bool,
}

fn clone_alg_entry(e: &AlgEntry) -> AlgEntry {
    AlgEntry {
        name: String::from(e.name.as_str()),
        driver: String::from(e.driver.as_str()),
        module: String::from(e.module.as_str()),
        type_str: e.type_str,
        kind: e.kind,
        op: e.op,
        alg_type_flags: e.alg_type_flags,
        priority: e.priority,
        refcnt: e.refcnt,
        selftest_ok: e.selftest_ok,
        internal: e.internal,
        blocksize: e.blocksize,
        digest_or_auth: e.digest_or_auth,
        min_keysize: e.min_keysize,
        max_keysize: e.max_keysize,
        ivsize: e.ivsize,
        seedsize: e.seedsize,
        removable: e.removable,
    }
}

fn clone_authenc_key(k: &Option<(Vec<u8>, Vec<u8>)>) -> Option<(Vec<u8>, Vec<u8>)> {
    match k {
        Some((a, b)) => Some((vec_from_slice(a.as_slice()), vec_from_slice(b.as_slice()))),
        None => None,
    }
}

struct CryptoRegistry {
    initialized: bool,
    selftest_passed: u32,
    selftest_failed: u32,
    algs: Vec<AlgEntry>,
}

exec static CRYPTO_REG: SpinLock<CryptoRegistry> = SpinLock::new(
    &CRYPTO_REG_CLASS,
    CryptoRegistry {
        initialized: false,
        selftest_passed: 0,
        selftest_failed: 0,
        algs: Vec::new(),
    },
);

exec static KERNEL_DRBG: SpinLock<Option<sec::DrbgSha256>> = SpinLock::new(&CRYPTO_DRBG_CLASS, None);
exec static CRYPTO_FP_READY: AtomicBoolCell = AtomicBoolCell::new(false);

pub fn mark_fp_ready() {
    CRYPTO_FP_READY.store(true);
}

/// Hardware ARMv8 Crypto Extensions SHA-256 (`FEAT_SHA256`), falling back to verified `sec::sha256`.
pub fn hw_sha256(data: &[u8]) -> (out: Vec<u8>) {
    if !crate::mmu::has_sha256_ce() || !CRYPTO_FP_READY.load_relaxed() {
        return sec::sha256(data);
    }
    let mut st: [u32; 8] = [
        0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
        0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
    ];
    let n = data.len();
    let full = n / 64;
    if full > 0 {
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::Sha256CeBlocks {
            state: &mut st,
            data,
            off: 0,
            nblocks: full,
        });
    }
    let rem_off = full * 64;
    let rem = n - rem_off;
    let mut pad = [0u8; 128];
    let mut i: usize = 0;
    while i < rem
        invariant
            0 <= i <= rem,
            rem < 64,
            n == data@.len(),
            rem_off + rem == n,
        decreases rem - i,
    {
        pad[i] = data[rem_off + i];
        i += 1;
    }
    pad[rem] = 0x80;
    let pad_blocks: usize = if rem < 56 { 1 } else { 2 };
    let len_off: usize = if rem < 56 { 56 } else { 120 };
    let bit_len = (n as u64).wrapping_mul(8);
    let lb = u64_to_be(bit_len);
    let mut bi: usize = 0;
    while bi < 8
        invariant
            0 <= bi <= 8,
            len_off + 8 <= 128,
        decreases 8 - bi,
    {
        pad[len_off + bi] = lb[bi];
        bi += 1;
    }
    let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::Sha256CeBlocks {
        state: &mut st,
        data: &pad,
        off: 0,
        nblocks: pad_blocks,
    });
    let mut out = Vec::with_capacity(32);
    let mut wi: usize = 0;
    while wi < 8
        invariant
            0 <= wi <= 8,
            out@.len() == wi * 4,
        decreases 8 - wi,
    {
        let wb = u32_to_be(st[wi]);
        out.push(wb[0]);
        out.push(wb[1]);
        out.push(wb[2]);
        out.push(wb[3]);
        wi += 1;
    }
    out
}

/// Zero-allocation two-slice SHA-256 over `a || b` using ARMv8 SHA-256 CE when available.
pub fn hw_sha256_two(a: &[u8], b: &[u8]) -> [u8; 32] {
    if !crate::mmu::has_sha256_ce() || !CRYPTO_FP_READY.load_relaxed() {
        let mut combined = Vec::with_capacity(a.len().saturating_add(b.len()));
        vec_extend_from_slice(&mut combined, a);
        vec_extend_from_slice(&mut combined, b);
        let h = sec::sha256(combined.as_slice());
        let mut out = [0u8; 32];
        if h.len() == 32 {
            let mut i: usize = 0;
            while i < 32
                invariant 0 <= i <= 32, h@.len() == 32,
                decreases 32 - i,
            {
                out[i] = h[i];
                i += 1;
            }
        }
        return out;
    }
    let mut st: [u32; 8] = [
        0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
        0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
    ];
    let alen = a.len();
    let full_a = alen / 64;
    if full_a > 0 {
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::Sha256CeBlocks {
            state: &mut st,
            data: a,
            off: 0,
            nblocks: full_a,
        });
    }
    let a_rem_off = full_a * 64;
    let a_rem = alen - a_rem_off;
    let mut blk = [0u8; 64];
    let mut ai: usize = 0;
    while ai < a_rem
        invariant 0 <= ai <= a_rem < 64, a_rem_off + a_rem == alen == a@.len(),
        decreases a_rem - ai,
    {
        blk[ai] = a[a_rem_off + ai];
        ai += 1;
    }
    let mut blk_len: usize = a_rem;

    let blen = b.len();
    let mut b_pos: usize = 0;
    if blk_len > 0 {
        let need = 64 - blk_len;
        if blen >= need {
            let mut ci: usize = 0;
            while ci < need
                invariant
                    0 <= ci <= need,
                    blk_len + need == 64,
                    need <= blen == b@.len(),
                decreases need - ci,
            {
                blk[blk_len + ci] = b[ci];
                ci += 1;
            }
            let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::Sha256CeBlocks {
                state: &mut st,
                data: &blk,
                off: 0,
                nblocks: 1,
            });
            blk_len = 0;
            b_pos = need;
        } else {
            let mut ci: usize = 0;
            while ci < blen
                invariant
                    0 <= ci <= blen,
                    blk_len + blen < 64,
                    blen == b@.len(),
                decreases blen - ci,
            {
                blk[blk_len + ci] = b[ci];
                ci += 1;
            }
            blk_len += blen;
            b_pos = blen;
        }
    }
    if b_pos < blen {
        let b_tail = blen - b_pos;
        let full_b = b_tail / 64;
        if full_b > 0 {
            let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::Sha256CeBlocks {
                state: &mut st,
                data: b,
                off: b_pos,
                nblocks: full_b,
            });
            b_pos += full_b * 64;
        }
        let b_rem = blen - b_pos;
        let mut ri: usize = 0;
        while ri < b_rem
            invariant 0 <= ri <= b_rem < 64, b_pos + b_rem == blen == b@.len(),
            decreases b_rem - ri,
        {
            blk[ri] = b[b_pos + ri];
            ri += 1;
        }
        blk_len = b_rem;
    }

    let mut pad = [0u8; 128];
    let mut pi: usize = 0;
    while pi < blk_len
        invariant 0 <= pi <= blk_len < 64,
        decreases blk_len - pi,
    {
        pad[pi] = blk[pi];
        pi += 1;
    }
    pad[blk_len] = 0x80;
    let pad_blocks: usize = if blk_len < 56 { 1 } else { 2 };
    let len_off: usize = if blk_len < 56 { 56 } else { 120 };
    let bit_len = ((alen as u64).wrapping_add(blen as u64)).wrapping_mul(8);
    let lb = u64_to_be(bit_len);
    let mut bi: usize = 0;
    while bi < 8
        invariant 0 <= bi <= 8, len_off + 8 <= 128,
        decreases 8 - bi,
    {
        pad[len_off + bi] = lb[bi];
        bi += 1;
    }
    let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::Sha256CeBlocks {
        state: &mut st,
        data: &pad,
        off: 0,
        nblocks: pad_blocks,
    });
    let mut out = [0u8; 32];
    let mut wi: usize = 0;
    while wi < 8
        invariant 0 <= wi <= 8,
        decreases 8 - wi,
    {
        let wb = u32_to_be(st[wi]);
        out[wi * 4] = wb[0];
        out[wi * 4 + 1] = wb[1];
        out[wi * 4 + 2] = wb[2];
        out[wi * 4 + 3] = wb[3];
        wi += 1;
    }
    out
}

/// Hardware-accelerated HMAC-SHA256 using `hw_sha256`.
pub fn hw_hmac_sha256(key: &[u8], data: &[u8]) -> (out: Vec<u8>) {
    if !crate::mmu::has_sha256_ce() || !CRYPTO_FP_READY.load_relaxed() {
        return match sec::hmac_digest(sec::HASH_ALG_SHA256, key, data) {
            Ok(v) => v,
            Err(_) => Vec::new(),
        };
    }
    let mut kblk = [0u8; 64];
    if key.len() > 64 {
        let kh = hw_sha256(key);
        let lim = if kh.len() < 32 { kh.len() } else { 32 };
        let mut i: usize = 0;
        while i < lim
            invariant 0 <= i <= lim, lim <= 32, lim <= kh@.len(),
            decreases lim - i,
        {
            kblk[i] = kh[i];
            i += 1;
        }
    } else {
        let mut i: usize = 0;
        while i < key.len()
            invariant 0 <= i <= key@.len(), key@.len() <= 64,
            decreases key@.len() - i,
        {
            kblk[i] = key[i];
            i += 1;
        }
    }
    let mut inner = Vec::with_capacity(64usize.saturating_add(data.len()));
    let mut i: usize = 0;
    while i < 64
        invariant 0 <= i <= 64,
        decreases 64 - i,
    {
        inner.push(kblk[i] ^ 0x36);
        i += 1;
    }
    vec_extend_from_slice(&mut inner, data);
    let ihash = hw_sha256(inner.as_slice());
    let mut outer = Vec::with_capacity(96);
    i = 0;
    while i < 64
        invariant 0 <= i <= 64,
        decreases 64 - i,
    {
        outer.push(kblk[i] ^ 0x5c);
        i += 1;
    }
    vec_extend_from_slice(&mut outer, ihash.as_slice());
    hw_sha256(outer.as_slice())
}

/// Hardware ARMv8 Crypto Extensions AES-ECB (`FEAT_AES`), falling back to `sec::aes_ecb_crypt`.
pub fn hw_aes_ecb_crypt(key: &[u8], enc: bool, input: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    if !crate::mmu::has_aes_ce() || !CRYPTO_FP_READY.load_relaxed() {
        return sec::aes_ecb_crypt(key, enc, input);
    }
    if (input.len() % 16) != 0 {
        return Err(EINVAL);
    }
    let aes = sec::AesKey::from_key(key)?;
    let rounds = aes.nr as u32;
    let rk = aes.rk.as_slice();
    let n = input.len();
    let mut out = vec_zeroed(n);
    let mut off: usize = 0;
    while off < n
        invariant
            0 <= off <= n,
            n == input@.len(),
            n % 16 == 0,
            off % 16 == 0,
            out@.len() == n,
        decreases n - off,
    {
        let mut blk = [0u8; 16];
        let mut j: usize = 0;
        while j < 16
            invariant 0 <= j <= 16, off + 16 <= n, n == input@.len(),
            decreases 16 - j,
        {
            blk[j] = input[off + j];
            j += 1;
        }
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::AesCeBlock {
            rk,
            rounds,
            enc,
            blk: &mut blk,
        });
        let os = out.as_mut_slice();
        j = 0;
        while j < 16
            invariant 0 <= j <= 16, off + 16 <= n, n == input@.len(), os@.len() == n,
            decreases 16 - j,
        {
            os[off + j] = blk[j];
            j += 1;
        }
        off += 16;
    }
    Ok(out)
}

/// Hardware ARMv8 Crypto Extensions AES-CBC (`FEAT_AES`), falling back to `sec::aes_cbc_crypt`.
pub fn hw_aes_cbc_crypt(key: &[u8], iv: &[u8], enc: bool, input: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    if !crate::mmu::has_aes_ce() || !CRYPTO_FP_READY.load_relaxed() {
        return sec::aes_cbc_crypt(key, iv, enc, input);
    }
    if iv.len() != 16 || (input.len() % 16) != 0 {
        return Err(EINVAL);
    }
    let aes = sec::AesKey::from_key(key)?;
    let rounds = aes.nr as u32;
    let rk = aes.rk.as_slice();
    let mut prev = [0u8; 16];
    let mut j: usize = 0;
    while j < 16
        invariant 0 <= j <= 16, iv@.len() == 16,
        decreases 16 - j,
    {
        prev[j] = iv[j];
        j += 1;
    }
    let n = input.len();
    let mut out = vec_zeroed(n);
    let mut off: usize = 0;
    while off < n
        invariant
            0 <= off <= n,
            n == input@.len(),
            n % 16 == 0,
            off % 16 == 0,
            out@.len() == n,
        decreases n - off,
    {
        let mut blk = [0u8; 16];
        let mut saved_ct = [0u8; 16];
        j = 0;
        while j < 16
            invariant 0 <= j <= 16, off + 16 <= input@.len(),
            decreases 16 - j,
        {
            let b = input[off + j];
            if enc {
                blk[j] = b ^ prev[j];
            } else {
                blk[j] = b;
                saved_ct[j] = b;
            }
            j += 1;
        }
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::AesCeBlock {
            rk,
            rounds,
            enc,
            blk: &mut blk,
        });
        let os = out.as_mut_slice();
        j = 0;
        while j < 16
            invariant 0 <= j <= 16, off + 16 <= os@.len(), os@.len() == n,
            decreases 16 - j,
        {
            if enc {
                os[off + j] = blk[j];
                prev[j] = blk[j];
            } else {
                os[off + j] = blk[j] ^ prev[j];
                prev[j] = saved_ct[j];
            }
            j += 1;
        }
        off += 16;
    }
    Ok(out)
}

/// Hardware ARMv8 Crypto Extensions AES-CTR (`FEAT_AES`), falling back to `sec::aes_ctr_crypt`.
pub fn hw_aes_ctr_crypt(key: &[u8], iv: &[u8], input: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    if !crate::mmu::has_aes_ce() || !CRYPTO_FP_READY.load_relaxed() {
        return sec::aes_ctr_crypt(key, iv, input);
    }
    if iv.len() != 16 {
        return Err(EINVAL);
    }
    let aes = sec::AesKey::from_key(key)?;
    let rounds = aes.nr as u32;
    let rk = aes.rk.as_slice();
    let mut ctr = [0u8; 16];
    let mut j: usize = 0;
    while j < 16
        invariant 0 <= j <= 16, iv@.len() == 16,
        decreases 16 - j,
    {
        ctr[j] = iv[j];
        j += 1;
    }
    let n = input.len();
    let mut out = vec_zeroed(n);
    let mut off: usize = 0;
    while off < n
        invariant
            0 <= off <= n,
            n == input@.len(),
            out@.len() == n,
        decreases n - off,
    {
        let mut ks = ctr;
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::AesCeBlock {
            rk,
            rounds,
            enc: true,
            blk: &mut ks,
        });
        let avail = n - off;
        let take = if avail < 16 { avail } else { 16 };
        let os = out.as_mut_slice();
        j = 0;
        while j < take
            invariant 0 <= j <= take, take <= 16, off + take <= n, n == input@.len(), os@.len() == n,
            decreases take - j,
        {
            os[off + j] = input[off + j] ^ ks[j];
            j += 1;
        }
        // Big-endian 128-bit counter increment matching `sec::inc_be128`.
        let mut idx: usize = 16;
        while idx > 0
            invariant 0 <= idx <= 16,
            decreases idx,
        {
            idx -= 1;
            let v = ctr[idx].wrapping_add(1);
            ctr[idx] = v;
            if v != 0 {
                break;
            }
        }
        off += take;
    }
    Ok(out)
}

/// Hardware 4-block NEON ChaCha20 (`__chacha20_neon_4x`) for payloads >= 256 bytes,
/// falling back to verified `sec::chacha20_crypt` for short inputs.
pub fn hw_chacha20_crypt(key: &[u8], iv16: &[u8], input: &[u8]) -> (res: Result<Vec<u8>, i32>) {
    if !CRYPTO_FP_READY.load_relaxed() || input.len() < 256 {
        return sec::chacha20_crypt(key, iv16, input);
    }
    if key.len() != 32 || iv16.len() != 16 {
        return Err(EINVAL);
    }
    let mut st: [u32; 16] = [
        0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574,
        u32_from_le([key[0], key[1], key[2], key[3]]),
        u32_from_le([key[4], key[5], key[6], key[7]]),
        u32_from_le([key[8], key[9], key[10], key[11]]),
        u32_from_le([key[12], key[13], key[14], key[15]]),
        u32_from_le([key[16], key[17], key[18], key[19]]),
        u32_from_le([key[20], key[21], key[22], key[23]]),
        u32_from_le([key[24], key[25], key[26], key[27]]),
        u32_from_le([key[28], key[29], key[30], key[31]]),
        u32_from_le([iv16[0], iv16[1], iv16[2], iv16[3]]),
        u32_from_le([iv16[4], iv16[5], iv16[6], iv16[7]]),
        u32_from_le([iv16[8], iv16[9], iv16[10], iv16[11]]),
        u32_from_le([iv16[12], iv16[13], iv16[14], iv16[15]]),
    ];
    let n = input.len();
    let mut out = vec_zeroed(n);
    let mut ks256 = [0u8; 256];
    let mut off: usize = 0;
    while n - off >= 256
        invariant
            0 <= off <= n,
            n == input@.len(),
            out@.len() == n,
        decreases n - off,
    {
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ChaCha20Neon4x {
            state: &st,
            out: &mut ks256,
            off: 0,
        });
        let os = out.as_mut_slice();
        let mut j: usize = 0;
        while j < 256
            invariant 0 <= j <= 256, off + 256 <= n, n == input@.len(), os@.len() == n,
            decreases 256 - j,
        {
            os[off + j] = input[off + j] ^ ks256[j];
            j += 1;
        }
        st[12] = st[12].wrapping_add(4);
        off += 256;
    }
    while off < n
        invariant
            0 <= off <= n,
            n == input@.len(),
            out@.len() == n,
        decreases n - off,
    {
        let ghost prev_off = off;
        let blk = crate::random::block(&st);
        let os = out.as_mut_slice();
        let mut wi: usize = 0;
        while wi < 16 && off < n
            invariant
                0 <= wi <= 16,
                prev_off <= off <= n,
                wi > 0 ==> off > prev_off,
                n == input@.len(),
                os@.len() == n,
            decreases 16 - wi,
        {
            let wb = u32_to_le(blk[wi]);
            let mut bi: usize = 0;
            while bi < 4 && off < n
                invariant
                    0 <= bi <= 4,
                    prev_off <= off <= n,
                    bi > 0 ==> off > prev_off,
                    wi > 0 ==> off > prev_off,
                    n == input@.len(),
                    os@.len() == n,
                decreases 4 - bi,
            {
                os[off] = input[off] ^ wb[bi];
                off += 1;
                bi += 1;
            }
            wi += 1;
        }
        st[12] = st[12].wrapping_add(1);
    }
    Ok(out)
}

fn crypto_align4(n: usize) -> (r: usize)
    requires n <= 1_000_000,
    ensures
        r >= n,
        r - n < 4,
{
    let rem = n % 4;
    if rem == 0 { n } else { n + (4 - rem) }
}

fn build_nlmsg(nl_type: u16, flags: u16, seq: u32, pid: u32, body: &[u8]) -> (pkt: Vec<u8>)
{
    if body.len() > 65536 {
        return Vec::new();
    }
    let aligned = crypto_align4(body.len());
    let total = 16usize + aligned;
    let total_u32 = total as u32;
    let mut pkt: Vec<u8> = Vec::with_capacity(total);
    pkt.push((total_u32 % 256) as u8);
    pkt.push(((total_u32 / 256) % 256) as u8);
    pkt.push(((total_u32 / 65536) % 256) as u8);
    pkt.push(((total_u32 / 16777216) % 256) as u8);
    pkt.push((nl_type % 256) as u8);
    pkt.push(((nl_type / 256) % 256) as u8);
    pkt.push((flags % 256) as u8);
    pkt.push(((flags / 256) % 256) as u8);
    pkt.push((seq % 256) as u8);
    pkt.push(((seq / 256) % 256) as u8);
    pkt.push(((seq / 65536) % 256) as u8);
    pkt.push(((seq / 16777216) % 256) as u8);
    pkt.push((pid % 256) as u8);
    pkt.push(((pid / 256) % 256) as u8);
    pkt.push(((pid / 65536) % 256) as u8);
    pkt.push(((pid / 16777216) % 256) as u8);
    let mut i: usize = 0;
    let blen = body.len();
    while i < blen
        invariant
            0 <= i <= blen,
            blen == body@.len(),
            pkt@.len() == 16 + i,
        decreases blen - i,
    {
        pkt.push(body[i]);
        i = i + 1;
    }
    while pkt.len() < total
        invariant
            pkt@.len() <= total,
        decreases total - pkt@.len(),
    {
        pkt.push(0);
    }
    pkt
}

#[derive(Clone, Copy)]
struct BuiltinAlgDef {
    alias: &'static str,
    name: &'static str,
    driver: &'static str,
    type_str: &'static str,
    kind: AlgKind,
    op: CipherOp,
    flags: u32,
    prio: u32,
    bs: u32,
    da: u32,
    mink: u32,
    maxk: u32,
    ivs: u32,
    rem: bool,
}

const BUILTIN_ALGS: [BuiltinAlgDef; 23] = [
    BuiltinAlgDef { alias: "sha1-generic", name: "sha1", driver: "sha1-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA1), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 64, da: 20, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha224-generic", name: "sha224", driver: "sha224-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA224), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 64, da: 28, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha256-generic", name: "sha256", driver: "sha256-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA256), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 64, da: 32, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha384-generic", name: "sha384", driver: "sha384-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA384), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 128, da: 48, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha512-generic", name: "sha512", driver: "sha512-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA512), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 128, da: 64, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha3-224-generic", name: "sha3-224", driver: "sha3-224-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA3_224), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 144, da: 28, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha3-256-generic", name: "sha3-256", driver: "sha3-256-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA3_256), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 136, da: 32, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha3-384-generic", name: "sha3-384", driver: "sha3-384-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA3_384), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 104, da: 48, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sha3-512-generic", name: "sha3-512", driver: "sha3-512-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SHA3_512), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 72, da: 64, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "sm3-generic", name: "sm3", driver: "sm3-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_SM3), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 64, da: 32, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "crc32c-generic", name: "crc32c", driver: "crc32c-generic", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hash(sec::HASH_ALG_CRC32C), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 1, da: 4, mink: 0, maxk: 4, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "hmac(sha256-generic)", name: "hmac(sha256)", driver: "hmac(sha256-generic)", type_str: "shash", kind: AlgKind::Shash, op: CipherOp::Hmac(sec::HASH_ALG_SHA256), flags: sec::CRYPTO_ALG_TYPE_SHASH, prio: 100, bs: 64, da: 32, mink: 0, maxk: 4096, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "ecb-aes-generic", name: "ecb(aes)", driver: "ecb-aes-generic", type_str: "skcipher", kind: AlgKind::Skcipher, op: CipherOp::AesEcb, flags: sec::CRYPTO_ALG_TYPE_SKCIPHER, prio: 100, bs: 16, da: 0, mink: 16, maxk: 32, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "cbc-aes-generic", name: "cbc(aes)", driver: "cbc-aes-generic", type_str: "skcipher", kind: AlgKind::Skcipher, op: CipherOp::AesCbc, flags: sec::CRYPTO_ALG_TYPE_SKCIPHER, prio: 100, bs: 16, da: 0, mink: 16, maxk: 32, ivs: 16, rem: false },
    BuiltinAlgDef { alias: "ctr-aes-generic", name: "ctr(aes)", driver: "ctr-aes-generic", type_str: "skcipher", kind: AlgKind::Skcipher, op: CipherOp::AesCtr, flags: sec::CRYPTO_ALG_TYPE_SKCIPHER, prio: 100, bs: 1, da: 0, mink: 16, maxk: 32, ivs: 16, rem: false },
    BuiltinAlgDef { alias: "chacha20-generic", name: "chacha20", driver: "chacha20-generic", type_str: "skcipher", kind: AlgKind::Skcipher, op: CipherOp::ChaCha20, flags: sec::CRYPTO_ALG_TYPE_SKCIPHER, prio: 100, bs: 1, da: 0, mink: 32, maxk: 32, ivs: 16, rem: false },
    BuiltinAlgDef { alias: "salsa20-generic", name: "salsa20", driver: "salsa20-generic", type_str: "skcipher", kind: AlgKind::Skcipher, op: CipherOp::Salsa20, flags: sec::CRYPTO_ALG_TYPE_SKCIPHER, prio: 100, bs: 1, da: 0, mink: 16, maxk: 32, ivs: 8, rem: false },
    BuiltinAlgDef { alias: "gcm_base(ctr(aes),ghash)", name: "gcm(aes)", driver: "gcm_base(ctr(aes),ghash)", type_str: "aead", kind: AlgKind::Aead, op: CipherOp::AesGcm, flags: sec::CRYPTO_ALG_TYPE_AEAD, prio: 100, bs: 1, da: 16, mink: 16, maxk: 32, ivs: 12, rem: false },
    BuiltinAlgDef { alias: "ccm_base(ctr(aes),cbcmac(aes))", name: "ccm(aes)", driver: "ccm_base(ctr(aes),cbcmac(aes))", type_str: "aead", kind: AlgKind::Aead, op: CipherOp::AesCcm, flags: sec::CRYPTO_ALG_TYPE_AEAD, prio: 100, bs: 1, da: 16, mink: 16, maxk: 32, ivs: 16, rem: false },
    BuiltinAlgDef { alias: "rfc7539(chacha20-generic,poly1305-generic)", name: "rfc7539(chacha20,poly1305)", driver: "rfc7539(chacha20-generic,poly1305-generic)", type_str: "aead", kind: AlgKind::Aead, op: CipherOp::ChaCha20Poly1305, flags: sec::CRYPTO_ALG_TYPE_AEAD, prio: 100, bs: 1, da: 16, mink: 32, maxk: 32, ivs: 12, rem: false },
    BuiltinAlgDef { alias: "authenc(hmac(sha256),cbc(aes))", name: "authenc(hmac(sha256),cbc(aes))", driver: "authenc(hmac(sha256),cbc(aes))", type_str: "aead", kind: AlgKind::Aead, op: CipherOp::AuthencHmacSha256CbcAes, flags: sec::CRYPTO_ALG_TYPE_AEAD, prio: 100, bs: 16, da: 32, mink: 0, maxk: 512, ivs: 16, rem: true },
    BuiltinAlgDef { alias: "drbg_nopr_sha256", name: "drbg_nopr_sha256", driver: "drbg_nopr_sha256", type_str: "rng", kind: AlgKind::Rng, op: CipherOp::DrbgSha256, flags: sec::CRYPTO_ALG_TYPE_RNG, prio: 100, bs: 1, da: 0, mink: 0, maxk: 0, ivs: 0, rem: false },
    BuiltinAlgDef { alias: "stdrng", name: "stdrng", driver: "drbg_nopr_sha256", type_str: "rng", kind: AlgKind::Rng, op: CipherOp::DrbgSha256, flags: sec::CRYPTO_ALG_TYPE_RNG, prio: 200, bs: 1, da: 0, mink: 0, maxk: 0, ivs: 0, rem: false },
];

fn entry_from_builtin(d: &BuiltinAlgDef, refcnt: u32, selftest_ok: bool, rem: bool) -> AlgEntry {
    AlgEntry {
        name: String::from(d.name),
        driver: String::from(d.driver),
        module: String::from("kernel"),
        type_str: d.type_str,
        kind: d.kind,
        op: d.op,
        alg_type_flags: d.flags,
        priority: d.prio,
        refcnt,
        selftest_ok,
        internal: false,
        blocksize: d.bs,
        digest_or_auth: d.da,
        min_keysize: d.mink,
        max_keysize: d.maxk,
        ivsize: d.ivs,
        seedsize: 0,
        removable: rem,
    }
}

fn parse_hmac_hash_bytes(inner_raw: &[u8]) -> Option<(u32, &'static str)> {
    let inner = if bytes_ends_with(inner_raw, b"-generic") && inner_raw.len() >= 8 {
        &inner_raw[..inner_raw.len() - 8]
    } else {
        inner_raw
    };
    if bytes_eq(inner, b"sha1") {
        Some((sec::HASH_ALG_SHA1, "sha1"))
    } else if bytes_eq(inner, b"sha224") {
        Some((sec::HASH_ALG_SHA224, "sha224"))
    } else if bytes_eq(inner, b"sha256") {
        Some((sec::HASH_ALG_SHA256, "sha256"))
    } else if bytes_eq(inner, b"sha384") {
        Some((sec::HASH_ALG_SHA384, "sha384"))
    } else if bytes_eq(inner, b"sha512") {
        Some((sec::HASH_ALG_SHA512, "sha512"))
    } else if bytes_eq(inner, b"sha3-224") {
        Some((sec::HASH_ALG_SHA3_224, "sha3-224"))
    } else if bytes_eq(inner, b"sha3-256") {
        Some((sec::HASH_ALG_SHA3_256, "sha3-256"))
    } else if bytes_eq(inner, b"sha3-384") {
        Some((sec::HASH_ALG_SHA3_384, "sha3-384"))
    } else if bytes_eq(inner, b"sha3-512") {
        Some((sec::HASH_ALG_SHA3_512, "sha3-512"))
    } else if bytes_eq(inner, b"sm3") {
        Some((sec::HASH_ALG_SM3, "sm3"))
    } else {
        None
    }
}

fn make_hmac_entry(inner_str: &str, hid: u32, refcnt: u32) -> AlgEntry {
    let mut nm = String::from("hmac(");
    nm.push_str(inner_str);
    nm.push(')');
    let mut drv = String::from("hmac(");
    drv.push_str(inner_str);
    drv.push_str("-generic)");
    AlgEntry {
        name: nm,
        driver: drv,
        module: String::from("kernel"),
        type_str: "shash",
        kind: AlgKind::Shash,
        op: CipherOp::Hmac(hid),
        alg_type_flags: sec::CRYPTO_ALG_TYPE_SHASH,
        priority: 100,
        refcnt,
        selftest_ok: true,
        internal: false,
        blocksize: sec::hash_block_size(hid) as u32,
        digest_or_auth: sec::hash_digest_size(hid) as u32,
        min_keysize: 0,
        max_keysize: 4096,
        ivsize: 0,
        seedsize: 0,
        removable: true,
    }
}

fn match_alg_name_drv(e: &AlgEntry, req_name: &[u8], req_drv: &[u8]) -> bool {
    (!req_name.is_empty() && bytes_eq(e.name.as_str().as_bytes(), req_name))
        || (!req_drv.is_empty() && bytes_eq(e.driver.as_str().as_bytes(), req_drv))
}

fn push_kv_str(out: &mut String, key_col: &str, val: &str) {
    out.push_str(key_col);
    out.push_str(val);
    out.push('\n');
}

fn push_kv_u32(out: &mut String, key_col: &str, val: u32) {
    out.push_str(key_col);
    push_dec_u64(out, val as u64);
    out.push('\n');
}

pub fn init() {
    {
        let mut rg = CRYPTO_REG.lock_irqsave();
        let reg = &mut *rg;
        if reg.initialized {
            return;
        }
        let (passed, failed) = sec::run_kat_selftests();
        reg.selftest_passed = passed;
        reg.selftest_failed = failed;
        reg.initialized = true;
        let ok = passed > 0 && failed == 0;
        let algs = &BUILTIN_ALGS;
        let nalgs = algs.len();
        let mut i: usize = 0;
        while i < nalgs
            invariant
                0 <= i <= nalgs,
                nalgs == algs@.len(),
            decreases nalgs - i,
        {
            let d = &algs[i];
            reg.algs.push(entry_from_builtin(d, 0, ok, d.rem));
            i += 1;
        }
    }
    let mut drbg_g = KERNEL_DRBG.lock_irqsave();
    if drbg_g.is_none() {
        let t = crate::time::now_ns();
        let cpu = crate::percpu::this_cpu() as u64;
        let mut seed: Vec<u8> = Vec::with_capacity(16);
        vec_extend_from_slice(&mut seed, &u64_to_le(t));
        vec_extend_from_slice(&mut seed, &u64_to_le(cpu));
        *drbg_g = Some(sec::DrbgSha256::new(seed.as_slice()));
    }
}

pub fn proc_crypto() -> String {
    init();
    let gg = CRYPTO_REG.lock_irqsave();
    let g = &*gg;
    let mut out = String::new();
    let mut i: usize = 0;
    while i < g.algs.len()
        invariant 0 <= i <= g.algs@.len(),
        decreases g.algs@.len() - i,
    {
        let e = &g.algs[i];
        let st = if e.selftest_ok { "passed" } else { "failed" };
        let internal = if e.internal { "yes" } else { "no" };
        push_kv_str(&mut out, "name         : ", e.name.as_str());
        push_kv_str(&mut out, "driver       : ", e.driver.as_str());
        push_kv_str(&mut out, "module       : ", e.module.as_str());
        push_kv_u32(&mut out, "priority     : ", e.priority);
        push_kv_u32(&mut out, "refcnt       : ", e.refcnt);
        push_kv_str(&mut out, "selftest     : ", st);
        push_kv_str(&mut out, "internal     : ", internal);
        push_kv_str(&mut out, "type         : ", e.type_str);
        match e.kind {
            AlgKind::Shash => {
                push_kv_u32(&mut out, "blocksize    : ", e.blocksize);
                push_kv_u32(&mut out, "digestsize   : ", e.digest_or_auth);
            }
            AlgKind::Skcipher => {
                out.push_str("async        : no\n");
                push_kv_u32(&mut out, "blocksize    : ", e.blocksize);
                push_kv_u32(&mut out, "min keysize  : ", e.min_keysize);
                push_kv_u32(&mut out, "max keysize  : ", e.max_keysize);
                push_kv_u32(&mut out, "ivsize       : ", e.ivsize);
                push_kv_u32(&mut out, "chunksize    : ", e.blocksize);
                push_kv_u32(&mut out, "walksize     : ", e.blocksize);
            }
            AlgKind::Aead => {
                out.push_str("async        : no\n");
                push_kv_u32(&mut out, "blocksize    : ", e.blocksize);
                push_kv_u32(&mut out, "ivsize       : ", e.ivsize);
                push_kv_u32(&mut out, "maxauthsize  : ", e.digest_or_auth);
                out.push_str("geniv        : <none>\n");
            }
            AlgKind::Rng => {
                push_kv_u32(&mut out, "seedsize     : ", e.seedsize);
            }
        }
        out.push('\n');
        i += 1;
    }
    out
}

/// Handles `NETLINK_CRYPTO` (`AF_NETLINK`, protocol 21) messages (`CRYPTO_MSG_*`),
/// returning zero-padded Netlink reply frames ready to push into the socket RX queue.
pub fn handle_netlink_crypto(
    nl_type: u16,
    nl_flags: u16,
    seq: u32,
    pid: u32,
    body: &[u8],
) -> Result<Vec<Vec<u8>>, i32> {
    init();
    let mut gg = CRYPTO_REG.lock_irqsave();
    let g = &mut *gg;
    let mut replies: Vec<Vec<u8>> = Vec::new();
    match nl_type {
        sec::CRYPTO_MSG_GETALG => {
            if (nl_flags & NLM_F_DUMP) == NLM_F_DUMP {
                let mut i: usize = 0;
                while i < g.algs.len()
                    invariant 0 <= i <= g.algs@.len(),
                    decreases g.algs@.len() - i,
                {
                    let e = &g.algs[i];
                    let payload = sec::encode_netlink_crypto_alg(
                        e.name.as_str().as_bytes(),
                        e.driver.as_str().as_bytes(),
                        e.module.as_str().as_bytes(),
                        e.alg_type_flags,
                        e.refcnt,
                        e.priority,
                        e.blocksize,
                        e.digest_or_auth,
                        e.min_keysize,
                        e.max_keysize,
                        e.ivsize,
                        e.seedsize,
                        e.type_str.as_bytes(),
                    );
                    replies.push(build_nlmsg(sec::CRYPTO_MSG_GETALG, NLM_F_MULTI, seq, pid, payload.as_slice()));
                    i += 1;
                }
                let zero = i32_to_le(0);
                replies.push(build_nlmsg(NLMSG_DONE, NLM_F_MULTI, seq, pid, &zero));
                Ok(replies)
            } else {
                let (req_name, req_drv, _t, _m) = sec::parse_netlink_crypto_alg(body)?;
                let mut found: Option<usize> = None;
                let mut i: usize = 0;
                while i < g.algs.len()
                    invariant
                        0 <= i <= g.algs@.len(),
                        found.is_some() ==> found.unwrap() < g.algs@.len(),
                    decreases g.algs@.len() - i,
                {
                    if match_alg_name_drv(&g.algs[i], req_name.as_slice(), req_drv.as_slice()) {
                        found = Some(i);
                        break;
                    }
                    i += 1;
                }
                if let Some(idx) = found {
                    let e = &g.algs[idx];
                    let payload = sec::encode_netlink_crypto_alg(
                        e.name.as_str().as_bytes(),
                        e.driver.as_str().as_bytes(),
                        e.module.as_str().as_bytes(),
                        e.alg_type_flags,
                        e.refcnt,
                        e.priority,
                        e.blocksize,
                        e.digest_or_auth,
                        e.min_keysize,
                        e.max_keysize,
                        e.ivsize,
                        e.seedsize,
                        e.type_str.as_bytes(),
                    );
                    replies.push(build_nlmsg(sec::CRYPTO_MSG_GETALG, 0, seq, pid, payload.as_slice()));
                    Ok(replies)
                } else {
                    Err(ENOENT)
                }
            }
        }
        sec::CRYPTO_MSG_NEWALG => {
            if !crate::perm::has(image_sec::perm::CAP_NET_ADMIN) {
                return Err(EPERM);
            }
            let (req_name, req_drv, _t, _m) = sec::parse_netlink_crypto_alg(body)?;
            let target_raw = if !req_drv.is_empty() { req_drv } else { req_name };
            let target_b = bytes_trim(target_raw.as_slice());
            if !vfs::vops::is_valid_utf8(target_b) {
                return Err(EINVAL);
            }
            sec::validate_alg_name_bytes(b"hash", target_b)?;
            let mut i: usize = 0;
            while i < g.algs.len()
                invariant 0 <= i <= g.algs@.len(),
                decreases g.algs@.len() - i,
            {
                if bytes_eq(g.algs[i].name.as_str().as_bytes(), target_b)
                    || bytes_eq(g.algs[i].driver.as_str().as_bytes(), target_b)
                {
                    return Err(EEXIST);
                }
                i += 1;
            }
            let entry = if bytes_starts_with(target_b, b"hmac(") && target_b.len() >= 6 && target_b[target_b.len() - 1] == b')' {
                let inner_raw = &target_b[5..target_b.len() - 1];
                let Some((hid, inner_str)) = parse_hmac_hash_bytes(inner_raw) else {
                    return Err(ENOENT);
                };
                make_hmac_entry(inner_str, hid, 0)
            } else {
                let mut hit: Option<usize> = None;
                let algs = &BUILTIN_ALGS;
                let nalgs = algs.len();
                let mut bi: usize = 0;
                while bi < nalgs
                    invariant
                        0 <= bi <= nalgs,
                        nalgs == algs@.len(),
                        hit.is_some() ==> hit.unwrap() < algs@.len(),
                    decreases nalgs - bi,
                {
                    let d = &algs[bi];
                    if bytes_eq(d.name.as_bytes(), target_b)
                        || bytes_eq(d.alias.as_bytes(), target_b)
                        || bytes_eq(d.driver.as_bytes(), target_b)
                    {
                        hit = Some(bi);
                        break;
                    }
                    bi += 1;
                }
                let Some(bi) = hit else { return Err(ENOENT) };
                entry_from_builtin(&algs[bi], 0, true, true)
            };
            g.algs.push(entry);
            if (nl_flags & NLM_F_ACK) != 0 {
                let zero = i32_to_le(0);
                replies.push(build_nlmsg(NLMSG_ERROR, 0, seq, pid, &zero));
            }
            Ok(replies)
        }
        sec::CRYPTO_MSG_DELALG => {
            if !crate::perm::has(image_sec::perm::CAP_NET_ADMIN) {
                return Err(EPERM);
            }
            let (req_name, req_drv, _t, _m) = sec::parse_netlink_crypto_alg(body)?;
            let mut pos_opt: Option<usize> = None;
            let mut i: usize = 0;
            while i < g.algs.len()
                invariant
                    0 <= i <= g.algs@.len(),
                    pos_opt.is_some() ==> pos_opt.unwrap() < g.algs@.len(),
                decreases g.algs@.len() - i,
            {
                if match_alg_name_drv(&g.algs[i], req_name.as_slice(), req_drv.as_slice()) {
                    pos_opt = Some(i);
                    break;
                }
                i += 1;
            }
            let Some(pos) = pos_opt else { return Err(ENOENT); };
            if g.algs[pos].refcnt > 0 || !g.algs[pos].removable {
                return Err(EBUSY);
            }
            let _ = g.algs.remove(pos);
            if (nl_flags & NLM_F_ACK) != 0 {
                let zero = i32_to_le(0);
                replies.push(build_nlmsg(NLMSG_ERROR, 0, seq, pid, &zero));
            }
            Ok(replies)
        }
        sec::CRYPTO_MSG_UPDATEALG | sec::CRYPTO_MSG_DELRNG => {
            if !crate::perm::has(image_sec::perm::CAP_NET_ADMIN) {
                return Err(EPERM);
            }
            if (nl_flags & NLM_F_ACK) != 0 {
                let zero = i32_to_le(0);
                replies.push(build_nlmsg(NLMSG_ERROR, 0, seq, pid, &zero));
            }
            Ok(replies)
        }
        _ => Err(EOPNOTSUPP),
    }
}

// ---- AF_ALG socket implementation ------------------------------------------

#[derive(Clone)]
enum AlgSocketRole {
    Unbound,
    Bound {
        spec: AlgEntry,
        key: Vec<u8>,
        authenc_key: Option<(Vec<u8>, Vec<u8>)>,
        authsize: u32,
        has_key: bool,
    },
    Request {
        spec: AlgEntry,
        key: Vec<u8>,
        authenc_key: Option<(Vec<u8>, Vec<u8>)>,
        authsize: u32,
        op_enc: bool,
        iv: Vec<u8>,
        assoclen: usize,
        input_buf: Vec<u8>,
        output_buf: Option<Result<Vec<u8>, i32>>,
        read_off: usize,
        more: bool,
    },
}

pub struct AfAlgSock {
    common: Common,
    sock_type: u32,
    state: SpinLock<AlgSocketRole>,
}

pub fn af_alg_create(ty: u32, proto: u32) -> Result<crate::net::SocketHandle, i32> {
    if ty != SOCK_SEQPACKET {
        return Err(ESOCKTNOSUPPORT);
    }
    if proto != 0 {
        return Err(EPROTONOSUPPORT);
    }
    init();
    Ok(crate::net::SocketHandle::AfAlg(Arc::new(AfAlgSock {
        common: Common::new(),
        sock_type: ty,
        state: SpinLock::new(&CRYPTO_SOCK_CLASS, AlgSocketRole::Unbound),
    })))
}

fn ty_matches_kind(ty_b: &[u8], kind: AlgKind) -> bool {
    if bytes_eq(ty_b, b"hash") {
        kind == AlgKind::Shash
    } else if bytes_eq(ty_b, b"skcipher") {
        kind == AlgKind::Skcipher
    } else if bytes_eq(ty_b, b"aead") {
        kind == AlgKind::Aead
    } else if bytes_eq(ty_b, b"rng") {
        kind == AlgKind::Rng
    } else {
        false
    }
}

fn inc_alg_refcnt(name: &str) {
    let mut reg_g = CRYPTO_REG.lock_irqsave();
    let reg = &mut *reg_g;
    let mut i: usize = 0;
    while i < reg.algs.len()
        invariant 0 <= i <= reg.algs@.len(),
        decreases reg.algs@.len() - i,
    {
        if str_eq(reg.algs[i].name.as_str(), name) {
            reg.algs[i].refcnt = reg.algs[i].refcnt.saturating_add(1);
            break;
        }
        i += 1;
    }
}

impl Socket for AfAlgSock {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { sec::AF_ALG }
    fn sock_type(&self) -> u32 { self.sock_type }

    fn bind(&self, addr: &[u8]) -> Result<(), i32> {
        let (ty_b, name_b, _feat, _mask) = sec::parse_sockaddr_alg_bytes(addr)?;
        if !vfs::vops::is_valid_utf8(ty_b.as_slice()) {
            return Err(EINVAL);
        }
        let trimmed_name_b = bytes_trim(name_b.as_slice());
        if !vfs::vops::is_valid_utf8(trimmed_name_b) {
            return Err(EINVAL);
        }
        sec::validate_alg_name_bytes(ty_b.as_slice(), trimmed_name_b)?;
        init();

        let spec = {
            let mut gg = CRYPTO_REG.lock_irqsave();
            let g = &mut *gg;
            let mut found_idx: Option<usize> = None;
            let mut i: usize = 0;
            while i < g.algs.len()
                invariant
                    0 <= i <= g.algs@.len(),
                    found_idx.is_some() ==> found_idx.unwrap() < g.algs@.len(),
                decreases g.algs@.len() - i,
            {
                let x = &g.algs[i];
                if ty_matches_kind(ty_b.as_slice(), x.kind)
                    && (bytes_eq(x.name.as_str().as_bytes(), trimmed_name_b)
                        || bytes_eq(x.driver.as_str().as_bytes(), trimmed_name_b))
                {
                    found_idx = Some(i);
                    break;
                }
                i += 1;
            }
            if let Some(idx) = found_idx {
                g.algs[idx].refcnt = g.algs[idx].refcnt.saturating_add(1);
                clone_alg_entry(&g.algs[idx])
            } else if bytes_eq(ty_b.as_slice(), b"hash")
                && bytes_starts_with(trimmed_name_b, b"hmac(")
                && trimmed_name_b.len() >= 6
                && trimmed_name_b[trimmed_name_b.len() - 1] == b')'
            {
                let inner_raw = &trimmed_name_b[5..trimmed_name_b.len() - 1];
                let Some((hid, inner_str)) = parse_hmac_hash_bytes(inner_raw) else {
                    return Err(ENOENT);
                };
                make_hmac_entry(inner_str, hid, 1)
            } else {
                let mut bi_opt: Option<usize> = None;
                let algs = &BUILTIN_ALGS;
                let nalgs = algs.len();
                let mut bi: usize = 0;
                while bi < nalgs
                    invariant
                        0 <= bi <= nalgs,
                        nalgs == algs@.len(),
                        bi_opt.is_some() ==> bi_opt.unwrap() < algs@.len(),
                    decreases nalgs - bi,
                {
                    let d = &algs[bi];
                    if bytes_eq(d.type_str.as_bytes(), ty_b.as_slice())
                        && (bytes_eq(d.name.as_bytes(), trimmed_name_b)
                            || bytes_eq(d.alias.as_bytes(), trimmed_name_b)
                            || bytes_eq(d.driver.as_bytes(), trimmed_name_b))
                    {
                        bi_opt = Some(bi);
                        break;
                    }
                    bi += 1;
                }
                let Some(bi) = bi_opt else { return Err(ENOENT) };
                entry_from_builtin(&algs[bi], 1, true, algs[bi].rem)
            }
        };

        let mut st_g = self.state.lock_irqsave();
        let st = &mut *st_g;
        if !matches!(*st, AlgSocketRole::Unbound) {
            return Err(EINVAL);
        }
        let default_auth = spec.digest_or_auth;
        *st = AlgSocketRole::Bound {
            spec,
            key: Vec::new(),
            authenc_key: None,
            authsize: default_auth,
            has_key: false,
        };
        Ok(())
    }

    fn accept(&self, _nonblock: bool) -> Result<(crate::net::SocketHandle, Vec<u8>), i32> {
        let st = self.state.lock_irqsave();
        let req_role = match &*st {
            AlgSocketRole::Unbound => return Err(EINVAL),
            AlgSocketRole::Bound { spec, key, authenc_key, authsize, .. } => {
                inc_alg_refcnt(spec.name.as_str());
                AlgSocketRole::Request {
                    spec: clone_alg_entry(spec),
                    key: vec_from_slice(key.as_slice()),
                    authenc_key: clone_authenc_key(authenc_key),
                    authsize: *authsize,
                    op_enc: true,
                    iv: vec_zeroed(spec.ivsize as usize),
                    assoclen: 0,
                    input_buf: Vec::new(),
                    output_buf: None,
                    read_off: 0,
                    more: false,
                }
            }
            AlgSocketRole::Request { spec, key, authenc_key, authsize, input_buf, .. } => {
                if spec.kind != AlgKind::Shash {
                    return Err(EOPNOTSUPP);
                }
                inc_alg_refcnt(spec.name.as_str());
                AlgSocketRole::Request {
                    spec: clone_alg_entry(spec),
                    key: vec_from_slice(key.as_slice()),
                    authenc_key: clone_authenc_key(authenc_key),
                    authsize: *authsize,
                    op_enc: true,
                    iv: Vec::new(),
                    assoclen: 0,
                    input_buf: vec_from_slice(input_buf.as_slice()),
                    output_buf: None,
                    read_off: 0,
                    more: false,
                }
            }
        };
        let child = Arc::new(AfAlgSock {
            common: Common::new(),
            sock_type: self.sock_type,
            state: SpinLock::new(&CRYPTO_SOCK_CLASS, req_role),
        });
        Ok((crate::net::SocketHandle::AfAlg(child), Vec::new()))
    }

    fn setopt(&self, level: u32, name: u32, val: &[u8]) -> Result<(), i32> {
        if level != sec::SOL_ALG {
            return Err(ENOPROTOOPT);
        }
        let mut st_g = self.state.lock_irqsave();
        match &mut *st_g {
            AlgSocketRole::Bound { spec, key, authenc_key, authsize, has_key } => match name {
                sec::ALG_SET_KEY => {
                    match spec.op {
                        CipherOp::AuthencHmacSha256CbcAes => {
                            let parsed = sec::parse_authenc_key(val)?;
                            *authenc_key = Some(parsed);
                            *key = vec_from_slice(val);
                            *has_key = true;
                            Ok(())
                        }
                        CipherOp::AesEcb | CipherOp::AesCbc | CipherOp::AesCtr | CipherOp::AesGcm | CipherOp::AesCcm => {
                            if val.len() != 16 && val.len() != 24 && val.len() != 32 {
                                return Err(EINVAL);
                            }
                            *key = vec_from_slice(val);
                            *has_key = true;
                            Ok(())
                        }
                        CipherOp::ChaCha20 | CipherOp::ChaCha20Poly1305 => {
                            if val.len() != 32 { return Err(EINVAL); }
                            *key = vec_from_slice(val);
                            *has_key = true;
                            Ok(())
                        }
                        CipherOp::Salsa20 => {
                            if val.len() != 16 && val.len() != 32 { return Err(EINVAL); }
                            *key = vec_from_slice(val);
                            *has_key = true;
                            Ok(())
                        }
                        CipherOp::Hmac(_) => {
                            *key = vec_from_slice(val);
                            *has_key = true;
                            Ok(())
                        }
                        CipherOp::Hash(sec::HASH_ALG_CRC32C) => {
                            if val.len() != 4 { return Err(EINVAL); }
                            *key = vec_from_slice(val);
                            *has_key = true;
                            Ok(())
                        }
                        _ => Err(ENOPROTOOPT),
                    }
                }
                sec::ALG_SET_AEAD_AUTHSIZE => {
                    if spec.kind != AlgKind::Aead {
                        return Err(ENOPROTOOPT);
                    }
                    let sz = if val.len() >= 4 {
                        u32_from_le([val[0], val[1], val[2], val[3]])
                    } else {
                        return Err(EINVAL);
                    };
                    if sz == 0 || sz > spec.digest_or_auth {
                        return Err(EINVAL);
                    }
                    *authsize = sz;
                    Ok(())
                }
                sec::ALG_SET_DRBG_ENTROPY => {
                    let mut drbg_g = KERNEL_DRBG.lock_irqsave();
                    if let Some(d) = (&mut *drbg_g).as_mut() {
                        if d.v.len() != sec::DRBG_SEEDLEN || d.c.len() != sec::DRBG_SEEDLEN {
                            *d = sec::DrbgSha256::new(val);
                        } else {
                            d.reseed(val);
                        }
                    }
                    Ok(())
                }
                _ => Err(ENOPROTOOPT),
            },
            AlgSocketRole::Request { op_enc, iv, assoclen, spec, .. } => match name {
                sec::ALG_SET_OP => {
                    if val.len() < 4 { return Err(EINVAL); }
                    let op = u32_from_le([val[0], val[1], val[2], val[3]]);
                    *op_enc = match op {
                        sec::ALG_OP_ENCRYPT => true,
                        sec::ALG_OP_DECRYPT => false,
                        _ => return Err(EINVAL),
                    };
                    Ok(())
                }
                sec::ALG_SET_IV => {
                    if val.len() < 4 { return Err(EINVAL); }
                    let ivlen = u32_from_le([val[0], val[1], val[2], val[3]]) as usize;
                    if ivlen > 32 || val.len() < 4 + ivlen {
                        return Err(EINVAL);
                    }
                    *iv = vec_from_slice(&val[4..4 + ivlen]);
                    Ok(())
                }
                sec::ALG_SET_AEAD_ASSOCLEN => {
                    if spec.kind != AlgKind::Aead || val.len() < 4 { return Err(EINVAL); }
                    *assoclen = u32_from_le([val[0], val[1], val[2], val[3]]) as usize;
                    Ok(())
                }
                _ => Err(ENOPROTOOPT),
            },
            AlgSocketRole::Unbound => Err(ENOPROTOOPT),
        }
    }

    fn send(&self, data: &[u8], _to: Option<&[u8]>, flags: u32, _nb: bool, _r: Vec<Shared<File>>) -> Result<usize, i32> {
        let mut st_g = self.state.lock_irqsave();
        let AlgSocketRole::Request {
            spec,
            key,
            authenc_key,
            authsize,
            op_enc,
            iv,
            assoclen,
            input_buf,
            output_buf,
            read_off,
            more,
        } = &mut *st_g
        else {
            return Err(ENOTCONN);
        };
        if output_buf.is_some() && !*more {
            input_buf.clear();
            *output_buf = None;
            *read_off = 0;
        }
        vec_extend_from_slice(input_buf, data);
        *more = (flags & MSG_MORE) != 0;
        if !*more && output_buf.is_none() {
            crate::sysreg::dit_enter();
            let res = match spec.op {
                CipherOp::Hash(sec::HASH_ALG_SHA256) => Ok(hw_sha256(input_buf.as_slice())),
                CipherOp::Hash(hid) => sec::hash_compute(hid, key.as_slice(), input_buf.as_slice()),
                CipherOp::Hmac(sec::HASH_ALG_SHA256) => Ok(hw_hmac_sha256(key.as_slice(), input_buf.as_slice())),
                CipherOp::Hmac(hid) => sec::hmac_digest(hid, key.as_slice(), input_buf.as_slice()),
                CipherOp::AesEcb => hw_aes_ecb_crypt(key.as_slice(), *op_enc, input_buf.as_slice()),
                CipherOp::AesCbc => hw_aes_cbc_crypt(key.as_slice(), iv.as_slice(), *op_enc, input_buf.as_slice()),
                CipherOp::AesCtr => hw_aes_ctr_crypt(key.as_slice(), iv.as_slice(), input_buf.as_slice()),
                CipherOp::ChaCha20 => hw_chacha20_crypt(key.as_slice(), iv.as_slice(), input_buf.as_slice()),
                CipherOp::Salsa20 => sec::salsa20_crypt(key.as_slice(), iv.as_slice(), input_buf.as_slice()),
                CipherOp::AesGcm | CipherOp::AesCcm | CipherOp::ChaCha20Poly1305 | CipherOp::AuthencHmacSha256CbcAes => {
                    let alen = *assoclen;
                    if input_buf.len() < alen {
                        Err(EINVAL)
                    } else {
                        let inp = input_buf.as_slice();
                        let aad = &inp[..alen];
                        let body = &inp[alen..];
                        let a_sz = if *authsize > 1 { *authsize as usize } else { 1 };
                        let max_sz = spec.digest_or_auth as usize;
                        let tag_len = if a_sz < max_sz { a_sz } else { max_sz };
                        let pt_or_ct = match spec.op {
                            CipherOp::AesGcm => sec::aes_gcm_crypt(key.as_slice(), iv.as_slice(), aad, body, tag_len, *op_enc),
                            CipherOp::AesCcm => sec::aes_ccm_crypt(key.as_slice(), iv.as_slice(), aad, body, tag_len, *op_enc),
                            CipherOp::ChaCha20Poly1305 => sec::chacha20poly1305_crypt(key.as_slice(), iv.as_slice(), aad, body, *op_enc),
                            CipherOp::AuthencHmacSha256CbcAes => {
                                if let Some((ak, ek)) = authenc_key.as_ref() {
                                    sec::authenc_hmac_sha256_cbc_aes(ak.as_slice(), ek.as_slice(), iv.as_slice(), aad, body, tag_len, *op_enc)
                                } else {
                                    Err(ENOKEY)
                                }
                            }
                            _ => Err(EINVAL),
                        };
                        match pt_or_ct {
                            Ok(chunk) => {
                                let mut out = vec_zeroed(alen);
                                vec_extend_from_slice(&mut out, chunk.as_slice());
                                Ok(out)
                            }
                            Err(e) => Err(e),
                        }
                    }
                }
                CipherOp::DrbgSha256 => Ok(Vec::new()),
            };
            crate::sysreg::dit_exit();
            *read_off = 0;
            *output_buf = Some(res);
        }
        vfs::vops::drop_val(st_g);
        self.common.wake();
        Ok(data.len())
    }

    fn recv(&self, buf: &mut [u8], _flags: u32, _nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>), i32> {
        let need_exec = {
            let st = self.state.lock_irqsave();
            let AlgSocketRole::Request { spec, output_buf, more, .. } = &*st else {
                return Err(ENOTCONN);
            };
            if spec.kind == AlgKind::Rng {
                crate::sysreg::dit_enter();
                let mut drbg_g = KERNEL_DRBG.lock_irqsave();
                let drbg = &mut *drbg_g;
                if drbg.is_none() {
                    *drbg = Some(sec::DrbgSha256::new(b"avos-default-entropy"));
                }
                let rnd = match drbg.as_mut() {
                    Some(d) => {
                        if d.v.len() != sec::DRBG_SEEDLEN || d.c.len() != sec::DRBG_SEEDLEN {
                            *d = sec::DrbgSha256::new(b"avos-default-entropy");
                        }
                        d.generate(buf.len())
                    }
                    None => Vec::new(),
                };
                crate::sysreg::dit_exit();
                if rnd.len() == buf.len() {
                    slice_copy(buf, rnd.as_slice());
                } else {
                    let take = if rnd.len() < buf.len() { rnd.len() } else { buf.len() };
                    slice_copy(&mut buf[..take], &rnd.as_slice()[..take]);
                }
                return Ok((rnd.len(), rnd.len(), None, Vec::new()));
            }
            *more || output_buf.is_none()
        };
        if need_exec {
            let _ = self.send(&[], None, 0, false, Vec::new())?;
        }
        let mut st_g = self.state.lock_irqsave();
        let AlgSocketRole::Request { input_buf, output_buf, read_off, .. } = &mut *st_g else {
            return Err(ENOTCONN);
        };
        let res = match output_buf.as_ref() {
            Some(Ok(out)) => {
                if *read_off >= out.len() {
                    Ok((0, 0, None, Vec::new()))
                } else {
                    let rem = out.len() - *read_off;
                    let take = if rem < buf.len() { rem } else { buf.len() };
                    slice_copy(&mut buf[..take], &out.as_slice()[*read_off..*read_off + take]);
                    *read_off += take;
                    if *read_off >= out.len() {
                        input_buf.clear();
                    }
                    Ok((take, take, None, Vec::new()))
                }
            }
            Some(Err(e)) => {
                let err = *e;
                *output_buf = None;
                input_buf.clear();
                Err(err)
            }
            None => Ok((0, 0, None, Vec::new())),
        };
        res
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let st = self.state.lock_irqsave();
        let mut sa = vec_zeroed(88);
        {
            let sas = sa.as_mut_slice();
            slice_copy(&mut sas[0..2], &u16_to_le(sec::AF_ALG));
            match &*st {
                AlgSocketRole::Bound { spec, .. } | AlgSocketRole::Request { spec, .. } => {
                    let tb = spec.type_str.as_bytes();
                    let tl = if tb.len() < 13 { tb.len() } else { 13 };
                    slice_copy(&mut sas[2..2 + tl], &tb[..tl]);
                    let nb = spec.name.as_str().as_bytes();
                    let nl = if nb.len() < 63 { nb.len() } else { 63 };
                    slice_copy(&mut sas[24..24 + nl], &nb[..nl]);
                }
                AlgSocketRole::Unbound => {}
            }
        }
        Ok(sa)
    }

    fn poll(&self) -> u16 {
        let st = self.state.lock_irqsave();
        match &*st {
            AlgSocketRole::Request { spec, output_buf, read_off, .. } => {
                let mut ev = POLLOUT;
                if spec.kind == AlgKind::Rng {
                    ev |= POLLIN;
                } else if let Some(res) = output_buf {
                    match res {
                        Ok(out) if *read_off < out.len() => ev |= POLLIN,
                        Err(_) => ev |= POLLERR | POLLIN,
                        _ => {}
                    }
                }
                ev
            }
            _ => POLLOUT,
        }
    }

    fn release(&self) {
        let spec_name = {
            let st = self.state.lock_irqsave();
            match &*st {
                AlgSocketRole::Bound { spec, .. } | AlgSocketRole::Request { spec, .. } => {
                    Some(String::from(spec.name.as_str()))
                }
                AlgSocketRole::Unbound => None,
            }
        };
        if let Some(nm) = spec_name {
            let mut gg = CRYPTO_REG.lock_irqsave();
            let g = &mut *gg;
            let mut i: usize = 0;
            while i < g.algs.len()
                invariant 0 <= i <= g.algs@.len(),
                decreases g.algs@.len() - i,
            {
                if str_eq(g.algs[i].name.as_str(), nm.as_str()) {
                    g.algs[i].refcnt = g.algs[i].refcnt.saturating_sub(1);
                    break;
                }
                i += 1;
            }
        }
    }
}

} // verus!

core::arch::global_asm!(
    r#"
    .section .rodata, "a", @progbits
    .balign 16
.Lchacha_0123:
    .word   0, 1, 2, 3
    .balign 16
.Lsha256_k:
    .word   0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5
    .word   0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
    .word   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3
    .word   0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
    .word   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc
    .word   0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
    .word   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7
    .word   0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
    .word   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13
    .word   0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
    .word   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3
    .word   0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
    .word   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5
    .word   0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
    .word   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208
    .word   0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2

    .section .text, "ax", @progbits
    .arch_extension simd
    .arch_extension aes
    .arch_extension sha2

    // u32 __csum_partial_arm64(u32 init_sum, const u8 *data, size_t len)
    // Pure GPR 64-byte unrolled LDP + ADCS carry-chain Internet checksum.
    .balign 16
    .globl __csum_partial_arm64
__csum_partial_arm64:
    bti     c
    mov     x4, xzr
    cmp     x2, #64
    b.lo    .Lcsum_16
.Lcsum_64:
    ldp     x5, x6, [x1]
    ldp     x7, x8, [x1, #16]
    ldp     x9, x10, [x1, #32]
    ldp     x11, x12, [x1, #48]
    add     x1, x1, #64
    sub     x2, x2, #64
    adds    x4, x4, x5
    adcs    x4, x4, x6
    adcs    x4, x4, x7
    adcs    x4, x4, x8
    adcs    x4, x4, x9
    adcs    x4, x4, x10
    adcs    x4, x4, x11
    adcs    x4, x4, x12
    adcs    x4, x4, xzr
    adc     x4, x4, xzr
    cmp     x2, #64
    b.hs    .Lcsum_64
.Lcsum_16:
    cmp     x2, #16
    b.lo    .Lcsum_8
    ldp     x5, x6, [x1], #16
    sub     x2, x2, #16
    adds    x4, x4, x5
    adcs    x4, x4, x6
    adcs    x4, x4, xzr
    adc     x4, x4, xzr
    b       .Lcsum_16
.Lcsum_8:
    tbz     x2, #3, .Lcsum_4
    ldr     x5, [x1], #8
    adds    x4, x4, x5
    adcs    x4, x4, xzr
    adc     x4, x4, xzr
.Lcsum_4:
    tbz     x2, #2, .Lcsum_2
    ldr     w5, [x1], #4
    adds    x4, x4, x5
    adcs    x4, x4, xzr
    adc     x4, x4, xzr
.Lcsum_2:
    tbz     x2, #1, .Lcsum_1
    ldrh    w5, [x1], #2
    adds    x4, x4, x5
    adcs    x4, x4, xzr
    adc     x4, x4, xzr
.Lcsum_1:
    tbz     x2, #0, .Lcsum_fold
    ldrb    w5, [x1]
    adds    x4, x4, x5
    adcs    x4, x4, xzr
    adc     x4, x4, xzr
.Lcsum_fold:
    lsr     x5, x4, #32
    adds    w4, w4, w5
    adc     w4, w4, wzr
    lsr     w5, w4, #16
    and     w4, w4, #0xffff
    add     w4, w4, w5
    add     w4, w4, w4, lsr #16
    and     w4, w4, #0xffff
    rev16   w4, w4
    and     w4, w4, #0xffff
    adds    w0, w0, w4
    adc     w0, w0, wzr
    ret

    // void __aes_ce_block(const u32 *rk, u32 rounds, u32 enc, u8 *blk)
    // ARMv8 Crypto Extensions AES-128/192/256 encrypt/decrypt with IRQ-masked stack FP save/restore.
    .balign 16
    .globl __aes_ce_block
__aes_ce_block:
    bti     c
    mrs     x9, daif
    msr     daifset, #2
    sub     sp, sp, #48
    stp     q0, q1, [sp, #0]
    str     q2, [sp, #32]
    ldr     q0, [x3]
    cbz     w2, .Laes_dec
    sub     w4, w1, #1
.Laes_enc_loop:
    ldr     q1, [x0], #16
    rev32   v1.16b, v1.16b
    aese    v0.16b, v1.16b
    aesmc   v0.16b, v0.16b
    subs    w4, w4, #1
    b.ne    .Laes_enc_loop
    ldr     q1, [x0], #16
    rev32   v1.16b, v1.16b
    aese    v0.16b, v1.16b
    ldr     q1, [x0]
    rev32   v1.16b, v1.16b
    eor     v0.16b, v0.16b, v1.16b
    b       .Laes_done
.Laes_dec:
    movi    v2.16b, #0
    add     x0, x0, w1, uxtw #4
    ldr     q1, [x0]
    rev32   v1.16b, v1.16b
    aesd    v0.16b, v1.16b
    sub     w4, w1, #1
.Laes_dec_loop:
    sub     x0, x0, #16
    ldr     q1, [x0]
    rev32   v1.16b, v1.16b
    eor     v0.16b, v0.16b, v1.16b
    aesimc  v0.16b, v0.16b
    aesd    v0.16b, v2.16b
    subs    w4, w4, #1
    b.ne    .Laes_dec_loop
    sub     x0, x0, #16
    ldr     q1, [x0]
    rev32   v1.16b, v1.16b
    eor     v0.16b, v0.16b, v1.16b
.Laes_done:
    str     q0, [x3]
    ldr     q2, [sp, #32]
    ldp     q0, q1, [sp, #0]
    add     sp, sp, #48
    msr     daif, x9
    ret

    .macro sha256_4r wreg
        ldr     q9, [x5], #16
        add     v8.4s, \wreg\().4s, v9.4s
        mov     v2.16b, v0.16b
        sha256h q0, q1, v8.4s
        sha256h2 q1, q2, v8.4s
    .endm

    // void __sha256_ce_blocks(u32 *state8, const u8 *data, size_t nblocks)
    // ARMv8 Crypto Extensions SHA-256 block compression with IRQ-masked stack FP save/restore.
    .balign 16
    .globl __sha256_ce_blocks
__sha256_ce_blocks:
    bti     c
    cbz     x2, .Lsha256_ret
    mrs     x9, daif
    msr     daifset, #2
    sub     sp, sp, #192
    stp     q0, q1, [sp, #0]
    stp     q2, q3, [sp, #32]
    stp     q4, q5, [sp, #64]
    stp     q6, q7, [sp, #96]
    stp     q8, q9, [sp, #128]
    stp     q10, q11, [sp, #160]
    ld1     {{v0.4s, v1.4s}}, [x0]
    adrp    x4, .Lsha256_k
    add     x4, x4, :lo12:.Lsha256_k
.Lsha256_blk:
    mov     v10.16b, v0.16b
    mov     v11.16b, v1.16b
    ld1     {{v4.16b, v5.16b, v6.16b, v7.16b}}, [x1], #64
    rev32   v4.16b, v4.16b
    rev32   v5.16b, v5.16b
    rev32   v6.16b, v6.16b
    rev32   v7.16b, v7.16b
    mov     x5, x4
    mov     w6, #3
.Lsha256_sched_loop:
    sha256_4r v4
    sha256su0 v4.4s, v5.4s
    sha256su1 v4.4s, v6.4s, v7.4s
    sha256_4r v5
    sha256su0 v5.4s, v6.4s
    sha256su1 v5.4s, v7.4s, v4.4s
    sha256_4r v6
    sha256su0 v6.4s, v7.4s
    sha256su1 v6.4s, v4.4s, v5.4s
    sha256_4r v7
    sha256su0 v7.4s, v4.4s
    sha256su1 v7.4s, v5.4s, v6.4s
    subs    w6, w6, #1
    b.ne    .Lsha256_sched_loop
    sha256_4r v4
    sha256_4r v5
    sha256_4r v6
    sha256_4r v7
    add     v0.4s, v0.4s, v10.4s
    add     v1.4s, v1.4s, v11.4s
    subs    x2, x2, #1
    b.ne    .Lsha256_blk
    st1     {{v0.4s, v1.4s}}, [x0]
    ldp     q10, q11, [sp, #160]
    ldp     q8, q9, [sp, #128]
    ldp     q6, q7, [sp, #96]
    ldp     q4, q5, [sp, #64]
    ldp     q2, q3, [sp, #32]
    ldp     q0, q1, [sp, #0]
    add     sp, sp, #192
    msr     daif, x9
.Lsha256_ret:
    ret

    .macro cc_qr a, b, c, d
        add     v\a\().4s, v\a\().4s, v\b\().4s
        eor     v\d\().16b, v\d\().16b, v\a\().16b
        rev32   v\d\().8h, v\d\().8h
        add     v\c\().4s, v\c\().4s, v\d\().4s
        eor     v\b\().16b, v\b\().16b, v\c\().16b
        ushr    v16.4s, v\b\().4s, #20
        sli     v16.4s, v\b\().4s, #12
        mov     v\b\().16b, v16.16b
        add     v\a\().4s, v\a\().4s, v\b\().4s
        eor     v\d\().16b, v\d\().16b, v\a\().16b
        ushr    v16.4s, v\d\().4s, #24
        sli     v16.4s, v\d\().4s, #8
        mov     v\d\().16b, v16.16b
        add     v\c\().4s, v\c\().4s, v\d\().4s
        eor     v\b\().16b, v\b\().16b, v\c\().16b
        ushr    v16.4s, v\b\().4s, #25
        sli     v16.4s, v\b\().4s, #7
        mov     v\b\().16b, v16.16b
    .endm

    .macro cc_store4 a, b, c, d, off
        trn1    v16.4s, v\a\().4s, v\b\().4s
        trn2    v17.4s, v\a\().4s, v\b\().4s
        trn1    v\a\().4s, v\c\().4s, v\d\().4s
        trn2    v\b\().4s, v\c\().4s, v\d\().4s
        trn1    v\c\().2d, v16.2d, v\a\().2d
        trn1    v\d\().2d, v17.2d, v\b\().2d
        str     q\c, [x1, #(0 + \off)]
        str     q\d, [x1, #(64 + \off)]
        trn2    v\c\().2d, v16.2d, v\a\().2d
        trn2    v\d\().2d, v17.2d, v\b\().2d
        str     q\c, [x1, #(128 + \off)]
        str     q\d, [x1, #(192 + \off)]
    .endm

    // void __chacha20_neon_4x(const u32 *state16, u8 *out256)
    // 4-block parallel NEON ChaCha20 (counters s[12]+0..3) with IRQ-masked stack FP save/restore.
    .balign 16
    .globl __chacha20_neon_4x
__chacha20_neon_4x:
    bti     c
    mrs     x9, daif
    msr     daifset, #2
    sub     sp, sp, #288
    stp     q0, q1, [sp, #0]
    stp     q2, q3, [sp, #32]
    stp     q4, q5, [sp, #64]
    stp     q6, q7, [sp, #96]
    stp     q8, q9, [sp, #128]
    stp     q10, q11, [sp, #160]
    stp     q12, q13, [sp, #192]
    stp     q14, q15, [sp, #224]
    stp     q16, q17, [sp, #256]
    mov     x3, x0
    ld1r    {{v0.4s}}, [x3], #4
    ld1r    {{v1.4s}}, [x3], #4
    ld1r    {{v2.4s}}, [x3], #4
    ld1r    {{v3.4s}}, [x3], #4
    ld1r    {{v4.4s}}, [x3], #4
    ld1r    {{v5.4s}}, [x3], #4
    ld1r    {{v6.4s}}, [x3], #4
    ld1r    {{v7.4s}}, [x3], #4
    ld1r    {{v8.4s}}, [x3], #4
    ld1r    {{v9.4s}}, [x3], #4
    ld1r    {{v10.4s}}, [x3], #4
    ld1r    {{v11.4s}}, [x3], #4
    ld1r    {{v12.4s}}, [x3], #4
    ld1r    {{v13.4s}}, [x3], #4
    ld1r    {{v14.4s}}, [x3], #4
    ld1r    {{v15.4s}}, [x3], #4
    adrp    x4, .Lchacha_0123
    ldr     q17, [x4, :lo12:.Lchacha_0123]
    add     v12.4s, v12.4s, v17.4s
    mov     w4, #10
.Lcc4_round:
    cc_qr 0, 4, 8, 12
    cc_qr 1, 5, 9, 13
    cc_qr 2, 6, 10, 14
    cc_qr 3, 7, 11, 15
    cc_qr 0, 5, 10, 15
    cc_qr 1, 6, 11, 12
    cc_qr 2, 7, 8, 13
    cc_qr 3, 4, 9, 14
    subs    w4, w4, #1
    b.ne    .Lcc4_round
    mov     x3, x0
    ld1r    {{v16.4s}}, [x3], #4
    add     v0.4s, v0.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v1.4s, v1.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v2.4s, v2.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v3.4s, v3.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v4.4s, v4.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v5.4s, v5.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v6.4s, v6.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v7.4s, v7.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v8.4s, v8.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v9.4s, v9.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v10.4s, v10.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v11.4s, v11.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v16.4s, v16.4s, v17.4s
    add     v12.4s, v12.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v13.4s, v13.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v14.4s, v14.4s, v16.4s
    ld1r    {{v16.4s}}, [x3], #4
    add     v15.4s, v15.4s, v16.4s
    cc_store4 0, 1, 2, 3, 0
    cc_store4 4, 5, 6, 7, 16
    cc_store4 8, 9, 10, 11, 32
    cc_store4 12, 13, 14, 15, 48
    ldp     q16, q17, [sp, #256]
    ldp     q14, q15, [sp, #224]
    ldp     q12, q13, [sp, #192]
    ldp     q10, q11, [sp, #160]
    ldp     q8, q9, [sp, #128]
    ldp     q6, q7, [sp, #96]
    ldp     q4, q5, [sp, #64]
    ldp     q2, q3, [sp, #32]
    ldp     q0, q1, [sp, #0]
    add     sp, sp, #288
    msr     daif, x9
    ret
"#
);
