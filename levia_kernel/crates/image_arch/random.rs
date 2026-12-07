// SPDX-License-Identifier: Apache-2.0
//! Randomness for getrandom(2), /dev/urandom and AT_RANDOM: ChaCha20 keyed
//! from the counter, the RTC and timing jitter at boot, reseeded from jitter
//! on every call. Compare drivers/char/random.c's ChaCha-based CRNG. There is
//! no hardware entropy source wired in yet (virtio-rng is M8); until there
//! is, this is unpredictable to a guest program, not to someone who can
//! replay the boot.
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, OnceSlot};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const ENTROPY_POOL_BITS_MAX: usize = 256;
pub const CHACHA_KEY_BYTES: usize = 32;
pub const CHACHA_BLOCK_BYTES: usize = 64;

pub const CHACHA_SIGMA0: u32 = 0x6170_7865;
pub const CHACHA_SIGMA1: u32 = 0x3320_646e;
pub const CHACHA_SIGMA2: u32 = 0x7962_2d32;
pub const CHACHA_SIGMA3: u32 = 0x6b20_6574;

pub fn clamp_entropy_bits(bits: usize) -> (clamped: usize)
    ensures
        clamped <= ENTROPY_POOL_BITS_MAX,
        bits <= ENTROPY_POOL_BITS_MAX ==> clamped == bits,
        bits > ENTROPY_POOL_BITS_MAX ==> clamped == ENTROPY_POOL_BITS_MAX,
{
    if bits > ENTROPY_POOL_BITS_MAX {
        ENTROPY_POOL_BITS_MAX
    } else {
        bits
    }
}

pub fn add_entropy_bits(cur_bits: usize, delta_bits: usize) -> (next_bits: usize)
    ensures
        next_bits <= ENTROPY_POOL_BITS_MAX,
        cur_bits <= ENTROPY_POOL_BITS_MAX ==> next_bits >= cur_bits,
{
    clamp_entropy_bits(cur_bits.saturating_add(delta_bits))
}

pub fn entropy_ready(bits: usize) -> (ready: bool)
    ensures
        ready <==> bits >= 128usize,
{
    bits >= 128
}

#[inline(always)]
pub fn rotl32(x: u32, n: u32) -> (r: u32)
    requires
        1u32 <= n && n < 32u32,
    ensures
        r == ((x << n) | (x >> (32u32 - n) as u32)),
{
    (x << n) | (x >> (32 - n))
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn qr_words(a0: u32, b0: u32, c0: u32, d0: u32) -> (res: (u32, u32, u32, u32)) {
    let mut a = a0.wrapping_add(b0);
    let mut d = rotl32(d0 ^ a, 16);
    let mut c = c0.wrapping_add(d);
    let mut b = rotl32(b0 ^ c, 12);
    a = a.wrapping_add(b);
    d = rotl32(d ^ a, 8);
    c = c.wrapping_add(d);
    b = rotl32(b ^ c, 7);
    (a, b, c, d)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn qr(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize)
    requires
        a < 16usize && b < 16usize && c < 16usize && d < 16usize,
        a != b && a != c && a != d && b != c && b != d && c != d,
{
    let (na, nb, nc, nd) = qr_words(s[a], s[b], s[c], s[d]);
    s[a] = na;
    s[b] = nb;
    s[c] = nc;
    s[d] = nd;
}

pub fn chacha_init_state(seed: &[u64; 4]) -> (state: [u32; 16])
    ensures
        state[0] == CHACHA_SIGMA0,
        state[1] == CHACHA_SIGMA1,
        state[2] == CHACHA_SIGMA2,
        state[3] == CHACHA_SIGMA3,
        state[4] == seed[0] as u32,
        state[5] == (seed[0] >> 32u64) as u32,
        state[11] == (seed[3] >> 32u64) as u32,
        state[12] == 0u32 && state[13] == 0u32 && state[14] == 0u32 && state[15] == 0u32,
{
    [
        CHACHA_SIGMA0,
        CHACHA_SIGMA1,
        CHACHA_SIGMA2,
        CHACHA_SIGMA3,
        seed[0] as u32,
        (seed[0] >> 32) as u32,
        seed[1] as u32,
        (seed[1] >> 32) as u32,
        seed[2] as u32,
        (seed[2] >> 32) as u32,
        seed[3] as u32,
        (seed[3] >> 32) as u32,
        0,
        0,
        0,
        0,
    ]
}

pub fn mix_counter_nonce(state: &mut [u32; 16], jitter: u64, counter: u64)
    ensures
        final(state)[14] == counter as u32,
        final(state)[15] == (counter >> 32u64) as u32,
{
    state[12] ^= jitter as u32;
    state[13] ^= (jitter >> 32) as u32;
    state[14] = counter as u32;
    state[15] = (counter >> 32) as u32;
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn block(input: &[u32; 16]) -> (out: [u32; 16]) {
    let mut x0 = input[0];
    let mut x1 = input[1];
    let mut x2 = input[2];
    let mut x3 = input[3];
    let mut x4 = input[4];
    let mut x5 = input[5];
    let mut x6 = input[6];
    let mut x7 = input[7];
    let mut x8 = input[8];
    let mut x9 = input[9];
    let mut x10 = input[10];
    let mut x11 = input[11];
    let mut x12 = input[12];
    let mut x13 = input[13];
    let mut x14 = input[14];
    let mut x15 = input[15];
    let mut round: usize = 0;
    while round < 10
        invariant
            0 <= round <= 10,
        decreases 10 - round,
    {
        let (a, b, c, d) = qr_words(x0, x4, x8, x12);
        x0 = a; x4 = b; x8 = c; x12 = d;
        let (a, b, c, d) = qr_words(x1, x5, x9, x13);
        x1 = a; x5 = b; x9 = c; x13 = d;
        let (a, b, c, d) = qr_words(x2, x6, x10, x14);
        x2 = a; x6 = b; x10 = c; x14 = d;
        let (a, b, c, d) = qr_words(x3, x7, x11, x15);
        x3 = a; x7 = b; x11 = c; x15 = d;
        let (a, b, c, d) = qr_words(x0, x5, x10, x15);
        x0 = a; x5 = b; x10 = c; x15 = d;
        let (a, b, c, d) = qr_words(x1, x6, x11, x12);
        x1 = a; x6 = b; x11 = c; x12 = d;
        let (a, b, c, d) = qr_words(x2, x7, x8, x13);
        x2 = a; x7 = b; x8 = c; x13 = d;
        let (a, b, c, d) = qr_words(x3, x4, x9, x14);
        x3 = a; x4 = b; x9 = c; x14 = d;
        round += 1;
    }
    [
        x0.wrapping_add(input[0]),
        x1.wrapping_add(input[1]),
        x2.wrapping_add(input[2]),
        x3.wrapping_add(input[3]),
        x4.wrapping_add(input[4]),
        x5.wrapping_add(input[5]),
        x6.wrapping_add(input[6]),
        x7.wrapping_add(input[7]),
        x8.wrapping_add(input[8]),
        x9.wrapping_add(input[9]),
        x10.wrapping_add(input[10]),
        x11.wrapping_add(input[11]),
        x12.wrapping_add(input[12]),
        x13.wrapping_add(input[13]),
        x14.wrapping_add(input[14]),
        x15.wrapping_add(input[15]),
    ]
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn u32_to_le_bytes(w: u32) -> (bytes: [u8; 4])
    ensures
        bytes[0] == (w & 0xffu32) as u8,
        bytes[1] == ((w >> 8u32) & 0xffu32) as u8,
        bytes[2] == ((w >> 16u32) & 0xffu32) as u8,
        bytes[3] == ((w >> 24u32) & 0xffu32) as u8,
{
    vfs::vops::u32_to_le(w)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn write_block_bytes(out: &mut [u8], done0: usize, b: &[u32; 16]) -> (done: usize)
    requires
        done0 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        done0 <= done && done <= old(out)@.len(),
        done - done0 <= CHACHA_BLOCK_BYTES,
        done0 < old(out)@.len() ==> done > done0,
{
    let mut done = done0;
    let olen = out.len();
    let mut wi: usize = 0;
    while wi < 16
        invariant
            0 <= wi <= 16,
            out@.len() == old(out)@.len(),
            olen == out@.len(),
            done0 <= done && done <= out@.len(),
            done - done0 <= wi * 4usize,
            (done0 < out@.len() && wi > 0usize) ==> done > done0,
        decreases 16 - wi,
    {
        let bytes = u32_to_le_bytes(b[wi]);
        if olen - done >= 4 {
            out[done] = bytes[0];
            out[done + 1] = bytes[1];
            out[done + 2] = bytes[2];
            out[done + 3] = bytes[3];
            done += 4;
        } else {
            let mut bi: usize = 0;
            while bi < 4
                invariant
                    0 <= bi <= 4,
                    wi < 16usize,
                    out@.len() == old(out)@.len(),
                    olen == out@.len(),
                    done0 <= done && done <= out@.len(),
                    done - done0 <= wi * 4usize + bi,
                    (done0 < out@.len() && (wi > 0usize || bi > 0usize)) ==> done > done0,
                decreases 4 - bi,
            {
                if done < olen {
                    out[done] = bytes[bi];
                    done += 1;
                }
                bi += 1;
            }
        }
        wi += 1;
    }
    done
}

struct CrngSlot {
    state: [u32; 16],
    ctr: u64,
    gen: u64,
    buf: [u8; 256],
    pos: usize,
}

exec static RNG_CLASS: LockClass = LockClass::new("crng");
exec static PERCPU_RNG_CLASS: LockClass = LockClass::new("crng_pcp");
exec static STATE: SpinLock<([u32; 16], u64)> = SpinLock::new(&RNG_CLASS, ([0; 16], 0));
exec static RESEED_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
exec static PERCPU_CRNG: crate::percpu::PerCpu<SpinLock<CrngSlot>> =
    crate::percpu::PerCpu::new(
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
        SpinLock::new(&PERCPU_RNG_CLASS, CrngSlot { state: [0; 16], ctr: 0, gen: 0, buf: [0u8; 256], pos: 256 }),
    );
exec static MIX: AtomicU64Cell = AtomicU64Cell::new(0x6a09_e667_f3bc_c908);
pub exec static IRQ_JITTER: AtomicU64Cell = AtomicU64Cell::new(0);
exec static ENTROPY_CNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static HW_SEEDED: AtomicBoolCell = AtomicBoolCell::new(false);

pub fn hw_seeded() -> bool {
    HW_SEEDED.load()
}

pub fn entropy_bits() -> u32 {
    ENTROPY_CNT.load()
}

pub fn clear_entropy_pool() {
    ENTROPY_CNT.store(0);
    HW_SEEDED.store(false);
    {
        let mut st = STATE.lock_irqsave();
        st.1 = 0;
    }
    let _ = RESEED_GEN.fetch_add(1);
}

#[verifier::truncate]
pub fn add_entropy(bytes: &[u8], bits: u32) {
    let irq_j = IRQ_JITTER.swap(0);
    let m = MIX.fetch_add(0x9e37_79b9_7f4a_7c15);
    let rot = (m << 17u64) | (m >> 47u64);
    let jitter = crate::clock::counter() ^ irq_j ^ rot;
    {
        let mut st = STATE.lock_irqsave();
        if st.1 == 0 {
            let seed = [crate::clock::counter(), crate::rtc::real_seconds(), crate::sysreg::read_midr(), jitter];
            st.0 = chacha_init_state(&seed);
        }
        let j_lo = (irq_j & 0xffff_ffffu64) as u32;
        let j_hi = ((irq_j >> 32u64) & 0xffff_ffffu64) as u32;
        st.0[14] ^= j_lo;
        st.0[15] ^= j_hi;
        let blen = bytes.len();
        if blen > 0 {
            let mut off = 0usize;
            while off < blen
                invariant
                    blen == bytes@.len(),
                    off <= blen,
                decreases blen - off,
            {
                let mut wi: usize = 0;
                while wi < 8
                    invariant
                        0 <= wi <= 8,
                        blen == bytes@.len(),
                        off <= blen,
                    decreases 8 - wi,
                {
                    let offset = wi * 4usize;
                    if offset >= blen - off {
                        break;
                    }
                    let start = off + offset;
                    let rem = blen - start;
                    let take = if rem < 4 { rem } else { 4 };
                    let mut acc: u32 = 0;
                    let mut bi: usize = 0;
                    let mut idx: usize = start;
                    while bi < take
                        invariant
                            0 <= bi <= take <= 4,
                            blen == bytes@.len(),
                            idx == start + bi,
                            start + take <= blen,
                        decreases take - bi,
                    {
                        acc = acc | ((bytes[idx] as u32) << ((bi * 8usize) as u32));
                        idx += 1;
                        bi += 1;
                    }
                    st.0[4 + wi] ^= acc;
                    wi += 1;
                }
                let nxt = st.1.wrapping_add(1);
                st.1 = if nxt == 0 { 1 } else { nxt };
                let ctr = st.1;
                mix_counter_nonce(&mut st.0, jitter, ctr);
                let k = block(&st.0);
                let mut i: usize = 0;
                while i < 8
                    invariant
                        0 <= i <= 8,
                    decreases 8 - i,
                {
                    st.0[4 + i] = k[i];
                    i += 1;
                }
                if blen - off <= 32 {
                    break;
                }
                off += 32;
            }
        } else {
            let nxt = st.1.wrapping_add(1);
            st.1 = if nxt == 0 { 1 } else { nxt };
            let ctr = st.1;
            mix_counter_nonce(&mut st.0, jitter, ctr);
            let k = block(&st.0);
            let mut i: usize = 0;
            while i < 8
                invariant
                    0 <= i <= 8,
                decreases 8 - i,
            {
                st.0[4 + i] = k[i];
                i += 1;
            }
        }
    }
    if bits > 0 {
        let cur = ENTROPY_CNT.load() as usize;
        let next = clamp_entropy_bits(cur.saturating_add(bits as usize)) as u32;
        ENTROPY_CNT.store(next);
        if next >= 128 {
            HW_SEEDED.store(true);
        }
    }
    let _ = RESEED_GEN.fetch_add(1);
}

pub fn mix_entropy(bytes: &[u8]) {
    if bytes.is_empty() {
        return;
    }
    let len32 = if bytes.len() > u32::MAX as usize {
        u32::MAX
    } else {
        bytes.len() as u32
    };
    let bits = len32.saturating_mul(8);
    add_entropy(bytes, bits);
}

#[verifier::truncate]
fn reseed_local_from_global(cpu_id: u64, jitter: u64) -> ([u32; 16], u64) {
    let mut st = STATE.lock_irqsave();
    if st.1 == 0 {
        let seed = [crate::clock::counter(), crate::rtc::real_seconds(), crate::sysreg::read_midr(), jitter];
        st.0 = chacha_init_state(&seed);
    }
    st.1 = st.1.wrapping_add(1);
    let ctr = st.1;
    mix_counter_nonce(&mut st.0, jitter ^ cpu_id.wrapping_mul(0x9e37_79b9_7f4a_7c15), ctr);
    let b = block(&st.0);
    let mut i: usize = 0;
    while i < 8
        invariant 0 <= i <= 8,
        decreases 8 - i,
    {
        st.0[4 + i] = b[i];
        i += 1;
    }
    let local_state = [
        CHACHA_SIGMA0,
        CHACHA_SIGMA1,
        CHACHA_SIGMA2,
        CHACHA_SIGMA3,
        b[8], b[9], b[10], b[11],
        b[12], b[13], b[14], b[15],
        0, 0, ctr as u32, (ctr >> 32) as u32,
    ];
    (local_state, 1)
}

/// Optional 4-block NEON ChaCha20 accelerator hook (installed after `enable_fp()`).
pub trait ChaCha4xHook: Sync {
    fn block4x(&self, state: &[u32; 16], out: &mut [u8; 256]);
}

exec static CHACHA4X_HOOK: OnceSlot<Option<&'static dyn ChaCha4xHook>> = OnceSlot::new(None);

pub fn set_chacha4x_hook<H: ChaCha4xHook + 'static>(h: &'static H) {
    CHACHA4X_HOOK.set(Some(h));
}

#[verifier::truncate]
pub fn fill(out: &mut [u8]) {
    if out.is_empty() {
        return;
    }
    let gen = RESEED_GEN.load_relaxed();
    let olen = out.len();
    let mut b0: [u32; 16] = [0u32; 16];
    let mut ctr: u64 = 0;
    let mut need_reseed = false;
    let mut served = false;
    let mut dit_active = false;
    let mut jitter_opt: Option<u64> = None;
    {
        let irq = crate::sysreg::irq_save();
        let mut pcp = PERCPU_CRNG.this().lock_raw_inv();
        {
            let st = pcp.borrow_mut();
            if st.gen != gen || st.ctr == 0 {
                need_reseed = true;
            } else if olen <= 224usize && st.pos <= 256usize && (256usize - st.pos) >= olen {
                let spos = st.pos;
                #[cfg(not(verus_keep_ghost))]
                {
                    let end = spos + olen;
                    out.copy_from_slice(&st.buf[spos..end]);
                    st.buf[spos..end].fill(0);
                }
                #[cfg(verus_keep_ghost)]
                {
                    let mut bi: usize = 0;
                    while bi < olen
                        invariant
                            0 <= bi <= olen == out@.len(),
                            spos + olen <= 256usize,
                        decreases olen - bi,
                    {
                        let idx = spos + bi;
                        out[bi] = st.buf[idx];
                        st.buf[idx] = 0u8;
                        bi += 1;
                    }
                }
                st.pos = spos + olen;
                served = true;
            } else {
                let irq_j = if IRQ_JITTER.load_relaxed() != 0 {
                    IRQ_JITTER.swap(0)
                } else {
                    0
                };
                let jitter = crate::clock::counter() ^ irq_j;
                jitter_opt = Some(jitter);
                crate::sysreg::dit_enter();
                dit_active = true;
                if olen <= 224usize {
                    if let Some(h) = CHACHA4X_HOOK.get() {
                        st.ctr = st.ctr.wrapping_add(1);
                        if irq_j != 0 {
                            st.state[14] ^= irq_j as u32;
                            st.state[15] ^= (irq_j >> 32u64) as u32;
                        }
                        mix_counter_nonce(&mut st.state, jitter, st.ctr);
                        h.block4x(&st.state, &mut st.buf);
                        let mut wi: usize = 0;
                        while wi < 8usize
                            invariant 0 <= wi <= 8usize,
                            decreases 8usize - wi,
                        {
                            let bo = wi * 4usize;
                            st.state[4usize + wi] = (st.buf[bo] as u32)
                                | ((st.buf[bo + 1usize] as u32) << 8u32)
                                | ((st.buf[bo + 2usize] as u32) << 16u32)
                                | ((st.buf[bo + 3usize] as u32) << 24u32);
                            st.buf[bo] = 0u8;
                            st.buf[bo + 1usize] = 0u8;
                            st.buf[bo + 2usize] = 0u8;
                            st.buf[bo + 3usize] = 0u8;
                            wi += 1;
                        }
                        #[cfg(not(verus_keep_ghost))]
                        {
                            let end = 32usize + olen;
                            out.copy_from_slice(&st.buf[32..end]);
                            st.buf[32..end].fill(0);
                        }
                        #[cfg(verus_keep_ghost)]
                        {
                            let mut bi: usize = 0;
                            while bi < olen
                                invariant
                                    0 <= bi <= olen <= 224usize,
                                    olen == out@.len(),
                                decreases olen - bi,
                            {
                                let idx = 32usize + bi;
                                out[bi] = st.buf[idx];
                                st.buf[idx] = 0u8;
                                bi += 1;
                            }
                        }
                        st.pos = 32usize + olen;
                        served = true;
                    }
                }
                if !served {
                    st.ctr = st.ctr.wrapping_add(1);
                    ctr = st.ctr;
                    if irq_j != 0 {
                        st.state[14] ^= irq_j as u32;
                        st.state[15] ^= (irq_j >> 32u64) as u32;
                    }
                    mix_counter_nonce(&mut st.state, jitter, ctr);
                    b0 = block(&st.state);
                    // Fast key erasure: replace per-CPU key immediately with first 32 bytes.
                    st.state[4] = b0[0];
                    st.state[5] = b0[1];
                    st.state[6] = b0[2];
                    st.state[7] = b0[3];
                    st.state[8] = b0[4];
                    st.state[9] = b0[5];
                    st.state[10] = b0[6];
                    st.state[11] = b0[7];
                    st.pos = 256usize;
                }
            }
        }
        pcp.unlock();
        crate::sysreg::irq_restore(irq);
    }
    if served {
        if dit_active {
            crate::sysreg::dit_exit();
        }
        return;
    }
    if !dit_active {
        crate::sysreg::dit_enter();
    }
    let jitter = match jitter_opt {
        Some(j) => j,
        None => {
            let irq_j = if IRQ_JITTER.load_relaxed() != 0 {
                IRQ_JITTER.swap(0)
            } else {
                0
            };
            crate::clock::counter() ^ irq_j
        }
    };
    if need_reseed {
        let cpu_id = crate::percpu::this_cpu() as u64;
        let (mut fresh_st, fresh_ctr) = reseed_local_from_global(cpu_id, jitter);
        ctr = fresh_ctr.wrapping_add(1);
        mix_counter_nonce(&mut fresh_st, jitter, ctr);
        b0 = block(&fresh_st);
        fresh_st[4] = b0[0];
        fresh_st[5] = b0[1];
        fresh_st[6] = b0[2];
        fresh_st[7] = b0[3];
        fresh_st[8] = b0[4];
        fresh_st[9] = b0[5];
        fresh_st[10] = b0[6];
        fresh_st[11] = b0[7];
        let irq = crate::sysreg::irq_save();
        let mut pcp = PERCPU_CRNG.this().lock_raw_inv();
        {
            let st = pcp.borrow_mut();
            st.state = fresh_st;
            st.ctr = ctr;
            st.gen = gen;
            st.pos = 256usize;
        }
        pcp.unlock();
        crate::sysreg::irq_restore(irq);
    }
    // Linux `crng_make_state` semantics: for <=32 bytes return b0[8..16] directly
    // (1 ChaCha20 block total); for >32 bytes key a local ChaCha20 state with b0[8..16]
    // and stream 64-byte blocks outside the lock with IRQs enabled.
    if olen <= 32 {
        let mut done: usize = 0;
        let mut wi: usize = 8;
        while wi < 16 && done < olen
            invariant
                8 <= wi <= 16,
                0 <= done <= olen == out@.len(),
            decreases 16 - wi,
        {
            let bytes = u32_to_le_bytes(b0[wi]);
            if olen - done >= 4 {
                out[done] = bytes[0];
                out[done + 1] = bytes[1];
                out[done + 2] = bytes[2];
                out[done + 3] = bytes[3];
                done += 4;
            } else {
                let mut bi: usize = 0;
                while bi < 4
                    invariant
                        0 <= bi <= 4,
                        0 <= done <= olen == out@.len(),
                    decreases 4 - bi,
                {
                    if done < olen {
                        out[done] = bytes[bi];
                        done += 1;
                    }
                    bi += 1;
                }
            }
            wi += 1;
        }
        crate::sysreg::dit_exit();
        return;
    }
    let mut tmp = [
        CHACHA_SIGMA0,
        CHACHA_SIGMA1,
        CHACHA_SIGMA2,
        CHACHA_SIGMA3,
        b0[8], b0[9], b0[10], b0[11],
        b0[12], b0[13], b0[14], b0[15],
        0, 0, ctr as u32, (ctr >> 32u64) as u32,
    ];
    let mut done: usize = 0;
    if olen >= 256 {
        if let Some(h) = CHACHA4X_HOOK.get() {
            let mut buf256 = [0u8; 256];
            while olen - done >= 256
                invariant
                    done <= out@.len(),
                    olen == out@.len(),
                decreases olen - done,
            {
                tmp[12] = tmp[12].wrapping_add(1);
                h.block4x(&tmp, &mut buf256);
                let mut bi: usize = 0;
                while bi < 256
                    invariant
                        0 <= bi <= 256,
                        done + 256 <= out@.len(),
                        olen == out@.len(),
                    decreases 256 - bi,
                {
                    out[done + bi] = buf256[bi];
                    bi += 1;
                }
                tmp[12] = tmp[12].wrapping_add(3);
                done += 256;
            }
        }
    }
    while done < olen
        invariant
            done <= out@.len(),
            olen == out@.len(),
        decreases olen - done,
    {
        tmp[12] = tmp[12].wrapping_add(1);
        let b = block(&tmp);
        done = write_block_bytes(out, done, &b);
    }
    crate::sysreg::dit_exit();
}

} // verus!
