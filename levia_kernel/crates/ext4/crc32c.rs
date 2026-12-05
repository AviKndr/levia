// SPDX-License-Identifier: Apache-2.0 OR MIT
//! CRC-32C (Castagnoli), the raw update ext4 uses: `crc32c(crc, p, len)` with
//! no inversion on the way in or out -- ext4 passes ~0 as the first seed
//! itself and stores the result as-is (fs/ext4/ext4.h, `ext4_chksum`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const POLY: u32 = 0x82f6_3b78; // reflected 0x1EDC6F41

pub open spec fn spec_crc32c_poly_step(c: u32) -> u32 {
    if (c & 1u32) != 0 { (c >> 1u32) ^ POLY } else { c >> 1u32 }
}

pub open spec fn spec_crc32c_poly_steps(c: u32, steps: nat) -> u32
    decreases steps,
{
    if steps == 0 {
        c
    } else {
        spec_crc32c_poly_step(spec_crc32c_poly_steps(c, (steps - 1) as nat))
    }
}

pub open spec fn spec_crc32c_poly_byte(b: u8) -> u32 {
    spec_crc32c_poly_steps(b as u32, 8nat)
}

pub const fn table() -> (t: [u32; 256])
    ensures
        forall|j: int| 0 <= j < 256 ==> #[trigger] t[j] == spec_crc32c_poly_byte(j as u8),
{
    let mut t = [0u32; 256];
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            forall|j: int| 0 <= j < i ==> #[trigger] t[j] == spec_crc32c_poly_byte(j as u8),
        decreases 256 - i,
    {
        let mut c = i as u32;
        let mut k: usize = 0;
        while k < 8
            invariant
                0 <= i < 256,
                0 <= k <= 8,
                c == spec_crc32c_poly_steps(i as u32, k as nat),
            decreases 8 - k,
        {
            c = if (c & 1) != 0 { (c >> 1) ^ POLY } else { c >> 1 };
            k += 1;
        }
        t[i] = c;
        i += 1;
    }
    t
}

pub const TABLE: [u32; 256] = [
    0x00000000, 0xf26b8303, 0xe13b70f7, 0x1350f3f4, 0xc79a971f, 0x35f1141c, 0x26a1e7e8, 0xd4ca64eb,
    0x8ad958cf, 0x78b2dbcc, 0x6be22838, 0x9989ab3b, 0x4d43cfd0, 0xbf284cd3, 0xac78bf27, 0x5e133c24,
    0x105ec76f, 0xe235446c, 0xf165b798, 0x030e349b, 0xd7c45070, 0x25afd373, 0x36ff2087, 0xc494a384,
    0x9a879fa0, 0x68ec1ca3, 0x7bbcef57, 0x89d76c54, 0x5d1d08bf, 0xaf768bbc, 0xbc267848, 0x4e4dfb4b,
    0x20bd8ede, 0xd2d60ddd, 0xc186fe29, 0x33ed7d2a, 0xe72719c1, 0x154c9ac2, 0x061c6936, 0xf477ea35,
    0xaa64d611, 0x580f5512, 0x4b5fa6e6, 0xb93425e5, 0x6dfe410e, 0x9f95c20d, 0x8cc531f9, 0x7eaeb2fa,
    0x30e349b1, 0xc288cab2, 0xd1d83946, 0x23b3ba45, 0xf779deae, 0x05125dad, 0x1642ae59, 0xe4292d5a,
    0xba3a117e, 0x4851927d, 0x5b016189, 0xa96ae28a, 0x7da08661, 0x8fcb0562, 0x9c9bf696, 0x6ef07595,
    0x417b1dbc, 0xb3109ebf, 0xa0406d4b, 0x522bee48, 0x86e18aa3, 0x748a09a0, 0x67dafa54, 0x95b17957,
    0xcba24573, 0x39c9c670, 0x2a993584, 0xd8f2b687, 0x0c38d26c, 0xfe53516f, 0xed03a29b, 0x1f682198,
    0x5125dad3, 0xa34e59d0, 0xb01eaa24, 0x42752927, 0x96bf4dcc, 0x64d4cecf, 0x77843d3b, 0x85efbe38,
    0xdbfc821c, 0x2997011f, 0x3ac7f2eb, 0xc8ac71e8, 0x1c661503, 0xee0d9600, 0xfd5d65f4, 0x0f36e6f7,
    0x61c69362, 0x93ad1061, 0x80fde395, 0x72966096, 0xa65c047d, 0x5437877e, 0x4767748a, 0xb50cf789,
    0xeb1fcbad, 0x197448ae, 0x0a24bb5a, 0xf84f3859, 0x2c855cb2, 0xdeeedfb1, 0xcdbe2c45, 0x3fd5af46,
    0x7198540d, 0x83f3d70e, 0x90a324fa, 0x62c8a7f9, 0xb602c312, 0x44694011, 0x5739b3e5, 0xa55230e6,
    0xfb410cc2, 0x092a8fc1, 0x1a7a7c35, 0xe811ff36, 0x3cdb9bdd, 0xceb018de, 0xdde0eb2a, 0x2f8b6829,
    0x82f63b78, 0x709db87b, 0x63cd4b8f, 0x91a6c88c, 0x456cac67, 0xb7072f64, 0xa457dc90, 0x563c5f93,
    0x082f63b7, 0xfa44e0b4, 0xe9141340, 0x1b7f9043, 0xcfb5f4a8, 0x3dde77ab, 0x2e8e845f, 0xdce5075c,
    0x92a8fc17, 0x60c37f14, 0x73938ce0, 0x81f80fe3, 0x55326b08, 0xa759e80b, 0xb4091bff, 0x466298fc,
    0x1871a4d8, 0xea1a27db, 0xf94ad42f, 0x0b21572c, 0xdfeb33c7, 0x2d80b0c4, 0x3ed04330, 0xccbbc033,
    0xa24bb5a6, 0x502036a5, 0x4370c551, 0xb11b4652, 0x65d122b9, 0x97baa1ba, 0x84ea524e, 0x7681d14d,
    0x2892ed69, 0xdaf96e6a, 0xc9a99d9e, 0x3bc21e9d, 0xef087a76, 0x1d63f975, 0x0e330a81, 0xfc588982,
    0xb21572c9, 0x407ef1ca, 0x532e023e, 0xa145813d, 0x758fe5d6, 0x87e466d5, 0x94b49521, 0x66df1622,
    0x38cc2a06, 0xcaa7a905, 0xd9f75af1, 0x2b9cd9f2, 0xff56bd19, 0x0d3d3e1a, 0x1e6dcdee, 0xec064eed,
    0xc38d26c4, 0x31e6a5c7, 0x22b65633, 0xd0ddd530, 0x0417b1db, 0xf67c32d8, 0xe52cc12c, 0x1747422f,
    0x49547e0b, 0xbb3ffd08, 0xa86f0efc, 0x5a048dff, 0x8ecee914, 0x7ca56a17, 0x6ff599e3, 0x9d9e1ae0,
    0xd3d3e1ab, 0x21b862a8, 0x32e8915c, 0xc083125f, 0x144976b4, 0xe622f5b7, 0xf5720643, 0x07198540,
    0x590ab964, 0xab613a67, 0xb831c993, 0x4a5a4a90, 0x9e902e7b, 0x6cfbad78, 0x7fab5e8c, 0x8dc0dd8f,
    0xe330a81a, 0x115b2b19, 0x020bd8ed, 0xf0605bee, 0x24aa3f05, 0xd6c1bc06, 0xc5914ff2, 0x37faccf1,
    0x69e9f0d5, 0x9b8273d6, 0x88d28022, 0x7ab90321, 0xae7367ca, 0x5c18e4c9, 0x4f48173d, 0xbd23943e,
    0xf36e6f75, 0x0105ec76, 0x12551f82, 0xe03e9c81, 0x34f4f86a, 0xc69f7b69, 0xd5cf889d, 0x27a40b9e,
    0x79b737ba, 0x8bdcb4b9, 0x988c474d, 0x6ae7c44e, 0xbe2da0a5, 0x4c4623a6, 0x5f16d052, 0xad7d5351,
];

pub open spec fn spec_crc32c_step(crc: u32, b: u8) -> u32 {
    TABLE[((crc ^ (b as u32)) & 0xffu32) as int] ^ (crc >> 8u32)
}

pub open spec fn spec_crc32c(crc: u32, data: Seq<u8>) -> u32
    decreases data.len(),
{
    if data.len() == 0 {
        crc
    } else {
        spec_crc32c(spec_crc32c_step(crc, data[0]), data.skip(1))
    }
}

pub proof fn lemma_crc32c_empty(crc: u32)
    ensures
        spec_crc32c(crc, Seq::<u8>::empty()) == crc,
{
}

pub proof fn lemma_crc32c_singleton(crc: u32, b: u8)
    ensures
        spec_crc32c(crc, seq![b]) == spec_crc32c_step(crc, b),
{
    let s = seq![b];
    assert(s.len() == 1);
    assert(s[0] == b);
    assert(s.skip(1) =~= Seq::<u8>::empty());
    let next = spec_crc32c_step(crc, b);
    assert(spec_crc32c(next, Seq::<u8>::empty()) == next);
}

pub proof fn lemma_crc32c_append(crc: u32, a: Seq<u8>, b: Seq<u8>)
    ensures
        spec_crc32c(crc, a + b) == spec_crc32c(spec_crc32c(crc, a), b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).len() > 0);
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        lemma_crc32c_append(spec_crc32c_step(crc, a[0]), a.skip(1), b);
    }
}

pub fn crc32c_step(crc: u32, b: u8) -> (res: u32)
    ensures
        res == spec_crc32c_step(crc, b),
{
    let idx = ((crc ^ (b as u32)) & 0xffu32) as usize;
    proof {
        assert(idx < 256) by (bit_vector)
            requires idx == (((crc ^ (b as u32)) & 0xffu32) as usize);
    }
    TABLE[idx] ^ (crc >> 8u32)
}

pub fn crc32c(crc: u32, data: &[u8]) -> (res: u32)
    ensures
        res == spec_crc32c(crc, data@),
{
    #[cfg(verus_keep_ghost)]
    {
        let mut c = crc;
        let mut i: usize = 0;
        proof {
            assert(data@.skip(0) =~= data@);
        }
        while i < data.len()
            invariant
                0 <= i <= data@.len(),
                spec_crc32c(c, data@.skip(i as int)) == spec_crc32c(crc, data@),
            decreases data@.len() - i,
        {
            let b = data[i];
            proof {
                assert(data@.skip(i as int).len() > 0);
                assert(data@.skip(i as int)[0] == b);
                assert(data@.skip(i as int).skip(1) =~= data@.skip(i + 1));
            }
            c = crc32c_step(c, b);
            i += 1;
        }
        proof {
            assert(data@.skip(i as int) =~= Seq::<u8>::empty());
        }
        c
    }
    #[cfg(all(not(verus_keep_ghost), target_arch = "aarch64"))]
    {
        crc32c_hw(crc, 0, data, 0, 0)
    }
    #[cfg(all(not(verus_keep_ghost), not(target_arch = "aarch64")))]
    {
        let mut c = crc;
        let mut chunks = data.chunks_exact(8);
        for ch in &mut chunks {
            let lo = c ^ u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]);
            let hi = u32::from_le_bytes([ch[4], ch[5], ch[6], ch[7]]);
            c = SLICE8[7][(lo & 0xff) as usize]
                ^ SLICE8[6][((lo >> 8) & 0xff) as usize]
                ^ SLICE8[5][((lo >> 16) & 0xff) as usize]
                ^ SLICE8[4][(lo >> 24) as usize]
                ^ SLICE8[3][(hi & 0xff) as usize]
                ^ SLICE8[2][((hi >> 8) & 0xff) as usize]
                ^ SLICE8[1][((hi >> 16) & 0xff) as usize]
                ^ SLICE8[0][(hi >> 24) as usize];
        }
        let rem = chunks.remainder();
        let mut c4 = rem.chunks_exact(4);
        for ch in &mut c4 {
            let v = c ^ u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]);
            c = SLICE8[3][(v & 0xff) as usize]
                ^ SLICE8[2][((v >> 8) & 0xff) as usize]
                ^ SLICE8[1][((v >> 16) & 0xff) as usize]
                ^ SLICE8[0][(v >> 24) as usize];
        }
        for &b in c4.remainder() {
            c = TABLE[((c ^ (b as u32)) & 0xff) as usize] ^ (c >> 8);
        }
        c
    }
}

pub fn crc32c_u32_le(crc: u32, v: u32) -> (res: u32)
    ensures
        res == spec_crc32c(crc, seq![
            (v & 0xffu32) as u8,
            ((v >> 8u32) & 0xffu32) as u8,
            ((v >> 16u32) & 0xffu32) as u8,
            ((v >> 24u32) & 0xffu32) as u8
        ]),
{
    #[cfg(all(not(verus_keep_ghost), target_arch = "aarch64"))]
    {
        crc32c_hw(crc, 1, &[], v, 0)
    }
    #[cfg(any(verus_keep_ghost, not(target_arch = "aarch64")))]
    {
        proof {
            assert(
                (v & 0xffu32) <= 0xffu32
                    && ((v >> 8u32) & 0xffu32) <= 0xffu32
                    && ((v >> 16u32) & 0xffu32) <= 0xffu32
                    && ((v >> 24u32) & 0xffu32) <= 0xffu32
            ) by (bit_vector);
        }
        let b0 = (v & 0xffu32) as u8;
        let b1 = ((v >> 8u32) & 0xffu32) as u8;
        let b2 = ((v >> 16u32) & 0xffu32) as u8;
        let b3 = ((v >> 24u32) & 0xffu32) as u8;
        let c0 = crc32c_step(crc, b0);
        let c1 = crc32c_step(c0, b1);
        let c2 = crc32c_step(c1, b2);
        let c3 = crc32c_step(c2, b3);
        proof {
            let s0 = seq![b0, b1, b2, b3];
            let s1 = seq![b1, b2, b3];
            let s2 = seq![b2, b3];
            let s3 = seq![b3];
            assert(s0.skip(1) =~= s1);
            assert(s1.skip(1) =~= s2);
            assert(s2.skip(1) =~= s3);
            lemma_crc32c_singleton(c2, b3);
            assert(spec_crc32c(c2, s3) == c3);
            assert(spec_crc32c(c1, s2) == spec_crc32c(c2, s3));
            assert(spec_crc32c(c0, s1) == spec_crc32c(c1, s2));
            assert(spec_crc32c(crc, s0) == spec_crc32c(c0, s1));
        }
        c3
    }
}

pub fn crc32c_u32_be(crc: u32, v: u32) -> (res: u32)
    ensures
        res == spec_crc32c(crc, seq![
            ((v >> 24u32) & 0xffu32) as u8,
            ((v >> 16u32) & 0xffu32) as u8,
            ((v >> 8u32) & 0xffu32) as u8,
            (v & 0xffu32) as u8
        ]),
{
    #[cfg(all(not(verus_keep_ghost), target_arch = "aarch64"))]
    {
        crc32c_hw(crc, 1, &[], v.swap_bytes(), 0)
    }
    #[cfg(any(verus_keep_ghost, not(target_arch = "aarch64")))]
    {
        proof {
            assert(
                (v & 0xffu32) <= 0xffu32
                    && ((v >> 8u32) & 0xffu32) <= 0xffu32
                    && ((v >> 16u32) & 0xffu32) <= 0xffu32
                    && ((v >> 24u32) & 0xffu32) <= 0xffu32
            ) by (bit_vector);
        }
        let b0 = ((v >> 24u32) & 0xffu32) as u8;
        let b1 = ((v >> 16u32) & 0xffu32) as u8;
        let b2 = ((v >> 8u32) & 0xffu32) as u8;
        let b3 = (v & 0xffu32) as u8;
        let c0 = crc32c_step(crc, b0);
        let c1 = crc32c_step(c0, b1);
        let c2 = crc32c_step(c1, b2);
        let c3 = crc32c_step(c2, b3);
        proof {
            let s0 = seq![b0, b1, b2, b3];
            let s1 = seq![b1, b2, b3];
            let s2 = seq![b2, b3];
            let s3 = seq![b3];
            assert(s0.skip(1) =~= s1);
            assert(s1.skip(1) =~= s2);
            assert(s2.skip(1) =~= s3);
            lemma_crc32c_singleton(c2, b3);
            assert(spec_crc32c(c2, s3) == c3);
            assert(spec_crc32c(c1, s2) == spec_crc32c(c2, s3));
            assert(spec_crc32c(c0, s1) == spec_crc32c(c1, s2));
            assert(spec_crc32c(crc, s0) == spec_crc32c(c0, s1));
        }
        c3
    }
}

pub open spec fn spec_zeros(count: nat) -> Seq<u8> {
    Seq::new(count, |_j: int| 0u8)
}

pub fn crc32c_zeros(crc: u32, count: usize) -> (res: u32)
    ensures
        res == spec_crc32c(crc, spec_zeros(count as nat)),
{
    #[cfg(all(not(verus_keep_ghost), target_arch = "aarch64"))]
    {
        crc32c_hw(crc, 2, &[], 0, count)
    }
    #[cfg(any(verus_keep_ghost, not(target_arch = "aarch64")))]
    {
        let mut c = crc;
        let mut i: usize = 0;
        proof {
            assert(spec_zeros(count as nat).skip(0) =~= spec_zeros(count as nat));
        }
        while i < count
            invariant
                0 <= i <= count,
                spec_crc32c(c, spec_zeros(count as nat).skip(i as int)) == spec_crc32c(crc, spec_zeros(count as nat)),
            decreases count - i,
        {
            proof {
                let target = spec_zeros(count as nat);
                assert(target.skip(i as int).len() > 0);
                assert(target.skip(i as int)[0] == 0u8);
                assert(target.skip(i as int).skip(1) =~= target.skip(i + 1));
            }
            c = crc32c_step(c, 0u8);
            i += 1;
        }
        proof {
            assert(spec_zeros(count as nat).skip(i as int) =~= Seq::<u8>::empty());
        }
        c
    }
}

#[cfg(all(not(verus_keep_ghost), target_arch = "aarch64"))]
#[inline(always)]
fn crc32c_hw(crc: u32, kind: u8, data: &[u8], v: u32, mut rem: usize) -> u32 {
    // SAFETY: ARMv8.4-A+ guarantees FEAT_CRC32; __crc32c{d,w,h,b} are pure register ALU ops.
    unsafe {
        if kind == 1 {
            core::arch::aarch64::__crc32cw(crc, v)
        } else if kind == 2 {
            let mut c = crc;
            while rem >= 8 {
                c = core::arch::aarch64::__crc32cd(c, 0);
                rem -= 8;
            }
            if rem >= 4 {
                c = core::arch::aarch64::__crc32cw(c, 0);
                rem -= 4;
            }
            if rem >= 2 {
                c = core::arch::aarch64::__crc32ch(c, 0);
                rem -= 2;
            }
            if rem != 0 {
                c = core::arch::aarch64::__crc32cb(c, 0);
            }
            c
        } else {
            let mut c = crc;
            let mut c32 = data.chunks_exact(32);
            for ch in &mut c32 {
                let w0 = u64::from_le_bytes([ch[0], ch[1], ch[2], ch[3], ch[4], ch[5], ch[6], ch[7]]);
                let w1 = u64::from_le_bytes([ch[8], ch[9], ch[10], ch[11], ch[12], ch[13], ch[14], ch[15]]);
                let w2 = u64::from_le_bytes([ch[16], ch[17], ch[18], ch[19], ch[20], ch[21], ch[22], ch[23]]);
                let w3 = u64::from_le_bytes([ch[24], ch[25], ch[26], ch[27], ch[28], ch[29], ch[30], ch[31]]);
                c = core::arch::aarch64::__crc32cd(c, w0);
                c = core::arch::aarch64::__crc32cd(c, w1);
                c = core::arch::aarch64::__crc32cd(c, w2);
                c = core::arch::aarch64::__crc32cd(c, w3);
            }
            let mut c8 = c32.remainder().chunks_exact(8);
            for ch in &mut c8 {
                let w = u64::from_le_bytes([ch[0], ch[1], ch[2], ch[3], ch[4], ch[5], ch[6], ch[7]]);
                c = core::arch::aarch64::__crc32cd(c, w);
            }
            let mut tail = c8.remainder();
            if tail.len() >= 4 {
                let w = u32::from_le_bytes([tail[0], tail[1], tail[2], tail[3]]);
                c = core::arch::aarch64::__crc32cw(c, w);
                tail = &tail[4..];
            }
            if tail.len() >= 2 {
                let h = u16::from_le_bytes([tail[0], tail[1]]);
                c = core::arch::aarch64::__crc32ch(c, h);
                tail = &tail[2..];
            }
            if !tail.is_empty() {
                c = core::arch::aarch64::__crc32cb(c, tail[0]);
            }
            c
        }
    }
}

} // verus!

#[cfg(all(not(verus_keep_ghost), not(target_arch = "aarch64")))]
const SLICE8: [[u32; 256]; 8] = {
    let mut t = [[0u32; 256]; 8];
    t[0] = TABLE;
    let mut i = 0;
    while i < 256 {
        let mut c = t[0][i];
        let mut k = 1;
        while k < 8 {
            c = TABLE[(c & 0xff) as usize] ^ (c >> 8);
            t[k][i] = c;
            k += 1;
        }
        i += 1;
    }
    t
};

#[cfg(all(not(verus_keep_ghost), not(target_arch = "aarch64")))]
const _: () = {
    let t = table();
    let mut i = 0;
    while i < 256 {
        if TABLE[i] != t[i] {
            panic!("crc32c table mismatch");
        }
        i += 1;
    }
    // Verify slicing-by-8 agrees bit-for-bit with byte-by-byte TABLE on 8-byte test vector.
    let probe: [u8; 8] = [0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0];
    let mut ref_c: u32 = !0u32;
    let mut j = 0;
    while j < 8 {
        ref_c = TABLE[((ref_c ^ (probe[j] as u32)) & 0xff) as usize] ^ (ref_c >> 8);
        j += 1;
    }
    let lo = (!0u32) ^ u32::from_le_bytes([probe[0], probe[1], probe[2], probe[3]]);
    let hi = u32::from_le_bytes([probe[4], probe[5], probe[6], probe[7]]);
    let s8 = SLICE8[7][(lo & 0xff) as usize]
        ^ SLICE8[6][((lo >> 8) & 0xff) as usize]
        ^ SLICE8[5][((lo >> 16) & 0xff) as usize]
        ^ SLICE8[4][(lo >> 24) as usize]
        ^ SLICE8[3][(hi & 0xff) as usize]
        ^ SLICE8[2][((hi >> 8) & 0xff) as usize]
        ^ SLICE8[1][((hi >> 16) & 0xff) as usize]
        ^ SLICE8[0][(hi >> 24) as usize];
    if s8 != ref_c {
        panic!("crc32c slice8 mismatch");
    }
};
