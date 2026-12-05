// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO packet protocol core extracted from `image/src/net/packet.rs`.
use crate::sock::AF_PACKET;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const PACKET_HOST: u8 = 0;
pub const PACKET_BROADCAST: u8 = 1;
pub const PACKET_MULTICAST: u8 = 2;
pub const PACKET_OTHERHOST: u8 = 3;
pub const PACKET_OUTGOING: u8 = 4;

pub const SOL_PACKET: u32 = 263;
pub const ETH_P_ALL: u16 = 3;
pub const TPACKET_V1: u32 = 0;
pub const TPACKET_V2: u32 = 1;
pub const TPACKET_V3: u32 = 2;
pub const TPACKET_ALIGNMENT: u32 = 16;
/// sizeof struct tpacket_hdr, tpacket2_hdr, tpacket3_hdr.
pub const HDR_SIZES: [u32; 3] = [32, 32, 48];
/// TPACKET_HDRLEN, TPACKET2_HDRLEN, TPACKET3_HDRLEN: the header aligned, plus a sockaddr_ll.
pub const HDRLENS: [u32; 3] = [52, 52, 68];
/// BLK_HDR_LEN: struct tpacket_block_desc, 8-aligned.
pub const BLK_HDR_LEN: u64 = 48;
pub const SOCKADDR_LL: usize = 20;
/// sizeof(struct virtio_net_hdr).
pub const VNET_HDR: usize = 10;
pub const RING_PAGE: usize = 4096;
pub const RING_MAX_PAGES: usize = 16384;

#[derive(Clone, Copy)]
pub struct Ring {
    pub block_size: u32,
    pub block_nr: u32,
    pub frame_size: u32,
    pub frame_nr: u32,
    pub priv_size: u32,
}

fn pkt_le16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
{
    let _len = b.len();
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

fn pkt_le32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    let _len = b.len();
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub open spec fn spec_tpacket_hdr_size(v: u32) -> u32 {
    if v == TPACKET_V3 { 48 } else { 32 }
}

pub open spec fn spec_tpacket_hdrlen(v: u32) -> u32 {
    if v == TPACKET_V3 { 68 } else { 52 }
}

pub fn tpacket_hdr_size(v: u32) -> (res: Option<u32>)
    ensures
        res.is_some() <==> v <= TPACKET_V3,
        res.is_some() ==> res.unwrap() == spec_tpacket_hdr_size(v),
{
    if v == TPACKET_V1 || v == TPACKET_V2 {
        Some(32)
    } else if v == TPACKET_V3 {
        Some(48)
    } else {
        None
    }
}

pub fn tpacket_hdrlen(v: u32) -> (res: Option<u32>)
    ensures
        res.is_some() <==> v <= TPACKET_V3,
        res.is_some() ==> res.unwrap() == spec_tpacket_hdrlen(v),
{
    if v == TPACKET_V1 || v == TPACKET_V2 {
        Some(52)
    } else if v == TPACKET_V3 {
        Some(68)
    } else {
        None
    }
}

pub open spec fn spec_ring_valid(r: Ring, version: u32, reserve: u32) -> bool {
    version <= TPACKET_V3
        && r.block_nr > 0
        && r.frame_nr > 0
        && (r.block_size as i32) > 0
        && (r.block_size as u64) % 4096u64 == 0u64
        && (r.frame_size as u64) >= (spec_tpacket_hdrlen(version) as u64) + (reserve as u64)
        && (r.frame_size & 15u32) == 0u32
        && (r.block_size / r.frame_size) >= 1
        && (r.block_size / r.frame_size) as u64 * (r.block_nr as u64) == (r.frame_nr as u64)
        && ((r.block_size as int) * (r.block_nr as int)) % 4096 == 0
        && 1 <= ((r.block_size as int) * (r.block_nr as int)) / 4096
        && ((r.block_size as int) * (r.block_nr as int)) / 4096 <= 16384
        && (version == TPACKET_V3 ==> (
            (r.block_size as u64) >= BLK_HDR_LEN + ((((r.priv_size as u64) + 7u64) as u64) & !7u64)
                + (spec_tpacket_hdrlen(version) as u64) + (reserve as u64)
        ))
}

pub fn validate_ring_req(v: &[u8], version: u32, reserve: u32, tx: bool) -> (res: Result<Option<(Ring, usize)>, i32>)
    requires
        version <= TPACKET_V3,
    ensures
        res.is_ok() ==> match res.unwrap() {
            None => true,
            Some((r, pages)) => spec_ring_valid(r, version, reserve)
                && 1 <= pages && pages <= RING_MAX_PAGES
                && (r.block_size as u64) * (r.block_nr as u64) == (pages as u64) * 4096u64,
        },
{
    let n = v.len();
    if n < 16 {
        return Err(EINVAL);
    }
    let block_size = pkt_le32(v, 0);
    let block_nr = pkt_le32(v, 4);
    let frame_size = pkt_le32(v, 8);
    let frame_nr = pkt_le32(v, 12);
    if block_nr == 0 {
        if frame_nr != 0 {
            return Err(EINVAL);
        }
        return Ok(None);
    }
    if version == TPACKET_V3 && n < 28 {
        return Err(EINVAL);
    }
    let hdrlen = if version == TPACKET_V3 { 68u64 } else { 52u64 };
    #[verifier::truncate]
    let bs_i32 = block_size as i32;
    let bs64 = block_size as u64;
    if bs_i32 <= 0 || bs64 % 4096 != 0 {
        return Err(EINVAL);
    }
    let min_frame = hdrlen + (reserve as u64);
    let priv_size = if version == TPACKET_V3 {
        let p = pkt_le32(v, 20);
        let p64 = p as u64;
        let p_aligned = (p64 + 7u64) & !7u64;
        proof {
            assert((((p64 + 7u64) as u64) & !7u64) <= p64 + 7u64) by (bit_vector)
                requires p64 <= 0xffff_ffffu64;
        }
        if bs64 < BLK_HDR_LEN + p_aligned + min_frame {
            return Err(EINVAL);
        }
        p
    } else {
        0
    };
    if (frame_size as u64) < min_frame {
        return Err(EINVAL);
    }
    if (frame_size & 15u32) != 0 {
        return Err(EINVAL);
    }
    let per_block = block_size / frame_size;
    if per_block == 0 || per_block > u32::MAX / block_nr {
        return Err(EINVAL);
    }
    proof {
        assert((per_block as u64) * (block_nr as u64) <= (u32::MAX as u64)) by (nonlinear_arith)
            requires per_block <= u32::MAX / block_nr, block_nr > 0u32;
    }
    if per_block * block_nr != frame_nr {
        return Err(EINVAL);
    }
    if version == TPACKET_V3 && tx && (pkt_le32(v, 16) != 0 || pkt_le32(v, 20) != 0 || pkt_le32(v, 24) != 0) {
        return Err(EINVAL);
    }
    let bnr64 = block_nr as u64;
    if bs64 > u64::MAX / bnr64 {
        return Err(ENOMEM);
    }
    proof {
        assert((bs64 as nat) * (bnr64 as nat) <= (u64::MAX as nat)) by (nonlinear_arith)
            requires bs64 <= u64::MAX / bnr64, bnr64 >= 1u64;
    }
    let total_bytes = bs64 * bnr64;
    let pages_u64 = total_bytes / 4096u64;
    if pages_u64 == 0 || pages_u64 > 16384u64 {
        return Err(ENOMEM);
    }
    let pages = pages_u64 as usize;
    let r = Ring { block_size, block_nr, frame_size, frame_nr, priv_size };
    proof {
        assert((bs_i32 > 0i32) ==> block_size <= 0x7fff_ffffu32) by (bit_vector)
            requires bs_i32 == (block_size as i32);
        assert((r.block_size as i32) > 0);
        let q: int = (bs64 as int) / 4096;
        assert((bs64 as int) == q * 4096);
        assert((bs64 as int) * (bnr64 as int) == (q * (bnr64 as int)) * 4096) by (nonlinear_arith)
            requires (bs64 as int) == q * 4096;
        assert(((bs64 as int) * (bnr64 as int)) % 4096 == 0);
        assert(((bs64 as int) * (bnr64 as int)) / 4096 == q * (bnr64 as int));
        assert(pages_u64 == q * (bnr64 as int));
        assert(total_bytes == pages_u64 * 4096u64);
        assert((pages as u64) == pages_u64);
        assert((r.block_size as u64) * (r.block_nr as u64) == (pages as u64) * 4096u64);
        assert((r.frame_size as u64) >= (spec_tpacket_hdrlen(version) as u64) + (reserve as u64));
        assert((per_block as int) * (block_nr as int) >= 1) by (nonlinear_arith)
            requires per_block >= 1u32, block_nr >= 1u32;
        assert((r.block_size / r.frame_size) as u64 * (r.block_nr as u64) == (r.frame_nr as u64));
        assert(r.frame_nr > 0u32);
        assert(version == TPACKET_V3 ==> (
            (r.block_size as u64) >= BLK_HDR_LEN + ((((r.priv_size as u64) + 7u64) as u64) & !7u64)
                + (spec_tpacket_hdrlen(version) as u64) + (reserve as u64)
        ));
        assert(spec_ring_valid(r, version, reserve));
    }
    Ok(Some((r, pages)))
}

pub fn ring_slot_off(ring: Ring, version: u32, idx: u32, _reserve: u32, pages: usize) -> (off: usize)
    requires
        spec_ring_valid(ring, version, _reserve),
        1 <= pages && pages <= RING_MAX_PAGES,
        (ring.block_size as u64) * (ring.block_nr as u64) == (pages as u64) * 4096u64,
        version == TPACKET_V3 ==> idx < ring.block_nr,
        version != TPACKET_V3 ==> idx < ring.frame_nr,
    ensures
        off % 16 == 0,
        version == TPACKET_V3 ==> (off % 4096 == 0 && off + (ring.block_size as usize) <= pages * RING_PAGE),
        version != TPACKET_V3 ==> off + (ring.frame_size as usize) <= pages * RING_PAGE,
        off + 12 <= pages * RING_PAGE,
{
    let _total_bytes = pages * RING_PAGE;
    let bs = ring.block_size as usize;
    proof {
        let bs32 = ring.block_size;
        #[verifier::truncate]
        let bs_s = bs32 as i32;
        assert((bs_s > 0i32) ==> bs32 <= 0x7fff_ffffu32 && bs32 > 0u32) by (bit_vector)
            requires bs_s == (bs32 as i32);
        assert((ring.block_size as u64) >= 4096u64) by (nonlinear_arith)
            requires (ring.block_size as u64) % 4096u64 == 0u64, ring.block_size > 0u32;
        assert((ring.block_nr as usize) * bs == _total_bytes);
        assert(_total_bytes <= 0x0400_0000usize);
    }
    if version == TPACKET_V3 {
        let idx_u = idx as usize;
        proof {
            assert(idx_u * bs + bs == (idx_u + 1) * bs) by (nonlinear_arith);
            assert((idx_u + 1) * bs <= (ring.block_nr as usize) * bs) by (nonlinear_arith)
                requires idx_u < ring.block_nr as usize, bs >= 4096;
            assert((idx_u as nat) * (bs as nat) + (bs as nat) <= (_total_bytes as nat));
        }
        let off = idx_u * bs;
        proof {
            let q_bs: int = (bs as int) / 4096;
            assert((bs as int) == q_bs * 4096);
            assert((off as int) == ((idx_u as int) * q_bs) * 4096) by (nonlinear_arith)
                requires (bs as int) == q_bs * 4096, off == idx_u * bs;
            assert((off as int) == ((idx_u as int) * q_bs * 256) * 16) by (nonlinear_arith)
                requires (off as int) == ((idx_u as int) * q_bs) * 4096;
            assert(off % 4096 == 0 && off % 16 == 0);
        }
        off
    } else {
        let fs = ring.frame_size as usize;
        let per_blk = ring.block_size / ring.frame_size;
        let _pb = per_blk as usize;
        let blk = (idx / per_blk) as usize;
        let in_blk = (idx % per_blk) as usize;
        proof {
            assert(blk < ring.block_nr as usize && in_blk < _pb) by (nonlinear_arith)
                requires
                    (idx as usize) < _pb * (ring.block_nr as usize),
                    blk == (idx as usize) / _pb,
                    in_blk == (idx as usize) % _pb,
                    _pb >= 1;
            assert(in_blk * fs + fs == (in_blk + 1) * fs) by (nonlinear_arith);
            assert((in_blk + 1) * fs <= _pb * fs && _pb * fs <= bs) by (nonlinear_arith)
                requires in_blk + 1 <= _pb, _pb == (bs / fs), fs >= 1, bs >= 1;
            assert(blk * bs + bs == (blk + 1) * bs && (blk + 1) * bs <= _total_bytes) by (nonlinear_arith)
                requires blk + 1 <= ring.block_nr as usize, _total_bytes == (ring.block_nr as usize) * bs;
            let fs32 = ring.frame_size;
            assert((fs32 % 16u32) == 0u32) by (bit_vector)
                requires (fs32 & 15u32) == 0u32;
            assert(blk * bs + in_blk * fs + fs <= _total_bytes);
            let q_bs: int = (bs as int) / 4096;
            let q_fs: int = (fs as int) / 16;
            assert((bs as int) == (q_bs * 256) * 16 && (fs as int) == q_fs * 16);
            assert(((blk as int) * (bs as int) + (in_blk as int) * (fs as int))
                == ((blk as int) * q_bs * 256 + (in_blk as int) * q_fs) * 16) by (nonlinear_arith)
                requires (bs as int) == (q_bs * 256) * 16, (fs as int) == q_fs * 16;
            assert((blk * bs + in_blk * fs) % 16 == 0);
        }
        blk * bs + in_blk * fs
    }
}

pub fn ring_write_step(byte_off: usize, remaining: usize, _total_pages: usize) -> (res: (usize, usize, usize))
    requires
        remaining > 0,
        1 <= _total_pages && _total_pages <= RING_MAX_PAGES,
        byte_off + remaining <= _total_pages * RING_PAGE,
    ensures
        ({
            let (pg, in_pg, take) = res;
            pg < _total_pages
                && in_pg < RING_PAGE
                && take >= 1
                && take <= remaining
                && in_pg + take <= RING_PAGE
                && (byte_off + take) + (remaining - take) <= _total_pages * RING_PAGE
        }),
{
    let pg = byte_off / RING_PAGE;
    let in_pg = byte_off % RING_PAGE;
    let room = RING_PAGE - in_pg;
    let take = if room < remaining { room } else { remaining };
    (pg, in_pg, take)
}

pub fn ring_u32_loc(byte_off: usize, _total_pages: usize) -> (res: (usize, usize))
    requires
        byte_off % 4 == 0,
        1 <= _total_pages && _total_pages <= RING_MAX_PAGES,
        byte_off + 4 <= _total_pages * RING_PAGE,
    ensures
        ({
            let (pg, in_pg) = res;
            pg < _total_pages && in_pg % 4 == 0 && in_pg + 4 <= RING_PAGE
        }),
{
    let pg = byte_off / RING_PAGE;
    let in_pg = byte_off % RING_PAGE;
    proof {
        assert((byte_off % 4096) % 4 == 0 && (byte_off % 4096) + 4 <= 4096) by (nonlinear_arith)
            requires byte_off % 4 == 0;
    }
    (pg, in_pg)
}

pub fn v3_frame_layout(
    ring: Ring,
    reserve: u32,
    _slot_off: usize,
    d_len: usize,
    is_raw: bool,
    _pages: usize,
) -> (res: Option<(usize, usize, usize, u16, u16)>)
    requires
        spec_ring_valid(ring, TPACKET_V3, reserve),
        1 <= _pages && _pages <= RING_MAX_PAGES,
        _slot_off + (ring.block_size as usize) <= _pages * RING_PAGE,
    ensures
        res.is_some() ==> ({
            let (first_pkt, macoff, snaplen, mac_rel, net_rel) = res.unwrap();
            first_pkt >= 48
                && first_pkt + 68 <= macoff
                && macoff < (ring.block_size as usize)
                && snaplen <= d_len
                && macoff + snaplen <= (ring.block_size as usize)
                && _slot_off + macoff + snaplen <= _pages * RING_PAGE
                && _slot_off + first_pkt + 48 <= _pages * RING_PAGE
                && _slot_off + first_pkt + 68 <= _pages * RING_PAGE
                && (mac_rel as usize) == macoff - first_pkt
                && (net_rel as usize) >= (mac_rel as usize)
        }),
{
    let p64 = ring.priv_size as u64;
    let priv_aligned = ((p64 + 7u64) & !7u64) as usize;
    proof {
        assert((((p64 + 7u64) as u64) & !7u64) <= p64 + 7u64) by (bit_vector)
            requires p64 <= 0xffff_ffffu64;
    }
    let first_pkt = (BLK_HDR_LEN as usize) + priv_aligned;
    let hdr_len: usize = 48;
    let aligned_hdr = (hdr_len + SOCKADDR_LL + 15) & !15;
    proof {
        assert((83u64 & !15u64) == 80u64) by (bit_vector);
    }
    if aligned_hdr > usize::MAX - first_pkt || reserve as usize > usize::MAX - (first_pkt + aligned_hdr) {
        return None;
    }
    let macoff = first_pkt + aligned_hdr + (reserve as usize);
    let bs = ring.block_size as usize;
    if macoff >= bs {
        return None;
    }
    let room = bs - macoff;
    let snaplen = if d_len < room { d_len } else { room };
    let rel_u = macoff - first_pkt;
    if rel_u > (u16::MAX as usize) - 14 {
        return None;
    }
    let mac_rel = rel_u as u16;
    let net_rel = mac_rel + if is_raw && snaplen >= 14 { 14u16 } else { 0u16 };
    Some((first_pkt, macoff, snaplen, mac_rel, net_rel))
}

pub fn v12_frame_layout(
    ring: Ring,
    _version: u32,
    reserve: u32,
    _slot_off: usize,
    d_len: usize,
    is_raw: bool,
    _pages: usize,
) -> (res: Option<(usize, usize, usize, u16)>)
    requires
        _version == TPACKET_V1 || _version == TPACKET_V2,
        spec_ring_valid(ring, _version, reserve),
        1 <= _pages && _pages <= RING_MAX_PAGES,
        _slot_off + (ring.frame_size as usize) <= _pages * RING_PAGE,
    ensures
        res.is_some() ==> ({
            let (hdr_len, macoff, snaplen, netoff) = res.unwrap();
            hdr_len == 32
                && hdr_len + SOCKADDR_LL <= macoff
                && macoff < (ring.frame_size as usize)
                && snaplen <= d_len
                && macoff + snaplen <= (ring.frame_size as usize)
                && _slot_off + 32 <= _pages * RING_PAGE
                && _slot_off + hdr_len + SOCKADDR_LL <= _pages * RING_PAGE
                && _slot_off + macoff + snaplen <= _pages * RING_PAGE
                && (netoff as usize) <= macoff + 14
        }),
{
    let hdr_len: usize = 32;
    let base: usize = 64;
    if (reserve as usize) > usize::MAX - base {
        return None;
    }
    let macoff = base + (reserve as usize);
    let fs = ring.frame_size as usize;
    if macoff >= fs {
        return None;
    }
    let room = fs - macoff;
    let snaplen = if d_len < room { d_len } else { room };
    if macoff > (u16::MAX as usize) - 14 {
        return None;
    }
    let netoff = (macoff as u16) + if is_raw && snaplen >= 14 { 14u16 } else { 0u16 };
    Some((hdr_len, macoff, snaplen, netoff))
}

pub fn validate_packet_mreq(v: &[u8]) -> (res: Option<(u32, u16, usize)>)
    ensures
        res.is_some() ==> ({
            let (_idx, _ty, alen) = res.unwrap();
            alen <= 6 && 8 + alen <= v@.len()
        }),
{
    let n = v.len();
    if n < 16 {
        return None;
    }
    let alen = pkt_le16(v, 6) as usize;
    let cap = if n < 40 { n } else { 40 };
    if alen > 6 || alen > cap - 8 {
        return None;
    }
    let idx = pkt_le32(v, 0);
    let mr_type = pkt_le16(v, 4);
    Some((idx, mr_type, alen))
}

pub fn clamp_packet_reserve(v: &[u8]) -> (res: Option<u32>)
    ensures
        res.is_some() ==> res.unwrap() <= (i32::MAX as u32),
{
    if v.len() != 4 {
        return None;
    }
    let x = pkt_le32(v, 0);
    if x > (i32::MAX as u32) {
        return None;
    }
    Some(x)
}

pub const PACKET_FANOUT_HASH: u8 = 0;
pub const PACKET_FANOUT_LB: u8 = 1;
pub const PACKET_FANOUT_CPU: u8 = 2;
pub const PACKET_FANOUT_ROLLOVER: u8 = 3;
pub const PACKET_FANOUT_RND: u8 = 4;
pub const PACKET_FANOUT_QM: u8 = 5;

pub fn validate_fanout_opt(val: u32) -> Option<(u16, u8, u8)> {
    let group_id = (val & 0xffff) as u16;
    let mode = ((val >> 16) & 0xff) as u8;
    let flags = ((val >> 24) & 0xff) as u8;
    if mode > PACKET_FANOUT_QM {
        return None;
    }
    Some((group_id, mode, flags))
}

pub fn select_fanout_idx(mode: u8, n: usize, hash: u32, rr: u32, cpu: u32, rng: u32) -> (idx: usize)
    requires
        n > 0,
    ensures
        idx < n,
{
    let raw: u32 = match mode {
        PACKET_FANOUT_HASH | PACKET_FANOUT_QM => hash,
        PACKET_FANOUT_LB => rr,
        PACKET_FANOUT_CPU => cpu,
        PACKET_FANOUT_RND => rng,
        _ => 0,
    };
    (raw as usize) % n
}

pub fn tpacket_tx_bounds(
    ring: Ring,
    version: u32,
    slot_off: usize,
    frame_len: u32,
    total_bytes: usize,
) -> Option<(usize, usize)> {
    if version == TPACKET_V3 {
        return None;
    }
    let hdr_len = tpacket_hdr_size(version)? as usize;
    let fs = ring.frame_size as usize;
    let fl = frame_len as usize;
    if hdr_len > fs || fl == 0 || fl > fs - hdr_len {
        return None;
    }
    if slot_off > total_bytes || hdr_len + fl > total_bytes - slot_off {
        return None;
    }
    Some((slot_off + hdr_len, slot_off + hdr_len + fl))
}

pub fn hatype_of(is_lo: bool) -> u16 {
    if is_lo { 772 } else { 1 }
}

pub fn sll_bytes(proto: u16, ifindex: u32, is_lo: bool, kind: u8, addr: &[u8]) -> [u8; 20] {
    let mut a = [0u8; 20];
    #[verifier::truncate] let f0 = (AF_PACKET & 0xff) as u8;
    #[verifier::truncate] let f1 = ((AF_PACKET >> 8) & 0xff) as u8;
    a[0] = f0;
    a[1] = f1;
    #[verifier::truncate] let p0 = (proto & 0xff) as u8;
    #[verifier::truncate] let p1 = ((proto >> 8) & 0xff) as u8;
    a[2] = p0;
    a[3] = p1;
    #[verifier::truncate] let i0 = (ifindex & 0xff) as u8;
    #[verifier::truncate] let i1 = ((ifindex >> 8) & 0xff) as u8;
    #[verifier::truncate] let i2 = ((ifindex >> 16) & 0xff) as u8;
    #[verifier::truncate] let i3 = ((ifindex >> 24) & 0xff) as u8;
    a[4] = i0; a[5] = i1; a[6] = i2; a[7] = i3;
    let ht = hatype_of(is_lo);
    #[verifier::truncate] let h0 = (ht & 0xff) as u8;
    #[verifier::truncate] let h1 = ((ht >> 8) & 0xff) as u8;
    a[8] = h0;
    a[9] = h1;
    a[10] = kind;
    let n = if addr.len() < 8 { addr.len() } else { 8 };
    a[11] = n as u8;
    let mut k = 0usize;
    while k < n
        invariant k <= n && n <= 8 && n <= addr@.len(),
        decreases n - k,
    {
        a[12 + k] = addr[k];
        k = k + 1;
    }
    a
}

pub fn decode_sockopt_i32(v: &[u8], exact: bool) -> Result<i32, i32> {
    if exact {
        if v.len() != 4 { return Err(EINVAL); }
    } else if v.len() < 4 {
        return Err(EINVAL);
    }
    let val = (v[0] as u32)
        | ((v[1] as u32) << 8)
        | ((v[2] as u32) << 16)
        | ((v[3] as u32) << 24);
    #[verifier::truncate]
    let iv = val as i32;
    Ok(iv)
}

} // verus!
