// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO vsock protocol core extracted from `image/src/net/vsock.rs`.
use alloc::vec::Vec;
use crate::sock::{AF_VSOCK, EADDRNOTAVAIL, EHOSTUNREACH};
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const VMADDR_CID_ANY: u32 = u32::MAX;
pub const VMADDR_CID_LOCAL: u32 = 1;
pub const VMADDR_PORT_ANY: u32 = u32::MAX;
pub const IOCTL_VM_SOCKETS_GET_LOCAL_CID: u32 = 0x7b9;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VsockAddr {
    pub cid: u32,
    pub port: u32,
}

pub open spec fn spec_vs_le16(b0: u8, b1: u8) -> u16 {
    ((b0 as u16) | ((b1 as u16) << 8u16)) as u16
}

pub open spec fn spec_vs_le32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) as u32
}

fn vs_le16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        res == spec_vs_le16(b@[off as int], b@[off + 1]),
{
    let _len = b.len();
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

fn vs_le32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        res == spec_vs_le32(b@[off as int], b@[off + 1], b@[off + 2], b@[off + 3]),
{
    let _len = b.len();
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

impl VsockAddr {
    pub fn encode(self) -> (b: Vec<u8>)
        ensures
            b@.len() == 16,
            spec_vs_le16(b@[0], b@[1]) == AF_VSOCK,
            spec_vs_le32(b@[4], b@[5], b@[6], b@[7]) == self.port,
            spec_vs_le32(b@[8], b@[9], b@[10], b@[11]) == self.cid,
    {
        let mut b = Vec::with_capacity(16);
        let mut z: usize = 0;
        while z < 16
            invariant
                z <= 16,
                b@.len() == z,
            decreases 16 - z,
        {
            b.push(0u8);
            z = z + 1;
        }
        let port = self.port;
        let cid = self.cid;
        #[verifier::truncate] let f0 = (AF_VSOCK & 0xff) as u8;
        #[verifier::truncate] let f1 = (AF_VSOCK >> 8) as u8;
        #[verifier::truncate] let p0 = (port & 0xff) as u8;
        #[verifier::truncate] let p1 = ((port >> 8) & 0xff) as u8;
        #[verifier::truncate] let p2 = ((port >> 16) & 0xff) as u8;
        #[verifier::truncate] let p3 = (port >> 24) as u8;
        #[verifier::truncate] let c0 = (cid & 0xff) as u8;
        #[verifier::truncate] let c1 = ((cid >> 8) & 0xff) as u8;
        #[verifier::truncate] let c2 = ((cid >> 16) & 0xff) as u8;
        #[verifier::truncate] let c3 = (cid >> 24) as u8;
        b[0] = f0; b[1] = f1;
        b[4] = p0; b[5] = p1; b[6] = p2; b[7] = p3;
        b[8] = c0; b[9] = c1; b[10] = c2; b[11] = c3;
        proof {
            assert(spec_vs_le16(f0, f1) == AF_VSOCK) by (bit_vector)
                requires f0 == ((AF_VSOCK & 0xffu16) as u8), f1 == ((AF_VSOCK >> 8u16) as u8);
            assert(spec_vs_le32(p0, p1, p2, p3) == port) by (bit_vector)
                requires
                    p0 == ((port & 0xffu32) as u8),
                    p1 == (((port >> 8u32) & 0xffu32) as u8),
                    p2 == (((port >> 16u32) & 0xffu32) as u8),
                    p3 == ((port >> 24u32) as u8);
            assert(spec_vs_le32(c0, c1, c2, c3) == cid) by (bit_vector)
                requires
                    c0 == ((cid & 0xffu32) as u8),
                    c1 == (((cid >> 8u32) & 0xffu32) as u8),
                    c2 == (((cid >> 16u32) & 0xffu32) as u8),
                    c3 == ((cid >> 24u32) as u8);
        }
        b
    }

    pub fn parse(raw: &[u8]) -> (res: Result<Self, i32>)
        ensures
            res.is_ok() <==> (raw@.len() >= 16 && spec_vs_le16(raw@[0], raw@[1]) == AF_VSOCK),
            res.is_ok() ==> ({
                let a = res.unwrap();
                a.port == spec_vs_le32(raw@[4], raw@[5], raw@[6], raw@[7])
                    && a.cid == spec_vs_le32(raw@[8], raw@[9], raw@[10], raw@[11])
            }),
    {
        if raw.len() < 16 {
            return Err(EINVAL);
        }
        let fam = vs_le16(raw, 0);
        if fam != AF_VSOCK {
            return Err(EINVAL);
        }
        let port = vs_le32(raw, 4);
        let cid = vs_le32(raw, 8);
        Ok(VsockAddr { cid, port })
    }
}

pub fn verify_vsock_addr_roundtrip(a: VsockAddr) -> (ok: bool)
    ensures
        ok,
{
    let enc = a.encode();
    match VsockAddr::parse(&enc) {
        Ok(p) => p.cid == a.cid && p.port == a.port,
        Err(_) => false,
    }
}

pub fn vsock_bind_cid(cid: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> res.unwrap() == VMADDR_CID_LOCAL,
{
    if cid != VMADDR_CID_ANY && cid != VMADDR_CID_LOCAL {
        return Err(EADDRNOTAVAIL);
    }
    Ok(VMADDR_CID_LOCAL)
}

pub fn vsock_connect_cid(cid: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> res.unwrap() == VMADDR_CID_LOCAL,
{
    if cid != VMADDR_CID_LOCAL && cid != VMADDR_CID_ANY {
        return Err(EHOSTUNREACH);
    }
    Ok(VMADDR_CID_LOCAL)
}

pub fn vsock_port_clamp(raw: u32) -> (p: u32)
    ensures
        p >= 1024u32,
{
    if raw < 1024 { 1024 } else { raw }
}

pub fn vsock_backlog_clamp(backlog: i32) -> (b: usize)
    ensures
        b >= 1,
{
    if backlog < 1 { 1 } else { backlog as usize }
}

#[derive(Clone, Copy)]
pub struct VsockCredit {
    pub buf_alloc: u32,
    pub tx_cnt: u32,
    pub fwd_cnt: u32,
    pub peer_buf_alloc: u32,
    pub peer_fwd_cnt: u32,
}

impl VsockCredit {
    pub fn clamp_buf_alloc(req: u64) -> (res: u32)
        ensures
            4096u32 <= res && res <= 262144u32,
    {
        if req < 4096 {
            4096u32
        } else if req > 262144 {
            262144u32
        } else {
            req as u32
        }
    }

    pub fn credit_avail(&self) -> (avail: u32)
        ensures
            avail <= self.peer_buf_alloc,
    {
        let inflight = self.tx_cnt.wrapping_sub(self.peer_fwd_cnt);
        if inflight >= self.peer_buf_alloc {
            0
        } else {
            self.peer_buf_alloc - inflight
        }
    }

    pub fn can_send(&self, n: usize) -> (ok: bool)
        ensures
            ok ==> (n as u64) <= (self.peer_buf_alloc as u64),
    {
        let avail = self.credit_avail() as u64;
        (n as u64) <= avail
    }

    pub fn advance_tx(&mut self, n: u32)
        ensures
            final(self).tx_cnt == old(self).tx_cnt.wrapping_add(n),
    {
        self.tx_cnt = self.tx_cnt.wrapping_add(n);
    }

    pub fn advance_fwd(&mut self, n: u32)
        ensures
            final(self).fwd_cnt == old(self).fwd_cnt.wrapping_add(n),
    {
        self.fwd_cnt = self.fwd_cnt.wrapping_add(n);
    }
}

} // verus!
