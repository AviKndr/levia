// SPDX-License-Identifier: Apache-2.0
//! Verified Sans-IO sock protocol core extracted from `image/src/net/mod.rs`.
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const AF_UNIX: u16 = 1;
pub const AF_INET: u16 = 2;
pub const AF_INET6: u16 = 10;
pub const AF_NETLINK: u16 = 16;
pub const AF_PACKET: u16 = 17;
pub const AF_VSOCK: u16 = 40;

pub const SOCK_STREAM: u32 = 1;
pub const SOCK_DGRAM: u32 = 2;
pub const SOCK_RAW: u32 = 3;
pub const SOCK_SEQPACKET: u32 = 5;
pub const SOCK_NONBLOCK: u32 = 0o4000;
pub const SOCK_CLOEXEC: u32 = 0o2000000;

pub const MSG_OOB: u32 = 1;
pub const MSG_PEEK: u32 = 2;
pub const MSG_TRUNC: u32 = 0x20;
pub const MSG_DONTWAIT: u32 = 0x40;
pub const MSG_EOR: u32 = 0x80;
pub const MSG_WAITALL: u32 = 0x100;
pub const MSG_NOSIGNAL: u32 = 0x4000;
pub const MSG_CMSG_CLOEXEC: u32 = 0x4000_0000;
pub const MSG_ERRQUEUE: u32 = 0x2000;
pub const MSG_MORE: u32 = 0x8000;

pub const EADDRINUSE: i32 = 98;
pub const EADDRNOTAVAIL: i32 = 99;
pub const ENETUNREACH: i32 = 101;
pub const ECONNABORTED: i32 = 103;
pub const ECONNRESET: i32 = 104;
pub const EISCONN: i32 = 106;
pub const ENOTCONN: i32 = 107;
pub const ETIMEDOUT: i32 = 110;
pub const ECONNREFUSED: i32 = 111;
pub const EHOSTUNREACH: i32 = 113;
pub const EALREADY: i32 = 114;
pub const EINPROGRESS: i32 = 115;
pub const EDESTADDRREQ: i32 = 89;
pub const EMSGSIZE: i32 = 90;
pub const EPROTOTYPE: i32 = 91;
pub const ENOPROTOOPT: i32 = 92;
pub const EPROTONOSUPPORT: i32 = 93;
pub const ESOCKTNOSUPPORT: i32 = 94;
pub const EAFNOSUPPORT_: i32 = 97;
pub const ENOBUFS: i32 = 105;
pub const ESHUTDOWN: i32 = 108;
pub const ESRCH_: i32 = 3;
pub const ENXIO: i32 = 6;
pub const ENETDOWN: i32 = 100;
pub const EOPNOTSUPP_: i32 = 95;

pub const POLLIN: u16 = 1;
pub const POLLPRI: u16 = 2;
pub const POLLOUT: u16 = 4;
pub const POLLERR: u16 = 8;
pub const POLLHUP: u16 = 16;
pub const POLLRDHUP: u16 = 0x2000;

pub const SOL_SOCKET: u32 = 1;
pub const SCM_RIGHTS: u32 = 1;
pub const SCM_CREDENTIALS: u32 = 2;
pub const SCM_PIDFD: u32 = 4;
pub const SCM_MAX_FD: usize = 253;

pub const QPAGE: usize = 4096;

/// What every socket keeps whatever its family: the SOL_SOCKET options
/// (struct sock's sk_rcvtimeo, sk_sndbuf, ...), and the queue its sleepers
/// wait on.
pub fn socket_inode(cookie: u64) -> (ino: u64)
    ensures
        cookie <= u64::MAX - 0x1_0000u64 ==> ino == 0x1_0000u64 + cookie,
{
    0x1_0000u64.wrapping_add(cookie)
}

pub fn validate_sock_type(ty: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> res.unwrap() <= 0xfu32,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (ty & !(0xfu32 | SOCK_NONBLOCK | SOCK_CLOEXEC)) != 0 {
        return Err(EINVAL);
    }
    let kind = ty & 0xfu32;
    proof {
        assert((ty & 0xfu32) <= 0xfu32) by (bit_vector);
    }
    Ok(kind)
}

pub fn align8(n: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> n <= usize::MAX - 7usize,
        res.is_some() ==> ({
            let r = res.unwrap();
            r % 8 == 0 && r >= n && r < n + 8
        }),
{
    if n > usize::MAX - 7 {
        return None;
    }
    let n64 = n as u64;
    let r64 = (n64 + 7u64) & !7u64;
    let r = r64 as usize;
    proof {
        assert((r64 & 7u64) == 0u64 && (r64 % 8u64) == 0u64 && r64 >= n64 && r64 < n64 + 8u64)
            by (bit_vector)
            requires
                n64 <= 0xffff_ffff_ffff_fff8u64,
                r64 == (((n64 + 7u64) as u64) & !7u64);
    }
    Some(r)
}

pub fn scm_rights_count(payload_len: usize, cur_rights: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() ==> cur_rights + res.unwrap() <= SCM_MAX_FD,
        res.is_ok() ==> res.unwrap() * 4 <= payload_len,
{
    if cur_rights > SCM_MAX_FD {
        return Err(EINVAL);
    }
    let cnt = payload_len / 4;
    if cnt > SCM_MAX_FD - cur_rights {
        return Err(EINVAL);
    }
    Ok(cnt)
}

pub fn cmsg_fits(cur_len: usize, need: usize, controllen: usize) -> (ok: bool)
    ensures
        ok <==> (cur_len <= controllen && need <= controllen - cur_len),
{
    cur_len <= controllen && need <= controllen - cur_len
}

pub fn iov_add_checked(cur: usize, add: usize, max_total: usize) -> (res: Result<usize, i32>)
    requires
        cur <= max_total,
    ensures
        res.is_ok() ==> res.unwrap() == cur + add && res.unwrap() <= max_total,
        res.is_err() ==> res.unwrap_err() == EMSGSIZE,
{
    if add > max_total - cur {
        return Err(EMSGSIZE);
    }
    Ok(cur + add)
}

fn mod_le32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn mod_le64(b: &[u8], off: usize) -> (res: u64)
    requires
        off + 8 <= b@.len(),
{
    let _blen = b.len();
    let lo = mod_le32(b, off) as u64;
    let hi = mod_le32(b, off + 4) as u64;
    lo | (hi << 32)
}

pub fn parse_cmsg_hdr(c: &[u8], off: usize) -> (res: Result<(usize, u32, u32, usize), i32>)
    requires
        off <= c@.len(),
        c@.len() - off >= 16,
    ensures
        res.is_ok() ==> ({
            let (len, _level, _ty, next_off) = res.unwrap();
            len >= 16 && off + len <= c@.len() && next_off > off
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let clen = c.len();
    let len_u64 = mod_le64(c, off);
    let level = mod_le32(c, off + 8);
    let ty = mod_le32(c, off + 12);
    if len_u64 < 16 || len_u64 > (clen - off) as u64 {
        return Err(EINVAL);
    }
    let len = len_u64 as usize;
    let next_off = match align8(len) {
        Some(step) if step <= usize::MAX - off => off + step,
        _ => clen,
    };
    Ok((len, level, ty, next_off))
}

pub fn timeval_ns(v: &[u8]) -> (res: Result<u64, i32>)
    ensures
        v@.len() < 16 ==> res.is_err() && res.unwrap_err() == EINVAL,
{
    if v.len() < 16 {
        return Err(EINVAL);
    }
    #[verifier::truncate]
    let s = mod_le64(v, 0) as i64;
    #[verifier::truncate]
    let us = mod_le64(v, 8) as i64;
    if us < 0 || us >= 1_000_000 {
        return Err(EDOM);
    }
    if s < 0 {
        return Ok(0);
    }
    let s_u = s as u64;
    let us_ns = (us as u64) * 1000u64;
    let sec_ns = if s_u > u64::MAX / 1_000_000_000u64 {
        u64::MAX
    } else {
        s_u * 1_000_000_000u64
    };
    if sec_ns > u64::MAX - us_ns {
        Ok(u64::MAX)
    } else {
        Ok(sec_ns + us_ns)
    }
}

pub fn timespec_ns_parts(s: i64, ns: i64) -> (res: Result<u64, i32>)
    ensures
        (s < 0 || ns < 0 || ns >= 1_000_000_000i64) ==> (res.is_err() && res.unwrap_err() == EINVAL),
{
    if s < 0 || ns < 0 || ns >= 1_000_000_000 {
        return Err(EINVAL);
    }
    let s_u = s as u64;
    let ns_u = ns as u64;
    let sec_ns = if s_u > u64::MAX / 1_000_000_000u64 {
        u64::MAX
    } else {
        s_u * 1_000_000_000u64
    };
    if sec_ns > u64::MAX - ns_u {
        Ok(u64::MAX)
    } else {
        Ok(sec_ns + ns_u)
    }
}

pub fn clamp_sndbuf(v: i32) -> (res: u32)
    ensures
        4608u32 <= res && res <= (4u32 << 20u32),
{
    let x = if v < 2304 { 2304u32 } else { v as u32 };
    let doubled = if x > u32::MAX / 2 { u32::MAX } else { x * 2 };
    let cap = 4u32 << 20;
    proof {
        assert((4u32 << 20u32) == 4_194_304u32) by (bit_vector);
    }
    if doubled > cap { cap } else { doubled }
}

pub fn clamp_rcvbuf(v: i32) -> (res: u32)
    ensures
        2304u32 <= res && res <= (4u32 << 20u32),
{
    let x = if v < 1152 { 1152u32 } else { v as u32 };
    let doubled = if x > u32::MAX / 2 { u32::MAX } else { x * 2 };
    let cap = 4u32 << 20;
    proof {
        assert((4u32 << 20u32) == 4_194_304u32) by (bit_vector);
    }
    if doubled > cap { cap } else { doubled }
}

pub fn pack_linger(on: i32, secs: i32) -> (res: u64)
    ensures
        (res >> 32u64) <= 1u64,
{
    #[verifier::truncate]
    let on_u = on as u64;
    let on_bit = (on_u & 1u64) << 32;
    #[verifier::truncate]
    let s_u32 = secs as u32;
    let su = s_u32 as u64;
    let res = on_bit | su;
    proof {
        assert((((on_u & 1u64) << 32u64) | su) >> 32u64 <= 1u64) by (bit_vector)
            requires
                su <= 0xffff_ffffu64;
    }
    res
}

/// A FIFO of bytes kept in 4 KiB pages: socket buffers of megabytes (SO_SNDBUF
/// can ask for 4 MiB) never need one contiguous allocation -- the C keeps
/// such queues as lists of skbs for the same reason. A VecDeque<u8> doubling
/// past the page allocator's largest block was a kernel panic.
pub struct ByteQueue {
    pub pages: VecDeque<Vec<u8>>,
    pub head: usize,
    pub len: usize,
    spare: Vec<Vec<u8>>,
}

impl ByteQueue {
    spec fn spec_pages_concat(pages: Seq<Vec<u8>>, idx: int) -> Seq<u8>
        decreases pages.len() - idx,
    {
        if idx < 0 || idx >= pages.len() {
            Seq::empty()
        } else {
            pages[idx]@ + Self::spec_pages_concat(pages, idx + 1)
        }
    }

    pub closed spec fn view(&self) -> Seq<u8> {
        if self.pages@.len() == 0 {
            Seq::empty()
        } else {
            self.pages@[0]@.subrange(self.head as int, self.pages@[0]@.len() as int)
                + Self::spec_pages_concat(self.pages@, 1)
        }
    }

    pub closed spec fn spec_truesize(&self) -> int {
        (self.pages@.len() as int) * (QPAGE as int)
    }

    pub closed spec fn inv(&self) -> bool {
        if self.pages@.len() == 0 {
            self.head == 0 && self.len == 0
        } else {
            (forall|i: int| 0 <= i < self.pages@.len() ==> 1 <= (#[trigger] self.pages@[i])@.len() && self.pages@[i]@.len() <= QPAGE)
                && (forall|i: int| 0 <= i < self.pages@.len() - 1 ==> (#[trigger] self.pages@[i])@.len() == QPAGE)
                && self.head < self.pages@[0]@.len()
                && self.head < QPAGE
                && (self.len as int) == self.view().len()
                && self.len <= usize::MAX - 2 * QPAGE
        }
    }

    proof fn lemma_pages_concat_len(pages: Seq<Vec<u8>>, idx: int)
        requires
            0 <= idx <= pages.len(),
            forall|i: int| 0 <= i < pages.len() ==> 1 <= (#[trigger] pages[i])@.len() && pages[i]@.len() <= QPAGE,
            forall|i: int| 0 <= i < pages.len() - 1 ==> (#[trigger] pages[i])@.len() == QPAGE,
        ensures
            idx < pages.len() ==> Self::spec_pages_concat(pages, idx).len()
                == (pages.len() - 1 - idx) * (QPAGE as int) + pages[pages.len() - 1]@.len(),
            idx == pages.len() ==> Self::spec_pages_concat(pages, idx).len() == 0,
        decreases pages.len() - idx,
    {
        if idx < pages.len() {
            Self::lemma_pages_concat_len(pages, idx + 1);
            if idx == pages.len() - 1 {
                assert(Self::spec_pages_concat(pages, idx) =~= pages[idx]@ + Seq::<u8>::empty());
            } else {
                assert(pages[idx]@.len() == QPAGE);
            }
        }
    }

    proof fn lemma_pages_concat_append(pages: Seq<Vec<u8>>, new_pg: Vec<u8>, idx: int)
        requires
            0 <= idx <= pages.len(),
        ensures
            Self::spec_pages_concat(pages.push(new_pg), idx)
                =~= Self::spec_pages_concat(pages, idx) + new_pg@,
        decreases pages.len() - idx,
    {
        if idx == pages.len() {
            let p2 = pages.push(new_pg);
            assert(p2[idx] == new_pg);
            assert(Self::spec_pages_concat(p2, idx + 1) =~= Seq::<u8>::empty());
            assert(Self::spec_pages_concat(p2, idx) =~= new_pg@ + Seq::<u8>::empty());
        } else {
            let p2 = pages.push(new_pg);
            assert(p2[idx] == pages[idx]);
            Self::lemma_pages_concat_append(pages, new_pg, idx + 1);
            assert(Self::spec_pages_concat(p2, idx) =~= pages[idx]@ + Self::spec_pages_concat(p2, idx + 1));
        }
    }

    proof fn lemma_pages_concat_index(pages: Seq<Vec<u8>>, idx: int, pos: int)
        requires
            0 <= idx < pages.len(),
            forall|i: int| 0 <= i < pages.len() ==> 1 <= (#[trigger] pages[i])@.len() && pages[i]@.len() <= QPAGE,
            forall|i: int| 0 <= i < pages.len() - 1 ==> (#[trigger] pages[i])@.len() == QPAGE,
            0 <= pos < Self::spec_pages_concat(pages, idx).len(),
        ensures
            idx + pos / (QPAGE as int) < pages.len(),
            pos % (QPAGE as int) < pages[idx + pos / (QPAGE as int)]@.len(),
            Self::spec_pages_concat(pages, idx)[pos]
                == pages[idx + pos / (QPAGE as int)]@[pos % (QPAGE as int)],
        decreases pages.len() - idx,
    {
        if pos < pages[idx]@.len() {
            assert(pos / (QPAGE as int) == 0);
            assert(pos % (QPAGE as int) == pos);
        } else {
            Self::lemma_pages_concat_len(pages, idx + 1);
            assert(idx < pages.len() - 1);
            assert(pages[idx]@.len() == QPAGE);
            let rest_pos = pos - (QPAGE as int);
            Self::lemma_pages_concat_index(pages, idx + 1, rest_pos);
            assert(pos / (QPAGE as int) == 1 + rest_pos / (QPAGE as int));
            assert(pos % (QPAGE as int) == rest_pos % (QPAGE as int));
        }
    }

    proof fn lemma_pages_concat_pop_front(pages: Seq<Vec<u8>>)
        requires
            pages.len() >= 2,
        ensures
            Self::spec_pages_concat(pages, 1)
                =~= pages[1]@ + Self::spec_pages_concat(pages.drop_first(), 1),
    {
        assert(Self::spec_pages_concat(pages, 1) =~= pages[1]@ + Self::spec_pages_concat(pages, 2));
        Self::lemma_pages_concat_shift(pages, 2);
    }

    proof fn lemma_pages_concat_shift(pages: Seq<Vec<u8>>, idx: int)
        requires
            1 <= idx <= pages.len(),
        ensures
            Self::spec_pages_concat(pages, idx)
                =~= Self::spec_pages_concat(pages.drop_first(), idx - 1),
        decreases pages.len() - idx,
    {
        if idx == pages.len() {
            assert(Self::spec_pages_concat(pages, idx) =~= Seq::<u8>::empty());
            assert(Self::spec_pages_concat(pages.drop_first(), idx - 1) =~= Seq::<u8>::empty());
        } else {
            assert(pages.drop_first()[idx - 1] == pages[idx]);
            Self::lemma_pages_concat_shift(pages, idx + 1);
        }
    }

    proof fn lemma_truesize_bound(&self)
        requires
            self.inv(),
        ensures
            self.len == 0 ==> self.spec_truesize() == 0,
            self.spec_truesize() <= (self.len as int) + 2 * (QPAGE as int),
    {
        if self.pages@.len() == 0 {
            assert(self.spec_truesize() == 0);
        } else {
            Self::lemma_pages_concat_len(self.pages@, 1);
            let p0 = self.pages@[0]@.subrange(self.head as int, self.pages@[0]@.len() as int);
            assert((self.len as int) == p0.len() + Self::spec_pages_concat(self.pages@, 1).len());
            if self.pages@.len() == 1 {
                assert(self.spec_truesize() == QPAGE as int);
            } else {
                assert(self.pages@[0]@.len() == QPAGE);
                assert(p0.len() == QPAGE - self.head);
                assert(Self::spec_pages_concat(self.pages@, 1).len()
                    == (self.pages@.len() - 2) * (QPAGE as int) + self.pages@[self.pages@.len() - 1]@.len());
                assert(self.pages@[self.pages@.len() - 1]@.len() >= 1);
                assert(self.spec_truesize() == (self.pages@.len() as int) * (QPAGE as int));
            }
        }
    }

    pub const fn new() -> (q: ByteQueue)
        ensures
            q.inv(),
            q.view() =~= Seq::<u8>::empty(),
    {
        ByteQueue { pages: VecDeque::new(), head: 0, len: 0, spare: Vec::new() }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn len(&self) -> (res: usize)
        requires
            self.inv(),
        ensures
            (res as int) == self.view().len(),
    {
        self.len
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn is_empty(&self) -> (res: bool)
        requires
            self.inv(),
        ensures
            res <==> (self.view().len() == 0),
    {
        self.len == 0
    }

    pub fn truesize(&self) -> (res: usize)
        requires
            self.inv(),
        ensures
            (res as int) == self.spec_truesize(),
            (res as int) <= self.view().len() + 2 * (QPAGE as int),
    {
        proof {
            self.lemma_truesize_bound();
        }
        self.pages.len() * QPAGE
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn clear(&mut self)
        ensures
            final(self).inv(),
            final(self).view() =~= Seq::<u8>::empty(),
    {
        while !vfs::vops::vecdeque_is_empty(&self.pages)
            decreases self.pages@.len(),
        {
            if let Some(mut p) = self.pages.pop_front() {
                if self.spare.len() < 16 {
                    p.clear();
                    self.spare.push(p);
                }
            }
        }
        self.head = 0;
        self.len = 0;
    }

    pub fn clear_and_release(&mut self)
        ensures
            final(self).inv(),
            final(self).view() =~= Seq::<u8>::empty(),
    {
        self.pages.clear();
        self.spare.clear();
        self.head = 0;
        self.len = 0;
    }

    pub fn release_spare(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).view() =~= old(self).view(),
    {
        self.spare.clear();
    }

    fn push_new_page(&mut self, chunk: &[u8])
        requires
            old(self).inv(),
            old(self).pages@.len() == 0 || old(self).pages@[old(self).pages@.len() - 1]@.len() == QPAGE,
            1 <= chunk@.len() && chunk@.len() <= QPAGE,
            old(self).view().len() + chunk@.len() <= usize::MAX - 2 * QPAGE,
        ensures
            final(self).inv(),
            final(self).view() =~= old(self).view() + chunk@,
    {
        let _n = self.pages.len();
        let mut pg = match self.spare.pop() {
            Some(mut p) => {
                p.clear();
                p
            }
            None => Vec::with_capacity(QPAGE),
        };
        pg.extend_from_slice(chunk);
        proof {
            if _n > 0 {
                Self::lemma_pages_concat_append(self.pages@, pg, 1);
            }
        }
        self.pages.push_back(pg);
        self.len += chunk.len();
        proof {
            if _n == 0 {
                assert(self.pages@ =~= seq![pg]);
                assert(Self::spec_pages_concat(self.pages@, 1) =~= Seq::<u8>::empty());
                assert(self.view() =~= pg@);
            } else {
                assert(self.pages@ =~= old(self).pages@.push(pg));
                assert(self.pages@[0] == old(self).pages@[0]);
                assert(self.view() =~= old(self).view() + chunk@);
            }
        }
    }

    fn push_fill_last(&mut self, chunk: &[u8])
        requires
            old(self).inv(),
            old(self).pages@.len() >= 1,
            1 <= chunk@.len(),
            old(self).pages@[old(self).pages@.len() - 1]@.len() + chunk@.len() <= QPAGE,
            old(self).view().len() + chunk@.len() <= usize::MAX - 2 * QPAGE,
        ensures
            final(self).inv(),
            final(self).view() =~= old(self).view() + chunk@,
    {
        let _n = self.pages.len();
        let mut last = self.pages.pop_back().unwrap();
        proof {
            let mid_pages = self.pages@;
            assert(mid_pages =~= old(self).pages@.drop_last());
            assert(mid_pages.push(last) =~= old(self).pages@);
            if mid_pages.len() > 0 {
                Self::lemma_pages_concat_append(mid_pages, last, 1);
            }
        }
        last.extend_from_slice(chunk);
        proof {
            let mid_pages = self.pages@;
            assert(mid_pages =~= old(self).pages@.drop_last());
            if mid_pages.len() > 0 {
                Self::lemma_pages_concat_append(mid_pages, last, 1);
            }
        }
        self.pages.push_back(last);
        self.len += chunk.len();
        proof {
            let old_last_vec = old(self).pages@[old(self).pages@.len() - 1];
            let old_last = old_last_vec@;
            let mid_pages = old(self).pages@.drop_last();
            assert(old(self).pages@ =~= mid_pages.push(old_last_vec));
            if _n == 1 {
                assert(old(self).pages@ =~= seq![old(self).pages@[0]]);
                assert(Self::spec_pages_concat(old(self).pages@, 1) =~= Seq::<u8>::empty());
                assert(self.pages@ =~= seq![last]);
                assert(Self::spec_pages_concat(self.pages@, 1) =~= Seq::<u8>::empty());
                assert(last@.subrange(self.head as int, last@.len() as int)
                    =~= old_last.subrange(self.head as int, old_last.len() as int) + chunk@);
                assert(self.view() =~= old(self).view() + chunk@);
            } else {
                assert(self.pages@ =~= mid_pages.push(last));
                assert(self.pages@[0] == old(self).pages@[0]);
                assert(Self::spec_pages_concat(self.pages@, 1)
                    =~= Self::spec_pages_concat(mid_pages, 1) + old_last + chunk@);
                assert(Self::spec_pages_concat(old(self).pages@, 1)
                    =~= Self::spec_pages_concat(mid_pages, 1) + old_last);
                assert(self.view() =~= old(self).view() + chunk@);
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn push(&mut self, data: &[u8])
        requires
            old(self).inv(),
            old(self).view().len() + data@.len() <= usize::MAX - 2 * QPAGE,
        ensures
            final(self).inv(),
            final(self).view() =~= old(self).view() + data@,
    {
        let mut off: usize = 0;
        while off < data.len()
            invariant
                self.inv(),
                0 <= off <= data@.len(),
                self.len == old(self).len + off,
                self.len + (data@.len() - off) <= usize::MAX - 2 * QPAGE,
                self.view() =~= old(self).view() + data@.take(off as int),
            decreases data@.len() - off,
        {
            let n = self.pages.len();
            let need_new = n == 0 || self.pages[n - 1].len() == QPAGE;
            let k = if need_new {
                let rem = data.len() - off;
                if QPAGE < rem { QPAGE } else { rem }
            } else {
                let room = QPAGE - self.pages[n - 1].len();
                let rem = data.len() - off;
                if room < rem { room } else { rem }
            };
            if need_new {
                self.push_new_page(&data[off..off + k]);
            } else {
                self.push_fill_last(&data[off..off + k]);
            }
            proof {
                assert(data@.take((off + k) as int) =~= data@.take(off as int) + data@.subrange(off as int, (off + k) as int));
            }
            off += k;
        }
        proof {
            assert(data@.take(data@.len() as int) =~= data@);
        }
    }

    /// Append a pre-filled `1..=QPAGE` page directly without copying when the
    /// queue is empty or its tail page is full.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn push_page_vec(&mut self, pg: Vec<u8>)
        requires
            old(self).inv(),
            1 <= pg@.len() && pg@.len() <= QPAGE,
            old(self).view().len() + pg@.len() <= usize::MAX - 2 * QPAGE,
        ensures
            final(self).inv(),
            final(self).view() =~= old(self).view() + pg@,
    {
        let n = self.pages.len();
        if n == 0 || self.pages[n - 1].len() == QPAGE {
            let k = pg.len();
            proof {
                if n > 0 {
                    Self::lemma_pages_concat_append(self.pages@, pg, 1);
                }
            }
            self.pages.push_back(pg);
            self.len += k;
            proof {
                if n == 0 {
                    assert(self.pages@ =~= seq![pg]);
                    assert(Self::spec_pages_concat(self.pages@, 1) =~= Seq::<u8>::empty());
                    assert(self.view() =~= pg@);
                } else {
                    assert(self.pages@ =~= old(self).pages@.push(pg));
                    assert(self.pages@[0] == old(self).pages@[0]);
                    assert(self.view() =~= old(self).view() + pg@);
                }
            }
        } else {
            self.push(pg.as_slice());
        }
    }

    /// Pop up to `max_len` bytes from the front as owned `(buf, start, end)` chunks,
    /// moving full front pages out zero-copy and only slicing a partial tail page.
    pub fn pop_front_chunks(&mut self, max_len: usize) -> (res: (Vec<(Vec<u8>, usize, usize)>, usize))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            res.1 <= max_len,
            res.1 <= old(self).view().len(),
            forall|i: int| 0 <= i < res.0@.len() ==>
                (#[trigger] res.0@[i]).1 <= res.0@[i].2 && res.0@[i].2 <= res.0@[i].0@.len(),
    {
        if self.len == 0 || max_len == 0 {
            return (Vec::new(), 0);
        }
        let want = if max_len < self.len { max_len } else { self.len };
        let mut out: Vec<(Vec<u8>, usize, usize)> = Vec::new();
        let mut done: usize = 0;
        while done < want
            invariant
                self.inv(),
                0 <= done <= want <= old(self).len,
                want <= max_len,
                self.len == old(self).len - done,
                forall|i: int| 0 <= i < out@.len() ==>
                    (#[trigger] out@[i]).1 <= out@[i].2 && out@[i].2 <= out@[i].0@.len(),
            decreases want - done,
        {
            proof {
                if self.pages@.len() == 0 {
                    assert(false);
                }
                Self::lemma_pages_concat_len(self.pages@, 1);
            }
            let p0_len = self.pages[0].len();
            let avail = p0_len - self.head;
            let rem = want - done;
            if rem >= avail {
                let start = self.head;
                let ghost old_pages = self.pages@;
                proof {
                    if old_pages.len() >= 2 {
                        Self::lemma_pages_concat_pop_front(old_pages);
                    }
                }
                let pg = self.pages.pop_front().unwrap();
                self.head = 0;
                self.len -= avail;
                done += avail;
                proof {
                    if old_pages.len() == 1 {
                        assert(self.pages@.len() == 0);
                        assert(self.len == 0);
                    } else {
                        assert(self.pages@ =~= old_pages.drop_first());
                        assert(self.pages@[0] == old_pages[1]);
                        assert(self.pages@[0]@.subrange(0, self.pages@[0]@.len() as int) =~= old_pages[1]@);
                        assert(self.view() =~= Self::spec_pages_concat(old_pages, 1));
                    }
                }
                out.push((pg, start, p0_len));
            } else {
                let start = self.head;
                let end = start + rem;
                let mut tail: Vec<u8> = Vec::with_capacity(rem);
                vfs::vops::vec_extend_from_slice(&mut tail, &self.pages[0].as_slice()[start..end]);
                self.head = end;
                self.len -= rem;
                done += rem;
                proof {
                    assert(self.head < self.pages@[0]@.len());
                    assert(self.pages@[0]@.subrange(self.head as int, self.pages@[0]@.len() as int).len()
                        == (avail - rem) as int);
                }
                out.push((tail, 0, rem));
            }
        }
        (out, done)
    }

    /// Copy bytes [start, start + out.len()) out without consuming them.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn copy_out(&self, start: usize, out: &mut [u8])
        requires
            self.inv(),
            start + old(out)@.len() <= self.view().len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            final(out)@ =~= self.view().subrange(start as int, (start + old(out)@.len()) as int),
    {
        proof {
            if self.pages@.len() > 0 {
                Self::lemma_pages_concat_len(self.pages@, 1);
            }
        }
        let mut pos = self.head + start;
        let mut done: usize = 0;
        let out_len = out.len();
        while done < out_len
            invariant
                self.inv(),
                0 <= done <= out_len,
                out@.len() == out_len,
                start + out_len <= self.len,
                pos == self.head + start + done,
                forall|j: int| 0 <= j < done ==> out@[j] == self.view()[start as int + j],
            decreases out_len - done,
        {
            let pg = pos / QPAGE;
            let off = pos % QPAGE;
            proof {
                let vpos = (start + done) as int;
                assert(0 <= vpos < self.view().len());
                let p0 = self.pages@[0]@.subrange(self.head as int, self.pages@[0]@.len() as int);
                if vpos < p0.len() {
                    assert(pos < self.pages@[0]@.len() <= QPAGE);
                    assert(pg == 0 && off == pos);
                } else {
                    assert(self.pages@.len() >= 2);
                    assert(self.pages@[0]@.len() == QPAGE);
                    let rpos = vpos - p0.len();
                    assert(pos == (QPAGE as int) + rpos);
                    Self::lemma_pages_concat_index(self.pages@, 1, rpos);
                    assert(pg == 1 + rpos / (QPAGE as int));
                    assert(off == rpos % (QPAGE as int));
                }
            }
            let p_len = self.pages[pg].len();
            let avail = p_len - off;
            let rem = out_len - done;
            let k = if avail < rem { avail } else { rem };
            #[cfg(verus_keep_ghost)]
            {
                let mut j: usize = 0;
                while j < k
                    invariant
                        self.inv(),
                        0 <= j <= k <= avail,
                        start + out_len <= self.len,
                        done + k <= out_len,
                        out@.len() == out_len,
                        pg < self.pages@.len(),
                        off + avail == self.pages@[pg as int]@.len(),
                        pos == self.head + start + done,
                        pg == pos / QPAGE,
                        off == pos % QPAGE,
                        forall|m: int| 0 <= m < done + j ==> out@[m] == self.view()[start as int + m],
                    decreases k - j,
                {
                    let b = self.pages[pg][off + j];
                    proof {
                        let vpos = (start + done + j) as int;
                        let p0 = self.pages@[0]@.subrange(self.head as int, self.pages@[0]@.len() as int);
                        if pg == 0 {
                            assert(off + j == self.head + start + done + j);
                            assert(vpos < p0.len());
                            assert(self.view()[vpos] == p0[vpos]);
                        } else {
                            assert(self.pages@[0]@.len() == QPAGE);
                            let rpos = vpos - p0.len();
                            assert(rpos + (QPAGE as int) == pos + j);
                            assert(0 <= rpos < Self::spec_pages_concat(self.pages@, 1).len());
                            assert((pos + j) / (QPAGE as int) == pg && (pos + j) % (QPAGE as int) == off + j) by (nonlinear_arith)
                                requires
                                    pg == pos / QPAGE,
                                    off == pos % QPAGE,
                                    off + j < QPAGE;
                            assert(1 + rpos / (QPAGE as int) == pg && rpos % (QPAGE as int) == off + j) by (nonlinear_arith)
                                requires
                                    rpos >= 0,
                                    rpos + (QPAGE as int) == pos + j,
                                    (pos + j) / (QPAGE as int) == pg,
                                    (pos + j) % (QPAGE as int) == off + j,
                                    QPAGE == 4096;
                            Self::lemma_pages_concat_index(self.pages@, 1, rpos);
                            assert(self.view()[vpos] == Self::spec_pages_concat(self.pages@, 1)[rpos]);
                        }
                        assert(b == self.view()[vpos]);
                    }
                    out[done + j] = b;
                    j += 1;
                }
            }
            #[cfg(not(verus_keep_ghost))]
            {
                out[done..done + k].copy_from_slice(&self.pages[pg][off..off + k]);
            }
            done += k;
            pos += k;
        }
        proof {
            assert(out@ =~= self.view().subrange(start as int, (start + out_len) as int));
        }
    }

    pub fn append_to_vec(&self, start: usize, count: usize, dst: &mut Vec<u8>)
        requires
            self.inv(),
            start <= self.view().len(),
            count <= self.view().len() - start,
            old(dst)@.len() + count <= usize::MAX,
        ensures
            final(dst)@.len() == old(dst)@.len() + count,
            forall|k: int| 0 <= k < old(dst)@.len() ==> final(dst)@[k] == old(dst)@[k],
    {
        if count == 0 {
            return;
        }
        let mut done: usize = 0;
        let mut pos = self.head + start;
        let _old_len = dst.len();
        while done < count
            invariant
                self.inv(),
                start <= self.len,
                count <= self.len - start,
                0 <= done <= count,
                pos == self.head + start + done,
                dst@.len() == _old_len + done,
                _old_len + count <= usize::MAX,
                forall|k: int| 0 <= k < _old_len ==> dst@[k] == old(dst)@[k],
            decreases count - done,
        {
            let pg = pos / QPAGE;
            let off = pos % QPAGE;
            proof {
                let vpos = (start + done) as int;
                assert(0 <= vpos < self.view().len());
                let p0 = self.pages@[0]@.subrange(self.head as int, self.pages@[0]@.len() as int);
                if vpos < p0.len() {
                    assert(pos < self.pages@[0]@.len() <= QPAGE);
                    assert(pg == 0 && off == pos);
                } else {
                    assert(self.pages@.len() >= 2);
                    assert(self.pages@[0]@.len() == QPAGE);
                    let rpos = vpos - p0.len();
                    assert(pos == (QPAGE as int) + rpos);
                    Self::lemma_pages_concat_index(self.pages@, 1, rpos);
                    assert(pg == 1 + rpos / (QPAGE as int));
                    assert(off == rpos % (QPAGE as int));
                }
            }
            let p_len = self.pages[pg].len();
            let avail = p_len - off;
            let rem = count - done;
            let k = if avail < rem { avail } else { rem };
            vfs::vops::vec_extend_from_slice(dst, &self.pages[pg].as_slice()[off..off + k]);
            done += k;
            pos += k;
        }
    }

    pub fn get(&self, i: usize) -> (b: u8)
        requires
            self.inv(),
            (i as int) < self.view().len(),
        ensures
            b == self.view()[i as int],
    {
        let mut buf = [0u8; 1];
        self.copy_out(i, &mut buf);
        buf[0]
    }

    /// Drop `n` bytes from the front.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn consume(&mut self, n: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            ({
                let drop_n: int = if (n as int) <= old(self).view().len() { n as int } else { old(self).view().len() as int };
                final(self).view() =~= old(self).view().skip(drop_n)
            }),
    {
        if n >= self.len {
            self.clear();
            return;
        }
        proof {
            assert(Self::spec_pages_concat(self.pages@, 0).skip(self.head as int) =~= old(self).view());
        }
        self.head += n;
        self.len -= n;
        while self.head >= QPAGE
            invariant
                self.pages@.len() >= 1,
                forall|i: int| 0 <= i < self.pages@.len() ==> 1 <= (#[trigger] self.pages@[i])@.len() && self.pages@[i]@.len() <= QPAGE,
                forall|i: int| 0 <= i < self.pages@.len() - 1 ==> (#[trigger] self.pages@[i])@.len() == QPAGE,
                self.len > 0,
                self.len <= usize::MAX - 2 * QPAGE,
                self.head + self.len <= usize::MAX - QPAGE,
                self.pages@.len() == 1 ==> self.head < self.pages@[0]@.len(),
                (self.pages@[0]@.len() - self.head as int) + Self::spec_pages_concat(self.pages@, 1).len() == self.len,
                self.head >= QPAGE ==> self.pages@.len() >= 2,
                Self::spec_pages_concat(self.pages@, 0).skip(self.head as int) =~= old(self).view().skip(n as int),
            decreases self.head,
        {
            proof {
                Self::lemma_pages_concat_len(self.pages@, 1);
                if self.pages@.len() == 1 {
                    assert(false);
                }
                assert(self.pages@[0]@.len() == QPAGE);
                Self::lemma_pages_concat_pop_front(self.pages@);
                Self::lemma_pages_concat_shift(self.pages@, 1);
                assert(Self::spec_pages_concat(self.pages@, 0)
                    =~= self.pages@[0]@ + Self::spec_pages_concat(self.pages@.drop_first(), 0));
                assert(Self::spec_pages_concat(self.pages@, 0).skip(self.head as int)
                    =~= Self::spec_pages_concat(self.pages@.drop_first(), 0).skip((self.head - QPAGE) as int));
            }
            if let Some(mut p) = self.pages.pop_front() {
                if self.spare.len() < 16 {
                    p.clear();
                    self.spare.push(p);
                }
            }
            self.head -= QPAGE;
        }
        proof {
            if self.pages@.len() == 1 {
                assert(self.head < self.pages@[0]@.len());
            } else {
                assert(self.pages@[0]@.len() == QPAGE);
            }
            assert(Self::spec_pages_concat(self.pages@, 0).skip(self.head as int) =~= self.view());
        }
    }
}

// ---- Classic BPF (socket filter VM, uapi/linux/filter.h) -----------------------------

pub const BPF_MAXINSNS: usize = 4096;
pub const BPF_MEMWORDS: usize = 16;
pub const SKF_AD_OFF: u32 = 0xffff_f000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CbpfInsn {
    pub code: u16,
    pub jt: u8,
    pub jf: u8,
    pub k: u32,
}

pub fn parse_cbpf_insns(raw: &[u8]) -> Option<Vec<CbpfInsn>> {
    if raw.len() == 0 || (raw.len() % 8) != 0 {
        return None;
    }
    let count = raw.len() / 8;
    if count > BPF_MAXINSNS {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            count * 8 == raw@.len(),
        decreases count - i,
    {
        let off = i * 8;
        let code = (raw[off] as u16) | ((raw[off + 1] as u16) << 8);
        let jt = raw[off + 2];
        let jf = raw[off + 3];
        let k = (raw[off + 4] as u32)
            | ((raw[off + 5] as u32) << 8)
            | ((raw[off + 6] as u32) << 16)
            | ((raw[off + 7] as u32) << 24);
        out.push(CbpfInsn { code, jt, jf, k });
        i += 1;
    }
    Some(out)
}

pub fn validate_cbpf(insns: &[CbpfInsn]) -> bool {
    let n = insns.len();
    if n == 0 || n > BPF_MAXINSNS {
        return false;
    }
    let last = insns[n - 1];
    if (last.code & 0x07) != 0x06 {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= BPF_MAXINSNS,
            n == insns@.len(),
        decreases n - i,
    {
        let insn = insns[i];
        let cls = insn.code & 0x07;
        let mode = insn.code & 0xe0;
        let sz = insn.code & 0x18;
        let op = insn.code & 0xf0;
        let src = insn.code & 0x08;
        if cls == 0x00 || cls == 0x01 {
            // LD / LDX
            if mode == 0x60 && (insn.k as usize) >= BPF_MEMWORDS {
                return false;
            }
            if cls == 0x00 {
                if !(mode == 0x00 || mode == 0x20 || mode == 0x40 || mode == 0x60 || mode == 0x80 || mode == 0xa0) {
                    return false;
                }
                if (mode == 0x20 || mode == 0x40) && sz == 0x18 {
                    return false;
                }
            } else {
                if !(mode == 0x00 || mode == 0x60 || mode == 0x80 || mode == 0xa0) {
                    return false;
                }
            }
        } else if cls == 0x02 || cls == 0x03 {
            // ST / STX
            if (insn.k as usize) >= BPF_MEMWORDS {
                return false;
            }
        } else if cls == 0x04 {
            // ALU
            if op > 0xa0 {
                return false;
            }
            if (op == 0x30 || op == 0x90) && src == 0 && insn.k == 0 {
                return false;
            }
        } else if cls == 0x05 {
            // JMP (must stay forward within insns)
            if op == 0x00 {
                let target = (i as u64) + 1u64 + (insn.k as u64);
                if target >= (n as u64) {
                    return false;
                }
            } else if op == 0x10 || op == 0x20 || op == 0x30 || op == 0x40 {
                let t1 = (i as u64) + 1u64 + (insn.jt as u64);
                let t2 = (i as u64) + 1u64 + (insn.jf as u64);
                if t1 >= (n as u64) || t2 >= (n as u64) {
                    return false;
                }
            } else {
                return false;
            }
        } else if cls == 0x06 {
            // RET
            if sz == 0x18 {
                return false;
            }
        } else if cls == 0x07 {
            // MISC
            if op != 0x00 && op != 0x80 {
                return false;
            }
        } else {
            return false;
        }
        i += 1;
    }
    true
}

fn cbpf_load_pkt(pkt: &[u8], off: u64, sz: u16, proto: u16, ifindex: u32, mark: u32) -> Option<u32> {
    if off >= (SKF_AD_OFF as u64) && off < (SKF_AD_OFF as u64) + 64u64 {
        let ad = (off - (SKF_AD_OFF as u64)) as u32;
        return match ad {
            0 => Some(proto as u32),
            4 => Some(0), // PACKET_HOST
            12 => Some(ifindex),
            20 => Some(mark),
            _ => Some(0),
        };
    }
    let width: u64 = match sz {
        0x00 => 4,
        0x08 => 2,
        0x10 => 1,
        _ => return None,
    };
    let n = pkt.len() as u64;
    if off > n || width > n - off {
        return None;
    }
    let idx = off as usize;
    match sz {
        0x00 => Some(
            ((pkt[idx] as u32) << 24)
                | ((pkt[idx + 1] as u32) << 16)
                | ((pkt[idx + 2] as u32) << 8)
                | (pkt[idx + 3] as u32),
        ),
        0x08 => Some(((pkt[idx] as u32) << 8) | (pkt[idx + 1] as u32)),
        _ => Some(pkt[idx] as u32),
    }
}

pub fn run_cbpf(insns: &[CbpfInsn], pkt: &[u8], proto: u16, ifindex: u32, mark: u32) -> u32 {
    if insns.len() == 0 || insns.len() > BPF_MAXINSNS {
        return 0;
    }
    let mut a: u32 = 0;
    let mut x: u32 = 0;
    let mut mem = [0u32; 16];
    let mut pc: usize = 0;
    let mut fuel: usize = insns.len();
    while fuel > 0
        invariant
            pc <= insns@.len(),
            insns@.len() <= BPF_MAXINSNS,
        decreases fuel,
    {
        if pc >= insns.len() {
            return 0;
        }
        let insn = insns[pc];
        let cls = insn.code & 0x07;
        let mode = insn.code & 0xe0;
        let sz = insn.code & 0x18;
        let op = insn.code & 0xf0;
        let src_flag = insn.code & 0x08;
        fuel -= 1;

        if cls == 0x00 {
            if mode == 0x00 {
                a = insn.k;
            } else if mode == 0x20 {
                match cbpf_load_pkt(pkt, insn.k as u64, sz, proto, ifindex, mark) {
                    Some(v) => a = v,
                    None => return 0,
                }
            } else if mode == 0x40 {
                let off = ((x as u64) + (insn.k as u64)) & 0xffff_ffffu64;
                match cbpf_load_pkt(pkt, off, sz, proto, ifindex, mark) {
                    Some(v) => a = v,
                    None => return 0,
                }
            } else if mode == 0x60 {
                if (insn.k as usize) >= 16 { return 0; }
                a = mem[insn.k as usize];
            } else if mode == 0x80 {
                a = if pkt.len() > (u32::MAX as usize) { u32::MAX } else { pkt.len() as u32 };
            } else {
                return 0;
            }
            pc += 1;
        } else if cls == 0x01 {
            if mode == 0x00 {
                x = insn.k;
            } else if mode == 0x60 {
                if (insn.k as usize) >= 16 { return 0; }
                x = mem[insn.k as usize];
            } else if mode == 0x80 {
                x = if pkt.len() > (u32::MAX as usize) { u32::MAX } else { pkt.len() as u32 };
            } else if mode == 0xa0 {
                if (insn.k as usize) >= pkt.len() { return 0; }
                x = ((pkt[insn.k as usize] & 0x0f) as u32) << 2;
            } else {
                return 0;
            }
            pc += 1;
        } else if cls == 0x02 {
            if (insn.k as usize) >= 16 { return 0; }
            mem[insn.k as usize] = a;
            pc += 1;
        } else if cls == 0x03 {
            if (insn.k as usize) >= 16 { return 0; }
            mem[insn.k as usize] = x;
            pc += 1;
        } else if cls == 0x04 {
            let rhs = if src_flag != 0 { x } else { insn.k };
            if op == 0x00 {
                a = a.wrapping_add(rhs);
            } else if op == 0x10 {
                a = a.wrapping_sub(rhs);
            } else if op == 0x20 {
                a = a.wrapping_mul(rhs);
            } else if op == 0x30 {
                if rhs == 0 { return 0; }
                a = a / rhs;
            } else if op == 0x40 {
                a = a | rhs;
            } else if op == 0x50 {
                a = a & rhs;
            } else if op == 0x60 {
                a = if rhs >= 32 { 0 } else { a << rhs };
            } else if op == 0x70 {
                a = if rhs >= 32 { 0 } else { a >> rhs };
            } else if op == 0x80 {
                a = 0u32.wrapping_sub(a);
            } else if op == 0x90 {
                if rhs == 0 { return 0; }
                a = a % rhs;
            } else if op == 0xa0 {
                a = a ^ rhs;
            } else {
                return 0;
            }
            pc += 1;
        } else if cls == 0x05 {
            let rhs = if src_flag != 0 { x } else { insn.k };
            let next = if op == 0x00 {
                (pc as u64) + 1u64 + (insn.k as u64)
            } else {
                let cond = if op == 0x10 {
                    a == rhs
                } else if op == 0x20 {
                    a > rhs
                } else if op == 0x30 {
                    a >= rhs
                } else if op == 0x40 {
                    (a & rhs) != 0
                } else {
                    return 0;
                };
                (pc as u64) + 1u64 + if cond { insn.jt as u64 } else { insn.jf as u64 }
            };
            if next >= (insns.len() as u64) {
                return 0;
            }
            pc = next as usize;
        } else if cls == 0x06 {
            return match sz {
                0x10 => a,
                0x08 => x,
                _ => insn.k,
            };
        } else {
            if op == 0x00 {
                x = a;
            } else if op == 0x80 {
                a = x;
            } else {
                return 0;
            }
            pc += 1;
        }
    }
    0
}

pub fn sock_filter_verdict(ret: u32, pkt_len: usize) -> (res: Option<usize>)
    ensures
        ret == 0 ==> res.is_none(),
        ret != 0 ==> res.is_some() && res.unwrap() <= pkt_len,
{
    if ret == 0 {
        None
    } else if (ret as usize) < pkt_len {
        Some(ret as usize)
    } else {
        Some(pkt_len)
    }
}

} // verus!
