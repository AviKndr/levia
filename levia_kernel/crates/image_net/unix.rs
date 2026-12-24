// SPDX-License-Identifier: Apache-2.0
//! Verified Sans-IO unix protocol core extracted from `image/src/net/unix.rs`.
use alloc::vec::Vec;
use crate::sock::AF_UNIX;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const SUN_PATH: usize = 108;
/// Raise dgram queue depth for systemd journal/notify concurrency (Arch sysctl is 512).
/// net.unix.max_dgram_qlen's default (net/unix/af_unix.c: 10).
pub const UNIX_DEFAULT_MAX_DGRAM_QLEN: i32 = 10;
/// What a queued message costs beyond its bytes (an skb's overhead).
pub const MSG_OVERHEAD: usize = 256;

fn un_le16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
{
    let _len = b.len();
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

pub enum UnAddrKind {
    Unnamed,
    Abstract { start: usize, end: usize },
    Path { start: usize, end: usize },
}

pub fn parse_sockaddr_un_kind(addr: &[u8]) -> (res: Result<UnAddrKind, i32>)
    ensures
        res.is_ok() ==> match res.unwrap() {
            UnAddrKind::Unnamed => addr@.len() >= 2,
            UnAddrKind::Abstract { start, end } =>
                start == 2 && start < end && end <= addr@.len() && end - start <= SUN_PATH,
            UnAddrKind::Path { start, end } =>
                start == 2 && start < end && end <= addr@.len() && end - start <= SUN_PATH,
        },
{
    let n = addr.len();
    let max_end = 2usize + SUN_PATH;
    if n < 2 || n > max_end || un_le16(addr, 0) != AF_UNIX {
        return Err(EINVAL);
    }
    let end = n;
    if end == 2 {
        return Ok(UnAddrKind::Unnamed);
    }
    if addr[2] == 0 {
        return Ok(UnAddrKind::Abstract { start: 2, end });
    }
    Ok(UnAddrKind::Path { start: 2, end })
}

pub fn unix_path_end(addr: &[u8]) -> (res: Result<(usize, usize), i32>)
    ensures
        res.is_ok() ==> ({
            let (start, end) = res.unwrap();
            start == 2 && start < end && end <= addr@.len() && end - start <= SUN_PATH
        }),
{
    let n = addr.len();
    if n < 2 {
        return Err(EINVAL);
    }
    let max_end = 2usize + SUN_PATH;
    let limit = if n < max_end { n } else { max_end };
    let mut i: usize = 2;
    while i < limit
        invariant
            2 <= i && i <= limit && limit <= n && limit <= 2 + SUN_PATH,
            n == addr@.len(),
        decreases limit - i,
    {
        if addr[i] == 0 {
            if i == 2 {
                return Err(ENOENT);
            }
            return Ok((2, i));
        }
        i = i + 1;
    }
    if i == 2 {
        Err(ENOENT)
    } else {
        Ok((2, i))
    }
}

pub fn unix_msg_cost(data_len: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> data_len <= usize::MAX - MSG_OVERHEAD,
        res.is_some() ==> res.unwrap() == data_len + MSG_OVERHEAD,
{
    if data_len > usize::MAX - MSG_OVERHEAD {
        None
    } else {
        Some(data_len + MSG_OVERHEAD)
    }
}

/// Room for one more message of `cost` bytes. `qlen_max` is the receiver's
/// max_dgram_qlen when the sender is not its peer (unix_recvq_full(): full
/// once more than that many are queued), else usize::MAX: a datagram or
/// seqpacket peer is held back only by bytes.
pub fn unix_can_enqueue(
    rx_bytes: usize,
    cost: usize,
    limit: usize,
    rx_len: usize,
    qlen_max: usize,
    is_stream: bool,
    force: bool,
) -> (ok: bool)
    ensures
        (!force && ok && !is_stream) ==> rx_len <= qlen_max,
        (!force && ok && rx_bytes > 0) ==> cost <= limit && rx_bytes <= limit - cost,
{
    if force {
        return true;
    }
    if rx_bytes > 0 && (cost > limit || rx_bytes > limit - cost) {
        return false;
    }
    if !is_stream && rx_len > qlen_max {
        return false;
    }
    true
}

pub fn unix_stream_coalesce_ok(last_len: usize, last_off: usize, add_len: usize) -> (ok: bool)
    ensures
        ok ==> (last_off <= last_len && add_len <= 65536 && (last_len - last_off) + add_len <= 65536),
{
    last_off <= last_len && add_len <= 65536 && last_len - last_off <= 65536 - add_len
}

pub fn unix_stream_chunk(limit: usize, rx_bytes: usize, rem: usize) -> (n: usize)
    ensures
        n <= rem,
        n <= 65536,
{
    let room = if limit > rx_bytes { limit - rx_bytes } else { 0 };
    let r1 = if room < rem { room } else { rem };
    if r1 < 65536 { r1 } else { 65536 }
}

pub fn unix_stream_take(buf_rem: usize, data_len: usize, off: usize) -> (k: usize)
    requires
        off <= data_len,
    ensures
        k <= buf_rem,
        off + k <= data_len,
{
    let avail = data_len - off;
    if buf_rem < avail { buf_rem } else { avail }
}

pub fn unix_rx_bytes_sub(rx_bytes: usize, data_len: usize) -> (next: usize)
    ensures
        next <= rx_bytes,
{
    let cost = if data_len > usize::MAX - MSG_OVERHEAD { usize::MAX } else { data_len + MSG_OVERHEAD };
    if rx_bytes > cost { rx_bytes - cost } else { 0 }
}

pub fn af_unix_unnamed() -> Vec<u8> {
    let mut v = Vec::with_capacity(2);
    #[verifier::truncate] let b0 = (AF_UNIX & 0xff) as u8;
    #[verifier::truncate] let b1 = ((AF_UNIX >> 8) & 0xff) as u8;
    v.push(b0);
    v.push(b1);
    v
}

} // verus!
