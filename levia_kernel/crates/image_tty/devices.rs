// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified character/block device routing, Termios/Termios2 conversions, and blk I/O plans.
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::convert::FromSpecImpl;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

/// termios, as TCGETS copies it out: c_iflag, c_oflag, c_cflag, c_lflag,
/// c_line, c_cc[19]. 36 bytes.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Termios {
    pub iflag: u32,
    pub oflag: u32,
    pub cflag: u32,
    pub lflag: u32,
    pub line: u8,
    pub cc: [u8; 19],
}

/// termios2, as TCGETS2 / TCSETS2 copies it out (44 bytes).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Termios2 {
    pub iflag: u32,
    pub oflag: u32,
    pub cflag: u32,
    pub lflag: u32,
    pub line: u8,
    pub cc: [u8; 19],
    pub ispeed: u32,
    pub ospeed: u32,
}

/// termio, as TCGETA / TCSETA copy it (18 bytes).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Termio {
    pub iflag: u16,
    pub oflag: u16,
    pub cflag: u16,
    pub lflag: u16,
    pub line: u8,
    pub cc: [u8; 8],
}

pub const DEFAULT_BAUD: u32 = 38400;
pub const VT_MAX_MINOR: u32 = 12;
pub const VCS_MAX_MINOR: u32 = 12;
pub const VCSA_BASE_MINOR: u32 = 128;
pub const VCSA_MAX_MINOR: u32 = 140;
pub const BLK_SECTOR_SZ: u64 = 512;
pub const KMSG_RING_CAP: usize = 512;
pub const KMSG_RECORD_MAX: usize = 992;
pub const KMSG_END_OFF: u64 = 1u64 << 60;
pub const RANDOM_POOL_BITS_MAX: u32 = 256;

pub const fn default_termios2() -> (res: Termios2)
    ensures
        res.line == 0u8,
        res.ispeed == DEFAULT_BAUD,
        res.ospeed == DEFAULT_BAUD,
{
    Termios2 {
        iflag: 0o400,
        oflag: 5,
        cflag: 0o2277,
        lflag: 1 | 2 | 0o10 | 0o20 | 0o40,
        line: 0,
        cc: [3, 28, 127, 21, 4, 0, 1, 0, 17, 19, 26, 0, 18, 15, 23, 22, 0, 0, 0],
        ispeed: DEFAULT_BAUD,
        ospeed: DEFAULT_BAUD,
    }
}

pub const fn termios_to_termios2(t: Termios) -> (res: Termios2)
    ensures
        res.iflag == t.iflag,
        res.oflag == t.oflag,
        res.cflag == t.cflag,
        res.lflag == t.lflag,
        res.line == t.line,
        res.cc == t.cc,
        res.ispeed == DEFAULT_BAUD,
        res.ospeed == DEFAULT_BAUD,
{
    Termios2 {
        iflag: t.iflag,
        oflag: t.oflag,
        cflag: t.cflag,
        lflag: t.lflag,
        line: t.line,
        cc: t.cc,
        ispeed: DEFAULT_BAUD,
        ospeed: DEFAULT_BAUD,
    }
}

pub const fn termios2_to_termios(t: Termios2) -> (res: Termios)
    ensures
        res.iflag == t.iflag,
        res.oflag == t.oflag,
        res.cflag == t.cflag,
        res.lflag == t.lflag,
        res.line == t.line,
        res.cc == t.cc,
{
    Termios {
        iflag: t.iflag,
        oflag: t.oflag,
        cflag: t.cflag,
        lflag: t.lflag,
        line: t.line,
        cc: t.cc,
    }
}

pub fn termios2_to_termio(g: Termios2) -> (res: Termio)
    ensures
        res.iflag == (g.iflag as u16),
        res.oflag == (g.oflag as u16),
        res.cflag == (g.cflag as u16),
        res.lflag == (g.lflag as u16),
        res.line == g.line,
        forall|k: int| 0 <= k < 8 ==> #[trigger] res.cc[k] == g.cc[k],
{
    #[verifier::truncate]
    let iflag = g.iflag as u16;
    #[verifier::truncate]
    let oflag = g.oflag as u16;
    #[verifier::truncate]
    let cflag = g.cflag as u16;
    #[verifier::truncate]
    let lflag = g.lflag as u16;
    let cc = [
        g.cc[0], g.cc[1], g.cc[2], g.cc[3],
        g.cc[4], g.cc[5], g.cc[6], g.cc[7],
    ];
    Termio { iflag, oflag, cflag, lflag, line: g.line, cc }
}

pub fn apply_termios_to_termios2(g: &mut Termios2, t: Termios)
    ensures
        final(g).iflag == t.iflag,
        final(g).oflag == t.oflag,
        final(g).cflag == t.cflag,
        final(g).lflag == t.lflag,
        final(g).line == t.line,
        final(g).cc == t.cc,
        final(g).ispeed == old(g).ispeed,
        final(g).ospeed == old(g).ospeed,
{
    g.iflag = t.iflag;
    g.oflag = t.oflag;
    g.cflag = t.cflag;
    g.lflag = t.lflag;
    g.line = t.line;
    g.cc = t.cc;
}

pub fn apply_termio_to_termios2(g: &mut Termios2, t: Termio)
    ensures
        (final(g).iflag & 0xffffu32) == (t.iflag as u32),
        (final(g).iflag & !0xffffu32) == (old(g).iflag & !0xffffu32),
        (final(g).oflag & 0xffffu32) == (t.oflag as u32),
        (final(g).cflag & 0xffffu32) == (t.cflag as u32),
        (final(g).lflag & 0xffffu32) == (t.lflag as u32),
        final(g).line == t.line,
        forall|k: int| 0 <= k < 8 ==> #[trigger] final(g).cc[k] == t.cc[k],
        forall|k: int| 8 <= k < 19 ==> #[trigger] final(g).cc[k] == old(g).cc[k],
{
    let old_iflag = g.iflag;
    let old_oflag = g.oflag;
    let old_cflag = g.cflag;
    let old_lflag = g.lflag;
    let ti = t.iflag;
    let tof = t.oflag;
    let tc = t.cflag;
    let tl = t.lflag;
    let nif = (old_iflag & !0xffffu32) | (ti as u32);
    let nof = (old_oflag & !0xffffu32) | (tof as u32);
    let ncf = (old_cflag & !0xffffu32) | (tc as u32);
    let nlf = (old_lflag & !0xffffu32) | (tl as u32);
    proof {
        assert(
            ((nif & 0xffffu32) == (ti as u32))
                && ((nif & !0xffffu32) == (old_iflag & !0xffffu32))
                && ((nof & 0xffffu32) == (tof as u32))
                && ((ncf & 0xffffu32) == (tc as u32))
                && ((nlf & 0xffffu32) == (tl as u32))
        ) by (bit_vector)
            requires
                nif == ((old_iflag & !0xffffu32) | (ti as u32)),
                nof == ((old_oflag & !0xffffu32) | (tof as u32)),
                ncf == ((old_cflag & !0xffffu32) | (tc as u32)),
                nlf == ((old_lflag & !0xffffu32) | (tl as u32));
    }
    g.iflag = nif;
    g.oflag = nof;
    g.cflag = ncf;
    g.lflag = nlf;
    g.line = t.line;
    let mut k: usize = 0;
    while k < 8
        invariant
            0 <= k <= 8,
            forall|j: int| 0 <= j < k ==> #[trigger] g.cc[j] == t.cc[j],
            forall|j: int| k <= j < 19 ==> #[trigger] g.cc[j] == old(g).cc[j],
        decreases 8 - k,
    {
        g.cc[k] = t.cc[k];
        k += 1;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemDevKind {
    Null,
    Zero,
    Full,
    Random,
    Urandom,
    Kmsg,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeviceRoute {
    Console,
    Tty,
    TtyAma0,
    Vt(u32),
    Vcs(u32),
    Ptmx,
    Mem(MemDevKind),
    MiscVsock,
    MiscUffd,
    MiscTun,
    MiscFuse,
    MiscLoopCtl,
    MiscHwrng,
    Zram(u32),
    Loop(u32),
    VirtioBlk(u32),
    Rtc(u32),
    Hvc(u32),
    Evdev(u32),
    DrmCard(u32),
    DrmRender(u32),
}

pub open spec fn spec_valid_dev_major_minor(maj: u32, min: u32) -> bool {
    maj <= 0xfffu32 && min <= 0xfffffu32
}

pub open spec fn spec_route_device(is_block: bool, maj: u32, min: u32) -> Option<DeviceRoute> {
    if !spec_valid_dev_major_minor(maj, min) {
        None
    } else if is_block {
        if maj == 7u32 {
            Some(DeviceRoute::Loop(min))
        } else if maj == 252u32 && min == 0u32 {
            Some(DeviceRoute::Zram(0))
        } else if maj == 254u32 && (min % 16u32) == 0u32 {
            Some(DeviceRoute::VirtioBlk(min / 16u32))
        } else {
            None
        }
    } else if maj == 1u32 {
        if min == 3u32 { Some(DeviceRoute::Mem(MemDevKind::Null)) }
        else if min == 5u32 { Some(DeviceRoute::Mem(MemDevKind::Zero)) }
        else if min == 7u32 { Some(DeviceRoute::Mem(MemDevKind::Full)) }
        else if min == 8u32 { Some(DeviceRoute::Mem(MemDevKind::Random)) }
        else if min == 9u32 { Some(DeviceRoute::Mem(MemDevKind::Urandom)) }
        else if min == 11u32 { Some(DeviceRoute::Mem(MemDevKind::Kmsg)) }
        else { None }
    } else if maj == 4u32 && min <= VT_MAX_MINOR {
        Some(DeviceRoute::Vt(min))
    } else if maj == 7u32 && (min <= VCS_MAX_MINOR || (VCSA_BASE_MINOR <= min && min <= VCSA_MAX_MINOR)) {
        Some(DeviceRoute::Vcs(min))
    } else if maj == 5u32 {
        if min == 0u32 { Some(DeviceRoute::Tty) }
        else if min == 1u32 { Some(DeviceRoute::Console) }
        else if min == 2u32 { Some(DeviceRoute::Ptmx) }
        else { None }
    } else if maj == 10u32 {
        if min == 125u32 { Some(DeviceRoute::MiscVsock) }
        else if min == 126u32 { Some(DeviceRoute::MiscUffd) }
        else if min == 183u32 { Some(DeviceRoute::MiscHwrng) }
        else if min == 200u32 { Some(DeviceRoute::MiscTun) }
        else if min == 229u32 { Some(DeviceRoute::MiscFuse) }
        else if min == 237u32 { Some(DeviceRoute::MiscLoopCtl) }
        else { None }
    } else if maj == 13u32 && min >= 64u32 {
        Some(DeviceRoute::Evdev((min - 64u32) as u32))
    } else if maj == 204u32 && min == 64u32 {
        Some(DeviceRoute::TtyAma0)
    } else if maj == 226u32 {
        if min == 0u32 { Some(DeviceRoute::DrmCard(0)) }
        else if min == 128u32 { Some(DeviceRoute::DrmRender(128)) }
        else { None }
    } else if maj == 229u32 && min == 0u32 {
        Some(DeviceRoute::Hvc(0))
    } else if maj == 253u32 && min == 0u32 {
        Some(DeviceRoute::Rtc(0))
    } else {
        None
    }
}

pub const fn valid_dev_major_minor(maj: u32, min: u32) -> (ok: bool)
    ensures
        ok == spec_valid_dev_major_minor(maj, min),
{
    maj <= 0xfffu32 && min <= 0xfffffu32
}

pub const fn route_device(is_block: bool, maj: u32, min: u32) -> (res: Option<DeviceRoute>)
    ensures
        res == spec_route_device(is_block, maj, min),
        !spec_valid_dev_major_minor(maj, min) ==> res.is_none(),
        is_block ==> (res.is_some() <==> (
            spec_valid_dev_major_minor(maj, min)
            && ((maj == 7u32) || (maj == 252u32 && min == 0u32) || (maj == 254u32 && (min % 16u32) == 0u32))
        )),
{
    if !valid_dev_major_minor(maj, min) {
        return None;
    }
    if is_block {
        return match maj {
            7 => Some(DeviceRoute::Loop(min)),
            252 if min == 0 => Some(DeviceRoute::Zram(0)),
            254 if min % 16 == 0 => Some(DeviceRoute::VirtioBlk(min / 16)),
            _ => None,
        };
    }
    match maj {
        1 => match min {
            3 => Some(DeviceRoute::Mem(MemDevKind::Null)),
            5 => Some(DeviceRoute::Mem(MemDevKind::Zero)),
            7 => Some(DeviceRoute::Mem(MemDevKind::Full)),
            8 => Some(DeviceRoute::Mem(MemDevKind::Random)),
            9 => Some(DeviceRoute::Mem(MemDevKind::Urandom)),
            11 => Some(DeviceRoute::Mem(MemDevKind::Kmsg)),
            _ => None,
        },
        4 if min <= VT_MAX_MINOR => Some(DeviceRoute::Vt(min)),
        7 if min <= VCS_MAX_MINOR || (VCSA_BASE_MINOR <= min && min <= VCSA_MAX_MINOR) => {
            Some(DeviceRoute::Vcs(min))
        }
        5 => match min {
            0 => Some(DeviceRoute::Tty),
            1 => Some(DeviceRoute::Console),
            2 => Some(DeviceRoute::Ptmx),
            _ => None,
        },
        10 => match min {
            125 => Some(DeviceRoute::MiscVsock),
            126 => Some(DeviceRoute::MiscUffd),
            183 => Some(DeviceRoute::MiscHwrng),
            200 => Some(DeviceRoute::MiscTun),
            229 => Some(DeviceRoute::MiscFuse),
            237 => Some(DeviceRoute::MiscLoopCtl),
            _ => None,
        },
        13 if min >= 64 => Some(DeviceRoute::Evdev(min - 64)),
        204 if min == 64 => Some(DeviceRoute::TtyAma0),
        226 => match min {
            0 => Some(DeviceRoute::DrmCard(0)),
            128 => Some(DeviceRoute::DrmRender(128)),
            _ => None,
        },
        229 if min == 0 => Some(DeviceRoute::Hvc(0)),
        253 if min == 0 => Some(DeviceRoute::Rtc(0)),
        _ => None,
    }
}

pub fn mem_null_read(dst: &[u8]) -> (res: vfs::Result<usize>)
    ensures
        res == Ok::<usize, i32>(0usize),
{
    let _ = dst;
    Ok(0)
}

pub fn mem_null_write(src: &[u8]) -> (res: vfs::Result<usize>)
    ensures
        res == Ok::<usize, i32>(src@.len() as usize),
{
    Ok(src.len())
}

pub fn mem_zero_read(dst: &mut [u8]) -> (res: vfs::Result<usize>)
    ensures
        res == Ok::<usize, i32>(old(dst)@.len() as usize),
        final(dst)@.len() == old(dst)@.len(),
        forall|k: int| 0 <= k < final(dst)@.len() ==> #[trigger] final(dst)@[k] == 0u8,
{
    let n = dst.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == dst@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] dst@[k] == 0u8,
        decreases n - i,
    {
        dst[i] = 0;
        i += 1;
    }
    Ok(n)
}

pub fn mem_zero_write(src: &[u8]) -> (res: vfs::Result<usize>)
    ensures
        res == Ok::<usize, i32>(src@.len() as usize),
{
    Ok(src.len())
}

pub fn mem_full_read(dst: &mut [u8]) -> (res: vfs::Result<usize>)
    ensures
        res == Ok::<usize, i32>(old(dst)@.len() as usize),
        final(dst)@.len() == old(dst)@.len(),
        forall|k: int| 0 <= k < final(dst)@.len() ==> #[trigger] final(dst)@[k] == 0u8,
{
    mem_zero_read(dst)
}

pub const fn mem_full_write() -> (res: vfs::Result<usize>)
    ensures
        res == Err::<usize, i32>(ENOSPC),
{
    Err(ENOSPC)
}

pub fn mem_random_rw_len(len: usize) -> (res: vfs::Result<usize>)
    ensures
        res == Ok::<usize, i32>(len),
{
    Ok(len)
}

pub fn mem_kmsg_write(src: &[u8]) -> (res: vfs::Result<usize>)
    ensures
        res == Ok::<usize, i32>(src@.len() as usize),
{
    Ok(src.len())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KmsgReadPlan {
    WaitOrAgain,
    OverwritePipe { new_seq: u64 },
    TooSmall { next_seq: u64 },
    Deliver { next_seq: u64, len: usize },
}

pub fn kmsg_parse_write_prefix(raw: &[u8]) -> (res: (u8, usize))
    ensures
        res.1 <= raw@.len(),
        (res.0 >> 3u8) >= 1u8,
{
    if raw.len() >= 3 && raw[0] == b'<' {
        let mut i: usize = 1;
        let mut val: u64 = 0;
        let mut found_digit = false;
        while i < raw.len() && i <= 11
            invariant
                1 <= i <= raw@.len(),
                i <= 12usize,
            decreases raw@.len() - i,
        {
            let b = raw[i];
            if b >= b'0' && b <= b'9' {
                let d = (b - b'0') as u64;
                if val <= 1_000_000u64 {
                    val = val * 10u64 + d;
                }
                found_digit = true;
                i += 1;
            } else {
                break;
            }
        }
        if found_digit && i < raw.len() && raw[i] == b'>' {
            let level_u64 = val & 7u64;
            let fac_raw = val >> 3u64;
            let fac_masked_u64 = fac_raw & 0x1fu64;
            proof {
                assert((val & 7u64) <= 7u64 && ((val >> 3u64) & 0x1fu64) <= 31u64) by (bit_vector);
            }
            let level = level_u64 as u8;
            let fac: u8 = if fac_raw == 0u64 {
                1u8
            } else {
                let masked = fac_masked_u64 as u8;
                if masked == 0u8 { 1u8 } else { masked }
            };
            let pri = (fac << 3u8) | level;
            proof {
                assert(((fac << 3u8) | level) >> 3u8 == fac) by (bit_vector)
                    requires
                        1u8 <= fac && fac <= 31u8,
                        level <= 7u8;
            }
            return (pri, i + 1);
        }
    }
    let def_pri: u8 = 12u8;
    proof {
        assert((12u8 >> 3u8) == 1u8) by (bit_vector);
    }
    (def_pri, 0usize)
}

pub fn push_u64_dec(out: &mut Vec<u8>, mut v: u64)
    requires
        old(out)@.len() <= KMSG_RECORD_MAX,
    ensures
        final(out)@.len() <= old(out)@.len() + 20usize,
        final(out)@.len() > old(out)@.len(),
{
    if v == 0u64 {
        out.push(b'0');
        return;
    }
    let mut tmp: Vec<u8> = Vec::with_capacity(20);
    while v > 0u64
        invariant
            tmp@.len() <= 20usize,
            v <= u64::MAX,
            tmp@.len() == 0 ==> v > 0u64,
        decreases v,
    {
        let d = (v % 10u64) as u8;
        if tmp.len() < 20 {
            tmp.push(b'0' + d);
        }
        v = v / 10u64;
    }
    let mut k = tmp.len();
    while k > 0
        invariant
            0 <= k <= tmp@.len(),
            tmp@.len() <= 20usize,
            out@.len() == old(out)@.len() + (tmp@.len() - k),
        decreases k,
    {
        k -= 1;
        out.push(tmp[k]);
    }
}

pub fn kmsg_format_record(pri: u8, seq: u64, ts_usec: u64, text: &[u8]) -> (rec: Vec<u8>)
    ensures
        rec@.len() >= 1usize,
        rec@.len() <= KMSG_RECORD_MAX,
        rec@[rec@.len() - 1] == b'\n',
{
    let mut out: Vec<u8> = Vec::with_capacity(128);
    push_u64_dec(&mut out, pri as u64);
    out.push(b',');
    push_u64_dec(&mut out, seq);
    out.push(b',');
    push_u64_dec(&mut out, ts_usec);
    out.push(b',');
    out.push(b'-');
    out.push(b';');

    let mut trim_len = text.len();
    while trim_len > 0 && (text[trim_len - 1] == b'\n' || text[trim_len - 1] == b'\r')
        invariant
            0 <= trim_len <= text@.len(),
        decreases trim_len,
    {
        trim_len -= 1;
    }
    // out.len() <= 3 + 1 + 20 + 1 + 20 + 3 = 48 bytes.
    let hdr_len = out.len();
    let max_body = KMSG_RECORD_MAX - 1 - hdr_len;
    let copy_len = if trim_len < max_body { trim_len } else { max_body };
    let mut i: usize = 0;
    while i < copy_len
        invariant
            0 <= i <= copy_len,
            copy_len <= max_body,
            copy_len <= trim_len,
            trim_len <= text@.len(),
            out@.len() == hdr_len + i,
            hdr_len <= 68usize,
        decreases copy_len - i,
    {
        let c = text[i];
        out.push(if c == 0u8 || c == b'\n' || c == b'\r' { b' ' } else { c });
        i += 1;
    }
    out.push(b'\n');
    out
}

pub fn kmsg_plan_read(
    user_seq: u64,
    first_seq: u64,
    next_seq: u64,
    buf_len: usize,
    rec_len: usize,
) -> (plan: KmsgReadPlan)
    requires
        first_seq <= next_seq,
        next_seq < u64::MAX,
    ensures
        user_seq >= next_seq ==> plan == KmsgReadPlan::WaitOrAgain,
        (user_seq < next_seq && user_seq < first_seq) ==>
            plan == (KmsgReadPlan::OverwritePipe { new_seq: first_seq }),
        (user_seq >= first_seq && user_seq < next_seq && rec_len > buf_len) ==>
            plan == (KmsgReadPlan::TooSmall { next_seq: (user_seq + 1) as u64 }),
        (user_seq >= first_seq && user_seq < next_seq && rec_len <= buf_len) ==>
            plan == (KmsgReadPlan::Deliver { next_seq: (user_seq + 1) as u64, len: rec_len }),
{
    if user_seq >= next_seq {
        KmsgReadPlan::WaitOrAgain
    } else if user_seq < first_seq {
        KmsgReadPlan::OverwritePipe { new_seq: first_seq }
    } else if rec_len > buf_len {
        KmsgReadPlan::TooSmall { next_seq: user_seq + 1 }
    } else {
        KmsgReadPlan::Deliver { next_seq: user_seq + 1, len: rec_len }
    }
}

pub fn kmsg_reconcile_seek(
    pos: u64,
    last_seen_off: u64,
    seen_clear_epoch: u64,
    clear_epoch: u64,
    first_seq: u64,
    next_seq: u64,
    clear_seq: u64,
    cur_seq: u64,
) -> (res: (u64, u64, u64))
    ensures
        res.1 == pos,
        res.2 == clear_epoch,
{
    if pos == last_seen_off {
        return (cur_seq, pos, clear_epoch);
    }
    if pos >= KMSG_END_OFF {
        return (next_seq, pos, clear_epoch);
    }
    if pos == 0u64 {
        let cleared_since = clear_epoch != seen_clear_epoch && last_seen_off >= KMSG_END_OFF;
        if cleared_since {
            let target = if clear_seq < first_seq { first_seq } else { clear_seq };
            return (target, 0u64, clear_epoch);
        }
        return (first_seq, 0u64, clear_epoch);
    }
    (cur_seq, pos, clear_epoch)
}

pub const fn rnd_clamp_bits(bits: i64) -> (clamped: u32)
    ensures
        clamped <= RANDOM_POOL_BITS_MAX,
        bits <= 0i64 ==> clamped == 0u32,
{
    if bits <= 0 {
        0
    } else if bits >= RANDOM_POOL_BITS_MAX as i64 {
        RANDOM_POOL_BITS_MAX
    } else {
        bits as u32
    }
}

pub const fn rnd_apply_entropy_delta(cur: u32, delta: i32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> res.unwrap() <= RANDOM_POOL_BITS_MAX,
{
    let next = (cur as i64) + (delta as i64);
    Ok(rnd_clamp_bits(next))
}

pub const fn rnd_validate_add_entropy(
    entropy_count: i32,
    buf_size: i32,
    cap_bytes: usize,
) -> (res: Result<(u32, usize), i32>)
    ensures
        res.is_ok() ==> (res.unwrap().0 <= RANDOM_POOL_BITS_MAX && res.unwrap().1 <= cap_bytes),
{
    if entropy_count < 0 || buf_size < 0 {
        return Err(EINVAL);
    }
    let sz = buf_size as usize;
    if sz > cap_bytes {
        return Err(EINVAL);
    }
    Ok((rnd_clamp_bits(entropy_count as i64), sz))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlkIoPlan {
    pub n: usize,
    pub start: u64,
    pub end: u64,
    pub buf_bytes: usize,
    pub slice_off: usize,
}

pub const fn blk_io_plan(capacity: u64, off: u64, buf_len: usize) -> (res: Option<BlkIoPlan>)
    ensures
        res.is_some() ==> ({
            let p = res.unwrap();
            p.n <= buf_len
                && p.start <= off
                && off + (p.n as u64) <= p.end
                && (p.start % BLK_SECTOR_SZ) == 0u64
                && (p.end % BLK_SECTOR_SZ) == 0u64
                && (p.end - p.start) == (p.buf_bytes as u64)
                && p.slice_off == ((off - p.start) as usize)
                && p.slice_off < (BLK_SECTOR_SZ as usize)
                && p.slice_off + p.n <= p.buf_bytes
        }),
{
    let Some(size) = capacity.checked_mul(BLK_SECTOR_SZ) else {
        return None;
    };
    if off >= size {
        return None;
    }
    let avail = (size - off) as usize;
    let n = if buf_len < avail { buf_len } else { avail };
    let end_raw = off + (n as u64);
    if end_raw > u64::MAX - 511u64 {
        return None;
    }
    let start = off & !511u64;
    let end = (end_raw + 511u64) & !511u64;
    proof {
        assert(
            start <= off
                && (start % 512u64) == 0u64
                && (off - start) < 512u64
                && (end % 512u64) == 0u64
                && end_raw <= end
        ) by (bit_vector)
            requires
                start == (off & !511u64),
                end_raw <= u64::MAX - 511u64,
                end == (add(end_raw, 511u64) & !511u64);
    }
    let span = end - start;
    if span > usize::MAX as u64 {
        return None;
    }
    let buf_bytes = span as usize;
    let slice_off = (off - start) as usize;
    Some(BlkIoPlan { n, start, end, buf_bytes, slice_off })
}

pub const fn console_vtime_ns(vtime: u8) -> (ns: u64)
    ensures
        ns == (vtime as u64) * 100_000_000u64,
        ns <= 25_500_000_000u64,
{
    (vtime as u64) * 100_000_000u64
}

pub const fn tun_valid_ifname_len(len: usize) -> (ok: bool)
    ensures
        ok <==> len <= 15usize,
{
    len <= 15
}

pub const fn blk_disk_letter(idx: usize) -> (res: Option<u8>)
    ensures
        res.is_some() <==> idx < 26usize,
        res.is_some() ==> (b'a' <= res.unwrap() && res.unwrap() <= b'z'),
{
    if idx < 26 {
        Some(b'a' + (idx as u8))
    } else {
        None
    }
}

pub fn rtc_seconds_to_tm(t: u64) -> (res: Option<[i32; 9]>)
    ensures
        res.is_some() ==> ({
            let tm = res.unwrap();
            0 <= tm[0] && tm[0] < 60
                && 0 <= tm[1] && tm[1] < 60
                && 0 <= tm[2] && tm[2] < 24
                && 1 <= tm[3] && tm[3] <= 31
                && 0 <= tm[4] && tm[4] < 12
                && 0 <= tm[6] && tm[6] < 7
                && 0 <= tm[7] && tm[7] < 366
        }),
{
    let days_u = t / 86400;
    if days_u > 100_000_000_000u64 {
        return None;
    }
    let rem = t % 86400;
    let days = days_u as i64;
    let z = days + 719468;
    let era = z / 146097;
    let doe = z - era * 146097;
    proof {
        assert(0 <= era && era <= 1_000_000 && 0 <= doe && doe < 146097) by (nonlinear_arith)
            requires
                719468 <= z && z <= 100_000_719_468i64,
                era == z / 146097,
                doe == z - era * 146097;
    }
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    proof {
        assert(0 <= yoe && yoe <= 399 && 0 <= doy && doy <= 365) by (nonlinear_arith)
            requires
                0 <= doe && doe <= 146096,
                yoe == (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365,
                doy == doe - (365 * yoe + yoe / 4 - yoe / 100);
    }
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    proof {
        assert(0 <= mp && mp <= 11 && 1 <= d && d <= 31) by (nonlinear_arith)
            requires
                0 <= doy && doy <= 365,
                mp == (5 * doy + 2) / 153,
                d == doy - (153 * mp + 2) / 5 + 1;
    }
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + if m <= 2 { 1 } else { 0 };
    let wday = (days + 4) % 7;
    let leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    let cum: [i64; 12] = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334];
    let yday = cum[(m - 1) as usize] + d - 1 + if leap && m > 2 { 1 } else { 0 };
    let sec = (rem % 60) as i32;
    let min = ((rem / 60) % 60) as i32;
    let hour = (rem / 3600) as i32;
    Some([
        sec,
        min,
        hour,
        d as i32,
        (m - 1) as i32,
        (y - 1900) as i32,
        wday as i32,
        yday as i32,
        0,
    ])
}

pub fn rtc_tm_to_seconds(tm: &[i32; 9]) -> (res: Option<u64>)
{
    let sec = tm[0];
    let min = tm[1];
    let hour = tm[2];
    let mday = tm[3];
    let mon = tm[4];
    let year1900 = tm[5];
    if sec < 0 || sec >= 60 || min < 0 || min >= 60 || hour < 0 || hour >= 24 {
        return None;
    }
    if mon < 0 || mon >= 12 || mday < 1 || mday > 31 {
        return None;
    }
    if year1900 < 70 || year1900 > 1_000_000 {
        return None;
    }
    let y = (year1900 as i64) + 1900i64;
    let m = (mon as i64) + 1i64;
    let d = mday as i64;
    let y_adj = if m <= 2 { y - 1 } else { y };
    let era = y_adj / 400;
    let yoe = y_adj - era * 400;
    let m_adj = if m > 2 { m - 3 } else { m + 9 };
    let doy = (153 * m_adj + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146097 + doe - 719468;
    if days < 0 || days > 100_000_000_000i64 {
        return None;
    }
    let secs = (days as u64) * 86400u64 + (hour as u64) * 3600u64 + (min as u64) * 60u64 + (sec as u64);
    Some(secs)
}

pub proof fn lemma_static_nodes_route_valid()
    ensures
        spec_route_device(false, 5, 1) == Some(DeviceRoute::Console),
        spec_route_device(false, 5, 0) == Some(DeviceRoute::Tty),
        spec_route_device(false, 204, 64) == Some(DeviceRoute::TtyAma0),
        spec_route_device(false, 5, 2) == Some(DeviceRoute::Ptmx),
        spec_route_device(false, 1, 3) == Some(DeviceRoute::Mem(MemDevKind::Null)),
        spec_route_device(false, 1, 5) == Some(DeviceRoute::Mem(MemDevKind::Zero)),
        spec_route_device(false, 1, 7) == Some(DeviceRoute::Mem(MemDevKind::Full)),
        spec_route_device(false, 1, 8) == Some(DeviceRoute::Mem(MemDevKind::Random)),
        spec_route_device(false, 1, 9) == Some(DeviceRoute::Mem(MemDevKind::Urandom)),
        spec_route_device(false, 1, 11) == Some(DeviceRoute::Mem(MemDevKind::Kmsg)),
        spec_route_device(false, 10, 125) == Some(DeviceRoute::MiscVsock),
        spec_route_device(false, 10, 126) == Some(DeviceRoute::MiscUffd),
        spec_route_device(false, 10, 200) == Some(DeviceRoute::MiscTun),
        spec_route_device(false, 10, 229) == Some(DeviceRoute::MiscFuse),
        spec_route_device(false, 10, 237) == Some(DeviceRoute::MiscLoopCtl),
        spec_route_device(true, 252, 0) == Some(DeviceRoute::Zram(0)),
        spec_route_device(true, 7, 0) == Some(DeviceRoute::Loop(0)),
        spec_route_device(true, 7, 7) == Some(DeviceRoute::Loop(7)),
        spec_route_device(false, 4, 0) == Some(DeviceRoute::Vt(0)),
        spec_route_device(false, 4, 6) == Some(DeviceRoute::Vt(6)),
        spec_route_device(false, 4, 8) == Some(DeviceRoute::Vt(8)),
        spec_route_device(false, 4, 12) == Some(DeviceRoute::Vt(12)),
        spec_route_device(false, 7, 0) == Some(DeviceRoute::Vcs(0)),
        spec_route_device(false, 7, 12) == Some(DeviceRoute::Vcs(12)),
        spec_route_device(false, 7, 128) == Some(DeviceRoute::Vcs(128)),
        spec_route_device(false, 7, 140) == Some(DeviceRoute::Vcs(140)),
        spec_route_device(false, 7, 14) == None,
{
}

#[cfg(verus_keep_ghost)]
impl FromSpecImpl<Termios> for Termios2 {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(t: Termios) -> Termios2 {
        Termios2 {
            iflag: t.iflag,
            oflag: t.oflag,
            cflag: t.cflag,
            lflag: t.lflag,
            line: t.line,
            cc: t.cc,
            ispeed: DEFAULT_BAUD,
            ospeed: DEFAULT_BAUD,
        }
    }
}

impl From<Termios> for Termios2 {
    fn from(t: Termios) -> Self {
        termios_to_termios2(t)
    }
}

#[cfg(verus_keep_ghost)]
impl FromSpecImpl<Termios2> for Termios {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(t: Termios2) -> Termios {
        Termios {
            iflag: t.iflag,
            oflag: t.oflag,
            cflag: t.cflag,
            lflag: t.lflag,
            line: t.line,
            cc: t.cc,
        }
    }
}

impl From<Termios2> for Termios {
    fn from(t: Termios2) -> Self {
        termios2_to_termios(t)
    }
}

} // verus!
