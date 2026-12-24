// SPDX-License-Identifier: Apache-2.0
//! Verified TTY line discipline ring, canonical buffering, winsize, and ANSI parser.
use alloc::vec::Vec;
use vfs::errno::EINVAL;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const VT_COUNT: u32 = 12;
pub const DEVPTS_SUPER_MAGIC: u64 = 0x1cd1;
pub const TTY_RING_INIT_CAP: usize = 256;
pub const TTY_RING_MAX_CAP: usize = 1_048_576;
/// How much one side of a pty holds before its writer waits for the reader
/// (tty_buffer.c's TTYB_DEFAULT_MEM_LIMIT). Echo may go past it.
pub const PTY_FLOW_LIMIT: usize = 65536;
pub const ANSI_MAX_PARAMS: usize = 16;
pub const ANSI_MAX_SEQ_LEN: usize = 256;

pub const TTY_ICRNL: u32 = 0o400;
pub const TTY_IXON: u32 = 0x0400;
pub const TTY_ONLCR: u32 = 4;
pub const TTY_OPOST: u32 = 1;
pub const TTY_ISIG: u32 = 1;
pub const TTY_ICANON: u32 = 2;
pub const TTY_ECHO: u32 = 0o10;
pub const TTY_ECHOE: u32 = 0o20;
pub const TTY_ECHOK: u32 = 0o40;

pub const CC_VINTR: usize = 0;
pub const CC_VQUIT: usize = 1;
pub const CC_VERASE: usize = 2;
pub const CC_VKILL: usize = 3;
pub const CC_VEOF: usize = 4;
pub const CC_VTIME: usize = 5;
pub const CC_VMIN: usize = 6;
pub const CC_VSTART: usize = 8;
pub const CC_VSTOP: usize = 9;
pub const CC_VSUSP: usize = 10;
pub const CC_VEOL: usize = 11;
pub const CC_VWERASE: usize = 14;

pub const N_TTY: u8 = 0;
pub const TIOCOUTQ_CMD: u32 = 0x5411;
pub const TIOCPKT_CMD: u32 = 0x5420;
pub const TIOCSETD_CMD: u32 = 0x5423;
pub const TIOCGETD_CMD: u32 = 0x5424;
pub const TIOCVHANGUP_CMD: u32 = 0x5437;
pub const TIOCGPKT_CMD: u32 = 0x8004_5438;

pub const TIOCPKT_DATA: u8 = 0;
pub const TIOCPKT_FLUSHREAD: u8 = 1;
pub const TIOCPKT_FLUSHWRITE: u8 = 2;
pub const TIOCPKT_STOP: u8 = 4;
pub const TIOCPKT_START: u8 = 8;
pub const TIOCPKT_NOSTOP: u8 = 16;
pub const TIOCPKT_DOSTOP: u8 = 32;

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct VtMode {
    pub mode: u8,
    pub waitv: u8,
    pub relsig: i16,
    pub acqsig: i16,
    pub frsig: i16,
}

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Winsize {
    pub ws_row: u16,
    pub ws_col: u16,
    pub ws_xpixel: u16,
    pub ws_ypixel: u16,
}

pub const fn default_pty_winsize() -> (w: [u16; 4])
    ensures
        w[0] == 24u16 && w[1] == 80u16,
{
    [24, 80, 0, 0]
}

pub const fn winsize_from_arr(w: [u16; 4]) -> (ws: Winsize)
    ensures
        ws.ws_row == w[0] && ws.ws_col == w[1] && ws.ws_xpixel == w[2] && ws.ws_ypixel == w[3],
{
    Winsize {
        ws_row: w[0],
        ws_col: w[1],
        ws_xpixel: w[2],
        ws_ypixel: w[3],
    }
}

pub const fn winsize_to_arr(ws: Winsize) -> (w: [u16; 4])
    ensures
        w[0] == ws.ws_row && w[1] == ws.ws_col && w[2] == ws.ws_xpixel && w[3] == ws.ws_ypixel,
{
    [ws.ws_row, ws.ws_col, ws.ws_xpixel, ws.ws_ypixel]
}

pub const fn winsize_cells(w: [u16; 4]) -> (cells: u32)
    ensures
        cells == (w[0] as u32) * (w[1] as u32),
{
    let r = w[0] as u32;
    let c = w[1] as u32;
    proof {
        assert((r as int) * (c as int) <= (u32::MAX as int)) by (nonlinear_arith)
            requires 0 <= r <= 65535, 0 <= c <= 65535;
    }
    r * c
}

pub const fn clamp_winsize(w: [u16; 4]) -> (out: [u16; 4])
    ensures
        out[0] >= 1u16 && out[1] >= 1u16,
{
    let r = if w[0] == 0 { 24u16 } else { w[0] };
    let c = if w[1] == 0 { 80u16 } else { w[1] };
    [r, c, w[2], w[3]]
}

pub struct TtyRing {
    pub buf: Vec<u8>,
    pub head: usize,
    pub len: usize,
}

impl TtyRing {
    pub open spec fn wf(&self) -> bool {
        self.buf@.len() > 0
            && self.buf@.len() <= TTY_RING_MAX_CAP
            && self.head < self.buf@.len()
            && self.len <= self.buf@.len()
    }

    pub open spec fn spec_at(&self, i: int) -> u8
        recommends
            self.wf(),
            0 <= i < self.len,
    {
        let cap = self.buf@.len() as int;
        let idx = if (self.head as int) + i >= cap {
            (self.head as int) + i - cap
        } else {
            (self.head as int) + i
        };
        self.buf@[idx]
    }

    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            r.len == 0usize,
            r.buf@.len() == TTY_RING_INIT_CAP,
    {
        let mut buf = Vec::with_capacity(TTY_RING_INIT_CAP);
        let mut i: usize = 0;
        while i < TTY_RING_INIT_CAP
            invariant
                0 <= i <= TTY_RING_INIT_CAP,
                buf@.len() == i,
            decreases TTY_RING_INIT_CAP - i,
        {
            buf.push(0);
            i += 1;
        }
        TtyRing { buf, head: 0, len: 0 }
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty <==> self.len == 0usize,
    {
        self.len == 0
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.len,
            n <= self.buf@.len(),
    {
        self.len
    }

    pub fn clear(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).len == 0usize,
            final(self).head == 0usize,
            final(self).buf@.len() == old(self).buf@.len(),
    {
        self.head = 0;
        self.len = 0;
    }

    fn grow(&mut self) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).len == old(self).len,
            ok ==> (
                final(self).buf@.len() > old(self).buf@.len()
                && final(self).len < final(self).buf@.len()
                && final(self).head == 0usize
                && forall|k: int| 0 <= k < final(self).len ==> #[trigger] final(self).spec_at(k) == old(self).spec_at(k)
            ),
            !ok ==> (
                old(self).buf@.len() >= TTY_RING_MAX_CAP
                && final(self).buf@.len() == old(self).buf@.len()
                && final(self).head == old(self).head
            ),
    {
        let old_cap = self.buf.len();
        if old_cap >= TTY_RING_MAX_CAP {
            return false;
        }
        let doubled = old_cap * 2;
        let new_cap = if doubled > TTY_RING_MAX_CAP { TTY_RING_MAX_CAP } else { doubled };
        let mut nb = Vec::with_capacity(new_cap);
        let mut i: usize = 0;
        while i < self.len
            invariant
                0 <= i <= self.len <= old_cap < new_cap <= TTY_RING_MAX_CAP,
                self.wf(),
                old_cap == self.buf@.len(),
                nb@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] nb@[k] == self.spec_at(k),
            decreases self.len - i,
        {
            let sum = self.head + i;
            let idx = if sum >= old_cap { sum - old_cap } else { sum };
            nb.push(self.buf[idx]);
            i += 1;
        }
        while nb.len() < new_cap
            invariant
                self.wf(),
                self.len <= nb@.len() <= new_cap <= TTY_RING_MAX_CAP,
                forall|k: int| 0 <= k < self.len ==> #[trigger] nb@[k] == self.spec_at(k),
            decreases new_cap - nb@.len(),
        {
            nb.push(0);
        }
        self.buf = nb;
        self.head = 0;
        true
    }

    pub fn push_byte(&mut self, b: u8) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            ok ==> (
                final(self).len == old(self).len + 1
                && final(self).spec_at(old(self).len as int) == b
            ),
            !ok ==> final(self).len == old(self).len && old(self).len >= TTY_RING_MAX_CAP,
    {
        if self.len == self.buf.len() {
            if !self.grow() {
                return false;
            }
        }
        let cap = self.buf.len();
        let sum = self.head + self.len;
        let tail = if sum >= cap { sum - cap } else { sum };
        vfs::vops::vec_set(&mut self.buf, tail, b);
        self.len += 1;
        true
    }

    pub fn push_slice(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).len <= TTY_RING_MAX_CAP,
    {
        let mut i: usize = 0;
        while i < data.len()
            invariant
                0 <= i <= data@.len(),
                self.wf(),
            decreases data@.len() - i,
        {
            if !self.push_byte(data[i]) {
                break;
            }
            i += 1;
        }
    }

    pub fn pop_front(&mut self) -> (res: Option<u8>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_some() <==> old(self).len > 0usize,
            res.is_some() ==> (
                final(self).len == old(self).len - 1
                && res.unwrap() == old(self).spec_at(0)
            ),
            res.is_none() ==> (final(self).len == 0usize && final(self).head == old(self).head),
    {
        if self.len == 0 {
            return None;
        }
        let b = self.buf[self.head];
        let cap = self.buf.len();
        self.head = if self.head + 1 >= cap { 0 } else { self.head + 1 };
        self.len -= 1;
        Some(b)
    }

    pub fn peek_back(&self) -> (res: Option<u8>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> self.len > 0usize,
            res.is_some() ==> res.unwrap() == self.spec_at((self.len - 1) as int),
    {
        if self.len == 0 {
            return None;
        }
        let cap = self.buf.len();
        let sum = self.head + (self.len - 1);
        let idx = if sum >= cap { sum - cap } else { sum };
        Some(self.buf[idx])
    }

    pub fn pop_back(&mut self) -> (res: Option<u8>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_some() <==> old(self).len > 0usize,
            res.is_some() ==> (
                final(self).len == old(self).len - 1
                && res.unwrap() == old(self).spec_at((old(self).len - 1) as int)
            ),
            res.is_none() ==> final(self).len == 0usize,
    {
        if self.len == 0 {
            return None;
        }
        let cap = self.buf.len();
        let sum = self.head + (self.len - 1);
        let idx = if sum >= cap { sum - cap } else { sum };
        let b = self.buf[idx];
        self.len -= 1;
        Some(b)
    }

    pub fn read_into(&mut self, dst: &mut [u8]) -> (n: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            n <= old(dst)@.len(),
            n <= old(self).len,
            final(self).len == old(self).len - n,
            final(dst)@.len() == old(dst)@.len(),
    {
        let n = if dst.len() < self.len { dst.len() } else { self.len };
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n <= dst@.len(),
                n <= old(self).len,
                self.wf(),
                self.len == old(self).len - i,
                dst@.len() == old(dst)@.len(),
            decreases n - i,
        {
            if let Some(b) = self.pop_front() {
                dst[i] = b;
            }
            i += 1;
        }
        n
    }

    pub fn flush_into(&mut self, dst: &mut TtyRing)
        requires
            old(self).wf(),
            old(dst).wf(),
        ensures
            final(self).wf(),
            final(self).len == 0usize,
            final(dst).wf(),
    {
        while self.len > 0
            invariant
                self.wf(),
                dst.wf(),
            decreases self.len,
        {
            if let Some(b) = self.pop_front() {
                let _ = dst.push_byte(b);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TtySignal {
    Int,
    Quit,
    Susp,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LdiscAction {
    Signal(TtySignal),
    StopOutput,
    StartOutput,
    Erase { echo_bs: bool },
    Kill { echo_kill: bool },
    Werase { echo_bs: bool },
    CanonEof,
    CanonChar { ch: u8, echo_crlf: bool, echo_ch: bool, flush: bool },
    RawChar { ch: u8, echo_ch: bool },
}

pub const fn ldisc_classify_byte(iflag: u32, lflag: u32, cc: &[u8; 19], raw: u8) -> (act: LdiscAction) {
    let c = if raw == b'\r' && (iflag & TTY_ICRNL) != 0 { b'\n' } else { raw };
    if (lflag & TTY_ISIG) != 0 && c != 0 {
        if c == cc[CC_VINTR] {
            return LdiscAction::Signal(TtySignal::Int);
        }
        if c == cc[CC_VQUIT] {
            return LdiscAction::Signal(TtySignal::Quit);
        }
        if c == cc[CC_VSUSP] {
            return LdiscAction::Signal(TtySignal::Susp);
        }
    }
    if (iflag & TTY_IXON) != 0 && c != 0 {
        if c == cc[CC_VSTOP] {
            return LdiscAction::StopOutput;
        }
        if c == cc[CC_VSTART] {
            return LdiscAction::StartOutput;
        }
    }
    let echo = (lflag & TTY_ECHO) != 0;
    if (lflag & TTY_ICANON) != 0 {
        if (c != 0 && c == cc[CC_VERASE]) || c == 8 {
            return LdiscAction::Erase { echo_bs: echo };
        }
        if c != 0 && c == cc[CC_VKILL] {
            return LdiscAction::Kill { echo_kill: echo };
        }
        if c != 0 && c == cc[CC_VWERASE] {
            return LdiscAction::Werase { echo_bs: echo };
        }
        if c != 0 && c == cc[CC_VEOF] {
            return LdiscAction::CanonEof;
        }
        let echo_crlf = echo && c == b'\n';
        let echo_ch = echo && c != b'\n';
        let flush = c == b'\n' || (c != 0 && c == cc[CC_VEOL]);
        LdiscAction::CanonChar { ch: c, echo_crlf, echo_ch, flush }
    } else {
        LdiscAction::RawChar { ch: c, echo_ch: echo }
    }
}

pub fn ldisc_erase(line: &mut TtyRing, echo_out: &mut TtyRing, echo_bs: bool)
    requires
        old(line).wf(),
        old(echo_out).wf(),
    ensures
        final(line).wf(),
        final(echo_out).wf(),
{
    if line.pop_back().is_some() && echo_bs {
        echo_out.push_slice(b"\x08 \x08");
    }
}

pub fn ldisc_kill(line: &mut TtyRing, echo_out: &mut TtyRing, echo_kill: bool)
    requires
        old(line).wf(),
        old(echo_out).wf(),
    ensures
        final(line).wf(),
        final(line).len == 0usize,
        final(echo_out).wf(),
{
    while line.len() > 0
        invariant
            line.wf(),
            echo_out.wf(),
        decreases line.len,
    {
        let _ = line.pop_back();
        if echo_kill {
            echo_out.push_slice(b"\x08 \x08");
        }
    }
}

pub fn ldisc_werase(line: &mut TtyRing, echo_out: &mut TtyRing, echo_bs: bool)
    requires
        old(line).wf(),
        old(echo_out).wf(),
    ensures
        final(line).wf(),
        final(echo_out).wf(),
{
    while line.len() > 0
        invariant
            line.wf(),
            echo_out.wf(),
        decreases line.len,
    {
        if let Some(b) = line.peek_back() {
            if b == b' ' || b == b'\t' {
                let _ = line.pop_back();
                if echo_bs {
                    echo_out.push_slice(b"\x08 \x08");
                }
            } else {
                break;
            }
        } else {
            break;
        }
    }
    while line.len() > 0
        invariant
            line.wf(),
            echo_out.wf(),
        decreases line.len,
    {
        if let Some(b) = line.peek_back() {
            if b != b' ' && b != b'\t' {
                let _ = line.pop_back();
                if echo_bs {
                    echo_out.push_slice(b"\x08 \x08");
                }
            } else {
                break;
            }
        } else {
            break;
        }
    }
}

pub fn ldisc_canon_eof(line: &mut TtyRing, in_ring: &mut TtyRing) -> (zero_eof: bool)
    requires
        old(line).wf(),
        old(in_ring).wf(),
    ensures
        final(line).wf(),
        final(line).len == 0usize,
        final(in_ring).wf(),
        zero_eof <==> old(line).len == 0usize,
{
    if line.is_empty() {
        true
    } else {
        line.flush_into(in_ring);
        false
    }
}

pub const fn ldisc_setd(ldisc: i32) -> (res: core::result::Result<u8, i32>)
    ensures
        (ldisc == 0i32) ==> res == Ok::<u8, i32>(0u8),
        (ldisc != 0i32) ==> res == Err::<u8, i32>(EINVAL),
{
    if ldisc == 0 {
        Ok(N_TTY)
    } else {
        Err(EINVAL)
    }
}

pub const fn ldisc_getd(line: u8) -> (ldisc: i32)
    ensures
        ldisc == (line as i32),
{
    line as i32
}

pub const fn pkt_stop_change_bits(
    old_iflag: u32,
    old_stop: u8,
    old_start: u8,
    new_iflag: u32,
    new_stop: u8,
    new_start: u8,
) -> (bits: u8)
    ensures
        bits == 0u8 || bits == TIOCPKT_DOSTOP || bits == TIOCPKT_NOSTOP,
{
    let was_dostop = (old_iflag & TTY_IXON) != 0 && old_stop == 19 && old_start == 17;
    let is_dostop = (new_iflag & TTY_IXON) != 0 && new_stop == 19 && new_start == 17;
    if was_dostop == is_dostop {
        0
    } else if is_dostop {
        TIOCPKT_DOSTOP
    } else {
        TIOCPKT_NOSTOP
    }
}

pub fn pty_master_read_buf(
    s2m: &mut TtyRing,
    pkt_mode: bool,
    pkt_status: &mut u8,
    dst: &mut [u8],
) -> (n: usize)
    requires
        old(s2m).wf(),
    ensures
        final(s2m).wf(),
        n <= old(dst)@.len(),
        final(dst)@.len() == old(dst)@.len(),
{
    if dst.len() == 0 {
        return 0;
    }
    if !pkt_mode {
        return s2m.read_into(dst);
    }
    let st = *pkt_status;
    if st != 0 {
        *pkt_status = 0;
        dst[0] = st;
        return 1;
    }
    if s2m.is_empty() {
        return 0;
    }
    dst[0] = TIOCPKT_DATA;
    let mut i: usize = 1;
    while i < dst.len()
        invariant
            1 <= i <= dst@.len(),
            s2m.wf(),
            dst@.len() == old(dst)@.len(),
        decreases dst@.len() - i,
    {
        if let Some(b) = s2m.pop_front() {
            dst[i] = b;
            i += 1;
        } else {
            break;
        }
    }
    i
}

/// Queue output for the master until its side is full. Returns how many bytes
/// of `buf` were taken: each of them is in the ring.
pub fn ldisc_slave_write(s2m: &mut TtyRing, buf: &[u8], onlcr: bool) -> (n: usize)
    requires
        old(s2m).wf(),
    ensures
        final(s2m).wf(),
        final(s2m).len <= TTY_RING_MAX_CAP,
        n <= buf@.len(),
        final(s2m).len >= old(s2m).len + n,
        n < buf@.len() ==> final(s2m).len >= PTY_FLOW_LIMIT,
{
    let mut i: usize = 0;
    while i < buf.len() && s2m.len() < PTY_FLOW_LIMIT
        invariant
            0 <= i <= buf@.len(),
            s2m.wf(),
            s2m.len >= old(s2m).len + i,
        decreases buf@.len() - i,
    {
        let b = buf[i];
        if b == b'\n' && onlcr {
            let _ = s2m.push_byte(b'\r');
        }
        let _ = s2m.push_byte(b);
        i += 1;
    }
    i
}

pub const fn resolve_vt_idx(minor: u32, active: u32) -> (idx: usize)
    ensures
        idx < VT_COUNT as usize,
{
    let v = if minor == 0 { active } else { minor };
    let clamped = if v < 1 { 1 } else if v > VT_COUNT { VT_COUNT } else { v };
    (clamped - 1) as usize
}

pub const fn is_valid_vt(target: u32) -> (ok: bool)
    ensures
        ok <==> (1u32 <= target && target <= VT_COUNT),
{
    1 <= target && target <= VT_COUNT
}

pub const fn vt_state_mask() -> (mask: u16)
    ensures
        mask == 0xfffu16,
{
    proof {
        assert(((1u32 << 12u32) - 1u32) == 0xfffu32) by (compute);
    }
    ((1u32 << VT_COUNT) - 1u32) as u16
}

pub const fn vt_openqry_candidate(cur: u32) -> (cand: i32)
    ensures
        1i32 <= cand && cand <= (VT_COUNT as i32),
        (cur == 1u32) ==> cand == 2i32,
        (cur != 1u32) ==> cand == 1i32,
{
    if cur == 1 { 2 } else { 1 }
}

pub const fn vtime_timeout_ns(vtime: u8) -> (ns: u64)
    ensures
        ns == (vtime as u64) * 100_000_000u64,
        ns <= 25_500_000_000u64,
{
    (vtime as u64) * 100_000_000u64
}

pub const fn devpts_lookup_ino(id: u32) -> (ino: u64)
    ensures
        ino >= 10u64,
        ino == 10u64 + (id as u64),
{
    10u64 + (id as u64)
}

pub const fn devpts_ino_to_id(ino: u64) -> (res: Option<u32>)
    ensures
        res.is_some() <==> (10u64 <= ino && ino <= 10u64 + (u32::MAX as u64)),
        res.is_some() ==> (10u64 + (res.unwrap() as u64) == ino),
{
    if ino >= 10 && ino <= 10 + (u32::MAX as u64) {
        Some((ino - 10) as u32)
    } else {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AnsiMode {
    Ground,
    Esc,
    Csi,
    Osc,
    OscEsc,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AnsiState {
    pub mode: AnsiMode,
    pub seq_len: usize,
    pub param_count: usize,
}

impl AnsiState {
    pub open spec fn wf(&self) -> bool {
        self.seq_len <= ANSI_MAX_SEQ_LEN
            && self.param_count <= ANSI_MAX_PARAMS
            && (self.mode == AnsiMode::Ground ==> (self.seq_len == 0usize && self.param_count == 0usize))
    }

    pub const fn new() -> (s: Self)
        ensures
            s.wf(),
            s.mode == AnsiMode::Ground,
    {
        AnsiState {
            mode: AnsiMode::Ground,
            seq_len: 0,
            param_count: 0,
        }
    }

    pub const fn reset(&mut self)
        ensures
            final(self).wf(),
            final(self).mode == AnsiMode::Ground,
    {
        self.mode = AnsiMode::Ground;
        self.seq_len = 0;
        self.param_count = 0;
    }

    pub open spec fn spec_step(self, b: u8) -> AnsiState {
        if b == 0x18u8 || b == 0x1au8 {
            AnsiState { mode: AnsiMode::Ground, seq_len: 0, param_count: 0 }
        } else if self.seq_len >= ANSI_MAX_SEQ_LEN {
            AnsiState { mode: AnsiMode::Ground, seq_len: 0, param_count: 0 }
        } else if b == 0x1bu8 && !matches!(self.mode, AnsiMode::Osc) {
            AnsiState { mode: AnsiMode::Esc, seq_len: 1, param_count: 0 }
        } else {
            match self.mode {
                AnsiMode::Ground => {
                    if b == 0x1bu8 {
                        AnsiState { mode: AnsiMode::Esc, seq_len: 1, param_count: 0 }
                    } else {
                        self
                    }
                }
                AnsiMode::Esc => {
                    let nl = (self.seq_len + 1) as usize;
                    if b == b'[' {
                        AnsiState { mode: AnsiMode::Csi, seq_len: nl, param_count: 1 }
                    } else if b == b']' {
                        AnsiState { mode: AnsiMode::Osc, seq_len: nl, param_count: 0 }
                    } else if b >= 0x20u8 && b <= 0x2fu8 {
                        AnsiState { mode: AnsiMode::Esc, seq_len: nl, param_count: self.param_count }
                    } else {
                        AnsiState { mode: AnsiMode::Ground, seq_len: 0, param_count: 0 }
                    }
                }
                AnsiMode::Csi => {
                    let nl = (self.seq_len + 1) as usize;
                    if b >= 0x40u8 && b <= 0x7eu8 {
                        AnsiState { mode: AnsiMode::Ground, seq_len: 0, param_count: 0 }
                    } else if b == b';' {
                        let np = if self.param_count < ANSI_MAX_PARAMS { (self.param_count + 1) as usize } else { self.param_count };
                        AnsiState { mode: AnsiMode::Csi, seq_len: nl, param_count: np }
                    } else if b >= 0x20u8 && b <= 0x3fu8 {
                        AnsiState { mode: AnsiMode::Csi, seq_len: nl, param_count: self.param_count }
                    } else {
                        AnsiState { mode: AnsiMode::Ground, seq_len: 0, param_count: 0 }
                    }
                }
                AnsiMode::Osc => {
                    let nl = (self.seq_len + 1) as usize;
                    if b == 0x07u8 {
                        AnsiState { mode: AnsiMode::Ground, seq_len: 0, param_count: 0 }
                    } else if b == 0x1bu8 {
                        AnsiState { mode: AnsiMode::OscEsc, seq_len: nl, param_count: self.param_count }
                    } else {
                        AnsiState { mode: AnsiMode::Osc, seq_len: nl, param_count: self.param_count }
                    }
                }
                AnsiMode::OscEsc => {
                    AnsiState { mode: AnsiMode::Ground, seq_len: 0, param_count: 0 }
                }
            }
        }
    }

    pub const fn step(&mut self, b: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            *final(self) == old(self).spec_step(b),
            (b == 0x18u8 || b == 0x1au8) ==> final(self).mode == AnsiMode::Ground,
            (old(self).mode == AnsiMode::Csi && 0x40u8 <= b && b <= 0x7eu8) ==> final(self).mode == AnsiMode::Ground,
            old(self).seq_len >= ANSI_MAX_SEQ_LEN ==> final(self).mode == AnsiMode::Ground,
    {
        if b == 0x18 || b == 0x1a {
            self.reset();
            return;
        }
        if self.seq_len >= ANSI_MAX_SEQ_LEN {
            self.reset();
            return;
        }
        if b == 0x1b && !matches!(self.mode, AnsiMode::Osc) {
            self.mode = AnsiMode::Esc;
            self.seq_len = 1;
            self.param_count = 0;
            return;
        }
        match self.mode {
            AnsiMode::Ground => {
                if b == 0x1b {
                    self.mode = AnsiMode::Esc;
                    self.seq_len = 1;
                    self.param_count = 0;
                }
            }
            AnsiMode::Esc => {
                self.seq_len += 1;
                if b == b'[' {
                    self.mode = AnsiMode::Csi;
                    self.param_count = 1;
                } else if b == b']' {
                    self.mode = AnsiMode::Osc;
                    self.param_count = 0;
                } else if b >= 0x30 && b <= 0x7e {
                    self.reset();
                } else if b < 0x20 || b > 0x2f {
                    self.reset();
                }
            }
            AnsiMode::Csi => {
                self.seq_len += 1;
                if b >= 0x40 && b <= 0x7e {
                    self.reset();
                } else if b == b';' {
                    if self.param_count < ANSI_MAX_PARAMS {
                        self.param_count += 1;
                    }
                } else if !(b >= 0x20 && b <= 0x3f) {
                    self.reset();
                }
            }
            AnsiMode::Osc => {
                self.seq_len += 1;
                if b == 0x07 {
                    self.reset();
                } else if b == 0x1b {
                    self.mode = AnsiMode::OscEsc;
                }
            }
            AnsiMode::OscEsc => {
                self.seq_len += 1;
                if b == b'\\' {
                    self.reset();
                } else {
                    self.reset();
                }
            }
        }
    }
}

pub proof fn lemma_ansi_csi_terminates(s0: AnsiState, final_byte: u8)
    requires
        s0.wf(),
        s0.mode == AnsiMode::Csi,
        0x40u8 <= final_byte && final_byte <= 0x7eu8,
    ensures
        s0.spec_step(final_byte).wf(),
        s0.spec_step(final_byte).mode == AnsiMode::Ground,
{
}

pub const VT_DEFAULT_ROWS: usize = 25;
pub const VT_DEFAULT_COLS: usize = 80;
pub const VT_MAX_ROWS: usize = 255;
pub const VT_MAX_COLS: usize = 255;
pub const VT_DEFAULT_ATTR: u8 = 0x07;
pub const VT_BLANK_CELL: u16 = ((VT_DEFAULT_ATTR as u16) << 8u16) | (b' ' as u16);

pub struct VtScreen {
    pub rows: usize,
    pub cols: usize,
    pub cur_row: usize,
    pub cur_col: usize,
    pub saved_row: usize,
    pub saved_col: usize,
    pub attr: u8,
    pub cells: Vec<u16>,
    pub esc_mode: u8, // 0=ground, 1=esc, 2=csi, 3=osc, 4=osc_esc
    pub esc_buf: Vec<u8>,
    pub esc_len: usize,
}

impl VtScreen {
    pub open spec fn wf(&self) -> bool {
        1 <= self.rows && self.rows <= VT_MAX_ROWS
            && 1 <= self.cols && self.cols <= VT_MAX_COLS
            && self.cells@.len() == self.rows * self.cols
            && self.cur_row < self.rows
            && self.cur_col < self.cols
            && self.saved_row < self.rows
            && self.saved_col < self.cols
            && self.esc_buf@.len() == 64usize
            && self.esc_len <= 64usize
    }

    pub fn new(rows: usize, cols: usize) -> (s: Self)
        ensures
            s.wf(),
    {
        let r = if rows == 0 {
            VT_DEFAULT_ROWS
        } else if rows > VT_MAX_ROWS {
            VT_MAX_ROWS
        } else {
            rows
        };
        let c = if cols == 0 {
            VT_DEFAULT_COLS
        } else if cols > VT_MAX_COLS {
            VT_MAX_COLS
        } else {
            cols
        };
        proof {
            assert((r as int) * (c as int) <= 65025) by (nonlinear_arith)
                requires 1 <= r <= 255, 1 <= c <= 255;
        }
        let total = r * c;
        let mut cells: Vec<u16> = Vec::with_capacity(total);
        let mut i: usize = 0;
        while i < total
            invariant
                0 <= i <= total,
                cells@.len() == i,
            decreases total - i,
        {
            cells.push(VT_BLANK_CELL);
            i += 1;
        }
        let mut esc_buf: Vec<u8> = Vec::with_capacity(64);
        let mut j: usize = 0;
        while j < 64
            invariant
                0 <= j <= 64,
                esc_buf@.len() == j,
            decreases 64 - j,
        {
            esc_buf.push(0);
            j += 1;
        }
        VtScreen {
            rows: r,
            cols: c,
            cur_row: 0,
            cur_col: 0,
            saved_row: 0,
            saved_col: 0,
            attr: VT_DEFAULT_ATTR,
            cells,
            esc_mode: 0,
            esc_buf,
            esc_len: 0,
        }
    }

    pub fn cell_index(&self, r: usize, c: usize) -> (idx: usize)
        requires
            self.wf(),
            r < self.rows,
            c < self.cols,
        ensures
            idx < self.cells@.len(),
            idx == r * self.cols + c,
    {
        proof {
            assert((r as int) * (self.cols as int) + (c as int) < (self.rows as int) * (self.cols as int)
                && (self.rows as int) * (self.cols as int) <= 65025)
                by (nonlinear_arith)
                requires
                    0 <= r < self.rows,
                    0 <= c < self.cols,
                    1 <= self.rows <= 255,
                    1 <= self.cols <= 255;
        }
        r * self.cols + c
    }

    pub fn blank_cell(&self) -> (cell: u16) {
        ((self.attr as u16) << 8u16) | (b' ' as u16)
    }

    pub fn set_cell(&mut self, r: usize, c: usize, val: u16)
        requires
            old(self).wf(),
            r < old(self).rows,
            c < old(self).cols,
        ensures
            final(self).wf(),
            final(self).rows == old(self).rows,
            final(self).cols == old(self).cols,
            final(self).cur_row == old(self).cur_row,
            final(self).cur_col == old(self).cur_col,
    {
        let idx = self.cell_index(r, c);
        vfs::vops::vec_set(&mut self.cells, idx, val);
    }

    pub fn clear_range(&mut self, start_idx: usize, end_idx: usize)
        requires
            old(self).wf(),
            start_idx <= end_idx,
            end_idx <= old(self).cells@.len(),
        ensures
            final(self).wf(),
            final(self).rows == old(self).rows,
            final(self).cols == old(self).cols,
            final(self).cur_row == old(self).cur_row,
            final(self).cur_col == old(self).cur_col,
    {
        let blank = self.blank_cell();
        let mut i = start_idx;
        while i < end_idx
            invariant
                self.wf(),
                self.rows == old(self).rows,
                self.cols == old(self).cols,
                self.cur_row == old(self).cur_row,
                self.cur_col == old(self).cur_col,
                start_idx <= i <= end_idx,
                end_idx <= self.cells@.len(),
            decreases end_idx - i,
        {
            vfs::vops::vec_set(&mut self.cells, i, blank);
            i += 1;
        }
    }

    pub fn scroll_up(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).rows == old(self).rows,
            final(self).cols == old(self).cols,
            final(self).cur_row == old(self).cur_row,
            final(self).cur_col == old(self).cur_col,
    {
        if self.rows > 1 {
            let mut r: usize = 0;
            while r + 1 < self.rows
                invariant
                    self.wf(),
                    self.rows == old(self).rows,
                    self.cols == old(self).cols,
                    self.cur_row == old(self).cur_row,
                    self.cur_col == old(self).cur_col,
                    0 <= r < self.rows,
                decreases self.rows - 1 - r,
            {
                let mut c: usize = 0;
                while c < self.cols
                    invariant
                        self.wf(),
                        self.rows == old(self).rows,
                        self.cols == old(self).cols,
                        self.cur_row == old(self).cur_row,
                        self.cur_col == old(self).cur_col,
                        0 <= r && r + 1 < self.rows,
                        0 <= c <= self.cols,
                    decreases self.cols - c,
                {
                    let src = self.cell_index(r + 1, c);
                    let val = self.cells[src];
                    self.set_cell(r, c, val);
                    c += 1;
                }
                r += 1;
            }
        }
        let last_start = self.cell_index(self.rows - 1, 0);
        let len = self.cells.len();
        self.clear_range(last_start, len);
    }

    pub fn linefeed(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if self.cur_row + 1 < self.rows {
            self.cur_row += 1;
        } else {
            self.scroll_up();
        }
    }

    pub fn put_char(&mut self, ch: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let cell = ((self.attr as u16) << 8u16) | (ch as u16);
        let r = self.cur_row;
        let c = self.cur_col;
        self.set_cell(r, c, cell);
        if self.cur_col + 1 < self.cols {
            self.cur_col += 1;
        } else {
            self.cur_col = 0;
            self.linefeed();
        }
    }

    pub fn parse_csi_params(&self) -> (res: (Vec<u16>, bool))
        requires
            self.wf(),
        ensures
            res.0@.len() <= 16usize,
    {
        let mut params: Vec<u16> = Vec::with_capacity(16);
        let mut start: usize = 0;
        let mut is_priv = false;
        if self.esc_len > 0 && (self.esc_buf[0] == b'?' || self.esc_buf[0] == b'>') {
            is_priv = true;
            start = 1;
        }
        let mut cur: u16 = 0;
        let mut has_digit = false;
        let mut i = start;
        while i < self.esc_len
            invariant
                start <= i <= self.esc_len,
                self.esc_len <= 64usize,
                self.esc_buf@.len() == 64usize,
                params@.len() <= 16usize,
            decreases self.esc_len - i,
        {
            let b = self.esc_buf[i];
            if b >= b'0' && b <= b'9' {
                let d = (b - b'0') as u16;
                if cur <= 6000u16 {
                    cur = cur * 10u16 + d;
                }
                has_digit = true;
            } else if b == b';' {
                if params.len() < 16 {
                    params.push(if has_digit { cur } else { 0 });
                }
                cur = 0;
                has_digit = false;
            }
            i += 1;
        }
        if (has_digit || params.len() > 0) && params.len() < 16 {
            params.push(cur);
        }
        (params, is_priv)
    }

    pub fn apply_sgr(&mut self, params: &Vec<u16>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if params.len() == 0 {
            self.attr = VT_DEFAULT_ATTR;
            return;
        }
        let mut i: usize = 0;
        while i < params.len()
            invariant
                0 <= i <= params@.len(),
                self.wf(),
            decreases params@.len() - i,
        {
            let p = params[i];
            if p == 0 {
                self.attr = VT_DEFAULT_ATTR;
            } else if p == 1 {
                self.attr = self.attr | 0x08u8;
            } else if p == 22 {
                self.attr = self.attr & !0x08u8;
            } else if p == 7 {
                let fg = self.attr & 0x0fu8;
                let bg = (self.attr >> 4u8) & 0x0fu8;
                self.attr = (fg << 4u8) | bg;
            } else if p >= 30 && p <= 37 {
                let fg = (p - 30) as u8;
                self.attr = (self.attr & 0xf8u8) | fg;
            } else if p == 39 {
                self.attr = (self.attr & 0xf8u8) | 0x07u8;
            } else if p >= 40 && p <= 47 {
                let bg = (p - 40) as u8;
                self.attr = (self.attr & 0x8fu8) | (bg << 4u8);
            } else if p == 49 {
                self.attr = self.attr & 0x8fu8;
            } else if p >= 90 && p <= 97 {
                let fg = ((p - 90) as u8) | 0x08u8;
                self.attr = (self.attr & 0xf0u8) | fg;
            }
            i += 1;
        }
    }

    pub fn exec_csi(&mut self, final_b: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let (params, is_priv) = self.parse_csi_params();
        if is_priv {
            return;
        }
        let p0: usize = if params.len() > 0 && params[0] > 0 { params[0] as usize } else { 1 };
        let p0_zero: u16 = if params.len() > 0 { params[0] } else { 0 };
        let p1: usize = if params.len() > 1 && params[1] > 0 { params[1] as usize } else { 1 };

        if final_b == b'A' {
            self.cur_row = if p0 <= self.cur_row { self.cur_row - p0 } else { 0 };
        } else if final_b == b'B' || final_b == b'e' {
            let nr = self.cur_row.saturating_add(p0);
            self.cur_row = if nr < self.rows { nr } else { self.rows - 1 };
        } else if final_b == b'C' || final_b == b'a' {
            let nc = self.cur_col.saturating_add(p0);
            self.cur_col = if nc < self.cols { nc } else { self.cols - 1 };
        } else if final_b == b'D' {
            self.cur_col = if p0 <= self.cur_col { self.cur_col - p0 } else { 0 };
        } else if final_b == b'E' {
            let nr = self.cur_row.saturating_add(p0);
            self.cur_row = if nr < self.rows { nr } else { self.rows - 1 };
            self.cur_col = 0;
        } else if final_b == b'F' {
            self.cur_row = if p0 <= self.cur_row { self.cur_row - p0 } else { 0 };
            self.cur_col = 0;
        } else if final_b == b'G' || final_b == b'`' {
            let nc = p0 - 1;
            self.cur_col = if nc < self.cols { nc } else { self.cols - 1 };
        } else if final_b == b'd' {
            let nr = p0 - 1;
            self.cur_row = if nr < self.rows { nr } else { self.rows - 1 };
        } else if final_b == b'H' || final_b == b'f' {
            let nr = p0 - 1;
            let nc = p1 - 1;
            self.cur_row = if nr < self.rows { nr } else { self.rows - 1 };
            self.cur_col = if nc < self.cols { nc } else { self.cols - 1 };
        } else if final_b == b'J' {
            let cur_idx = self.cell_index(self.cur_row, self.cur_col);
            let total = self.cells.len();
            if p0_zero == 0 {
                self.clear_range(cur_idx, total);
            } else if p0_zero == 1 {
                self.clear_range(0, cur_idx + 1);
            } else if p0_zero == 2 || p0_zero == 3 {
                self.clear_range(0, total);
            }
        } else if final_b == b'K' {
            let row_start = self.cell_index(self.cur_row, 0);
            let cur_idx = self.cell_index(self.cur_row, self.cur_col);
            proof {
                assert((self.cur_row as int) * (self.cols as int) + (self.cols as int)
                    <= (self.rows as int) * (self.cols as int)
                    && (self.rows as int) * (self.cols as int) <= 65025)
                    by (nonlinear_arith)
                    requires
                        self.cur_row < self.rows,
                        1 <= self.rows <= 255,
                        1 <= self.cols <= 255;
            }
            let row_end = row_start + self.cols;
            if row_end <= self.cells.len() {
                if p0_zero == 0 {
                    self.clear_range(cur_idx, row_end);
                } else if p0_zero == 1 {
                    self.clear_range(row_start, cur_idx + 1);
                } else if p0_zero == 2 {
                    self.clear_range(row_start, row_end);
                }
            }
        } else if final_b == b'm' {
            self.apply_sgr(&params);
        } else if final_b == b's' {
            self.saved_row = self.cur_row;
            self.saved_col = self.cur_col;
        } else if final_b == b'u' {
            self.cur_row = self.saved_row;
            self.cur_col = self.saved_col;
        }
    }

    pub fn write_byte(&mut self, b: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if b == 0x1b && self.esc_mode != 3 {
            self.esc_mode = 1;
            self.esc_len = 0;
            return;
        }
        if self.esc_mode == 1 {
            if b == b'[' {
                self.esc_mode = 2;
                self.esc_len = 0;
            } else if b == b']' {
                self.esc_mode = 3;
                self.esc_len = 0;
            } else if b == b'7' {
                self.saved_row = self.cur_row;
                self.saved_col = self.cur_col;
                self.esc_mode = 0;
            } else if b == b'8' {
                self.cur_row = self.saved_row;
                self.cur_col = self.saved_col;
                self.esc_mode = 0;
            } else if b == b'c' {
                self.attr = VT_DEFAULT_ATTR;
                self.cur_row = 0;
                self.cur_col = 0;
                self.saved_row = 0;
                self.saved_col = 0;
                let total = self.cells.len();
                self.clear_range(0, total);
                self.esc_mode = 0;
            } else if b >= 0x30 && b <= 0x7e {
                self.esc_mode = 0;
            } else if b < 0x20 || b > 0x2f {
                self.esc_mode = 0;
            }
            return;
        }
        if self.esc_mode == 2 {
            if b >= 0x40 && b <= 0x7e {
                self.exec_csi(b);
                self.esc_mode = 0;
                self.esc_len = 0;
            } else if b >= 0x20 && b <= 0x3f {
                if self.esc_len < 64 {
                    let idx = self.esc_len;
                    vfs::vops::vec_set(&mut self.esc_buf, idx, b);
                    self.esc_len += 1;
                }
            } else {
                self.esc_mode = 0;
                self.esc_len = 0;
            }
            return;
        }
        if self.esc_mode == 3 {
            if b == 0x07 {
                self.esc_mode = 0;
            } else if b == 0x1b {
                self.esc_mode = 4;
            }
            return;
        }
        if self.esc_mode == 4 {
            self.esc_mode = 0;
            return;
        }
        if b == b'\r' {
            self.cur_col = 0;
        } else if b == b'\n' || b == 0x0b || b == 0x0c {
            self.linefeed();
        } else if b == 0x08 {
            if self.cur_col > 0 {
                self.cur_col -= 1;
            }
        } else if b == b'\t' {
            let next_tab = (self.cur_col / 8 + 1) * 8;
            if next_tab < self.cols {
                self.cur_col = next_tab;
            } else {
                self.cur_col = self.cols - 1;
            }
        } else if b >= 0x20 && b != 0x7f {
            self.put_char(b);
        }
    }

    pub fn write_bytes(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let mut i: usize = 0;
        while i < data.len()
            invariant
                0 <= i <= data@.len(),
                self.wf(),
            decreases data@.len() - i,
        {
            self.write_byte(data[i]);
            i += 1;
        }
    }

    pub fn resize(&mut self, rows_u16: u16, cols_u16: u16) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if rows_u16 == 0 || cols_u16 == 0
            || rows_u16 > VT_MAX_ROWS as u16 || cols_u16 > VT_MAX_COLS as u16
        {
            return Err(EINVAL);
        }
        let nr = rows_u16 as usize;
        let nc = cols_u16 as usize;
        proof {
            assert((nr as int) * (nc as int) <= 65025) by (nonlinear_arith)
                requires 1 <= nr <= 255, 1 <= nc <= 255;
        }
        let total = nr * nc;
        let mut new_cells: Vec<u16> = Vec::with_capacity(total);
        let blank = self.blank_cell();
        let mut r: usize = 0;
        while r < nr
            invariant
                0 <= r <= nr,
                1 <= nr <= VT_MAX_ROWS,
                1 <= nc <= VT_MAX_COLS,
                self.wf(),
                new_cells@.len() == r * nc,
            decreases nr - r,
        {
            let mut c: usize = 0;
            while c < nc
                invariant
                    0 <= r < nr,
                    0 <= c <= nc,
                    1 <= nr <= VT_MAX_ROWS,
                    1 <= nc <= VT_MAX_COLS,
                    self.wf(),
                    new_cells@.len() == r * nc + c,
                decreases nc - c,
            {
                let v = if r < self.rows && c < self.cols {
                    let old_idx = self.cell_index(r, c);
                    self.cells[old_idx]
                } else {
                    blank
                };
                new_cells.push(v);
                c += 1;
            }
            proof {
                assert((r + 1) * nc == r * nc + nc) by (nonlinear_arith);
            }
            r += 1;
        }
        self.rows = nr;
        self.cols = nc;
        self.cells = new_cells;
        if self.cur_row >= nr { self.cur_row = nr - 1; }
        if self.cur_col >= nc { self.cur_col = nc - 1; }
        if self.saved_row >= nr { self.saved_row = nr - 1; }
        if self.saved_col >= nc { self.saved_col = nc - 1; }
        Ok(())
    }

    pub fn vcs_size(&self, with_attr: bool) -> (sz: usize)
        requires
            self.wf(),
        ensures
            sz == (if with_attr { 4 + self.cells@.len() * 2 } else { self.cells@.len() }),
            sz <= 200_000usize,
    {
        proof {
            assert((self.rows as int) * (self.cols as int) <= 65025) by (nonlinear_arith)
                requires 1 <= self.rows <= 255, 1 <= self.cols <= 255;
        }
        if with_attr {
            4 + self.cells.len() * 2
        } else {
            self.cells.len()
        }
    }

    pub fn read_vcs(&self, with_attr: bool, off: usize, dst: &mut [u8]) -> (n: usize)
        requires
            self.wf(),
        ensures
            n <= old(dst)@.len(),
            final(dst)@.len() == old(dst)@.len(),
    {
        let total = self.vcs_size(with_attr);
        if off >= total || dst.len() == 0 {
            return 0;
        }
        let rem = total - off;
        let to_copy = if dst.len() < rem { dst.len() } else { rem };
        let mut i: usize = 0;
        while i < to_copy
            invariant
                0 <= i <= to_copy,
                to_copy <= rem,
                rem == total - off,
                off < total,
                to_copy <= dst@.len(),
                dst@.len() == old(dst)@.len(),
                total == (if with_attr { 4 + self.cells@.len() * 2 } else { self.cells@.len() }),
                self.wf(),
            decreases to_copy - i,
        {
            let p = off + i;
            let byte: u8 = if !with_attr {
                let raw = self.cells[p];
                proof { assert((raw & 0xffu16) < 256u16) by (bit_vector); }
                (raw & 0xffu16) as u8
            } else if p == 0 {
                self.rows as u8
            } else if p == 1 {
                self.cols as u8
            } else if p == 2 {
                self.cur_col as u8
            } else if p == 3 {
                self.cur_row as u8
            } else {
                let adj = p - 4;
                let cell_idx = adj / 2;
                let cell = self.cells[cell_idx];
                proof { assert((cell & 0xffu16) < 256u16 && (cell >> 8u16) < 256u16) by (bit_vector); }
                if (adj % 2) == 0 {
                    (cell & 0xffu16) as u8
                } else {
                    (cell >> 8u16) as u8
                }
            };
            dst[i] = byte;
            i += 1;
        }
        to_copy
    }
}

} // verus!
