// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `println!` for a kernel with one UART. The base address is set once at
//! boot; before that, printing is a no-op rather than a fault.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

#[cfg(not(verus_keep_ghost))]
use core::fmt::{self, Write};
use sync::hooks::{AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};

verus! {

pub const LOG_SIZE: usize = 65536;
pub const LOG_MASK: u64 = 65535;
pub const LOG_BYTES: usize = LOG_SIZE;

pub const SYSLOG_LEVEL_MAX: u8 = 7;
pub const SYSLOG_DEFAULT_LEVEL: u8 = 6;
pub const CONSOLE_LOGLEVEL_MIN: i32 = 1;
pub const CONSOLE_LOGLEVEL_MAX: i32 = 8;

pub open spec fn spec_ring_slot(pos: u64) -> usize {
    (pos & LOG_MASK) as usize
}

pub fn ring_slot(pos: u64) -> (slot: usize)
    ensures
        slot < LOG_SIZE,
        slot == spec_ring_slot(pos),
        (slot as u64) == pos % (LOG_SIZE as u64),
{
    let slot = (pos & LOG_MASK) as usize;
    proof {
        assert((pos & 0xffffu64) < 65536u64 && (pos & 0xffffu64) == pos % 65536u64) by (bit_vector);
    }
    slot
}

pub proof fn lemma_ring_wrap_step(pos: u64)
    ensures
        (spec_ring_slot(pos.wrapping_add(1u64)) as nat)
            == ((spec_ring_slot(pos) as nat) + 1) % (LOG_SIZE as nat),
{
    let next = pos.wrapping_add(1u64);
    assert(
        (pos & 0xffffu64) < 65536u64
            && (next & 0xffffu64) < 65536u64
            && (next & 0xffffu64) == (((pos & 0xffffu64) + 1u64) as u64) % 65536u64
    ) by (bit_vector)
        requires next == pos.wrapping_add(1u64);
}

pub fn syslog_level_clamp(level: u8) -> (clamped: u8)
    ensures
        clamped <= SYSLOG_LEVEL_MAX,
        level <= SYSLOG_LEVEL_MAX ==> clamped == level,
        level > SYSLOG_LEVEL_MAX ==> clamped == SYSLOG_LEVEL_MAX,
{
    if level <= SYSLOG_LEVEL_MAX { level } else { SYSLOG_LEVEL_MAX }
}

pub fn syslog_level_ascii(level: u8) -> (ch: u8)
    ensures
        b'0' <= ch && ch <= b'7',
        (ch - b'0') <= SYSLOG_LEVEL_MAX,
{
    b'0' + syslog_level_clamp(level)
}

pub fn valid_console_loglevel(level: i32) -> (ok: bool)
    ensures
        ok <==> (CONSOLE_LOGLEVEL_MIN <= level && level <= CONSOLE_LOGLEVEL_MAX),
{
    CONSOLE_LOGLEVEL_MIN <= level && level <= CONSOLE_LOGLEVEL_MAX
}

pub fn buf_copy_len(buf_len: usize, cur_n: usize, s_len: usize) -> (k: usize)
    requires
        cur_n <= buf_len,
    ensures
        cur_n + k <= buf_len,
        k <= s_len,
{
    let rem = buf_len - cur_n;
    if s_len < rem { s_len } else { rem }
}

pub fn hex_nibble_char(v: u64, shift_idx: usize) -> (ch: u8)
    requires
        shift_idx < 16usize,
    ensures
        (b'0' <= ch && ch <= b'9') || (b'a' <= ch && ch <= b'f'),
{
    let d = ((v >> ((shift_idx * 4) as u64)) & 0xf) as u8;
    proof {
        assert((v >> ((shift_idx * 4) as u64) & 0xfu64) < 16u64) by (bit_vector);
    }
    if d < 10 { b'0' + d } else { b'a' + (d - 10) }
}

#[derive(Clone, Copy)]
pub struct DmesgCursors {
    pub head: u64,
    pub read: u64,
    pub clear: u64,
}

impl DmesgCursors {
    pub open spec fn wf(self) -> bool {
        self.read <= self.head && self.clear <= self.head
    }

    pub const fn new() -> (c: Self)
        ensures
            c.wf(),
            c.head == 0u64,
            c.read == 0u64,
            c.clear == 0u64,
    {
        DmesgCursors { head: 0, read: 0, clear: 0 }
    }

    pub fn advance_head(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).head < u64::MAX ==> final(self).head == old(self).head + 1u64,
    {
        if self.head < u64::MAX {
            self.head += 1;
        }
    }

    pub fn read_plan(self, all: bool, consume: bool, clear: bool, max: usize) -> (res: (u64, u64, DmesgCursors))
        requires
            self.wf(),
        ensures
            ({
                let (from, count, next) = res;
                let oldest: u64 = if self.head >= LOG_SIZE as u64 { (self.head - (LOG_SIZE as u64)) as u64 } else { 0u64 };
                next.wf()
                    && oldest <= from
                    && from <= self.head
                    && count == self.head - from
                    && count <= LOG_SIZE as u64
                    && count <= max as u64
            }),
    {
        let oldest = self.head.saturating_sub(LOG_SIZE as u64);
        let cur = if all { self.clear } else { self.read };
        let from0 = if cur > oldest { cur } else { oldest };
        let max_from = self.head.saturating_sub(max as u64);
        let from = if from0 > max_from { from0 } else { max_from };
        let count = self.head - from;
        let next = DmesgCursors {
            head: self.head,
            read: if consume { self.head } else { self.read },
            clear: if clear { self.head } else { self.clear },
        };
        (from, count, next)
    }

    pub fn unread_count(self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n <= LOG_SIZE,
    {
        let oldest = self.head.saturating_sub(LOG_SIZE as u64);
        let from = if self.read > oldest { self.read } else { oldest };
        (self.head - from) as usize
    }
}

pub exec static UART: AtomicU64Cell = AtomicU64Cell::new(0);

/// Whole lines from different CPUs must not interleave, so printing takes a
/// lock -- with interrupts masked, since an interrupt handler prints too. The
/// lock records its owner CPU and is re-entered by it rather than waited on:
/// an oops raised while this CPU is mid-line must still get out.
exec static OWNER: AtomicUsizeCell = AtomicUsizeCell::new(usize::MAX);

pub struct Log {
    pub buf: [u8; LOG_SIZE],
    pub cursors: DmesgCursors,
    pub at_line_start: bool,
}

pub struct LogInv;

impl LockInv<Log> for LogInv {
    open spec fn inv(v: &Log) -> bool {
        v.cursors.wf()
    }
}

exec static LOG_CLASS: LockClass = LockClass::new("con_log");
exec static LOG: SpinLock<Log, LogInv> = SpinLock::new_inv(
    &LOG_CLASS,
    Log {
        buf: [0u8; LOG_SIZE],
        cursors: DmesgCursors::new(),
        at_line_start: true,
    },
);

pub fn init(base: u64) {
    crate::uart::init(base);
    UART.store(base);
}

pub fn uart_base() -> u64 {
    UART.load()
}

#[verifier::exec_allows_no_decreases_clause]
fn con_lock() -> (u64, bool) {
    let flags = crate::sysreg::irq_save();
    let me = crate::percpu::this_cpu();
    if OWNER.load() == me {
        return (flags, false);
    }
    while OWNER.compare_exchange_weak(usize::MAX, me).is_err() {
        crate::sysreg::spin_loop_hint();
    }
    (flags, true)
}

fn con_unlock(state: (u64, bool)) {
    let (flags, taken) = state;
    if taken {
        OWNER.store(usize::MAX);
    }
    crate::sysreg::irq_restore(flags);
}

fn uart_write_bytes_unlocked(b: &[u8]) {
    let base = uart_base();
    if base == 0 {
        return;
    }
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let ch = b[i];
        if ch == b'\n' {
            crate::uart::putc(base, b'\r');
        }
        crate::uart::putc(base, ch);
        i += 1;
    }
}

fn format_klog_timestamp(ns: u64, stamp: &mut [u8; 32]) -> (n: usize)
    ensures
        n <= 32usize,
{
    let secs = ns / 1_000_000_000u64;
    let usecs = (ns / 1_000u64) % 1_000_000u64;
    let mut rev_sec = [0u8; 20];
    let mut rlen: usize = 0;
    if secs == 0 {
        rev_sec[0] = b'0';
        rlen = 1;
    } else {
        let mut s = secs;
        while s > 0 && rlen < 20
            invariant
                rlen <= 20usize,
            decreases s,
        {
            rev_sec[rlen] = b'0' + (s % 10u64) as u8;
            rlen += 1;
            s = s / 10u64;
        }
    }
    let pad = if rlen < 5 { 5 - rlen } else { 0 };
    let mut pos: usize = 0;
    stamp[pos] = b'<';
    pos += 1;
    stamp[pos] = syslog_level_ascii(SYSLOG_DEFAULT_LEVEL);
    pos += 1;
    stamp[pos] = b'>';
    pos += 1;
    stamp[pos] = b'[';
    pos += 1;
    let mut p: usize = 0;
    while p < pad && pos < 20
        invariant
            pos <= 20usize,
            p <= pad,
        decreases pad - p,
    {
        stamp[pos] = b' ';
        pos += 1;
        p += 1;
    }
    let mut k = rlen;
    while k > 0 && pos < 20
        invariant
            0 <= k <= rlen <= 20usize,
            pos <= 20usize,
        decreases k,
    {
        k -= 1;
        stamp[pos] = rev_sec[k];
        pos += 1;
    }
    stamp[pos] = b'.';
    pos += 1;
    let mut div: u64 = 100_000;
    let mut d: usize = 0;
    while d < 6
        invariant
            0 <= d <= 6usize,
            pos <= 21usize + d,
            div >= 1u64,
        decreases 6usize - d,
    {
        let dig = ((usecs / div) % 10u64) as u8;
        stamp[pos] = b'0' + dig;
        pos += 1;
        d += 1;
        if div >= 10u64 {
            div = div / 10u64;
        }
    }
    stamp[pos] = b']';
    pos += 1;
    stamp[pos] = b' ';
    pos += 1;
    pos
}

fn log_put_byte(l: &mut Log, b: u8)
    requires
        old(l).cursors.wf(),
    ensures
        final(l).cursors.wf(),
{
    let slot = ring_slot(l.cursors.head);
    l.buf[slot] = b;
    l.cursors.advance_head();
}

fn log_append_unlocked(s: &[u8]) {
    let Some(mut lg) = LOG.try_lock_irqsave_inv() else {
        return;
    };
    let ns = crate::clock::now_ns();
    let mut stamp = [0u8; 32];
    let stamp_n = format_klog_timestamp(ns, &mut stamp);
    {
        let l = lg.borrow_mut();
        let n = s.len();
        let mut i: usize = 0;
        while i < n
            invariant
                n == s@.len(),
                0 <= i <= n,
                l.cursors.wf(),
                stamp_n <= 32usize,
            decreases n - i,
        {
            let b = s[i];
            if l.at_line_start {
                let mut k: usize = 0;
                while k < stamp_n
                    invariant
                        0 <= k <= stamp_n <= 32usize,
                        l.cursors.wf(),
                    decreases stamp_n - k,
                {
                    log_put_byte(l, stamp[k]);
                    k += 1;
                }
                l.at_line_start = false;
            }
            log_put_byte(l, b);
            if b == b'\n' {
                l.at_line_start = true;
            }
            i += 1;
        }
    }
    lg.unlock();
}

pub fn print_bytes_unlocked(b: &[u8]) {
    uart_write_bytes_unlocked(b);
    log_append_unlocked(b);
}

pub fn print_bytes(b: &[u8]) {
    let g = con_lock();
    print_bytes_unlocked(b);
    con_unlock(g);
}

/// Stack-allocated fixed-capacity log line formatter usable before heap or inside `verus!`.
pub struct KLine {
    pub buf: [u8; 512],
    pub len: usize,
}

impl KLine {
    pub open spec fn spec_wf(&self) -> bool {
        self.len <= 512usize
    }

    pub const fn new() -> (s: Self)
        ensures
            s.spec_wf(),
            s.len == 0usize,
    {
        KLine { buf: [0u8; 512], len: 0 }
    }

    pub fn push_byte(&mut self, b: u8)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        if self.len < 512 {
            self.buf[self.len] = b;
            self.len += 1;
        }
    }

    pub fn push_str(&mut self, s: &str)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        let bs = s.as_bytes();
        let k = buf_copy_len(512, self.len, bs.len());
        let mut i: usize = 0;
        while i < k
            invariant
                0 <= i <= k,
                k <= bs@.len(),
                self.len + (k - i) <= 512usize,
                self.spec_wf(),
            decreases k - i,
        {
            self.buf[self.len] = bs[i];
            self.len += 1;
            i += 1;
        }
    }

    pub fn push_dec_u64(&mut self, v: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        if v == 0 {
            self.push_byte(b'0');
            return;
        }
        let mut rev = [0u8; 20];
        let mut rlen: usize = 0;
        let mut x = v;
        while x > 0 && rlen < 20
            invariant
                rlen <= 20usize,
            decreases x,
        {
            rev[rlen] = b'0' + (x % 10u64) as u8;
            rlen += 1;
            x = x / 10u64;
        }
        let mut i = rlen;
        while i > 0
            invariant
                0 <= i <= rlen <= 20usize,
                self.spec_wf(),
            decreases i,
        {
            i -= 1;
            self.push_byte(rev[i]);
        }
    }

    pub fn push_hex_u64(&mut self, v: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        self.push_str("0x");
        if v == 0 {
            self.push_byte(b'0');
            return;
        }
        let mut rev = [0u8; 16];
        let mut rlen: usize = 0;
        let mut x = v;
        while x > 0 && rlen < 16
            invariant
                rlen <= 16usize,
            decreases x,
        {
            let d = (x % 16u64) as u8;
            rev[rlen] = if d < 10u8 { b'0' + d } else { b'a' + (d - 10u8) };
            rlen += 1;
            x = x / 16u64;
        }
        let mut i = rlen;
        while i > 0
            invariant
                0 <= i <= rlen <= 16usize,
                self.spec_wf(),
            decreases i,
        {
            i -= 1;
            self.push_byte(rev[i]);
        }
    }

    pub fn print_line(&mut self)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).len == 0usize,
    {
        if self.len < 512 {
            self.buf[self.len] = b'\n';
            self.len += 1;
        } else {
            self.buf[511] = b'\n';
        }
        print_bytes(&self.buf[..self.len]);
        self.len = 0;
    }
}

/// syslog(2)'s view of the ring: everything since `clear` (READ_ALL) or
/// since the last READ; `consume` advances the read position.
pub fn log_read(all: bool, consume: bool, clear: bool, out: &mut alloc::vec::Vec<u8>, max: usize) {
    let g = con_lock();
    if let Some(mut lg) = LOG.try_lock_irqsave_inv() {
        {
            let l = lg.borrow_mut();
            let (from, count, next) = l.cursors.read_plan(all, consume, clear, max);
            let mut off: u64 = 0;
            while off < count
                invariant
                    0 <= off <= count <= LOG_SIZE as u64,
                decreases count - off,
            {
                let slot = ring_slot(from.wrapping_add(off));
                out.push(l.buf[slot]);
                off += 1;
            }
            l.cursors = next;
        }
        lg.unlock();
    }
    con_unlock(g);
}

pub fn log_unread() -> usize {
    let g = con_lock();
    let mut n: usize = 0;
    if let Some(lg) = LOG.try_lock_irqsave_inv() {
        n = lg.borrow().cursors.unread_count();
        lg.unlock();
    }
    con_unlock(g);
    n
}

/// Raw bytes from a user write(2) to the console: under the console lock,
/// with the \r before each \n that ONLCR asks for.
pub fn write_bytes(b: &[u8]) {
    let g = con_lock();
    uart_write_bytes_unlocked(b);
    con_unlock(g);
}

/// Print with no core::fmt in the path. For the oops printer and for probing
/// a boot that stops before formatting can be trusted.
pub fn raw_str(s: &str) {
    uart_write_bytes_unlocked(s.as_bytes());
}

/// `0x` + 16 hex digits, likewise without core::fmt.
pub fn raw_hex(v: u64) {
    let mut buf = [0u8; 18];
    buf[0] = b'0';
    buf[1] = b'x';
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16usize,
        decreases 16usize - i,
    {
        buf[2 + i] = hex_nibble_char(v, 15 - i);
        i += 1;
    }
    uart_write_bytes_unlocked(&buf[..]);
}

#[cfg(not(verus_keep_ghost))]
struct Console;

#[cfg(not(verus_keep_ghost))]
impl Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        print_bytes_unlocked(s.as_bytes());
        Ok(())
    }
}

pub fn _print(args: core::fmt::Arguments) {
    #[cfg(not(verus_keep_ghost))]
    {
        let g = con_lock();
        let _ = Console.write_fmt(args);
        con_unlock(g);
    }
    #[cfg(verus_keep_ghost)]
    {
        let _ = args;
    }
}

} // verus!

#[macro_export]
macro_rules! __arch_println {
    () => { $crate::console::_print(format_args!("\n")) };
    ($($arg:tt)*) => { $crate::console::_print(format_args!("{}\n", format_args!($($arg)*))) };
}
pub use crate::__arch_println as println;
