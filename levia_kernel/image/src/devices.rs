// SPDX-License-Identifier: Apache-2.0
//! Character devices and devtmpfs: the console tty, /dev/null and friends.
//! Compare drivers/tty/n_tty.c (the line discipline, much reduced),
//! drivers/char/mem.c and drivers/base/devtmpfs.c.
extern crate alloc;
use crate::sched::WaitQueue;
use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell};
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::{mkdev, CharDevice, CharDeviceNode, Vfs, S_IFCHR, S_IFBLK};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_tty::devices::*;

verus! {

#[repr(C)]
#[derive(Clone, Copy)]
struct RtcWkalrm {
    enabled: u8,
    pending: u8,
    pad: [u8; 2],
    time: [i32; 9],
}

impl crate::uaccess::UserBytes for RtcWkalrm {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 40];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        let mut time = [0i32; 9];
        let mut i: usize = 0;
        while i < 9
            invariant
                0 <= i <= 9usize,
                b@.len() == 40,
            decreases 9usize - i,
        {
            time[i] = crate::uaccess::ub_get_i32(&b, 4 + i * 4);
            i += 1;
        }
        Ok(RtcWkalrm {
            enabled: b[0],
            pending: b[1],
            pad: [b[2], b[3]],
            time,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 40];
        b[0] = self.enabled;
        b[1] = self.pending;
        b[2] = self.pad[0];
        b[3] = self.pad[1];
        let mut i: usize = 0;
        while i < 9
            invariant
                0 <= i <= 9usize,
                b@.len() == 40,
            decreases 9usize - i,
        {
            crate::uaccess::ub_put_i32(&mut b, 4 + i * 4, self.time[i]);
            i += 1;
        }
        crate::uaccess::copy_to_user(addr, &b)
    }
}

fn usize_min(a: usize, b: usize) -> (r: usize)
    ensures
        r <= a && r <= b,
{
    if a < b { a } else { b }
}

fn write_val_zero<T: crate::uaccess::UserBytes>(arg: u64, val: &T) -> vfs::Result<i64> {
    match crate::uaccess::write_val(arg, val) {
        Ok(()) => Ok(0),
        Err(_) => Err(EFAULT),
    }
}

fn read_val_efault<T: crate::uaccess::UserBytes>(arg: u64) -> vfs::Result<T> {
    match crate::uaccess::read_val(arg) {
        Ok(v) => Ok(v),
        Err(_) => Err(EFAULT),
    }
}

fn con_echo_byte(ch: u8) {
    if ch < 0x80 {
        let buf = [ch];
        crate::console::write_bytes(&buf);
    } else {
        let buf = [0xc0u8 | (ch >> 6), 0x80u8 | (ch & 0x3f)];
        crate::console::write_bytes(&buf);
    }
}

pub fn common_tty_ioctl<F: FnOnce()>(
    termios: &SpinLock<Termios2>,
    flush_in: F,
    devnum: u32,
    cmd: u32,
    arg: u64,
) -> Option<vfs::Result<i64>>
    requires
        flush_in.requires(()),
{
    match cmd {
        0x5401 => { // TCGETS
            let tg = termios.lock_irqsave();
            let t = Termios::from(*tg.borrow());
            vfs::vops::drop_val(tg);
            Some(write_val_zero(arg, &t))
        }
        0x5402..=0x5404 => { // TCSETS / TCSETSW / TCSETSF
            let t: Termios = match crate::uaccess::read_val(arg) { Ok(v) => v, Err(_) => return Some(Err(EFAULT)) };
            let mut g = termios.lock_irqsave();
            apply_termios_to_termios2(g.borrow_mut(), t);
            vfs::vops::drop_val(g);
            if cmd == 0x5404 { flush_in(); }
            Some(Ok(0))
        }
        0x5405 => { // TCGETA
            let tg = termios.lock_irqsave();
            let t = termios2_to_termio(*tg.borrow());
            vfs::vops::drop_val(tg);
            Some(write_val_zero(arg, &t))
        }
        0x5406..=0x5408 => { // TCSETA / TCSETAW / TCSETAF
            let t: Termio = match crate::uaccess::read_val(arg) { Ok(v) => v, Err(_) => return Some(Err(EFAULT)) };
            let mut g = termios.lock_irqsave();
            apply_termio_to_termios2(g.borrow_mut(), t);
            vfs::vops::drop_val(g);
            if cmd == 0x5408 { flush_in(); }
            Some(Ok(0))
        }
        0x802c_542a => { // TCGETS2
            let tg = termios.lock_irqsave();
            let t = *tg.borrow();
            vfs::vops::drop_val(tg);
            Some(write_val_zero(arg, &t))
        }
        0x402c_542b..=0x402c_542d => { // TCSETS2 / TCSETSW2 / TCSETSF2
            let t: Termios2 = match crate::uaccess::read_val(arg) { Ok(v) => v, Err(_) => return Some(Err(EFAULT)) };
            let mut g = termios.lock_irqsave();
            *g.borrow_mut() = t;
            vfs::vops::drop_val(g);
            if cmd == 0x402c_542d { flush_in(); }
            Some(Ok(0))
        }
        0x5409 | 0x540a => Some(Ok(0)), // TCSBRK / TCXONC
        0x540b => { // TCFLSH
            if arg == 0 || arg == 2 { flush_in(); }
            Some(Ok(0))
        }
        0x540c | 0x540d | 0x5437 => Some(Ok(0)), // TIOCEXCL / TIOCNXCL / TIOCVHANGUP
        0x5411 => Some(write_val_zero(arg, &0i32)), // TIOCOUTQ
        0x5423 => { // TIOCSETD
            let d: i32 = match crate::uaccess::read_val(arg) { Ok(v) => v, Err(_) => return Some(Err(EFAULT)) };
            Some(match crate::tty::ldisc_setd(d) {
                Ok(line) => {
                    let mut g = termios.lock_irqsave();
                    g.borrow_mut().line = line;
                    Ok(0)
                }
                Err(e) => Err(e),
            })
        }
        0x5424 => { // TIOCGETD
            let g = termios.lock_irqsave();
            let d = crate::tty::ldisc_getd(g.borrow().line);
            vfs::vops::drop_val(g);
            Some(write_val_zero(arg, &d))
        }
        0x8004_5432 => Some(write_val_zero(arg, &devnum)), // TIOCGDEV
        _ => None,
    }
}

#[allow(dead_code)]
const ICRNL: u32 = 0o400;
#[allow(dead_code)]
const OPOST: u32 = 1;
#[allow(dead_code)]
const ONLCR: u32 = 4;
#[allow(dead_code)]
const ISIG: u32 = 1;
const ICANON: u32 = 2;
#[allow(dead_code)]
const ECHO: u32 = 0o10;
#[allow(dead_code)]
const ECHOE: u32 = 0o20;
#[allow(dead_code)]
const ECHOK: u32 = 0o40;

pub struct Console {
    pub termios: SpinLock<Termios2>,
    pub(crate) winsz: SpinLock<[u16; 4]>,
    pub(crate) input: SpinLock<VecDeque<u8>>,
    pub(crate) line: SpinLock<VecDeque<u8>>,
    pub wq: WaitQueue,
    pub pgrp: AtomicU32Cell,
    pub sid: AtomicU32Cell,
    pub hungup: AtomicBoolCell,
}

exec static CON_TERM_CLASS: LockClass = LockClass::new("con_termios");
exec static CON_WINSZ_CLASS: LockClass = LockClass::new("con_winsz");
exec static CON_IN_CLASS: LockClass = LockClass::new("con_in");
exec static CON_LINE_CLASS: LockClass = LockClass::new("con_line");
exec static CON_WQ_CLASS: LockClass = LockClass::new("con_wq");
exec static CON_GLOBAL_CLASS: LockClass = LockClass::new("con_global");

impl Console {
    pub fn new() -> Console {
        Console {
            termios: SpinLock::new(&CON_TERM_CLASS, default_termios2()),
            winsz: SpinLock::new(&CON_WINSZ_CLASS, [24, 80, 0, 0]),
            input: SpinLock::new(&CON_IN_CLASS, VecDeque::new()),
            line: SpinLock::new(&CON_LINE_CLASS, VecDeque::new()),
            wq: WaitQueue::with_class(&CON_WQ_CLASS),
            pgrp: AtomicU32Cell::new(0),
            sid: AtomicU32Cell::new(0),
            hungup: AtomicBoolCell::new(false),
        }
    }

    /// A byte from the UART's receive interrupt.
    pub fn receive(&self, c: u8) {
        let t = *self.termios.lock_irqsave();
        match crate::tty::ldisc_classify_byte(t.iflag, t.lflag, &t.cc, c) {
            crate::tty::LdiscAction::Signal(sig) => {
                let signo = match sig {
                    crate::tty::TtySignal::Int => crate::signal::SIGINT,
                    crate::tty::TtySignal::Quit => crate::signal::SIGQUIT,
                    crate::tty::TtySignal::Susp => crate::signal::SIGTSTP,
                };
                crate::tty::signal_pgrp(self.pgrp.load(), signo);
            }
            crate::tty::LdiscAction::StopOutput | crate::tty::LdiscAction::StartOutput => {}
            crate::tty::LdiscAction::Erase { echo_bs } => {
                if self.line.lock_irqsave().pop_back().is_some() && echo_bs {
                    crate::console::write_bytes(b"\x08 \x08");
                }
            }
            crate::tty::LdiscAction::Kill { echo_kill } => {
                let mut l_g = self.line.lock_irqsave();
                let l = l_g.borrow_mut();
                while l.pop_back().is_some()
                    decreases l@.len(),
                {
                    if echo_kill { crate::console::write_bytes(b"\x08 \x08"); }
                }
            }
            crate::tty::LdiscAction::Werase { echo_bs } => {
                let mut l_g = self.line.lock_irqsave();
                let l = l_g.borrow_mut();
                loop
                    decreases l@.len(),
                {
                    let is_ws = match vfs::vops::vecdeque_back(&*l) { Some(&b) => b == b' ' || b == b'\t', None => false };
                    if !is_ws { break; }
                    l.pop_back();
                    if echo_bs { crate::console::write_bytes(b"\x08 \x08"); }
                }
                loop
                    decreases l@.len(),
                {
                    let is_word = match vfs::vops::vecdeque_back(&*l) { Some(&b) => b != b' ' && b != b'\t', None => false };
                    if !is_word { break; }
                    l.pop_back();
                    if echo_bs { crate::console::write_bytes(b"\x08 \x08"); }
                }
            }
            crate::tty::LdiscAction::CanonEof => {
                let mut l_g = self.line.lock_irqsave();
                let mut done: VecDeque<u8> = vfs::vops::mem_replace(l_g.borrow_mut(), VecDeque::new());
                vfs::vops::drop_val(l_g);
                {
                    let mut inp = self.input.lock_irqsave();
                    while let Some(b) = done.pop_front()
                        decreases done@.len(),
                    {
                        inp.push_back(b);
                    }
                }
                self.wq.wake_all();
                crate::anon::global_poll_hub().notify();
            }
            crate::tty::LdiscAction::CanonChar { ch, echo_crlf, echo_ch, flush } => {
                let mut l_g = self.line.lock_irqsave();
                if echo_crlf {
                    crate::console::write_bytes(b"\n");
                } else if echo_ch {
                    con_echo_byte(ch);
                }
                l_g.borrow_mut().push_back(ch);
                if flush {
                    let mut done: VecDeque<u8> = vfs::vops::mem_replace(l_g.borrow_mut(), VecDeque::new());
                    vfs::vops::drop_val(l_g);
                    {
                        let mut inp = self.input.lock_irqsave();
                        while let Some(b) = done.pop_front()
                            decreases done@.len(),
                        {
                            inp.push_back(b);
                        }
                    }
                    self.wq.wake_all();
                    crate::anon::global_poll_hub().notify();
                }
            }
            crate::tty::LdiscAction::RawChar { ch, echo_ch } => {
                if echo_ch { con_echo_byte(ch); }
                self.input.lock_irqsave().push_back(ch);
                self.wq.wake_all();
                crate::anon::global_poll_hub().notify();
            }
        }
    }
}

impl CharDeviceNode for Console {}

impl CharDevice for Console {
    fn poll(&self) -> u16 {
        let mut r = if self.hungup.load() { 16 } else { 4 };
        if self.input.lock_irqsave().len() != 0 { r |= 1; }
        r
    }
    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _off: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        if buf.is_empty() { return Ok(0); }
        loop {
            if self.hungup.load() { return Ok(0); }
            let t = *self.termios.lock_irqsave();
            let canon = t.lflag & ICANON != 0;
            {
                let mut i = self.input.lock_irqsave();
                if i.len() != 0 {
                    let eof = t.cc[4];
                    let mut n = 0;
                    while n < buf.len()
                        invariant
                            0 <= n <= buf@.len(),
                        decreases buf@.len() - n,
                    {
                        let Some(c) = i.pop_front() else { break };
                        if canon && c == eof { break; }
                        buf[n] = c;
                        n += 1;
                        if canon && c == b'\n' { break; }
                    }
                    return Ok(n);
                }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            if !canon && t.cc[6] == 0 {
                if t.cc[5] == 0 { return Ok(0); }
                let deadline = Some(crate::time::now_ns().saturating_add(console_vtime_ns(t.cc[5])));
                self.wq.wait_until_deadline(|| !vfs::vops::vecdeque_is_empty(self.input.lock_irqsave().borrow()) || self.hungup.load() || crate::signal::pending_for_current(), deadline, true);
                if vfs::vops::vecdeque_is_empty(self.input.lock_irqsave().borrow()) && !crate::signal::pending_for_current() { return Ok(0); }
                continue;
            }
            self.wq.wait_until_interruptible(|| !vfs::vops::vecdeque_is_empty(self.input.lock_irqsave().borrow()) || self.hungup.load() || crate::signal::pending_for_current());
        }
    }
    fn write(&self, _off: u64, buf: &[u8]) -> vfs::Result<usize> {
        if self.hungup.load() { return Err(EIO); }
        // console::_print adds the \r before \n (ONLCR)
        crate::console::write_bytes(buf);
        Ok(buf.len())
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        if let Some(res) = common_tty_ioctl(&self.termios, || self.input.lock_irqsave().clear(), mkdev(5, 1), cmd, arg) {
            return res;
        }
        const TIOCSCTTY: u32 = 0x540e;
        const TIOCGPGRP: u32 = 0x540f;
        const TIOCSPGRP: u32 = 0x5410;
        const TIOCGWINSZ: u32 = 0x5413;
        const TIOCSWINSZ: u32 = 0x5414;
        const TIOCMGET: u32 = 0x5415;
        const TIOCMBIS: u32 = 0x5416;
        const TIOCMBIC: u32 = 0x5417;
        const TIOCMSET: u32 = 0x5418;
        const FIONREAD: u32 = 0x541b;
        const TIOCNOTTY: u32 = 0x5422;
        const TIOCGSID: u32 = 0x5429;
        match cmd {
            TIOCGWINSZ => {
                let ws = crate::tty::winsize_from_arr(*self.winsz.lock_irqsave());
                write_val_zero(arg, &ws)
            }
            TIOCSWINSZ => {
                let ws: crate::tty::Winsize = read_val_efault(arg)?;
                let next = crate::tty::winsize_to_arr(ws);
                let mut g = self.winsz.lock_irqsave();
                let changed = *g != next;
                *g = next;
                vfs::vops::drop_val(g);
                if changed {
                    crate::tty::signal_pgrp(self.pgrp.load(), crate::signal::SIGWINCH);
                }
                Ok(0)
            }
            TIOCSCTTY => {
                if let Some(p) = crate::process::current_process() {
                    self.sid.store(p.sid.load());
                    self.pgrp.store(p.pgid.load());
                    p.ctty.store(mkdev(204, 64));
                }
                Ok(0)
            }
            TIOCNOTTY => {
                if let Some(p) = crate::process::current_process() {
                    p.ctty.store(0);
                }
                Ok(0)
            }
            TIOCGSID => {
                let s = self.sid.load() as i32;
                write_val_zero(arg, &s)
            }
            TIOCMGET => {
                let m = (0x002 | 0x004 | 0x020 | 0x040 | 0x100) as i32; // TIOCM_DTR|RTS|CTS|CAR|DSR
                write_val_zero(arg, &m)
            }
            TIOCMBIS | TIOCMBIC | TIOCMSET => Ok(0),
            TIOCGPGRP => {
                let pg = self.pgrp.load();
                write_val_zero(arg, &pg)
            }
            TIOCSPGRP => {
                let pg: i32 = read_val_efault(arg)?;
                let verified = crate::tty::validate_tiocspgrp(self.sid.load(), pg)?;
                self.pgrp.store(verified);
                Ok(0)
            }
            FIONREAD => {
                let n = self.input.lock_irqsave().len() as i32;
                write_val_zero(arg, &n)
            }
            _ => Err(ENOTTY),
        }
    }
}

// ---- mem devices ---------------------------------------------------------------------

struct MemSimple(MemDevKind);
impl CharDeviceNode for MemSimple {}
impl CharDevice for MemSimple {
    fn read(&self, _: u64, b: &mut [u8], _: bool) -> vfs::Result<usize> {
        match self.0 {
            MemDevKind::Null => mem_null_read(b),
            MemDevKind::Zero => mem_zero_read(b),
            _ => mem_full_read(b),
        }
    }
    fn write(&self, _: u64, b: &[u8]) -> vfs::Result<usize> {
        match self.0 {
            MemDevKind::Null => mem_null_write(b),
            MemDevKind::Zero => mem_zero_write(b),
            _ => mem_full_write(),
        }
    }
    fn seekable(&self) -> bool {
        true
    }
    fn pollable(&self) -> bool { false }
    fn is_null_dev(&self) -> bool { matches!(self.0, MemDevKind::Null) }
}

pub trait EntropyHooks: Send + Sync {
    fn mix(&self, b: &[u8]);
    fn get_bits(&self) -> Option<i32>;
    fn add_bits(&self, delta: i32) -> Option<i32>;
    fn clear(&self) -> bool;
}

exec static ENTROPY_HOOK_CLASS: LockClass = LockClass::new("entropy_hook");
exec static ENTROPY_HOOKS: SpinLock<Option<&'static dyn EntropyHooks>> = SpinLock::new(&ENTROPY_HOOK_CLASS, None);
exec static ENTROPY_BITS: AtomicU32Cell = AtomicU32Cell::new(u32::MAX);

pub fn set_entropy_hooks(hooks: &'static dyn EntropyHooks) {
    *ENTROPY_HOOKS.lock_irqsave() = Some(hooks);
}

fn rnd_mix(b: &[u8]) {
    let hook = *ENTROPY_HOOKS.lock_irqsave();
    if let Some(h) = hook {
        h.mix(b);
    } else {
        crate::random::mix_entropy(b);
    }
}

fn rnd_cur_bits() -> u32 {
    let hook = *ENTROPY_HOOKS.lock_irqsave();
    if let Some(h) = hook {
        if let Some(v) = h.get_bits() {
            return rnd_clamp_bits(v as i64);
        }
    }
    let cached = ENTROPY_BITS.load();
    if cached != u32::MAX {
        cached
    } else if crate::random::hw_seeded() {
        RANDOM_POOL_BITS_MAX
    } else {
        0
    }
}

fn rnd_set_bits(val: u32) {
    ENTROPY_BITS.store(val);
}

fn rnd_add_bits(delta: i32) -> vfs::Result<()> {
    let hook = *ENTROPY_HOOKS.lock_irqsave();
    let ab = match hook {
        Some(h) => h.add_bits(delta),
        None => None,
    };
    if let Some(v) = ab {
        let next = rnd_clamp_bits(v as i64);
        rnd_set_bits(next);
    } else {
        let next = rnd_apply_entropy_delta(rnd_cur_bits(), delta)?;
        rnd_set_bits(next);
    }
    Ok(())
}

struct Random;
impl CharDeviceNode for Random {}
impl CharDevice for Random {
    fn read(&self, _: u64, b: &mut [u8], _: bool) -> vfs::Result<usize> {
        crate::random::fill(b);
        mem_random_rw_len(b.len())
    }
    fn write(&self, _: u64, b: &[u8]) -> vfs::Result<usize> {
        rnd_mix(b);
        mem_random_rw_len(b.len())
    }
    fn seekable(&self) -> bool {
        true
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        match cmd {
            0x8004_5200 => { // RNDGETENTCNT
                let cnt = rnd_cur_bits() as i32;
                write_val_zero(arg, &cnt)
            }
            0x4004_5201 => { // RNDADDTOENTCNT
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                let delta: i32 = read_val_efault(arg)?;
                rnd_add_bits(delta)?;
                Ok(0)
            }
            0x4008_5203 => { // RNDADDENTROPY
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                let hdr: [i32; 2] = read_val_efault(arg)?;
                let (add_b, sz) = rnd_validate_add_entropy(hdr[0], hdr[1], 4096)?;
                let mut pool_in = vfs::vops::vec_zeroed(sz);
                if sz > 0 {
                    if crate::uaccess::copy_from_user(&mut pool_in, arg.wrapping_add(8)).is_err() {
                        return Err(EFAULT);
                    }
                    rnd_mix(&pool_in);
                }
                rnd_add_bits(add_b as i32)?;
                Ok(0)
            }
            0x5204 | 0x5206 => { // RNDZAPENTCNT / RNDCLEARPOOL
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                rnd_set_bits(0);
                if cmd == 0x5206 {
                    let hook = *ENTROPY_HOOKS.lock_irqsave();
                    let handled = match hook {
                        Some(h) => h.clear(),
                        None => false,
                    };
                    if !handled {
                        let zeros = [0u8; 32];
                        crate::random::mix_entropy(&zeros);
                    }
                }
                Ok(0)
            }
            0x5207 => { // RNDRESEEDCRNG
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                let ts = vfs::vops::u64_to_le(crate::time::now_ns());
                rnd_mix(&ts);
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

pub trait KmsgHooks: Send + Sync {
    fn on_write(&self, b: &[u8]);
    fn on_clear(&self);
}

struct KmsgRing {
    recs: VecDeque<(u64, Vec<u8>)>,
    next_seq: u64,
    clear_seq: u64,
    clear_epoch: u64,
    hooks: Option<&'static dyn KmsgHooks>,
}

exec static KMSG_RING_CLASS: LockClass = LockClass::new("kmsg_ring");
exec static KMSG_FILE_CLASS: LockClass = LockClass::new("kmsg_file");
exec static KMSG_WQ_CLASS: LockClass = LockClass::new("kmsg_wq");
exec static KMSG_WQ: WaitQueue = WaitQueue::with_class(&KMSG_WQ_CLASS);
exec static KMSG_RING: SpinLock<KmsgRing> = SpinLock::new(&KMSG_RING_CLASS, KmsgRing {
    recs: VecDeque::new(),
    next_seq: 1,
    clear_seq: 1,
    clear_epoch: 0,
    hooks: None,
});

fn kmsg_first(r: &KmsgRing) -> u64 {
    match vfs::vops::vecdeque_front(&r.recs) {
        Some(x) => x.0,
        None => r.next_seq,
    }
}

pub fn set_kmsg_hooks(hooks: &'static dyn KmsgHooks) {
    let mut r = KMSG_RING.lock_irqsave();
    r.hooks = Some(hooks);
}

pub fn kmsg_push(pri: u8, ts_usec: u64, text: &[u8]) {
    {
        let mut r_g = KMSG_RING.lock_irqsave();
        let r = r_g.borrow_mut();
        let seq = r.next_seq;
        r.next_seq = seq.saturating_add(1);
        let rec = kmsg_format_record(pri, seq, ts_usec, text);
        while r.recs.len() >= KMSG_RING_CAP
            decreases r.recs@.len(),
        {
            r.recs.pop_front();
        }
        r.recs.push_back((seq, rec));
    }
    KMSG_WQ.wake_all();
    crate::anon::global_poll_hub().notify();
}

pub fn kmsg_clear() {
    let cb = {
        let mut r = KMSG_RING.lock_irqsave();
        r.clear_seq = r.next_seq;
        r.clear_epoch = r.clear_epoch.saturating_add(1);
        r.hooks
    };
    if let Some(f) = cb { f.on_clear(); }
}

struct Kmsg;
struct KmsgFile {
    inner: SpinLock<(u64 /* seq */, u64 /* last_seen_off */, u64 /* seen_clear_epoch */)>,
}

impl CharDevice for Kmsg {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EAGAIN) }
    fn write(&self, _: u64, b: &[u8]) -> vfs::Result<usize> { KmsgFile { inner: SpinLock::new(&KMSG_FILE_CLASS, (1, 0, 0)) }.write(0, b) }
}

impl CharDeviceNode for Kmsg {
    fn open(&self, _flags: u32) -> vfs::Result<Option<vfs::CharDeviceHandle>> {
        let (first, epoch) = {
            let r = KMSG_RING.lock_irqsave();
            (kmsg_first(&r), r.clear_epoch)
        };
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(KmsgFile {
            inner: SpinLock::new(&KMSG_FILE_CLASS, (first, 0, epoch)),
        }))))
    }
}

impl CharDevice for KmsgFile {
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(KMSG_END_OFF) }
    fn poll(&self) -> u16 {
        let mut st = self.inner.lock_irqsave();
        let r = KMSG_RING.lock_irqsave();
        let first = kmsg_first(&r);
        if st.0 < first || st.0 < r.next_seq {
            if st.0 < first { st.0 = first; }
            4 | 1
        } else {
            4
        }
    }
    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, off: u64, buf: &mut [u8], nb: bool) -> vfs::Result<usize> {
        loop {
            let mut stg = self.inner.lock_irqsave();
            let st = stg.borrow_mut();
            let rg = KMSG_RING.lock_irqsave();
            let r = rg.borrow();
            let first = kmsg_first(r);
            let (nseq, nlo, nep) = kmsg_reconcile_seek(
                off, st.1, st.2, r.clear_epoch, first, r.next_seq, r.clear_seq, st.0,
            );
            st.0 = nseq;
            st.1 = nlo;
            st.2 = nep;
            let rec_idx = if nseq >= first && nseq < r.next_seq {
                let d = nseq - first;
                if d <= (usize::MAX as u64) { Some(d as usize) } else { None }
            } else {
                None
            };
            let rec_len = match rec_idx {
                Some(idx) => match vfs::vops::vecdeque_get(&r.recs, idx) {
                    Some(x) => x.1.len(),
                    None => 0,
                },
                None => 0,
            };
            if r.next_seq == u64::MAX || first > r.next_seq {
                vfs::vops::drop_val(rg);
                vfs::vops::drop_val(stg);
                return Err(EIO);
            }
            match kmsg_plan_read(nseq, first, r.next_seq, buf.len(), rec_len) {
                KmsgReadPlan::OverwritePipe { new_seq } => {
                    st.0 = new_seq;
                    return Err(EPIPE);
                }
                KmsgReadPlan::TooSmall { next_seq } => {
                    st.0 = next_seq;
                    return Err(EINVAL);
                }
                KmsgReadPlan::Deliver { next_seq, len } => {
                    if let Some(idx) = rec_idx {
                        if let Some(x) = vfs::vops::vecdeque_get(&r.recs, idx) {
                            if len <= buf.len() && len <= x.1.len() {
                                vfs::vops::slice_copy(&mut buf[..len], &x.1.as_slice()[..len]);
                            }
                            st.0 = next_seq;
                            st.1 = off.saturating_add(len as u64);
                            return Ok(len);
                        }
                    }
                    return Err(EAGAIN);
                }
                KmsgReadPlan::WaitOrAgain => {
                    let wait_seq = st.0;
                    vfs::vops::drop_val(rg);
                    vfs::vops::drop_val(stg);
                    if nb { return Err(EAGAIN); }
                    if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
                    KMSG_WQ.wait_until_interruptible(|| {
                        KMSG_RING.lock_irqsave().next_seq > wait_seq
                            || crate::signal::pending_for_current()
                    });
                }
            }
        }
    }
    fn write(&self, _: u64, b: &[u8]) -> vfs::Result<usize> {
        if b.len() > KMSG_RECORD_MAX { return Err(EINVAL); }
        let (pri, start) = kmsg_parse_write_prefix(b);
        let ts_usec = crate::time::now_ns() / 1000;
        kmsg_push(pri, ts_usec, &b[start..]);
        let h = KMSG_RING.lock_irqsave().hooks;
        if let Some(cb) = h {
            cb.on_write(b);
        }
        mem_kmsg_write(b)
    }
}

struct VcsDev(u32);
impl CharDeviceNode for VcsDev {}
impl CharDevice for VcsDev {
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> {
        match crate::tty::vcs_access(self.0, 0, None) {
            Ok(n) => Some(n as u64),
            Err(_) => None,
        }
    }
    fn read(&self, off: u64, b: &mut [u8], _: bool) -> vfs::Result<usize> {
        crate::tty::vcs_access(self.0, off, Some(b))
    }
    fn write(&self, _: u64, b: &[u8]) -> vfs::Result<usize> { Ok(b.len()) }
}
struct UserfaultfdDev;
impl CharDeviceNode for UserfaultfdDev {}
impl CharDevice for UserfaultfdDev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        const USERFAULTFD_IOC_NEW: u32 = 0x0000_aa00;
        if cmd == USERFAULTFD_IOC_NEW { crate::uffd::sys_userfaultfd(arg as u32) } else { Err(ENOTTY) }
    }
}

// ---- hardware behind device nodes ------------------------------------------------------

/// A virtio disk as a block device node: byte-addressed reads and writes
/// through to the device, what dd and mkfs see (fs/block_dev.c without the
/// page cache).
fn blk_part_name(letter: u8, part: Option<u32>) -> String {
    let mut s = String::new();
    s.push_str("vd");
    s.push(letter as char);
    if let Some(p) = part {
        vfs::vops::push_dec_u64(&mut s, p as u64);
    }
    s
}

fn blk_res_zero(res: ext4::Result<()>) -> vfs::Result<i64> {
    match res {
        Ok(()) => Ok(0),
        Err(_) => Err(EIO),
    }
}

fn blk_dev_read(
    disk: &Arc<crate::virtio_blk::VirtioBlk>,
    start_sector: u64,
    sector_count: u64,
    off: u64,
    b: &mut [u8],
) -> vfs::Result<usize> {
    let Some(p) = blk_io_plan(sector_count, off, b.len()) else { return Ok(0); };
    let Some(s) = start_sector.checked_mul(512) else { return Err(EINVAL); };
    let Some(base_off) = s.checked_add(p.start) else { return Err(EINVAL); };
    let mut tmp = vfs::vops::vec_zeroed(p.buf_bytes);
    if ext4::Disk::read_at(&crate::virtio_blk::BlkDisk(disk.clone()), base_off, &mut tmp).is_err() {
        return Err(EIO);
    }
    vfs::vops::slice_copy(&mut b[..p.n], &tmp[p.slice_off..p.slice_off + p.n]);
    Ok(p.n)
}

fn blk_dev_write(
    disk: &Arc<crate::virtio_blk::VirtioBlk>,
    start_sector: u64,
    sector_count: u64,
    off: u64,
    b: &[u8],
) -> vfs::Result<usize> {
    let Some(p) = blk_io_plan(sector_count, off, b.len()) else { return Err(ENOSPC); };
    let Some(s) = start_sector.checked_mul(512) else { return Err(EINVAL); };
    let Some(base_off) = s.checked_add(p.start) else { return Err(EINVAL); };
    let bd = crate::virtio_blk::BlkDisk(disk.clone());
    let mut tmp = vfs::vops::vec_zeroed(p.buf_bytes);
    if p.start != off || off.checked_add(p.n as u64) != Some(p.end) {
        if ext4::Disk::read_at(&bd, base_off, &mut tmp).is_err() {
            return Err(EIO);
        }
    }
    if p.slice_off > tmp.len() || p.n > tmp.len() - p.slice_off || p.n > b.len() {
        return Err(EIO);
    }
    let slice_end = p.slice_off + p.n;
    vfs::vops::slice_copy(&mut tmp.as_mut_slice()[p.slice_off..slice_end], &b[..p.n]);
    if ext4::Disk::write_at(&bd, base_off, &tmp).is_err() {
        return Err(EIO);
    }
    Ok(p.n)
}

fn blk_dev_ioctl_common(
    disk: &Arc<crate::virtio_blk::VirtioBlk>,
    start_sector: u64,
    sector_count: u64,
    cmd: u32,
    arg: u64,
) -> vfs::Result<i64> {
    const BLKGETSIZE64: u32 = 0x80081272;
    const BLKGETSIZE: u32 = 0x1260;
    const BLKSSZGET: u32 = 0x1268;
    const BLKBSZGET: u32 = 0x80081270;
    const BLKPBSZGET: u32 = 0x127b;
    const BLKFLSBUF: u32 = 0x1261;
    const BLKRASET: u32 = 0x1262;
    const BLKRAGET: u32 = 0x1263;
    const BLKROGET: u32 = 0x125e;
    const BLKDISCARD: u32 = 0x1277;
    const BLKZEROOUT: u32 = 0x127f;
    const BLKRRPART: u32 = 0x125f;
    match cmd {
        BLKGETSIZE64 => write_val_zero(arg, &(sector_count.saturating_mul(512))),
        BLKGETSIZE => write_val_zero(arg, &sector_count),
        BLKSSZGET => write_val_zero(arg, &512i32),
        BLKBSZGET => write_val_zero(arg, &4096u64),
        BLKPBSZGET => write_val_zero(arg, &512u32),
        BLKROGET => write_val_zero(arg, &0i32),
        BLKRASET => Ok(0),
        BLKRAGET => write_val_zero(arg, &256u64),
        BLKFLSBUF => blk_res_zero(ext4::Disk::flush(&crate::virtio_blk::BlkDisk(disk.clone()))),
        BLKDISCARD => {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
            let range: [u64; 2] = read_val_efault(arg)?;
            let (off, len) = (range[0], range[1]);
            let max_b = sector_count.saturating_mul(512);
            let bad_end = match off.checked_add(len) {
                Some(e) => e > max_b,
                None => true,
            };
            if (off & 511) != 0 || (len & 511) != 0 || bad_end {
                return Err(EINVAL);
            }
            if len == 0 { return Ok(0); }
            if !disk.discard_ok { return Err(EOPNOTSUPP); }
            let Some(phys_off) = start_sector.saturating_mul(512).checked_add(off) else {
                return Err(EINVAL);
            };
            blk_res_zero(disk.discard(phys_off, len))
        }
        BLKZEROOUT => {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
            let range: [u64; 2] = read_val_efault(arg)?;
            let (off, len) = (range[0], range[1]);
            let max_b = sector_count.saturating_mul(512);
            let bad_end = match off.checked_add(len) {
                Some(e) => e > max_b,
                None => true,
            };
            if (off & 511) != 0 || (len & 511) != 0 || bad_end {
                return Err(EINVAL);
            }
            if len == 0 { return Ok(0); }
            if !disk.write_zeroes_ok { return Err(EOPNOTSUPP); }
            let Some(phys_off) = start_sector.saturating_mul(512).checked_add(off) else {
                return Err(EINVAL);
            };
            blk_res_zero(disk.write_zeroes(phys_off, len, false))
        }
        BLKRRPART => Err(EINVAL),
        _ => Err(ENOTTY),
    }
}

struct BlockPartDev {
    disk: Arc<crate::virtio_blk::VirtioBlk>,
    start_sector: u64,
    sector_count: u64,
}
impl CharDeviceNode for BlockPartDev {}
impl CharDevice for BlockPartDev {
    fn read(&self, off: u64, b: &mut [u8], _: bool) -> vfs::Result<usize> {
        blk_dev_read(&self.disk, self.start_sector, self.sector_count, off, b)
    }
    fn write(&self, off: u64, b: &[u8]) -> vfs::Result<usize> {
        blk_dev_write(&self.disk, self.start_sector, self.sector_count, off, b)
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        blk_dev_ioctl_common(&self.disk, self.start_sector, self.sector_count, cmd, arg)
    }
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(self.sector_count.saturating_mul(512)) }
}

struct BlockDev {
    disk: Arc<crate::virtio_blk::VirtioBlk>,
    start_sector: u64,
    sector_count: u64,
    part_idx: u32,
}
impl CharDeviceNode for BlockDev {}
impl CharDevice for BlockDev {
    fn read(&self, off: u64, b: &mut [u8], _: bool) -> vfs::Result<usize> {
        blk_dev_read(&self.disk, self.start_sector, self.sector_count, off, b)
    }
    fn write(&self, off: u64, b: &[u8]) -> vfs::Result<usize> {
        blk_dev_write(&self.disk, self.start_sector, self.sector_count, off, b)
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        const BLKRRPART: u32 = 0x125f;
        if cmd != BLKRRPART {
            return blk_dev_ioctl_common(&self.disk, self.start_sector, self.sector_count, cmd, arg);
        }
        if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
        if self.part_idx != 0 { return Err(EINVAL); }
        let ns = crate::storage::ns();
        let disks = crate::virtio_blk::disks();
        let mut di: usize = 0;
        let mut found: Option<usize> = None;
        while di < disks.len()
            invariant 0 <= di <= disks@.len(),
            decreases disks@.len() - di,
        {
            if disks[di].t.common == self.disk.t.common {
                found = Some(di);
                break;
            }
            di += 1;
        }
        if let Some(i) = found {
            let minor_base = if i < 65536 { 16u32 * (i as u32) } else { 16u32 * 65535u32 };
            let mut min: u32 = 1;
            while min < 16
                invariant 1 <= min <= 16,
                decreases 16 - min,
            {
                ns.unregister_chrdev(mkdev(254, minor_base.saturating_add(min)) | 0x8000_0000);
                min += 1;
            }
            let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(self.disk.clone()), self.disk.capacity);
            let dev_loc = match ns.resolve(ns.root(), "/dev", true) {
                Ok(l) => Some(l),
                Err(_) => None,
            };
            if let (Some(letter), Some(dl)) = (blk_disk_letter(i), dev_loc) {
                let fs = ns.fs(dl);
                let mut m2: u32 = 1;
                while m2 < 16
                    invariant 1 <= m2 <= 16,
                    decreases 16 - m2,
                {
                    let nm = blk_part_name(letter, Some(m2));
                    let _ = fs.unlink(dl.ino, &nm);
                    m2 += 1;
                }
                let mut pi: usize = 0;
                while pi < parts.len()
                    invariant 0 <= pi <= parts@.len(),
                    decreases parts@.len() - pi,
                {
                    let p = &parts[pi];
                    if 1 <= p.index && p.index < 16 {
                        let devnum = mkdev(254, minor_base.saturating_add(p.index));
                        ns.register_chrdev(devnum | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(BlockPartDev {
                            disk: self.disk.clone(), start_sector: p.start_lba,
                            sector_count: p.sector_count,
                        })));
                        let nm = blk_part_name(letter, Some(p.index));
                        let _ = fs.create(dl.ino, &nm, S_IFBLK | 0o660, devnum);
                    }
                    pi += 1;
                }
            } else {
                let mut pi: usize = 0;
                while pi < parts.len()
                    invariant 0 <= pi <= parts@.len(),
                    decreases parts@.len() - pi,
                {
                    let p = &parts[pi];
                    if 1 <= p.index && p.index < 16 {
                        ns.register_chrdev(mkdev(254, minor_base.saturating_add(p.index)) | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(BlockPartDev {
                            disk: self.disk.clone(), start_sector: p.start_lba,
                            sector_count: p.sector_count,
                        })));
                    }
                    pi += 1;
                }
            }
        }
        Ok(0)
    }
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(self.sector_count.saturating_mul(512)) }
}

/// /dev/rtc0: the PL031 through the RTC class interface (RTC_RD_TIME / SET_TIME / ALM).
struct Rtc;
impl CharDeviceNode for Rtc {}
impl CharDevice for Rtc {
    fn poll(&self) -> u16 {
        let (alm_ep, alm_on, uie_on) = crate::rtc::alarm_ctl(0, 0);
        if (alm_on && crate::rtc::real_seconds() >= alm_ep) || uie_on { 0x41 } else { 0 }
    }
    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _: u64, b: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        if b.len() < 4 { return Err(EINVAL); }
        let (alm_ep, alm_on, uie_on) = crate::rtc::alarm_ctl(0, 0);
        if !alm_on && !uie_on { return Err(EINVAL); }
        let target = if uie_on && !alm_on {
            crate::rtc::real_seconds().saturating_add(1)
        } else {
            alm_ep
        };
        while crate::rtc::real_seconds() < target {
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            crate::time::msleep(50);
        }
        let val: u64 = if alm_on { 0xa0 } else { 0xc0 }; // RTC_IRQF | RTC_AF or RTC_UF
        let n = usize_min(b.len(), 8);
        let le = vfs::vops::u64_to_le(val);
        vfs::vops::slice_copy(&mut b[..n], &le[..n]);
        Ok(n)
    }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        const RTC_AIE_ON: u32 = 0x0000_7001;
        const RTC_AIE_OFF: u32 = 0x0000_7002;
        const RTC_UIE_ON: u32 = 0x0000_7003;
        const RTC_UIE_OFF: u32 = 0x0000_7004;
        const RTC_ALM_SET: u32 = 0x4024_7007;
        const RTC_ALM_READ: u32 = 0x8024_7008;
        const RTC_RD_TIME: u32 = 0x8024_7009;
        const RTC_SET_TIME: u32 = 0x4024_700a;
        const RTC_WKALM_SET: u32 = 0x4028_700f;
        const RTC_WKALM_RD: u32 = 0x8028_7010;
        match cmd {
            RTC_RD_TIME => {
                let t = crate::rtc::real_seconds();
                let Some(tm) = rtc_seconds_to_tm(t) else { return Err(EOVERFLOW); };
                write_val_zero(arg, &tm)
            }
            RTC_SET_TIME => {
                if !crate::perm::has(25) && !crate::perm::has(21) { return Err(EACCES); }
                let tm: [i32; 9] = read_val_efault(arg)?;
                let Some(secs) = rtc_tm_to_seconds(&tm) else { return Err(EINVAL); };
                crate::rtc::set_time_seconds(secs);
                Ok(0)
            }
            RTC_ALM_READ => {
                let (ep, _, _) = crate::rtc::alarm_ctl(0, 0);
                let base = if ep == 0 { crate::rtc::real_seconds() } else { ep };
                let Some(tm) = rtc_seconds_to_tm(base) else { return Err(EOVERFLOW); };
                write_val_zero(arg, &tm)
            }
            RTC_ALM_SET => {
                let tm: [i32; 9] = read_val_efault(arg)?;
                let Some(mut now_tm) = rtc_seconds_to_tm(crate::rtc::real_seconds()) else { return Err(EOVERFLOW); };
                if tm[0] < 0 || tm[0] >= 60 || tm[1] < 0 || tm[1] >= 60 || tm[2] < 0 || tm[2] >= 24 {
                    return Err(EINVAL);
                }
                now_tm[0] = tm[0];
                now_tm[1] = tm[1];
                now_tm[2] = tm[2];
                let has_date = 1 <= tm[3] && tm[3] <= 31;
                if has_date && 0 <= tm[4] && tm[4] < 12 && tm[5] >= 70 {
                    now_tm[3] = tm[3];
                    now_tm[4] = tm[4];
                    now_tm[5] = tm[5];
                }
                let Some(mut ep) = rtc_tm_to_seconds(&now_tm) else { return Err(EINVAL); };
                let cur = crate::rtc::real_seconds();
                if !has_date && ep <= cur {
                    ep = ep.saturating_add(86400);
                }
                crate::rtc::alarm_ctl(1, ep);
                Ok(0)
            }
            RTC_WKALM_RD => {
                let (ep, enabled, _) = crate::rtc::alarm_ctl(0, 0);
                let base = if ep == 0 { crate::rtc::real_seconds() } else { ep };
                let Some(tm) = rtc_seconds_to_tm(base) else { return Err(EOVERFLOW); };
                let wa = RtcWkalrm {
                    enabled: if enabled { 1 } else { 0 },
                    pending: if enabled && crate::rtc::real_seconds() >= base { 1 } else { 0 },
                    pad: [0; 2],
                    time: tm,
                };
                write_val_zero(arg, &wa)
            }
            RTC_WKALM_SET => {
                let wa: RtcWkalrm = read_val_efault(arg)?;
                let Some(ep) = rtc_tm_to_seconds(&wa.time) else { return Err(EINVAL); };
                crate::rtc::alarm_ctl(1, ep);
                crate::rtc::alarm_ctl(if wa.enabled != 0 { 2 } else { 3 }, 0);
                Ok(0)
            }
            RTC_AIE_ON => { crate::rtc::alarm_ctl(2, 0); Ok(0) }
            RTC_AIE_OFF => { crate::rtc::alarm_ctl(3, 0); Ok(0) }
            RTC_UIE_ON => { crate::rtc::alarm_ctl(4, 0); Ok(0) }
            RTC_UIE_OFF => { crate::rtc::alarm_ctl(5, 0); Ok(0) }
            _ => Err(ENOTTY),
        }
    }
}

struct Hwrng(Arc<crate::virtio_rng::VirtioRng>);
impl CharDeviceNode for Hwrng {}
impl CharDevice for Hwrng {
    fn read(&self, _: u64, b: &mut [u8], _: bool) -> vfs::Result<usize> { Ok(self.0.read(b)) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
}

/// `/dev/vsock`: AF_VSOCK misc char device (`IOCTL_VM_SOCKETS_GET_LOCAL_CID`).
struct VsockDev;
impl CharDeviceNode for VsockDev {}
impl CharDevice for VsockDev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        const IOCTL_VM_SOCKETS_GET_LOCAL_CID: u32 = 0x7b9;
        match cmd {
            IOCTL_VM_SOCKETS_GET_LOCAL_CID => write_val_zero(arg, &crate::net::vsock::VMADDR_CID_LOCAL),
            _ => Err(ENOTTY),
        }
    }
}

/// `/dev/net/tun`: TUN/TAP misc char device (`TUNGETFEATURES`, `TUNSETIFF`).
exec static TUN_LAST_CLASS: LockClass = LockClass::new("tun_last");
exec static TUN_LAST: SpinLock<alloc::collections::BTreeMap<u32, (u32, u32)>> = SpinLock::new(&TUN_LAST_CLASS, alloc::collections::BTreeMap::new());

struct TunState {
    net_id: u32,
    iface: Shared<crate::net::iface::Iface>,
    queue: Arc<crate::net::iface::TunQueue>,
    persist: bool,
}

struct TunFile {
    st: SpinLock<Option<TunState>>,
}

fn tun_find_nul(b: &[u8]) -> (res: usize)
    ensures
        res <= 16usize && res <= b@.len(),
{
    let mut i: usize = 0;
    let lim = usize_min(16, b.len());
    while i < lim
        invariant
            0 <= i <= lim,
            lim <= 16usize && lim <= b@.len(),
        decreases lim - i,
    {
        if b[i] == 0 {
            return i;
        }
        i += 1;
    }
    lim
}

fn tun_find_pct_d(b: &[u8]) -> Option<usize> {
    if b.len() < 2 {
        return None;
    }
    let mut i: usize = 0;
    let end = b.len() - 1;
    while i < end
        invariant
            0 <= i <= end,
            end + 1 == b@.len(),
        decreases end - i,
    {
        if b[i] == b'%' && b[i + 1] == b'd' {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn tun_format_pct_d(req_name: &str, n: u32) -> String {
    let b = req_name.as_bytes();
    let mut out = String::new();
    let mut i: usize = 0;
    let len = b.len();
    while i < len
        invariant
            0 <= i <= len,
            len == b@.len(),
        decreases len - i,
    {
        if len - i > 1 && b[i] == b'%' && b[i + 1] == b'd' {
            vfs::vops::push_dec_u64(&mut out, n as u64);
            i += 2;
        } else {
            let start = i;
            i += 1;
            while len - i > 1 && !(b[i] == b'%' && b[i + 1] == b'd')
                invariant
                    start < i <= len,
                    len == b@.len(),
                decreases len - i,
            {
                i += 1;
            }
            if len - i <= 1 {
                i = len;
            }
            if let Ok(seg) = vfs::vops::bytes_slice_to_utf8_string(&b[start..i]) {
                out.push_str(&seg);
            }
        }
    }
    out
}

fn tun_format_prefix_num(prefix: &str, n: u32) -> String {
    let mut out = String::new();
    out.push_str(prefix);
    vfs::vops::push_dec_u64(&mut out, n as u64);
    out
}

impl CharDevice for TunFile {
    fn close(&self) {
        let taken = self.st.lock_irqsave().take();
        if let Some(st) = taken {
            st.iface.detach_tun();
            st.queue.wq.wake_all();
            crate::anon::global_poll_hub().notify();
            if !st.persist {
                if let Some(net) = crate::net::iface::net_by_id(st.net_id) {
                    crate::net::netlink::notify_link_del(net.id, &st.iface);
                    let _ = net.remove_iface(st.iface.index);
                }
            }
        }
    }

    fn poll(&self) -> u16 {
        let q = match *self.st.lock_irqsave() {
            Some(ref s) => Some(s.queue.clone()),
            None => None,
        };
        match q {
            Some(q) => (if q.has_rx() { 1 } else { 0 }) | 4,
            None => 0,
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        let Some(q) = (match *self.st.lock_irqsave() {
            Some(ref s) => Some(s.queue.clone()),
            None => None,
        }) else {
            return Err(EINVAL);
        };
        if buf.is_empty() { return Ok(0); }
        loop {
            if let Some(pkt) = q.pop_to_user() {
                let n = usize_min(pkt.len(), buf.len());
                vfs::vops::slice_copy(&mut buf[..n], &pkt[..n]);
                return Ok(n);
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            q.wq.wait_until_interruptible(|| q.has_rx() || crate::signal::pending_for_current());
        }
    }

    fn write(&self, _: u64, buf: &[u8]) -> vfs::Result<usize> {
        let Some((iface, q)) = (match *self.st.lock_irqsave() {
            Some(ref s) => Some((s.iface.clone(), s.queue.clone())),
            None => None,
        }) else {
            return Err(EINVAL);
        };
        q.inject_from_user(&iface, buf)
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        const TUNGETFEATURES: u32 = 0x8004_54cf;
        const TUNSETIFF: u32 = 0x4004_54ca;
        const TUNSETPERSIST: u32 = 0x4004_54cb;
        const TUNSETOWNER: u32 = 0x4004_54cc;
        const TUNSETLINK: u32 = 0x4004_54cd;
        const TUNSETGROUP: u32 = 0x4004_54ce;
        const TUNGETIFF: u32 = 0x8004_54d2;
        const TUNSETNOCSUM: u32 = 0x4004_54c8;
        const TUNSETDEBUG: u32 = 0x4004_54c9;
        let features = crate::net::tun_dev_features();
        match cmd {
            TUNGETFEATURES => {
                if arg == 0 { return Err(EFAULT); }
                write_val_zero(arg, &features)
            }
            TUNGETIFF => {
                let (nm, fl) = {
                    let g = self.st.lock_irqsave();
                    let Some(st) = g.as_ref() else { return Err(EINVAL); };
                    (st.iface.name(), st.queue.flags.load() as u16)
                };
                let mut ifr = [0u8; 18];
                let nb = nm.as_str().as_bytes();
                let copy_len = usize_min(nb.len(), 15);
                vfs::vops::slice_copy(&mut ifr[..copy_len], &nb[..copy_len]);
                let fl_le = vfs::vops::u16_to_le(fl);
                vfs::vops::slice_copy(&mut ifr[16..18], &fl_le);
                if crate::uaccess::copy_to_user(arg, &ifr).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            TUNSETIFF => {
                if self.st.lock_irqsave().is_some() { return Err(EINVAL); }
                let net = crate::nsproxy::current().net;
                if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN) {
                    return Err(EPERM);
                }
                let mut ifr = [0u8; 18];
                if crate::uaccess::copy_from_user(&mut ifr, arg).is_err() { return Err(EFAULT); }
                let nul = tun_find_nul(&ifr);
                let req_str = match vfs::vops::bytes_slice_to_utf8_string(&ifr[..nul]) {
                    Ok(s) => s,
                    Err(_) => String::new(),
                };
                let req_name = req_str.as_str();
                let fl = vfs::vops::u16_from_le([ifr[16], ifr[17]]);
                let pid = match crate::process::current_process() {
                    Some(p) => p.pid,
                    None => 0,
                };
                let has_pct_d = tun_find_pct_d(req_name.as_bytes()).is_some();
                if !req_name.is_empty() && !has_pct_d {
                    if let Some(existing) = net.by_exact_name(req_name) {
                        if existing.link_kind != crate::net::iface::LinkKind::Tun {
                            return Err(EINVAL);
                        }
                        let q = crate::net::iface::TunQueue::new(fl);
                        existing.attach_tun(q.clone());
                        *self.st.lock_irqsave() = Some(TunState { net_id: net.id, iface: existing.clone(), queue: q, persist: false });
                        TUN_LAST.lock_irqsave().insert(pid, (net.id, existing.index));
                        let mut name_out = [0u8; 16];
                        let nb = req_name.as_bytes();
                        let cl = usize_min(nb.len(), 15);
                        vfs::vops::slice_copy(&mut name_out[..cl], &nb[..cl]);
                        if crate::uaccess::copy_to_user(arg, &name_out).is_err() { return Err(EFAULT); }
                        return Ok(0);
                    }
                }
                let prefix = if fl & 2 != 0 { "tap" } else { "tun" };
                let final_name = if req_name.is_empty() || has_pct_d {
                    let mut n = 0u32;
                    let chosen;
                    loop {
                        let cand = if has_pct_d {
                            tun_format_pct_d(req_name, n)
                        } else {
                            tun_format_prefix_num(prefix, n)
                        };
                        if net.by_exact_name(&cand).is_none() {
                            chosen = cand;
                            break;
                        }
                        if n == u32::MAX {
                            return Err(ENOSPC);
                        }
                        n += 1;
                    }
                    chosen
                } else {
                    alloc::string::String::from(req_name)
                };
                if !tun_valid_ifname_len(final_name.as_str().len()) { return Err(EINVAL); }
                let idx = crate::net::iface::alloc_ifindex();
                let mac = if fl & 2 != 0 {
                    [0x02, 0x54, (idx >> 16) as u8, (idx >> 8) as u8, idx as u8, 0x01]
                } else {
                    [0u8; 6]
                };
                let if_flags = crate::net::iface::IFF_NOARP | if fl & 2 != 0 {
                    crate::net::iface::IFF_BROADCAST | crate::net::iface::IFF_MULTICAST
                } else {
                    0x10 | crate::net::iface::IFF_MULTICAST
                };
                let dev = crate::net::iface::make_iface(
                    idx,
                    net.id,
                    Shared::downgrade(&net),
                    final_name.clone(),
                    mac,
                    1500,
                    if_flags,
                    crate::net::iface::LinkKind::Tun,
                    "noqueue",
                    None,
                );
                let q = crate::net::iface::TunQueue::new(fl);
                dev.attach_tun(q.clone());
                net.add_iface(dev.clone());
                *self.st.lock_irqsave() = Some(TunState { net_id: net.id, iface: dev.clone(), queue: q, persist: false });
                TUN_LAST.lock_irqsave().insert(pid, (net.id, idx));
                let mut name_out = [0u8; 16];
                let nb = final_name.as_str().as_bytes();
                let cl = usize_min(nb.len(), 16);
                vfs::vops::slice_copy(&mut name_out[..cl], &nb[..cl]);
                if crate::uaccess::copy_to_user(arg, &name_out).is_err() { return Err(EFAULT); }
                crate::net::netlink::notify_link(net.id, &dev);
                Ok(0)
            }
            TUNSETPERSIST => {
                let net = crate::nsproxy::current().net;
                if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN) {
                    return Err(EPERM);
                }
                let mut g = self.st.lock_irqsave();
                if let Some(st) = g.as_mut() {
                    st.persist = arg != 0;
                    return Ok(0);
                }
                vfs::vops::drop_val(g);
                if arg == 0 {
                    let pid = match crate::process::current_process() {
                        Some(p) => p.pid,
                        None => 0,
                    };
                    if let Some((nid, idx)) = TUN_LAST.lock_irqsave().remove(&pid) {
                        if let Some(tnet) = crate::net::iface::net_by_id(nid) {
                            if let Some(dev) = tnet.by_index(idx) {
                                crate::net::netlink::notify_link_del(tnet.id, &dev);
                                let _ = tnet.remove_iface(idx);
                            }
                        }
                    }
                }
                Ok(0)
            }
            TUNSETOWNER | TUNSETLINK | TUNSETGROUP | TUNSETNOCSUM | TUNSETDEBUG => Ok(0),
            _ => Err(ENOTTY),
        }
    }
}

struct TunDev;
impl CharDevice for TunDev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
}

impl CharDeviceNode for TunDev {
    fn open(&self, _: u32) -> vfs::Result<Option<vfs::CharDeviceHandle>> {
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(TunFile { st: SpinLock::new(&TUN_LAST_CLASS, None) }))))
    }
}

/// Register what the hardware probe found: disks, partitions, the RTC, the hwrng.
pub fn register_hw(ns: &Vfs) {
    let disks = crate::virtio_blk::disks();
    let mut i: usize = 0;
    while i < disks.len()
        invariant 0 <= i <= disks@.len(),
        decreases disks@.len() - i,
    {
        let d = &disks[i];
        let cap = d.capacity;
        let minor_base = if i < 65536 { 16u32 * (i as u32) } else { 16u32 * 65535u32 };
        ns.register_chrdev(mkdev(254, minor_base) | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(BlockDev {
            disk: d.clone(), start_sector: 0, sector_count: cap, part_idx: 0,
        })));
        let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(d.clone()), cap);
        let mut pi: usize = 0;
        while pi < parts.len()
            invariant 0 <= pi <= parts@.len(),
            decreases parts@.len() - pi,
        {
            let p = &parts[pi];
            if 1 <= p.index && p.index < 16 {
                ns.register_chrdev(mkdev(254, minor_base.saturating_add(p.index)) | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(BlockPartDev {
                    disk: d.clone(), start_sector: p.start_lba, sector_count: p.sector_count,
                })));
            }
            pi += 1;
        }
        i += 1;
    }
    if crate::rtc::present() { ns.register_chrdev(mkdev(253, 0), vfs::CharDeviceNodeHandle::new(Arc::new(Rtc))); }
    if let Some(r) = crate::virtio_rng::get() { ns.register_chrdev(mkdev(10, 183), vfs::CharDeviceNodeHandle::new(Arc::new(Hwrng(r)))); }
    if let Some(c) = crate::virtio_console::get() { ns.register_chrdev(mkdev(229, 0), vfs::CharDeviceNodeHandle::new(c)); }
    let inputs = crate::input::devices();
    let mut idx: usize = 0;
    while idx < inputs.len()
        invariant 0 <= idx <= inputs@.len(),
        decreases inputs@.len() - idx,
    {
        let d = inputs[idx].clone();
        let ev_off = if idx < 1_000_000 { idx as u32 } else { 1_000_000u32 };
        ns.register_chrdev(mkdev(13, 64u32 + ev_off), vfs::CharDeviceNodeHandle::new(Arc::new(crate::input::Evdev(d))));
        idx += 1;
    }
    if let Some(gpu) = crate::virtio_gpu::get() {
        crate::drm::init(gpu);
        ns.register_chrdev(mkdev(226, 0), vfs::CharDeviceNodeHandle::new(Arc::new(crate::drm::DrmNode { is_render: false })));
        ns.register_chrdev(mkdev(226, 128), vfs::CharDeviceNodeHandle::new(Arc::new(crate::drm::DrmNode { is_render: true })));
    }
    if crate::virtio_snd::present() {
        ns.register_chrdev(mkdev(116, 0), vfs::CharDeviceNodeHandle::new(Arc::new(crate::virtio_snd::SndCtlDev)));
        ns.register_chrdev(mkdev(116, 16), vfs::CharDeviceNodeHandle::new(Arc::new(crate::virtio_snd::SndPcmNode { is_capture: false })));
        if crate::virtio_snd::has_capture() {
            ns.register_chrdev(mkdev(116, 24), vfs::CharDeviceNodeHandle::new(Arc::new(crate::virtio_snd::SndPcmNode { is_capture: true })));
        }
        ns.register_chrdev(mkdev(116, 33), vfs::CharDeviceNodeHandle::new(Arc::new(crate::virtio_snd::SndTimerNode)));
    }
}

pub exec static CONSOLE: SpinLock<Option<Arc<Console>>> = SpinLock::new(&CON_GLOBAL_CLASS, None);

pub fn console() -> Option<Arc<Console>> { CONSOLE.lock_irqsave().clone() }

struct KernelUartRxHook;
impl crate::uart::UartRxHook for KernelUartRxHook {
    fn on_rx(&self, c: u8) {
        if let Some(con) = console() {
            con.receive(c);
        }
    }
}
exec static KERNEL_UART_RX_HOOK: KernelUartRxHook = KernelUartRxHook;

/// Register every device, and make a devtmpfs-like directory of nodes at `path`.
pub fn register(ns: &Vfs) {
    let con = Arc::new(Console::new());
    *CONSOLE.lock_irqsave() = Some(con.clone());
    crate::uart::set_rx_hook(&KERNEL_UART_RX_HOOK);
    ns.register_chrdev(mkdev(5, 1), vfs::CharDeviceNodeHandle::new(con.clone()));   // /dev/console
    ns.register_chrdev(mkdev(5, 0), vfs::CharDeviceNodeHandle::new(Arc::new(crate::tty::ControllingTty))); // /dev/tty
    ns.register_chrdev(mkdev(204, 64), vfs::CharDeviceNodeHandle::new(con));        // /dev/ttyAMA0
    let mut min: u32 = 0;
    while min <= crate::tty::VT_COUNT
        invariant 0 <= min <= crate::tty::VT_COUNT + 1,
        decreases (crate::tty::VT_COUNT + 1) - min,
    {
        ns.register_chrdev(mkdev(4, min), vfs::CharDeviceNodeHandle::new(Arc::new(crate::tty::VtDev(min, 0))));
        ns.register_chrdev(mkdev(7, min), vfs::CharDeviceNodeHandle::new(Arc::new(VcsDev(min))));
        ns.register_chrdev(mkdev(7, VCSA_BASE_MINOR + min), vfs::CharDeviceNodeHandle::new(Arc::new(VcsDev(VCSA_BASE_MINOR + min))));
        min += 1;
    }
    ns.register_chrdev(mkdev(5, 2), vfs::CharDeviceNodeHandle::new(Arc::new(crate::tty::Ptmx)));
    ns.register_chrdev(mkdev(1, 3), vfs::CharDeviceNodeHandle::new(Arc::new(MemSimple(MemDevKind::Null))));
    ns.register_chrdev(mkdev(1, 5), vfs::CharDeviceNodeHandle::new(Arc::new(MemSimple(MemDevKind::Zero))));
    ns.register_chrdev(mkdev(1, 7), vfs::CharDeviceNodeHandle::new(Arc::new(MemSimple(MemDevKind::Full))));
    ns.register_chrdev(mkdev(1, 8), vfs::CharDeviceNodeHandle::new(Arc::new(Random)));
    ns.register_chrdev(mkdev(1, 9), vfs::CharDeviceNodeHandle::new(Arc::new(Random)));
    ns.register_chrdev(mkdev(1, 11), vfs::CharDeviceNodeHandle::new(Arc::new(Kmsg)));
    if KMSG_RING.lock_irqsave().recs.len() == 0 {
        kmsg_push(6, 0, b"avos: kernel boot");
    }
    ns.register_chrdev(mkdev(10, 125), vfs::CharDeviceNodeHandle::new(Arc::new(VsockDev)));
    ns.register_chrdev(mkdev(10, 126), vfs::CharDeviceNodeHandle::new(Arc::new(UserfaultfdDev)));
    ns.register_chrdev(mkdev(10, 200), vfs::CharDeviceNodeHandle::new(Arc::new(TunDev)));
    ns.register_chrdev(mkdev(10, 229), vfs::CharDeviceNodeHandle::new(Arc::new(crate::fuse::FuseDev)));
    ns.register_chrdev(mkdev(10, 231), crate::kexec_pm::snapshot_dev());
    ns.register_chrdev(mkdev(10, 62), crate::pstore_quota::pmsg_cdev_node());
    ns.register_chrdev(mkdev(10, 61), vfs::CharDeviceNodeHandle::new(Arc::new(crate::drm::AshmemDev)));
    ns.register_chrdev(mkdev(248, 1), vfs::CharDeviceNodeHandle::new(crate::binder::BinderDev::new_shared()));
    ns.register_chrdev(mkdev(248, 2), vfs::CharDeviceNodeHandle::new(crate::binder::BinderDev::new_shared()));
    ns.register_chrdev(mkdev(248, 3), vfs::CharDeviceNodeHandle::new(crate::binder::BinderDev::new_shared()));
    ns.register_chrdev(mkdev(249, 0), vfs::CharDeviceNodeHandle::new(Arc::new(crate::drm::DmaHeapSystemDev)));
    ns.register_chrdev(mkdev(252, 0) | 0x8000_0000, vfs::CharDeviceNodeHandle::new(Arc::new(crate::zram::ZramDev)));
    crate::platform_devs::register_chrdevs(ns);
    crate::loopdev::register(ns);
    crate::dm::register(ns);
    // init/noinitramfs.c's default_rootfs(): /dev/console before init runs
    let _ = ns.mkdir(ns.root(), "/dev", 0o755);
    let _ = ns.mknod(ns.root(), "/dev/console", S_IFCHR | 0o600, mkdev(5, 1));
}

/// The nodes devtmpfs creates.
pub const NODES: [(&str, u32, u32, u32); 69] = [
    ("console", S_IFCHR, 5, 1), ("tty", S_IFCHR, 5, 0), ("ttyAMA0", S_IFCHR, 204, 64),
    ("tty0", S_IFCHR, 4, 0), ("tty1", S_IFCHR, 4, 1), ("tty2", S_IFCHR, 4, 2),
    ("tty3", S_IFCHR, 4, 3), ("tty4", S_IFCHR, 4, 4), ("tty5", S_IFCHR, 4, 5), ("tty6", S_IFCHR, 4, 6),
    ("tty7", S_IFCHR, 4, 7), ("tty8", S_IFCHR, 4, 8), ("tty9", S_IFCHR, 4, 9),
    ("tty10", S_IFCHR, 4, 10), ("tty11", S_IFCHR, 4, 11), ("tty12", S_IFCHR, 4, 12),
    ("vcs", S_IFCHR, 7, 0), ("vcs1", S_IFCHR, 7, 1), ("vcs2", S_IFCHR, 7, 2), ("vcs3", S_IFCHR, 7, 3),
    ("vcs4", S_IFCHR, 7, 4), ("vcs5", S_IFCHR, 7, 5), ("vcs6", S_IFCHR, 7, 6), ("vcs7", S_IFCHR, 7, 7),
    ("vcs8", S_IFCHR, 7, 8), ("vcs9", S_IFCHR, 7, 9), ("vcs10", S_IFCHR, 7, 10), ("vcs11", S_IFCHR, 7, 11),
    ("vcs12", S_IFCHR, 7, 12),
    ("vcsa", S_IFCHR, 7, 128), ("vcsa1", S_IFCHR, 7, 129), ("vcsa2", S_IFCHR, 7, 130), ("vcsa3", S_IFCHR, 7, 131),
    ("vcsa4", S_IFCHR, 7, 132), ("vcsa5", S_IFCHR, 7, 133), ("vcsa6", S_IFCHR, 7, 134), ("vcsa7", S_IFCHR, 7, 135),
    ("vcsa8", S_IFCHR, 7, 136), ("vcsa9", S_IFCHR, 7, 137), ("vcsa10", S_IFCHR, 7, 138), ("vcsa11", S_IFCHR, 7, 139),
    ("vcsa12", S_IFCHR, 7, 140),
    ("ptmx", S_IFCHR, 5, 2),
    ("null", S_IFCHR, 1, 3), ("zero", S_IFCHR, 1, 5), ("full", S_IFCHR, 1, 7),
    ("random", S_IFCHR, 1, 8), ("urandom", S_IFCHR, 1, 9), ("kmsg", S_IFCHR, 1, 11),
    ("vsock", S_IFCHR, 10, 125), ("userfaultfd", S_IFCHR, 10, 126), ("fuse", S_IFCHR, 10, 229), ("snapshot", S_IFCHR, 10, 231), ("ashmem", S_IFCHR, 10, 61), ("pmsg0", S_IFCHR, 10, 62), ("binder", S_IFCHR, 248, 1), ("hwbinder", S_IFCHR, 248, 2), ("vndbinder", S_IFCHR, 248, 3), ("zram0", S_IFBLK, 252, 0),
    ("device-mapper", S_IFCHR, 10, 236),
    ("loop-control", S_IFCHR, 10, 237),
    ("loop0", S_IFBLK, 7, 0), ("loop1", S_IFBLK, 7, 1), ("loop2", S_IFBLK, 7, 2), ("loop3", S_IFBLK, 7, 3),
    ("loop4", S_IFBLK, 7, 4), ("loop5", S_IFBLK, 7, 5), ("loop6", S_IFBLK, 7, 6), ("loop7", S_IFBLK, 7, 7),
];

fn event_dev_name(idx: usize) -> String {
    let mut s = String::new();
    s.push_str("event");
    vfs::vops::push_dec_u64(&mut s, idx as u64);
    s
}

fn mkdir_or_lookup_res(fs: &vfs::FsHandle, parent: u64, name: &str, mode: u32) -> vfs::Result<u64> {
    match fs.mkdir(parent, name, mode) {
        Ok(i) => Ok(i),
        Err(_) => fs.lookup(parent, name),
    }
}

fn devnode_mode(name: &str, kind: u32) -> u32 {
    if kind != S_IFCHR {
        return 0o660;
    }
    if vfs::vops::str_eq(name, "null")
        || vfs::vops::str_eq(name, "zero")
        || vfs::vops::str_eq(name, "full")
        || vfs::vops::str_eq(name, "random")
        || vfs::vops::str_eq(name, "urandom")
        || vfs::vops::str_eq(name, "tty")
        || vfs::vops::str_eq(name, "ptmx")
        || vfs::vops::str_eq(name, "ashmem")
        || vfs::vops::str_eq(name, "binder")
        || vfs::vops::str_eq(name, "hwbinder")
        || vfs::vops::str_eq(name, "vndbinder")
        || vfs::vops::str_eq(name, "fuse")
    {
        return 0o666;
    }
    if vfs::vops::str_eq(name, "pmsg0") {
        return 0o222;
    }
    if vfs::vops::str_eq(name, "console")
        || vfs::vops::str_eq(name, "kmsg")
        || vfs::vops::str_eq(name, "device-mapper")
        || vfs::vops::str_eq(name, "loop-control")
        || vfs::vops::str_eq(name, "snapshot")
    {
        return 0o600;
    }
    0o660
}

pub fn populate(fs: &vfs::FsHandle) {
    let root = fs.root();
    let mut ni: usize = 0;
    while ni < NODES.len()
        invariant 0 <= ni <= NODES@.len(),
        decreases NODES@.len() - ni,
    {
        let (name, kind, maj, min) = NODES[ni];
        let _ = fs.create(root, name, kind | devnode_mode(name, kind), mkdev(maj, min));
        ni += 1;
    }
    // and what the probe found, as devtmpfs creates a node per registered device
    let disks = crate::virtio_blk::disks();
    let mut i: usize = 0;
    while i < disks.len()
        invariant 0 <= i <= disks@.len(),
        decreases disks@.len() - i,
    {
        let Some(letter) = blk_disk_letter(i) else { break };
        let name = blk_part_name(letter, None);
        let minor_base = if i < 65536 { 16u32 * (i as u32) } else { 16u32 * 65535u32 };
        let _ = fs.create(root, &name, S_IFBLK | 0o660, mkdev(254, minor_base));
        let d = &disks[i];
        let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(d.clone()), d.capacity);
        let mut pi: usize = 0;
        while pi < parts.len()
            invariant 0 <= pi <= parts@.len(),
            decreases parts@.len() - pi,
        {
            let p = &parts[pi];
            if 1 <= p.index && p.index < 16 {
                let pname = blk_part_name(letter, Some(p.index));
                let _ = fs.create(root, &pname, S_IFBLK | 0o660, mkdev(254, minor_base.saturating_add(p.index)));
            }
            pi += 1;
        }
        i += 1;
    }
    if crate::rtc::present() { let _ = fs.create(root, "rtc0", S_IFCHR | 0o600, mkdev(253, 0)); }
    if crate::virtio_rng::get().is_some() { let _ = fs.create(root, "hwrng", S_IFCHR | 0o600, mkdev(10, 183)); }
    if crate::virtio_console::get().is_some() { let _ = fs.create(root, "hvc0", S_IFCHR | 0o600, mkdev(229, 0)); }
    let inputs = crate::input::devices();
    if !inputs.is_empty() {
        let dir_ino = match mkdir_or_lookup_res(fs, root, "input", 0o755) {
            Ok(i) => i,
            Err(_) => root,
        };
        let mut ii: usize = 0;
        while ii < inputs.len()
            invariant 0 <= ii <= inputs@.len(),
            decreases inputs@.len() - ii,
        {
            let nm = event_dev_name(inputs[ii].idx);
            let ev_off = if inputs[ii].idx < 1_000_000 { inputs[ii].idx as u32 } else { 1_000_000u32 };
            let _ = fs.create(dir_ino, &nm, S_IFCHR | 0o660, mkdev(13, 64u32 + ev_off));
            ii += 1;
        }
    }
    if crate::virtio_gpu::get().is_some() {
        let dir_ino = match mkdir_or_lookup_res(fs, root, "dri", 0o755) {
            Ok(i) => i,
            Err(_) => root,
        };
        let _ = fs.create(dir_ino, "card0", S_IFCHR | 0o660, mkdev(226, 0));
        let _ = fs.create(dir_ino, "renderD128", S_IFCHR | 0o666, mkdev(226, 128));
    }
    if let Ok(m_ino) = mkdir_or_lookup_res(fs, root, "mapper", 0o755) {
        let _ = fs.create(m_ino, "control", S_IFCHR | 0o600, mkdev(10, 236));
    }
    if crate::virtio_snd::present() {
        if let Ok(snd_ino) = mkdir_or_lookup_res(fs, root, "snd", 0o755) {
            let _ = fs.create(snd_ino, "controlC0", S_IFCHR | 0o660, mkdev(116, 0));
            let _ = fs.create(snd_ino, "pcmC0D0p", S_IFCHR | 0o660, mkdev(116, 16));
            if crate::virtio_snd::has_capture() {
                let _ = fs.create(snd_ino, "pcmC0D0c", S_IFCHR | 0o660, mkdev(116, 24));
            }
            let _ = fs.create(snd_ino, "timer", S_IFCHR | 0o660, mkdev(116, 33));
        }
    }
    let _ = fs.mkdir(root, "shm", 0o1777);
    let _ = fs.mkdir(root, "pts", 0o755);
    if let Ok(net_ino) = mkdir_or_lookup_res(fs, root, "net", 0o755) {
        let _ = fs.create(net_ino, "tun", S_IFCHR | 0o666, mkdev(10, 200));
    }
    if let Ok(dh_ino) = mkdir_or_lookup_res(fs, root, "dma_heap", 0o755) {
        let _ = fs.create(dh_ino, "system", S_IFCHR | 0o444, mkdev(249, 0));
    }
    let _ = fs.symlink(root, "fd", "/proc/self/fd");
    let _ = fs.symlink(root, "stdin", "/proc/self/fd/0");
    let _ = fs.symlink(root, "stdout", "/proc/self/fd/1");
    let _ = fs.symlink(root, "stderr", "/proc/self/fd/2");
    crate::platform_devs::populate_devtmpfs(fs);
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<RtcWkalrm>() == 40);
