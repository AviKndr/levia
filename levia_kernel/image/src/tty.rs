// SPDX-License-Identifier: Apache-2.0
//! Virtual terminals (`/dev/tty0..6`), VT/KD ioctls, and Unix98 PTYs (`/dev/ptmx`, `/dev/pts/N`).
//! Compare drivers/tty/vt/vt.c, vt_ioctl.c, and fs/devpts/inode.c + drivers/tty/pty.c.
extern crate alloc;
use crate::devices::Termios2;
use crate::sched::WaitQueue;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU8Cell};
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;
use vfs::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use image_tty::devices::VCSA_BASE_MINOR;
pub use image_tty::tty::*;

verus! {

pub(crate) fn validate_tiocspgrp(tty_sid: u32, pg: i32) -> Result<u32> {
    if pg <= 0 {
        return Err(EINVAL);
    }
    let pg_u = pg as u32;
    let Some(cur) = crate::process::current_process() else {
        return Err(ENOTTY);
    };
    let cur_sid = cur.sid.load();
    if cur_sid == 0 || tty_sid == 0 || cur_sid != tty_sid {
        return Err(ENOTTY);
    }
    let hpg = match crate::nsproxy::host_pid_for_current(pg_u) {
        Some(v) => v,
        None => return Err(ESRCH),
    };
    let procs = crate::process::all_processes();
    let mut ok = false;
    let mut pi: usize = 0;
    while pi < procs.len()
        invariant 0 <= pi <= procs@.len(),
        decreases procs@.len() - pi,
    {
        let pr = &procs[pi];
        if pr.pgid.load() == hpg {
            if pr.sid.load() != tty_sid {
                return Err(EPERM);
            }
            ok = true;
        }
        pi += 1;
    }
    if !ok {
        return Err(EPERM);
    }
    Ok(hpg)
}

#[repr(C)]
#[derive(Clone, Copy)]
struct KbEntry {
    table: u8,
    index: u8,
    value: u16,
}

impl crate::uaccess::UserBytes for KbEntry {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 4];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(KbEntry {
            table: b[0],
            index: b[1],
            value: crate::uaccess::ub_get_u16(&b, 2),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 4];
        b[0] = self.table;
        b[1] = self.index;
        crate::uaccess::ub_put_u16(&mut b, 2, self.value);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct ConsoleFontDesc {
    charcount: u16,
    charheight: u16,
    _pad: u32,
    chardata: u64,
}

impl crate::uaccess::UserBytes for ConsoleFontDesc {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 16];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(ConsoleFontDesc {
            charcount: crate::uaccess::ub_get_u16(&b, 0),
            charheight: crate::uaccess::ub_get_u16(&b, 2),
            _pad: crate::uaccess::ub_get_u32(&b, 4),
            chardata: crate::uaccess::ub_get_u64(&b, 8),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 16];
        crate::uaccess::ub_put_u16(&mut b, 0, self.charcount);
        crate::uaccess::ub_put_u16(&mut b, 2, self.charheight);
        crate::uaccess::ub_put_u32(&mut b, 4, self._pad);
        crate::uaccess::ub_put_u64(&mut b, 8, self.chardata);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

fn tty_usize_min(a: usize, b: usize) -> (r: usize)
    ensures
        r <= a && r <= b,
{
    if a < b { a } else { b }
}

fn tty_u16_min(a: u16, b: u16) -> u16 {
    if a < b { a } else { b }
}

fn tty_write_val_zero<T: crate::uaccess::UserBytes>(arg: u64, val: &T) -> Result<i64> {
    match crate::uaccess::write_val(arg, val) {
        Ok(()) => Ok(0),
        Err(_) => Err(EFAULT),
    }
}

fn tty_read_val_efault<T: crate::uaccess::UserBytes>(arg: u64) -> Result<T> {
    match crate::uaccess::read_val(arg) {
        Ok(v) => Ok(v),
        Err(_) => Err(EFAULT),
    }
}

fn tty_attr_zero(ino: Ino, mode: u32, nlink: u32, rdev: u32, blksize: u32) -> Attr {
    Attr {
        ino,
        mode,
        nlink,
        uid: 0,
        gid: 0,
        rdev,
        size: 0,
        blocks: 0,
        blksize,
        atime: 0,
        mtime: 0,
        ctime: 0,
    }
}

exec static VT_TERM_CLASS: LockClass = LockClass::new("vt_termios");
exec static VT_WINSZ_CLASS: LockClass = LockClass::new("vt_winsz");
exec static VT_MODE_CLASS: LockClass = LockClass::new("vt_mode");
exec static VT_IN_CLASS: LockClass = LockClass::new("vt_in");
exec static VT_LINE_CLASS: LockClass = LockClass::new("vt_line");
exec static VT_ANSI_CLASS: LockClass = LockClass::new("vt_ansi");
exec static VT_KEYMAP_CLASS: LockClass = LockClass::new("vt_keymap");
exec static VT_FONT_CLASS: LockClass = LockClass::new("vt_font");
exec static VT_WQ_CLASS: LockClass = LockClass::new("vt_wq");
exec static VT_MGR_CLASS: LockClass = LockClass::new("vt_mgr");
exec static VT_WAIT_WQ_CLASS: LockClass = LockClass::new("vt_wait_wq");
exec static PTY_M2S_CLASS: LockClass = LockClass::new("pty_m2s");
exec static PTY_S2M_CLASS: LockClass = LockClass::new("pty_s2m");
exec static PTY_LINE_CLASS: LockClass = LockClass::new("pty_line");
exec static PTY_TERM_CLASS: LockClass = LockClass::new("pty_termios");
exec static PTY_WINSZ_CLASS: LockClass = LockClass::new("pty_winsz");
exec static PTY_WQM_CLASS: LockClass = LockClass::new("pty_wqm");
exec static PTY_WQS_CLASS: LockClass = LockClass::new("pty_wqs");
exec static DEVPTS_SLAVES_CLASS: LockClass = LockClass::new("devpts_slaves");
exec static PTMX_MAP_CLASS: LockClass = LockClass::new("ptmx_map");
exec static PTY_SLOTS_CLASS: LockClass = LockClass::new("pty_slots");
exec static DEVPTS_FS_CLASS: LockClass = LockClass::new("devpts_fs");

pub fn signal_pgrp(pg: u32, signo: u32) {
    if pg == 0 { return; }
    let procs = crate::process::all_processes();
    let mut pi: usize = 0;
    while pi < procs.len()
        invariant 0 <= pi <= procs@.len(),
        decreases procs@.len() - pi,
    {
        let p = &procs[pi];
        if p.pgid.load() == pg {
            crate::signal::send_process(p, signo);
        }
        pi += 1;
    }
}

// ---- Virtual Terminals -----------------------------------------------------------------

struct TtyRingInv;
impl LockInv<TtyRing> for TtyRingInv {
    open spec fn inv(r: &TtyRing) -> bool {
        r.wf()
    }
}

struct VtScreenInv;
impl LockInv<VtScreen> for VtScreenInv {
    open spec fn inv(s: &VtScreen) -> bool {
        s.wf()
    }
}

struct KeymapStateInv;
impl LockInv<image_tty::input::KeymapState> for KeymapStateInv {
    open spec fn inv(k: &image_tty::input::KeymapState) -> bool {
        k.wf()
    }
}

struct Vt {
    idx: u32,
    termios: SpinLock<Termios2>,
    winsz: SpinLock<[u16; 4]>,
    mode: SpinLock<VtMode>,
    kd_mode: AtomicU32Cell,
    kb_mode: AtomicU32Cell,
    kb_mute: AtomicU32Cell,
    kb_led: AtomicU32Cell,
    pgrp: AtomicU32Cell,
    sid: AtomicU32Cell,
    owner_pid: AtomicU32Cell,
    hungup: AtomicBoolCell,
    eof_pending: AtomicBoolCell,
    gen: AtomicU32Cell,
    input: SpinLock<TtyRing, TtyRingInv>,
    line: SpinLock<TtyRing, TtyRingInv>,
    screen: SpinLock<VtScreen, VtScreenInv>,
    keymap: SpinLock<image_tty::input::KeymapState, KeymapStateInv>,
    font: SpinLock<(u16, u16, Vec<u8>)>,
    wq: WaitQueue,
}

exec static ACTIVE_VT: AtomicU32Cell = AtomicU32Cell::new(1);
exec static VTCON_BOUND: AtomicBoolCell = AtomicBoolCell::new(true);

pub fn active_vt() -> u32 { ACTIVE_VT.load() }
pub fn vtcon_bound() -> bool { VTCON_BOUND.load() }
pub fn set_vtcon_bound(b: bool) { VTCON_BOUND.store(b); }

exec static PENDING_VT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static VT_SWITCH_LOCKED: AtomicBoolCell = AtomicBoolCell::new(false);
exec static VT_WAIT: WaitQueue = WaitQueue::with_class(&VT_WAIT_WQ_CLASS);
exec static VTS: SpinLock<Vec<Arc<Vt>>> = SpinLock::new(&VT_MGR_CLASS, Vec::new());

fn new_vt(idx_num: u32) -> Arc<Vt> {
    Arc::new(Vt {
        idx: idx_num,
        termios: SpinLock::new(&VT_TERM_CLASS, crate::devices::default_termios2()),
        winsz: SpinLock::new(&VT_WINSZ_CLASS, [VT_DEFAULT_ROWS as u16, VT_DEFAULT_COLS as u16, 0, 0]),
        mode: SpinLock::new(&VT_MODE_CLASS, VtMode { mode: 0, waitv: 0, relsig: 0, acqsig: 0, frsig: 0 }),
        kd_mode: AtomicU32Cell::new(0),
        kb_mode: AtomicU32Cell::new(image_tty::input::K_UNICODE),
        kb_mute: AtomicU32Cell::new(0),
        kb_led: AtomicU32Cell::new(0),
        pgrp: AtomicU32Cell::new(0),
        sid: AtomicU32Cell::new(0),
        owner_pid: AtomicU32Cell::new(0),
        hungup: AtomicBoolCell::new(false),
        eof_pending: AtomicBoolCell::new(false),
        gen: AtomicU32Cell::new(0),
        input: SpinLock::new_inv(&VT_IN_CLASS, TtyRing::new()),
        line: SpinLock::new_inv(&VT_LINE_CLASS, TtyRing::new()),
        screen: SpinLock::new_inv(&VT_ANSI_CLASS, VtScreen::new(VT_DEFAULT_ROWS, VT_DEFAULT_COLS)),
        keymap: SpinLock::new_inv(&VT_KEYMAP_CLASS, image_tty::input::KeymapState::new()),
        font: SpinLock::new(&VT_FONT_CLASS, (256, 16, vfs::vops::vec_zeroed(256 * 32))),
        wq: WaitQueue::with_class(&VT_WQ_CLASS),
    })
}

fn vt_get(minor: u32) -> Arc<Vt> {
    let idx = resolve_vt_idx(minor, active_vt());
    let mut g = VTS.lock_irqsave();
    let target_len = if idx + 1 > VT_COUNT as usize { idx + 1 } else { VT_COUNT as usize };
    let v = g.borrow_mut();
    if v.len() < target_len {
        while v.len() < target_len
            invariant
                idx < target_len,
                v@.len() <= target_len,
            decreases target_len - v@.len(),
        {
            let cur_len = v.len();
            let next_num = if cur_len > (u32::MAX as usize - 1) { u32::MAX } else { (cur_len as u32) + 1 };
            v.push(new_vt(next_num));
        }
    }
    v[idx].clone()
}

pub fn vt_handle_key_event(code: u16, value: i32) {
    let cur = active_vt();
    let vt = vt_get(cur);
    let mut bytes = Vec::new();
    let (act, led) = {
        let mut kmg = vt.keymap.lock_irqsave_inv();
        let a = kmg.borrow_mut().process_key(code, value, &mut bytes);
        let l = kmg.borrow().led_mask();
        kmg.unlock();
        (a, l)
    };
    vt.kb_led.store(led as u32);
    match act {
        image_tty::input::KeyAction::SwitchVt(target) => {
            if !VT_SWITCH_LOCKED.load() && is_valid_vt(target) && target != cur {
                let m = *vt.mode.lock_irqsave();
                let opid = vt.owner_pid.load();
                if m.mode == 1 && m.relsig > 0 && opid != 0 {
                    if let Some(p) = crate::process::find_process(opid) {
                        PENDING_VT.store(target);
                        crate::signal::send_process(&p, m.relsig as u32);
                        return;
                    }
                }
                finish_vt_switch(target);
            }
        }
        image_tty::input::KeyAction::Bytes if !bytes.is_empty() => {
            let t = *vt.termios.lock_irqsave();
            let mut echo = TtyRing::new();
            let mut bi: usize = 0;
            while bi < bytes.len()
                invariant
                    0 <= bi <= bytes@.len(),
                    echo.wf(),
                decreases bytes@.len() - bi,
            {
                let raw = bytes[bi];
                match ldisc_classify_byte(t.iflag, t.lflag, &t.cc, raw) {
                    LdiscAction::Signal(sig) => {
                        let signo = match sig {
                            TtySignal::Int => crate::signal::SIGINT,
                            TtySignal::Quit => crate::signal::SIGQUIT,
                            TtySignal::Susp => crate::signal::SIGTSTP,
                        };
                        signal_pgrp(vt.pgrp.load(), signo);
                    }
                    LdiscAction::Erase { echo_bs } => {
                        let mut lg = vt.line.lock_irqsave_inv();
                        ldisc_erase(lg.borrow_mut(), &mut echo, echo_bs);
                        lg.unlock();
                    }
                    LdiscAction::Kill { echo_kill } => {
                        let mut lg = vt.line.lock_irqsave_inv();
                        ldisc_kill(lg.borrow_mut(), &mut echo, echo_kill);
                        lg.unlock();
                    }
                    LdiscAction::Werase { echo_bs } => {
                        let mut lg = vt.line.lock_irqsave_inv();
                        ldisc_werase(lg.borrow_mut(), &mut echo, echo_bs);
                        lg.unlock();
                    }
                    LdiscAction::CanonEof => {
                        let mut lg = vt.line.lock_irqsave_inv();
                        let mut inpg = vt.input.lock_irqsave_inv();
                        if ldisc_canon_eof(lg.borrow_mut(), inpg.borrow_mut()) {
                            vt.eof_pending.store(true);
                        }
                        inpg.unlock();
                        lg.unlock();
                    }
                    LdiscAction::CanonChar { ch, echo_crlf, echo_ch, flush } => {
                        if echo_crlf { echo.push_slice(b"\r\n"); }
                        else if echo_ch { let _ = echo.push_byte(ch); }
                        let mut lg = vt.line.lock_irqsave_inv();
                        let _ = lg.borrow_mut().push_byte(ch);
                        if flush {
                            let mut inpg = vt.input.lock_irqsave_inv();
                            while let Some(b) = lg.borrow_mut().pop_front()
                                invariant
                                    lg@.wf(),
                                    inpg@.wf(),
                                decreases lg@.len,
                            {
                                let _ = inpg.borrow_mut().push_byte(b);
                            }
                            inpg.unlock();
                        }
                        lg.unlock();
                    }
                    LdiscAction::RawChar { ch, echo_ch } => {
                        if echo_ch { let _ = echo.push_byte(ch); }
                        let mut inpg = vt.input.lock_irqsave_inv();
                        let _ = inpg.borrow_mut().push_byte(ch);
                        inpg.unlock();
                    }
                    LdiscAction::StopOutput | LdiscAction::StartOutput => {}
                }
                bi += 1;
            }
            if !echo.is_empty() {
                let mut ebuf = [0u8; 64];
                loop
                    invariant
                        echo.wf(),
                    decreases echo.len,
                {
                    let n = echo.read_into(&mut ebuf);
                    if n == 0 { break; }
                    {
                        let mut sg = vt.screen.lock_irqsave_inv();
                        sg.borrow_mut().write_bytes(&ebuf[..n]);
                        sg.unlock();
                    }
                    if vt.kd_mode.load() == 0 {
                        crate::console::write_bytes(&ebuf[..n]);
                    }
                }
            }
            vt.wq.wake_all();
            crate::anon::global_poll_hub().notify();
        }
        _ => {}
    }
}

pub fn vcs_access(minor: u32, off: u64, dst: Option<&mut [u8]>) -> Result<usize> {
    let with_attr = minor >= VCSA_BASE_MINOR;
    let rel = if with_attr { minor - VCSA_BASE_MINOR } else { minor };
    if rel > VT_COUNT { return Err(ENXIO); }
    let vt = vt_get(rel);
    let sg = vt.screen.lock_irqsave_inv();
    let res = match dst {
        None => Ok(sg.borrow().vcs_size(with_attr)),
        Some(buf) => {
            #[verifier::truncate]
            let off_u = off as usize;
            Ok(sg.borrow().read_vcs(with_attr, off_u, buf))
        }
    };
    sg.unlock();
    res
}

fn finish_vt_switch(target: u32) {
    if !is_valid_vt(target) { return; }
    ACTIVE_VT.store(target);
    crate::procfs::bump_vt_active_gen();
    PENDING_VT.store(0);
    let nxt = vt_get(target);
    let m = *nxt.mode.lock_irqsave();
    let opid = nxt.owner_pid.load();
    if m.mode == 1 && m.acqsig > 0 && opid != 0 {
        if let Some(p) = crate::process::find_process(opid) {
            crate::signal::send_process(&p, m.acqsig as u32);
        }
    }
    VT_WAIT.wake_all();
}

pub struct VtDev(pub u32, pub u32);

const PTY_DEV_ID_TAG: u64 = 1u64 << 63;

impl CharDeviceNode for VtDev {
    fn open(&self, _flags: u32) -> Result<Option<vfs::CharDeviceHandle>> {
        let vt = vt_get(self.0);
        vt.hungup.store(false);
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(VtDev(self.0, vt.gen.load())))))
    }
}

impl CharDevice for VtDev {

    fn poll(&self) -> u16 {
        let vt = vt_get(self.0);
        if vt.hungup.load() || self.1 != vt.gen.load() {
            return 16;
        }
        let mut r = 4u16;
        let inpg = vt.input.lock_irqsave_inv();
        let non_empty = !inpg.borrow().is_empty();
        inpg.unlock();
        if non_empty || vt.eof_pending.load() { r |= 1; }
        r
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _off: u64, buf: &mut [u8], nonblock: bool) -> Result<usize> {
        let vt = vt_get(self.0);
        if buf.is_empty() { return Ok(0); }
        loop
            invariant
                buf@.len() == old(buf)@.len(),
        {
            if vt.hungup.load() || self.1 != vt.gen.load() {
                return Ok(0);
            }
            let t = *vt.termios.lock_irqsave();
            let canon = t.lflag & TTY_ICANON != 0;
            {
                let mut qg = vt.input.lock_irqsave_inv();
                if !qg.borrow().is_empty() {
                    let n = qg.borrow_mut().read_into(buf);
                    qg.unlock();
                    return Ok(n);
                }
                qg.unlock();
            }
            if vt.eof_pending.swap(false) {
                return Ok(0);
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            if !canon && t.cc[6] == 0 {
                if t.cc[5] == 0 { return Ok(0); }
                let deadline = Some(crate::time::now_ns().saturating_add(vtime_timeout_ns(t.cc[5])));
                vt.wq.wait_until_deadline(|| {
                    let qg = vt.input.lock_irqsave_inv();
                    let ne = !qg.borrow().is_empty();
                    qg.unlock();
                    ne || vt.hungup.load() || self.1 != vt.gen.load() || vt.eof_pending.load() || crate::signal::pending_for_current()
                }, deadline, true);
                let qg = vt.input.lock_irqsave_inv();
                let emp = qg.borrow().is_empty();
                qg.unlock();
                if emp && !vt.hungup.load() && self.1 == vt.gen.load() && !crate::signal::pending_for_current() { return Ok(0); }
                continue;
            }
            vt.wq.wait_until_interruptible(|| {
                let qg = vt.input.lock_irqsave_inv();
                let ne = !qg.borrow().is_empty();
                qg.unlock();
                ne || vt.hungup.load() || self.1 != vt.gen.load() || vt.eof_pending.load() || crate::signal::pending_for_current()
            });
        }
    }

    fn write(&self, _off: u64, buf: &[u8]) -> Result<usize> {
        let vt = vt_get(self.0);
        if vt.hungup.load() || self.1 != vt.gen.load() {
            return Err(EIO);
        }
        {
            let mut sg = vt.screen.lock_irqsave_inv();
            sg.borrow_mut().write_bytes(buf);
            sg.unlock();
        }
        if vt.idx == active_vt() && vt.kd_mode.load() == 0 {
            crate::console::write_bytes(buf);
        }
        Ok(buf.len())
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64> {
        let vt = vt_get(self.0);
        if vt.hungup.load() || self.1 != vt.gen.load() {
            return Err(EIO);
        }
        if let Some(res) = crate::devices::common_tty_ioctl(
            &vt.termios,
            || {
                let mut inpg = vt.input.lock_irqsave_inv();
                inpg.borrow_mut().clear();
                inpg.unlock();
                let mut lg = vt.line.lock_irqsave_inv();
                lg.borrow_mut().clear();
                lg.unlock();
                vt.eof_pending.store(false);
            },
            mkdev(4, vt.idx),
            cmd,
            arg,
        ) {
            return res;
        }
        match cmd {
            0x5413 => { // TIOCGWINSZ
                let ws = winsize_from_arr(*vt.winsz.lock_irqsave());
                tty_write_val_zero(arg, &ws)
            }
            0x5414 => { // TIOCSWINSZ
                let ws: Winsize = tty_read_val_efault(arg)?;
                let next = winsize_to_arr(ws);
                let mut g = vt.winsz.lock_irqsave();
                let changed = *g != next;
                *g = next;
                vfs::vops::drop_val(g);
                if changed {
                    signal_pgrp(vt.pgrp.load(), crate::signal::SIGWINCH);
                }
                Ok(0)
            }
            0x540e | 0x5422 => { // TIOCSCTTY / TIOCNOTTY
                if let Some(p) = crate::process::current_process() {
                    if cmd == 0x540e {
                        vt.sid.store(p.sid.load());
                        vt.pgrp.store(p.pgid.load());
                        p.ctty.store(mkdev(4, vt.idx));
                    } else {
                        p.ctty.store(0);
                    }
                }
                Ok(0)
            }
            0x540f => { // TIOCGPGRP
                tty_write_val_zero(arg, &(vt.pgrp.load() as i32))
            }
            0x5410 => { // TIOCSPGRP
                let pg: i32 = tty_read_val_efault(arg)?;
                let verified = validate_tiocspgrp(vt.sid.load(), pg)?;
                vt.pgrp.store(verified);
                Ok(0)
            }
            0x5429 => { // TIOCGSID
                tty_write_val_zero(arg, &(vt.sid.load() as i32))
            }
            0x541b => { // FIONREAD
                let inpg = vt.input.lock_irqsave_inv();
                let n = inpg.borrow().len() as i32;
                inpg.unlock();
                tty_write_val_zero(arg, &n)
            }
            0x5600 => { // VT_OPENQRY
                let cand = vt_openqry_candidate(active_vt());
                tty_write_val_zero(arg, &cand)
            }
            0x5601 => { // VT_GETMODE
                let m = *vt.mode.lock_irqsave();
                tty_write_val_zero(arg, &m)
            }
            0x5602 => { // VT_SETMODE
                let m: VtMode = tty_read_val_efault(arg)?;
                *vt.mode.lock_irqsave() = m;
                let pid = match crate::process::current_process() {
                    Some(p) => p.pid,
                    None => 0,
                };
                vt.owner_pid.store(if m.mode == 1 { pid } else { 0 });
                Ok(0)
            }
            0x5603 => { // VT_GETSTATE
                let st: [u16; 3] = [active_vt() as u16, 0, vt_state_mask()];
                tty_write_val_zero(arg, &st)
            }
            0x5605 => { // VT_RELDISP
                if arg == 1 {
                    let p = PENDING_VT.load();
                    if p != 0 { finish_vt_switch(p); }
                }
                Ok(0)
            }
            0x5606 => { // VT_ACTIVATE
                if VT_SWITCH_LOCKED.load() { return Err(EPERM); }
                let target = arg as u32;
                if !is_valid_vt(target) { return Err(ENXIO); }
                let cur = active_vt();
                if cur != target {
                    let c = vt_get(cur);
                    let m = *c.mode.lock_irqsave();
                    let opid = c.owner_pid.load();
                    if m.mode == 1 && m.relsig > 0 && opid != 0 {
                        if let Some(p) = crate::process::find_process(opid) {
                            PENDING_VT.store(target);
                            crate::signal::send_process(&p, m.relsig as u32);
                            return Ok(0);
                        }
                    }
                    finish_vt_switch(target);
                }
                Ok(0)
            }
            0x5607 => { // VT_WAITACTIVE
                let target = arg as u32;
                if !is_valid_vt(target) { return Err(ENXIO); }
                while active_vt() != target {
                    if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
                    VT_WAIT.wait_until_interruptible(|| active_vt() == target || crate::signal::pending_for_current());
                }
                Ok(0)
            }
            0x5608 => Ok(0), // VT_DISALLOCATE
            0x5609 => { // VT_RESIZE
                let sz: [u16; 3] = tty_read_val_efault(arg)?;
                let mut cur_ws = *vt.winsz.lock_irqsave();
                let nr = if sz[0] == 0 { cur_ws[0] } else { sz[0] };
                let nc = if sz[1] == 0 { cur_ws[1] } else { sz[1] };
                {
                    let mut sg = vt.screen.lock_irqsave_inv();
                    let r = sg.borrow_mut().resize(nr, nc);
                    sg.unlock();
                    r?;
                }
                cur_ws[0] = nr;
                cur_ws[1] = nc;
                let changed = {
                    let mut g = vt.winsz.lock_irqsave();
                    let chg = *g != cur_ws;
                    *g = cur_ws;
                    chg
                };
                if changed { signal_pgrp(vt.pgrp.load(), crate::signal::SIGWINCH); }
                Ok(0)
            }
            0x560a => { // VT_RESIZEX
                let sz: [u16; 6] = tty_read_val_efault(arg)?;
                let mut cur_ws = *vt.winsz.lock_irqsave();
                let nr = if sz[0] == 0 { cur_ws[0] } else { sz[0] };
                let nc = if sz[1] == 0 { cur_ws[1] } else { sz[1] };
                {
                    let mut sg = vt.screen.lock_irqsave_inv();
                    let r = sg.borrow_mut().resize(nr, nc);
                    sg.unlock();
                    r?;
                }
                cur_ws[0] = nr;
                cur_ws[1] = nc;
                if sz[4] != 0 { cur_ws[2] = sz[4]; }
                if sz[2] != 0 { cur_ws[3] = sz[2]; }
                let changed = {
                    let mut g = vt.winsz.lock_irqsave();
                    let chg = *g != cur_ws;
                    *g = cur_ws;
                    chg
                };
                if changed { signal_pgrp(vt.pgrp.load(), crate::signal::SIGWINCH); }
                Ok(0)
            }
            0x560b => { VT_SWITCH_LOCKED.store(true); Ok(0) } // VT_LOCKSWITCH
            0x560c => { VT_SWITCH_LOCKED.store(false); Ok(0) } // VT_UNLOCKSWITCH
            0x560d => { tty_write_val_zero(arg, &0u16) } // VT_GETHIFONTMASK
            0x4b2f | 0x4b30 => Ok(0), // KDMKTONE / KIOCSOUND
            0x4b33 => { tty_write_val_zero(arg, &2u8) } // KDGKBTYPE (KB_101)
            0x4B3B => { tty_write_val_zero(arg, &(vt.kd_mode.load() as i32)) }
            0x4B3A => { vt.kd_mode.store(arg as u32); Ok(0) }
            0x4B44 => { // KDGKBMODE
                let kmg = vt.keymap.lock_irqsave_inv();
                let m = kmg.borrow().kbd_mode as i32;
                kmg.unlock();
                tty_write_val_zero(arg, &m)
            }
            0x4B45 => { // KDSKBMODE
                let m = image_tty::input::validate_kbd_mode(arg as u32)?;
                vt.kb_mode.store(m);
                let mut kmg = vt.keymap.lock_irqsave_inv();
                kmg.borrow_mut().kbd_mode = m;
                kmg.unlock();
                Ok(0)
            }
            0x4B46 => { // KDGKBENT
                let mut e: KbEntry = tty_read_val_efault(arg)?;
                let kmg = vt.keymap.lock_irqsave_inv();
                let res = kmg.borrow().get_entry(e.table, e.index);
                kmg.unlock();
                e.value = res?;
                tty_write_val_zero(arg, &e)
            }
            0x4B47 => { // KDSKBENT
                let e: KbEntry = tty_read_val_efault(arg)?;
                let mut kmg = vt.keymap.lock_irqsave_inv();
                let res = kmg.borrow_mut().set_entry(e.table, e.index, e.value);
                kmg.unlock();
                res?;
                Ok(0)
            }
            0x4B60 => { // GIO_FONT
                let data = vt.font.lock_irqsave().2.clone();
                let mut out = vfs::vops::vec_zeroed(8192);
                let n = tty_usize_min(data.len(), 8192);
                vfs::vops::slice_copy(&mut out.as_mut_slice()[..n], &data.as_slice()[..n]);
                if crate::uaccess::copy_to_user(arg, &out).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x4B61 => { // PIO_FONT
                let mut inp = vfs::vops::vec_zeroed(8192);
                if crate::uaccess::copy_from_user(&mut inp, arg).is_err() { return Err(EFAULT); }
                *vt.font.lock_irqsave() = (256, 16, inp);
                Ok(0)
            }
            0x4B6B | 0x4B6C => { // GIO_FONTX / PIO_FONTX
                let mut d: ConsoleFontDesc = tty_read_val_efault(arg)?;
                if cmd == 0x4B6B {
                    let (f_cnt, f_h, f_len, out_opt) = {
                        let fg = vt.font.lock_irqsave();
                        let f = fg.borrow();
                        let cnt = tty_u16_min(d.charcount, f.0);
                        if d.chardata != 0 && cnt > 0 {
                            let bytes = (cnt as usize) * 32;
                            let mut out = vfs::vops::vec_zeroed(bytes);
                            let n = tty_usize_min(f.2.len(), bytes);
                            vfs::vops::slice_copy(&mut out.as_mut_slice()[..n], &f.2.as_slice()[..n]);
                            (f.0, f.1, bytes, Some(out))
                        } else {
                            (f.0, f.1, 0, None)
                        }
                    };
                    let _ = f_len;
                    d.charcount = f_cnt;
                    d.charheight = f_h;
                    if let Some(out) = out_opt {
                        if crate::uaccess::copy_to_user(d.chardata, &out).is_err() { return Err(EFAULT); }
                    }
                    tty_write_val_zero(arg, &d)
                } else {
                    if d.charcount == 0 || d.charcount > 512 || d.charheight == 0 || d.charheight > 32 {
                        return Err(EINVAL);
                    }
                    let mut inp = vfs::vops::vec_zeroed((d.charcount as usize) * 32);
                    if crate::uaccess::copy_from_user(&mut inp, d.chardata).is_err() { return Err(EFAULT); }
                    *vt.font.lock_irqsave() = (d.charcount, d.charheight, inp);
                    Ok(0)
                }
            }
            0x4B6D => { // PIO_FONTRESET
                *vt.font.lock_irqsave() = (256, 16, vfs::vops::vec_zeroed(256 * 32));
                Ok(0)
            }
            0x4B4E => Ok(0), // KDSIGACCEPT
            0x4B51 => { vt.kb_mute.store(arg as u32); Ok(0) }
            0x4B64 | 0x4B31 => { tty_write_val_zero(arg, &(vt.kb_led.load() as i32)) }
            0x4B65 | 0x4B32 => { vt.kb_led.store(arg as u32); Ok(0) }
            _ => Err(ENOTTY),
        }
    }
}

// ---- Unix98 PTYs & devpts --------------------------------------------------------------

struct PtyPair {
    num: u32,
    m2s: SpinLock<TtyRing, TtyRingInv>,
    s2m: SpinLock<TtyRing, TtyRingInv>,
    line: SpinLock<TtyRing, TtyRingInv>,
    termios: SpinLock<Termios2>,
    winsz: SpinLock<[u16; 4]>,
    pgrp: AtomicU32Cell,
    sid: AtomicU32Cell,
    locked: AtomicBoolCell,
    hungup: AtomicBoolCell,
    other_closed: AtomicBoolCell,
    eof_pending: AtomicBoolCell,
    stopped: AtomicBoolCell,
    pkt_mode: AtomicBoolCell,
    pkt_status: AtomicU8Cell,
    master_open: AtomicU32Cell,
    slave_open: AtomicU32Cell,
    /// Set exactly once by whichever close frees `num` in `PTY_SLOTS`; master
    /// and last-slave close can both observe zero open counts concurrently.
    slot_freed: AtomicBoolCell,
    uid: AtomicU32Cell,
    gid: AtomicU32Cell,
    mode: AtomicU32Cell,
    wq_m: WaitQueue,
    wq_s: WaitQueue,
}

pub struct PtyMaster(Arc<PtyPair>);
pub struct PtySlave(Arc<PtyPair>);

fn tty_is_set_termios_cmd(cmd: u32) -> bool {
    match cmd {
        0x5402..=0x5404 | 0x5406..=0x5408 | 0x402c_542b..=0x402c_542d => true,
        _ => false,
    }
}

impl PtyPair {
    /// Whether one more byte may be queued for the master (`to_master`) or the slave.
    fn has_room(&self, to_master: bool) -> bool {
        let qg = if to_master { self.s2m.lock_irqsave_inv() } else { self.m2s.lock_irqsave_inv() };
        let l = qg.borrow().len();
        qg.unlock();
        l < PTY_FLOW_LIMIT
    }

    /// After a reader or a flush made room: wake writers and pollers.
    fn wake_writers(&self, to_master: bool) {
        if to_master { self.wq_s.wake_all(); } else { self.wq_m.wake_all(); }
        crate::anon::global_poll_hub().notify();
    }
}

fn pty_common_ioctl(p: &PtyPair, is_master: bool, cmd: u32, arg: u64) -> Result<i64> {
    if !is_master && p.hungup.load() {
        return Err(EIO);
    }
    match cmd {
        TIOCPKT_CMD => {
            if !is_master { return Err(ENOTTY); }
            let v: i32 = tty_read_val_efault(arg)?;
            p.pkt_mode.store(v != 0);
            p.pkt_status.store(0);
            return Ok(0);
        }
        TIOCGPKT_CMD => {
            if !is_master { return Err(ENOTTY); }
            let v = p.pkt_mode.load() as i32;
            return tty_write_val_zero(arg, &v);
        }
        TIOCOUTQ_CMD => {
            let n = if is_master {
                let qg = p.m2s.lock_irqsave_inv();
                let l = qg.borrow().len();
                qg.unlock();
                l
            } else {
                let qg = p.s2m.lock_irqsave_inv();
                let l = qg.borrow().len();
                qg.unlock();
                l
            } as i32;
            return tty_write_val_zero(arg, &n);
        }
        0x540a => { // TCXONC
            if arg == 0 {
                p.stopped.store(true);
                if p.pkt_mode.load() {
                    p.pkt_status.fetch_or(TIOCPKT_STOP);
                    p.wq_m.wake_all();
                    crate::anon::global_poll_hub().notify();
                }
            } else if arg == 1 {
                p.stopped.store(false);
                if p.pkt_mode.load() {
                    p.pkt_status.fetch_or(TIOCPKT_START);
                    p.wq_m.wake_all();
                }
                p.wq_s.wake_all();
                crate::anon::global_poll_hub().notify();
            }
            return Ok(0);
        }
        0x540b => { // TCFLSH
            if arg == 0 || arg == 2 {
                if is_master {
                    let mut qg = p.s2m.lock_irqsave_inv();
                    qg.borrow_mut().clear();
                    qg.unlock();
                } else {
                    let mut lg = p.line.lock_irqsave_inv();
                    lg.borrow_mut().clear();
                    lg.unlock();
                    let mut qg = p.m2s.lock_irqsave_inv();
                    qg.borrow_mut().clear();
                    qg.unlock();
                    p.eof_pending.store(false);
                    if p.pkt_mode.load() {
                        p.pkt_status.fetch_or(TIOCPKT_FLUSHREAD);
                        p.wq_m.wake_all();
                        crate::anon::global_poll_hub().notify();
                    }
                }
            }
            if arg == 1 || arg == 2 {
                if is_master {
                    let mut lg = p.line.lock_irqsave_inv();
                    lg.borrow_mut().clear();
                    lg.unlock();
                    let mut qg = p.m2s.lock_irqsave_inv();
                    qg.borrow_mut().clear();
                    qg.unlock();
                } else {
                    let mut qg = p.s2m.lock_irqsave_inv();
                    qg.borrow_mut().clear();
                    qg.unlock();
                    if p.pkt_mode.load() {
                        p.pkt_status.fetch_or(TIOCPKT_FLUSHWRITE);
                        p.wq_m.wake_all();
                        crate::anon::global_poll_hub().notify();
                    }
                }
            }
            p.wake_writers(true);
            p.wake_writers(false);
            return Ok(0);
        }
        _ => {}
    }
    let old_t = *p.termios.lock_irqsave();
    if let Some(res) = crate::devices::common_tty_ioctl(
        &p.termios,
        || {
            if is_master {
                let mut qg = p.s2m.lock_irqsave_inv();
                qg.borrow_mut().clear();
                qg.unlock();
            } else {
                let mut lg = p.line.lock_irqsave_inv();
                lg.borrow_mut().clear();
                lg.unlock();
                let mut qg = p.m2s.lock_irqsave_inv();
                qg.borrow_mut().clear();
                qg.unlock();
                p.eof_pending.store(false);
            }
        },
        mkdev(136, p.num),
        cmd,
        arg,
    ) {
        if res.is_ok() && tty_is_set_termios_cmd(cmd) {
            // TCSETSF and its like flushed the input
            p.wake_writers(is_master);
            let new_t = *p.termios.lock_irqsave();
            if (new_t.iflag & TTY_IXON) == 0 && p.stopped.swap(false) {
                p.wq_s.wake_all();
                crate::anon::global_poll_hub().notify();
            }
            let bits = pkt_stop_change_bits(
                old_t.iflag, old_t.cc[CC_VSTOP], old_t.cc[CC_VSTART],
                new_t.iflag, new_t.cc[CC_VSTOP], new_t.cc[CC_VSTART],
            );
            if bits != 0 && p.pkt_mode.load() {
                let mut cur = p.pkt_status.load();
                cur = (cur & !(TIOCPKT_DOSTOP | TIOCPKT_NOSTOP)) | bits;
                p.pkt_status.store(cur);
                p.wq_m.wake_all();
                crate::anon::global_poll_hub().notify();
            }
        }
        return res;
    }
    match cmd {
        0x5413 => {
            let ws = winsize_from_arr(*p.winsz.lock_irqsave());
            tty_write_val_zero(arg, &ws)
        }
        0x5414 => {
            let ws: Winsize = tty_read_val_efault(arg)?;
            let next = winsize_to_arr(ws);
            let mut g = p.winsz.lock_irqsave();
            let changed = *g != next;
            *g = next;
            vfs::vops::drop_val(g);
            if changed {
                signal_pgrp(p.pgrp.load(), crate::signal::SIGWINCH);
            }
            Ok(0)
        }
        0x540e | 0x5422 => {
            if let Some(cur) = crate::process::current_process() {
                if cmd == 0x540e {
                    p.sid.store(cur.sid.load());
                    p.pgrp.store(cur.pgid.load());
                    if !is_master {
                        cur.ctty.store(mkdev(136, p.num));
                    }
                } else {
                    cur.ctty.store(0);
                }
            }
            Ok(0)
        }
        0x540f => { tty_write_val_zero(arg, &(p.pgrp.load() as i32)) }
        0x5410 => {
            let pg: i32 = tty_read_val_efault(arg)?;
            let verified = validate_tiocspgrp(p.sid.load(), pg)?;
            p.pgrp.store(verified);
            Ok(0)
        }
        0x5429 => { tty_write_val_zero(arg, &(p.sid.load() as i32)) }
        0x541b => {
            let n = if is_master {
                let qg = p.s2m.lock_irqsave_inv();
                let l = qg.borrow().len();
                qg.unlock();
                l
            } else {
                let qg = p.m2s.lock_irqsave_inv();
                let l = qg.borrow().len();
                qg.unlock();
                l
            } as i32;
            tty_write_val_zero(arg, &n)
        }
        0x8004_5430 => { tty_write_val_zero(arg, &p.num) } // TIOCGPTN
        0x4004_5431 => { let v: i32 = tty_read_val_efault(arg)?; p.locked.store(v != 0); Ok(0) } // TIOCSPTLCK
        0x8004_5439 => { let v = p.locked.load() as i32; tty_write_val_zero(arg, &v) } // TIOCGPTLCK
        _ => Err(ENOTTY),
    }
}

impl PtyMaster {
    /// Room in the slave's input, waiting for it if need be. `done` bytes of
    /// this write are queued already: their reader has to know before we sleep.
    fn wait_room(&self, done: usize, nb: bool) -> (res: Result<usize>)
        ensures
            res matches Ok(r) ==> 1 <= r <= PTY_FLOW_LIMIT,
    {
        let mut told = done == 0;
        let mut round: u64 = 0;
        while round < u64::MAX
            decreases u64::MAX - round,
        {
            round += 1;
            let qg = self.0.m2s.lock_irqsave_inv();
            let l = qg.borrow().len();
            qg.unlock();
            if l < PTY_FLOW_LIMIT { return Ok(PTY_FLOW_LIMIT - l); }
            if self.0.other_closed.load() || self.0.hungup.load() { return Err(EIO); }
            if nb { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            if !told {
                told = true;
                self.0.wq_s.wake_all();
                self.0.wq_m.wake_all();
                crate::anon::global_poll_hub().notify();
            }
            self.0.wq_m.wait_until_interruptible(|| {
                self.0.has_room(false)
                    || self.0.other_closed.load()
                    || self.0.hungup.load()
                    || crate::signal::pending_for_current()
            });
        }
        Err(EAGAIN)
    }
}

impl CharDevice for PtyMaster {
    fn dev_id(&self) -> Option<u64> {
        Some(PTY_DEV_ID_TAG | self.0.num as u64)
    }
    fn close(&self) {
        if self.0.master_open.fetch_sub(1) == 1 {
            PTMX_PTR_TO_PAIR.lock_irqsave().remove(&(self.0.num as usize));
            self.0.hungup.store(true);
            DEVPTS_SLAVES.lock_irqsave().remove(&self.0.num);
            let pg = self.0.pgrp.load();
            if pg != 0 {
                signal_pgrp(pg, crate::signal::SIGHUP);
                signal_pgrp(pg, crate::signal::SIGCONT);
            }
            self.0.wq_s.wake_all();
            crate::anon::global_poll_hub().notify();
            release_pty_slot_if_unused(&self.0);
        }
    }
    fn poll(&self) -> u16 {
        let mut r = if self.0.has_room(false) { 4u16 } else { 0 };
        let qg = self.0.s2m.lock_irqsave_inv();
        let ne = !qg.borrow().is_empty();
        qg.unlock();
        if ne
            || (self.0.pkt_mode.load() && self.0.pkt_status.load() != 0)
        {
            r |= 1;
        }
        if self.0.other_closed.load() || self.0.hungup.load() {
            r |= 16;
        }
        r
    }
    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _off: u64, buf: &mut [u8], nb: bool) -> Result<usize> {
        if buf.is_empty() { return Ok(0); }
        loop
            invariant
                buf@.len() == old(buf)@.len(),
        {
            let pkt = self.0.pkt_mode.load();
            {
                let mut qg = self.0.s2m.lock_irqsave_inv();
                let mut st = if pkt { self.0.pkt_status.swap(0) } else { 0 };
                let was_full = qg.borrow().len() >= PTY_FLOW_LIMIT;
                let n = pty_master_read_buf(qg.borrow_mut(), pkt, &mut st, buf);
                let made_room = was_full && qg.borrow().len() < PTY_FLOW_LIMIT;
                qg.unlock();
                if made_room { self.0.wake_writers(true); }
                if n > 0 {
                    if pkt && st != 0 {
                        self.0.pkt_status.fetch_or(st);
                    }
                    return Ok(n);
                }
            }
            if self.0.other_closed.load() || self.0.hungup.load() {
                return Err(EIO);
            }
            if nb { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.0.wq_m.wait_until_interruptible(|| {
                let qg = self.0.s2m.lock_irqsave_inv();
                let ne = !qg.borrow().is_empty();
                qg.unlock();
                ne
                    || (self.0.pkt_mode.load() && self.0.pkt_status.load() != 0)
                    || self.0.other_closed.load()
                    || self.0.hungup.load()
                    || crate::signal::pending_for_current()
            });
        }
    }
    fn write(&self, off: u64, buf: &[u8]) -> Result<usize> {
        self.write_nb(off, buf, false)
    }
    fn write_nb(&self, _off: u64, buf: &[u8], nb: bool) -> (res: Result<usize>)
        ensures
            res matches Ok(n) ==> n <= buf@.len(),
    {
        if self.0.hungup.load() { return Err(EIO); }
        let t = *self.0.termios.lock_irqsave();
        let mut bi: usize = 0;
        // how many bytes surely fit before the slave's side must be looked at
        let mut room: usize = 0;
        while bi < buf.len()
            invariant 0 <= bi <= buf@.len(),
            decreases buf@.len() - bi,
        {
            if room == 0 {
                match self.wait_room(bi, nb) {
                    Ok(r) => { room = r; }
                    Err(e) => {
                        if bi == 0 { return Err(e); }
                        break;
                    }
                }
            }
            if room > 0 { room -= 1; }
            let raw = buf[bi];
            match ldisc_classify_byte(t.iflag, t.lflag, &t.cc, raw) {
                LdiscAction::Signal(sig) => {
                    let signo = match sig {
                        TtySignal::Int => crate::signal::SIGINT,
                        TtySignal::Quit => crate::signal::SIGQUIT,
                        TtySignal::Susp => crate::signal::SIGTSTP,
                    };
                    signal_pgrp(self.0.pgrp.load(), signo);
                }
                LdiscAction::StopOutput => {
                    self.0.stopped.store(true);
                    if self.0.pkt_mode.load() {
                        self.0.pkt_status.fetch_or(TIOCPKT_STOP);
                    }
                }
                LdiscAction::StartOutput => {
                    self.0.stopped.store(false);
                    if self.0.pkt_mode.load() {
                        self.0.pkt_status.fetch_or(TIOCPKT_START);
                    }
                }
                LdiscAction::Erase { echo_bs } => {
                    let mut lg = self.0.line.lock_irqsave_inv();
                    let mut s2mg = self.0.s2m.lock_irqsave_inv();
                    ldisc_erase(lg.borrow_mut(), s2mg.borrow_mut(), echo_bs);
                    s2mg.unlock();
                    lg.unlock();
                }
                LdiscAction::Kill { echo_kill } => {
                    let mut lg = self.0.line.lock_irqsave_inv();
                    let mut s2mg = self.0.s2m.lock_irqsave_inv();
                    ldisc_kill(lg.borrow_mut(), s2mg.borrow_mut(), echo_kill);
                    s2mg.unlock();
                    lg.unlock();
                }
                LdiscAction::Werase { echo_bs } => {
                    let mut lg = self.0.line.lock_irqsave_inv();
                    let mut s2mg = self.0.s2m.lock_irqsave_inv();
                    ldisc_werase(lg.borrow_mut(), s2mg.borrow_mut(), echo_bs);
                    s2mg.unlock();
                    lg.unlock();
                }
                LdiscAction::CanonEof => {
                    let mut lg = self.0.line.lock_irqsave_inv();
                    let mut m2sg = self.0.m2s.lock_irqsave_inv();
                    if ldisc_canon_eof(lg.borrow_mut(), m2sg.borrow_mut()) {
                        self.0.eof_pending.store(true);
                    }
                    m2sg.unlock();
                    lg.unlock();
                }
                LdiscAction::CanonChar { ch, echo_crlf, echo_ch, flush } => {
                    let mut lg = self.0.line.lock_irqsave_inv();
                    if echo_crlf {
                        let mut s2mg = self.0.s2m.lock_irqsave_inv();
                        s2mg.borrow_mut().push_slice(b"\r\n");
                        s2mg.unlock();
                    } else if echo_ch {
                        let mut s2mg = self.0.s2m.lock_irqsave_inv();
                        let _ = s2mg.borrow_mut().push_byte(ch);
                        s2mg.unlock();
                    }
                    let _ = lg.borrow_mut().push_byte(ch);
                    if flush {
                        let mut m2sg = self.0.m2s.lock_irqsave_inv();
                        lg.borrow_mut().flush_into(m2sg.borrow_mut());
                        m2sg.unlock();
                    }
                    lg.unlock();
                }
                LdiscAction::RawChar { ch, echo_ch } => {
                    if echo_ch {
                        let mut s2mg = self.0.s2m.lock_irqsave_inv();
                        let _ = s2mg.borrow_mut().push_byte(ch);
                        s2mg.unlock();
                    }
                    let mut m2sg = self.0.m2s.lock_irqsave_inv();
                    let _ = m2sg.borrow_mut().push_byte(ch);
                    m2sg.unlock();
                }
            }
            bi += 1;
        }
        self.0.wq_s.wake_all();
        self.0.wq_m.wake_all();
        crate::anon::global_poll_hub().notify();
        Ok(bi)
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64> {
        pty_common_ioctl(&self.0, true, cmd, arg)
    }
}

impl CharDeviceNode for PtySlave {
    fn open(&self, _flags: u32) -> Result<Option<vfs::CharDeviceHandle>> {
        if self.0.master_open.load() == 0 || self.0.hungup.load() {
            return Err(EIO);
        }
        self.0.other_closed.store(false);
        self.0.slave_open.fetch_add(1);
        // The master may have closed between the check above and the
        // increment; undo through the normal close path in that case.
        if self.0.master_open.load() == 0 || self.0.hungup.load() {
            if self.0.slave_open.fetch_sub(1) == 1 {
                release_pty_slot_if_unused(&self.0);
            }
            return Err(EIO);
        }
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(PtySlave(self.0.clone())))))
    }
}

impl CharDevice for PtySlave {
    fn close(&self) {
        if self.0.slave_open.fetch_sub(1) == 1 {
            self.0.other_closed.store(true);
            self.0.wq_m.wake_all();
            crate::anon::global_poll_hub().notify();
            release_pty_slot_if_unused(&self.0);
        }
    }
    fn poll(&self) -> u16 {
        let hup = self.0.master_open.load() == 0 || self.0.hungup.load();
        let mut r = if hup { 16 } else if self.0.stopped.load() || !self.0.has_room(true) { 0 } else { 4 };
        let qg = self.0.m2s.lock_irqsave_inv();
        let ne = !qg.borrow().is_empty();
        qg.unlock();
        if ne || self.0.eof_pending.load() { r |= 1; }
        r
    }
    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _off: u64, buf: &mut [u8], nb: bool) -> (res: Result<usize>)
        ensures
            res matches Ok(n) ==> n <= old(buf)@.len(),
    {
        if buf.is_empty() { return Ok(0); }
        loop
            invariant
                buf@.len() == old(buf)@.len(),
        {
            if self.0.hungup.load() { return Ok(0); }
            {
                let mut qg = self.0.m2s.lock_irqsave_inv();
                if !qg.borrow().is_empty() {
                    let was_full = qg.borrow().len() >= PTY_FLOW_LIMIT;
                    let n = qg.borrow_mut().read_into(buf);
                    let made_room = was_full && qg.borrow().len() < PTY_FLOW_LIMIT;
                    qg.unlock();
                    if made_room { self.0.wake_writers(false); }
                    return Ok(n);
                }
                qg.unlock();
            }
            if self.0.eof_pending.swap(false) { return Ok(0); }
            if self.0.master_open.load() == 0 { return Ok(0); }
            if nb { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.0.wq_s.wait_until_interruptible(|| {
                let qg = self.0.m2s.lock_irqsave_inv();
                let ne = !qg.borrow().is_empty();
                qg.unlock();
                ne || self.0.master_open.load() == 0 || self.0.hungup.load() || self.0.eof_pending.load() || crate::signal::pending_for_current()
            });
        }
    }
    fn write(&self, off: u64, buf: &[u8]) -> Result<usize> {
        self.write_nb(off, buf, false)
    }
    /// n_tty_write(): sleep while the master's side is full or output is
    /// stopped. A signal or O_NONBLOCK ends it with what was taken so far.
    #[verifier::exec_allows_no_decreases_clause]
    fn write_nb(&self, _off: u64, buf: &[u8], nb: bool) -> (res: Result<usize>)
        ensures
            res matches Ok(n) ==> n <= buf@.len(),
    {
        let onlcr = self.0.termios.lock_irqsave().oflag & (TTY_OPOST | TTY_ONLCR) == (TTY_OPOST | TTY_ONLCR);
        let mut done: usize = 0;
        loop
            invariant
                done <= buf@.len(),
        {
            if self.0.master_open.load() == 0 || self.0.hungup.load() {
                return if done > 0 { Ok(done) } else { Err(EIO) };
            }
            if !self.0.stopped.load() {
                let n = {
                    let mut qg = self.0.s2m.lock_irqsave_inv();
                    let n = ldisc_slave_write(qg.borrow_mut(), &buf[done..buf.len()], onlcr);
                    qg.unlock();
                    n
                };
                done += n;
                if n > 0 {
                    self.0.wq_m.wake_all();
                    crate::anon::global_poll_hub().notify();
                }
                if done == buf.len() { return Ok(done); }
            }
            if nb { return if done > 0 { Ok(done) } else { Err(EAGAIN) }; }
            if crate::signal::pending_for_current() {
                return if done > 0 { Ok(done) } else { Err(crate::signal::ERESTARTSYS) };
            }
            self.0.wq_s.wait_until_interruptible(|| {
                (!self.0.stopped.load() && self.0.has_room(true))
                    || self.0.hungup.load()
                    || self.0.master_open.load() == 0
                    || crate::signal::pending_for_current()
            });
        }
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64> {
        pty_common_ioctl(&self.0, false, cmd, arg)
    }
}

pub const NR_PTY_MAX: u32 = 4096;

exec static DEVPTS_SLAVES: SpinLock<BTreeMap<u32, Arc<PtyPair>>> = SpinLock::new(&DEVPTS_SLAVES_CLASS, BTreeMap::new());
exec static PTY_SLOTS: SpinLock<[u64; 64]> = SpinLock::new(&PTY_SLOTS_CLASS, [0u64; 64]);
exec static PTMX_PTR_TO_PAIR: SpinLock<BTreeMap<usize, Arc<PtyPair>>> = SpinLock::new(&PTMX_MAP_CLASS, BTreeMap::new());

fn alloc_pty_slot() -> Option<u32> {
    let mut g = PTY_SLOTS.lock_irqsave();
    let mut w: usize = 0;
    while w < 64
        invariant 0 <= w <= 64,
        decreases 64usize - w,
    {
        if g[w] != u64::MAX {
            let mut b: u32 = 0;
            while b < 64
                invariant
                    0 <= b <= 64,
                    0 <= w < 64,
                decreases 64u32 - b,
            {
                let bit = 1u64 << (b as u64);
                if (g[w] & bit) == 0 {
                    g[w] |= bit;
                    return Some((w as u32) * 64u32 + b);
                }
                b += 1;
            }
        }
        w += 1;
    }
    None
}

fn free_pty_slot(num: u32) {
    if num >= NR_PTY_MAX {
        return;
    }
    let w = (num / 64u32) as usize;
    let b = num % 64u32;
    let mut g = PTY_SLOTS.lock_irqsave();
    g[w] &= !(1u64 << (b as u64));
}

fn release_pty_slot_if_unused(pair: &PtyPair) {
    if pair.master_open.load() == 0 && pair.slave_open.load() == 0 && !pair.slot_freed.swap(true) {
        free_pty_slot(pair.num);
    }
}

/// Direct major-136 lookup for `/dev/pts/<minor>` so `Ptmx::open` does not leak `Vfs::chrdevs` entries.
pub fn devpts_slave_node(minor: u32) -> Option<vfs::CharDeviceNodeHandle> {
    let pair = DEVPTS_SLAVES.lock_irqsave().get(&minor).cloned()?;
    if pair.hungup.load() || pair.master_open.load() == 0 {
        return None;
    }
    Some(vfs::CharDeviceNodeHandle::new(Arc::new(PtySlave(pair))))
}

exec static DEVPTS_DEF_GID: AtomicU32Cell = AtomicU32Cell::new(u32::MAX);
exec static DEVPTS_DEF_MODE: AtomicU32Cell = AtomicU32Cell::new(0o620);
exec static DEVPTS_PTMX_MODE: AtomicU32Cell = AtomicU32Cell::new(0o666);

pub struct Ptmx;

impl CharDevice for Ptmx {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> Result<usize> { Err(EIO) }
    fn write(&self, _: u64, _: &[u8]) -> Result<usize> { Err(EIO) }
}

impl CharDeviceNode for Ptmx {
    fn open(&self, _flags: u32) -> Result<Option<vfs::CharDeviceHandle>> {
        let Some(num) = alloc_pty_slot() else {
            return Err(ENOSPC);
        };
        let cred = crate::perm::current();
        let def_gid = DEVPTS_DEF_GID.load();
        let pty_gid = if def_gid != u32::MAX { def_gid } else { cred.fsgid };
        let pty_mode = DEVPTS_DEF_MODE.load() & 0o7777;
        let pair = Arc::new(PtyPair {
            num,
            m2s: SpinLock::new_inv(&PTY_M2S_CLASS, TtyRing::new()),
            s2m: SpinLock::new_inv(&PTY_S2M_CLASS, TtyRing::new()),
            line: SpinLock::new_inv(&PTY_LINE_CLASS, TtyRing::new()),
            termios: SpinLock::new(&PTY_TERM_CLASS, crate::devices::default_termios2()),
            winsz: SpinLock::new(&PTY_WINSZ_CLASS, default_pty_winsize()),
            pgrp: AtomicU32Cell::new(0),
            sid: AtomicU32Cell::new(0),
            locked: AtomicBoolCell::new(true),
            hungup: AtomicBoolCell::new(false),
            other_closed: AtomicBoolCell::new(false),
            eof_pending: AtomicBoolCell::new(false),
            stopped: AtomicBoolCell::new(false),
            pkt_mode: AtomicBoolCell::new(false),
            pkt_status: AtomicU8Cell::new(0),
            master_open: AtomicU32Cell::new(1),
            slave_open: AtomicU32Cell::new(0),
            slot_freed: AtomicBoolCell::new(false),
            uid: AtomicU32Cell::new(cred.fsuid),
            gid: AtomicU32Cell::new(pty_gid),
            mode: AtomicU32Cell::new(pty_mode),
            wq_m: WaitQueue::with_class(&PTY_WQM_CLASS),
            wq_s: WaitQueue::with_class(&PTY_WQS_CLASS),
        });
        DEVPTS_SLAVES.lock_irqsave().insert(num, pair.clone());
        let m = vfs::CharDeviceHandle::new(Arc::new(PtyMaster(pair.clone())));
        PTMX_PTR_TO_PAIR.lock_irqsave().insert(num as usize, pair);
        Ok(Some(m))
    }
}

/// Character device entry for `/dev/tty` (`mkdev(5, 0)`): opening resolves to
/// the caller's controlling terminal (`current_process().ctty`).
pub struct ControllingTty;

impl CharDevice for ControllingTty {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> Result<usize> { Err(ENXIO) }
    fn write(&self, _: u64, _: &[u8]) -> Result<usize> { Err(ENXIO) }
}

impl CharDeviceNode for ControllingTty {
    fn open(&self, flags: u32) -> Result<Option<vfs::CharDeviceHandle>> {
        open_controlling_tty(flags)
    }
}

/// Resolve the current process's controlling terminal (`/dev/tty`).
pub fn open_controlling_tty(flags: u32) -> Result<Option<vfs::CharDeviceHandle>> {
    let ctty = match crate::process::current_process() {
        Some(p) => p.ctty.load(),
        None => 0,
    };
    if ctty == 0 {
        return Err(ENXIO);
    }
    match (dev_major(ctty), dev_minor(ctty)) {
        (4, min) if min <= VT_COUNT => {
            let vt = vt_get(min);
            if vt.hungup.load() {
                return Err(ENXIO);
            }
            Ok(Some(vfs::CharDeviceHandle::new(Arc::new(VtDev(min, vt.gen.load())))))
        }
        (136, num) => {
            let Some(pair) = DEVPTS_SLAVES.lock_irqsave().get(&num).cloned() else { return Err(ENXIO); };
            if pair.hungup.load() {
                return Err(ENXIO);
            }
            PtySlave(pair).open(flags)
        }
        (204, 64) | (5, 1) => match crate::devices::console() {
            Some(c) if !c.hungup.load() => Ok(Some(vfs::CharDeviceHandle::new(c))),
            _ => Err(ENXIO),
        },
        _ => Err(ENXIO),
    }
}

/// `sys_vhangup()` (syscall 58): hang up current process's controlling terminal.
pub fn vhangup_current() -> Result<()> {
    if !crate::perm::has(crate::perm::CAP_SYS_TTY_CONFIG) {
        return Err(EPERM);
    }
    let Some(cur) = crate::process::current_process() else {
        return Ok(());
    };
    let ctty = cur.ctty.swap(0);
    if ctty == 0 {
        return Ok(());
    }
    let procs = crate::process::all_processes();
    let mut pi: usize = 0;
    while pi < procs.len()
        invariant 0 <= pi <= procs@.len(),
        decreases procs@.len() - pi,
    {
        let _ = procs[pi].ctty.compare_exchange(ctty, 0);
        pi += 1;
    }
    match (dev_major(ctty), dev_minor(ctty)) {
        (4, min) if min <= VT_COUNT => {
            let vt = vt_get(min);
            vt.hungup.store(true);
            vt.gen.fetch_add(1);
            {
                let mut inpg = vt.input.lock_irqsave_inv();
                inpg.borrow_mut().clear();
                inpg.unlock();
                let mut lg = vt.line.lock_irqsave_inv();
                lg.borrow_mut().clear();
                lg.unlock();
            }
            vt.eof_pending.store(false);
            let pg = vt.pgrp.swap(0);
            vt.sid.store(0);
            if pg != 0 {
                signal_pgrp(pg, crate::signal::SIGHUP);
                signal_pgrp(pg, crate::signal::SIGCONT);
            }
            vt.wq.wake_all();
            crate::anon::global_poll_hub().notify();
        }
        (136, num) => {
            if let Some(pair) = DEVPTS_SLAVES.lock_irqsave().get(&num).cloned() {
                pair.hungup.store(true);
                pair.other_closed.store(true);
                {
                    let mut m2sg = pair.m2s.lock_irqsave_inv();
                    m2sg.borrow_mut().clear();
                    m2sg.unlock();
                    let mut lg = pair.line.lock_irqsave_inv();
                    lg.borrow_mut().clear();
                    lg.unlock();
                }
                pair.eof_pending.store(false);
                let pg = pair.pgrp.swap(0);
                pair.sid.store(0);
                if pg != 0 {
                    signal_pgrp(pg, crate::signal::SIGHUP);
                    signal_pgrp(pg, crate::signal::SIGCONT);
                }
                pair.wq_s.wake_all();
                pair.wq_m.wake_all();
                crate::anon::global_poll_hub().notify();
            }
        }
        (204, 64) | (5, 1) => {
            if let Some(con) = crate::devices::console() {
                con.hungup.store(true);
                let pg = con.pgrp.swap(0);
                con.sid.store(0);
                if pg != 0 {
                    signal_pgrp(pg, crate::signal::SIGHUP);
                    signal_pgrp(pg, crate::signal::SIGCONT);
                }
                con.wq.wake_all();
                crate::anon::global_poll_hub().notify();
            }
        }
        _ => {}
    }
    Ok(())
}

/// POSIX controlling-terminal disassociation on session leader exit (`disassociate_ctty`).
pub fn disassociate_ctty(p: &crate::process::Process) {
    if p.pid != p.sid.load() {
        return;
    }
    let ctty = p.ctty.swap(0);
    if ctty == 0 {
        return;
    }
    let procs = crate::process::all_processes();
    let mut pi: usize = 0;
    while pi < procs.len()
        invariant 0 <= pi <= procs@.len(),
        decreases procs@.len() - pi,
    {
        if procs[pi].sid.load() == p.pid {
            let _ = procs[pi].ctty.compare_exchange(ctty, 0);
        }
        pi += 1;
    }
    match (dev_major(ctty), dev_minor(ctty)) {
        (4, min) if min <= VT_COUNT => {
            let vt = vt_get(min);
            if vt.sid.compare_exchange(p.pid, 0).is_ok() {
                let pg = vt.pgrp.swap(0);
                let target_pg = if pg != 0 { pg } else { p.pgid.load() };
                if target_pg != 0 {
                    signal_pgrp(target_pg, crate::signal::SIGHUP);
                    signal_pgrp(target_pg, crate::signal::SIGCONT);
                }
                vt.wq.wake_all();
                crate::anon::global_poll_hub().notify();
            }
        }
        (136, num) => {
            let pair_opt = DEVPTS_SLAVES.lock_irqsave().get(&num).cloned();
            if let Some(pair) = pair_opt {
                if pair.sid.compare_exchange(p.pid, 0).is_ok() {
                    let pg = pair.pgrp.swap(0);
                    let target_pg = if pg != 0 { pg } else { p.pgid.load() };
                    if target_pg != 0 {
                        signal_pgrp(target_pg, crate::signal::SIGHUP);
                        signal_pgrp(target_pg, crate::signal::SIGCONT);
                    }
                    pair.wq_s.wake_all();
                    pair.wq_m.wake_all();
                    crate::anon::global_poll_hub().notify();
                }
            }
        }
        (204, 64) | (5, 1) => {
            if let Some(con) = crate::devices::console() {
                if con.sid.compare_exchange(p.pid, 0).is_ok() {
                    let pg = con.pgrp.swap(0);
                    let target_pg = if pg != 0 { pg } else { p.pgid.load() };
                    if target_pg != 0 {
                        signal_pgrp(target_pg, crate::signal::SIGHUP);
                        signal_pgrp(target_pg, crate::signal::SIGCONT);
                    }
                    con.wq.wake_all();
                    crate::anon::global_poll_hub().notify();
                }
            }
        }
        _ => {}
    }
}

fn tty_pts_path(num: u32) -> String {
    let mut s = String::new();
    s.push_str("/dev/pts/");
    vfs::vops::push_dec_u64(&mut s, num as u64);
    s
}

/// Handle `TIOCGPTPEER` (`0x5441`) on an open master fd: open slave directly with `flags`.
pub fn tiocgptpeer(dev: &vfs::CharDeviceHandle, flags: u32, ns: &Arc<Vfs>) -> Result<i64> {
    let Some(id) = dev.dev_id() else { return Err(ENOTTY); };
    if id & PTY_DEV_ID_TAG == 0 {
        return Err(ENOTTY);
    }
    let key = (id & !PTY_DEV_ID_TAG) as usize;
    let Some(pair) = PTMX_PTR_TO_PAIR.lock_irqsave().get(&key).cloned() else { return Err(ENOTTY); };
    let num = pair.num;
    let slave = Arc::new(PtySlave(pair));
    let slave_dev = match slave.open(flags)? {
        Some(d) => d,
        None => vfs::CharDeviceHandle::new(slave),
    };
    let path = tty_pts_path(num);
    let loc = match ns.resolve(ns.root(), &path, true) {
        Ok(l) => l,
        Err(_) => Loc { mnt: 0, ino: 10000 + num as u64 },
    };
    let f = crate::process::File::new_with_path(
        crate::process::Kind::Chr { dev: slave_dev, ns: ns.clone(), loc },
        flags & !(0o100 | 0o200 | 0o1000 | 0o2000000),
        Some(path),
    );
    let t = crate::syscall::files()?;
    match t.alloc(0, crate::process::Fd { file: f, cloexec: flags & 0o2000000 != 0 }) {
        Ok(x) => Ok(x as i64),
        Err(e) => Err(e),
    }
}

pub struct DevPtsFs {
    sb_id: usize,
}

exec static DEVPTS_FS: SpinLock<Option<Arc<DevPtsFs>>> = SpinLock::new(&DEVPTS_FS_CLASS, None);

fn tty_parse_octal(b: &[u8]) -> Option<u32> {
    if b.is_empty() { return None; }
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant 0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < b'0' || c > b'7' { return None; }
        let d = (c - b'0') as u32;
        acc = match acc.checked_mul(8) {
            Some(v) => match v.checked_add(d) {
                Some(w) => w,
                None => return None,
            },
            None => return None,
        };
        i += 1;
    }
    Some(acc)
}

pub fn devpts_fs() -> Arc<DevPtsFs> {
    let mut g = DEVPTS_FS.lock_irqsave();
    if let Some(ref fs) = *g {
        return fs.clone();
    }
    let fs = Arc::new(DevPtsFs { sb_id: vfs::alloc_sb_id() });
    *g = Some(fs.clone());
    fs
}

pub fn devpts_fs_opts(opts: &str) -> Result<Arc<DevPtsFs>> {
    let ob = opts.as_bytes();
    let mut gid_opt: Option<u32> = None;
    let mut mode_opt: Option<u32> = None;
    let mut ptmx_opt: Option<u32> = None;
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i <= ob.len()
        invariant
            0 <= i <= ob@.len(),
            0 <= start <= i,
        decreases ob@.len() - i,
    {
        if i == ob.len() || ob[i] == b',' {
            let tok = vfs::vops::bytes_trim(&ob[start..i]);
            if vfs::vops::bytes_starts_with(tok, b"gid=") {
                let Some(gv) = vfs::vops::parse_u64_dec(&tok[4..]) else { return Err(EINVAL); };
                if gv > u32::MAX as u64 { return Err(EINVAL); }
                gid_opt = Some(gv as u32);
            } else if vfs::vops::bytes_starts_with(tok, b"mode=") {
                let Some(mv) = tty_parse_octal(&tok[5..]) else { return Err(EINVAL); };
                mode_opt = Some(mv & 0o7777);
            } else if vfs::vops::bytes_starts_with(tok, b"ptmxmode=") {
                let Some(pm) = tty_parse_octal(&tok[9..]) else { return Err(EINVAL); };
                ptmx_opt = Some(pm & 0o7777);
            }
            if i == ob.len() { break; }
            start = i + 1;
        }
        i += 1;
    }
    if let Some(g) = gid_opt { DEVPTS_DEF_GID.store(g); }
    if let Some(m) = mode_opt { DEVPTS_DEF_MODE.store(m); }
    if let Some(pm) = ptmx_opt { DEVPTS_PTMX_MODE.store(pm); }
    Ok(devpts_fs())
}

impl FileSystem for DevPtsFs {
    fn name(&self) -> &'static str { "devpts" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { 1 }
    fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> {
        if dir != 1 { return Err(ENOTDIR); }
        if vfs::vops::str_eq(name, ".") || vfs::vops::str_eq(name, "..") {
            Ok(1)
        } else if vfs::vops::str_eq(name, "ptmx") {
            Ok(2)
        } else {
            let Some(v) = vfs::vops::parse_u64_dec(name.as_bytes()) else { return Err(ENOENT); };
            if v > u32::MAX as u64 { return Err(ENOENT); }
            let id = v as u32;
            if DEVPTS_SLAVES.lock_irqsave().contains_key(&id) { Ok(devpts_lookup_ino(id)) } else { Err(ENOENT) }
        }
    }
    fn getattr(&self, ino: Ino) -> Result<Attr> {
        match ino {
            1 => Ok(tty_attr_zero(1, S_IFDIR | 0o755, 2, 0, 4096)),
            2 => Ok(tty_attr_zero(2, S_IFCHR | (DEVPTS_PTMX_MODE.load() & 0o7777), 1, mkdev(5, 2), 4096)),
            n if n >= 10 => {
                let Some(id) = devpts_ino_to_id(n) else { return Err(ENOENT); };
                let Some(pair) = DEVPTS_SLAVES.lock_irqsave().get(&id).cloned() else { return Err(ENOENT); };
                Ok(Attr {
                    ino,
                    mode: S_IFCHR | (pair.mode.load() & 0o7777),
                    nlink: 1,
                    uid: pair.uid.load(),
                    gid: pair.gid.load(),
                    rdev: mkdev(136, id),
                    size: 0,
                    blocks: 0,
                    blksize: 4096,
                    atime: 0,
                    mtime: 0,
                    ctime: 0,
                })
            }
            _ => Err(ENOENT),
        }
    }
    fn read(&self, _: Ino, _: u64, _: &mut [u8]) -> Result<usize> { Err(EINVAL) }
    fn write(&self, _: Ino, _: u64, _: &[u8]) -> Result<usize> { Err(EINVAL) }
    fn readdir(&self, dir: Ino) -> Result<Vec<DirEntry>> {
        if dir != 1 { return Err(ENOTDIR); }
        let mut out: Vec<DirEntry> = Vec::new();
        out.push(DirEntry { name: String::from("."), ino: 1, dtype: dtype_of(S_IFDIR) });
        out.push(DirEntry { name: String::from(".."), ino: 1, dtype: dtype_of(S_IFDIR) });
        out.push(DirEntry { name: String::from("ptmx"), ino: 2, dtype: dtype_of(S_IFCHR) });
        let slaves = DEVPTS_SLAVES.lock_irqsave();
        let ids = vfs::vops::btree_keys(&*slaves);
        let mut ii: usize = 0;
        while ii < ids.len()
            invariant 0 <= ii <= ids@.len(),
            decreases ids@.len() - ii,
        {
            let id = ids[ii];
            let mut nm = String::new();
            vfs::vops::push_dec_u64(&mut nm, id as u64);
            out.push(DirEntry { name: nm, ino: devpts_lookup_ino(id), dtype: dtype_of(S_IFCHR) });
            ii += 1;
        }
        Ok(out)
    }
    fn create(&self, _: Ino, _: &str, _: u32, _: u32) -> Result<Ino> { Err(EPERM) }
    fn mkdir(&self, _: Ino, _: &str, _: u32) -> Result<Ino> { Err(EPERM) }
    fn unlink(&self, _: Ino, _: &str) -> Result<()> { Err(EPERM) }
    fn rmdir(&self, _: Ino, _: &str) -> Result<()> { Err(EPERM) }
    fn rename(&self, _: Ino, _: &str, _: Ino, _: &str) -> Result<()> { Err(EPERM) }
    fn symlink(&self, _: Ino, _: &str, _: &str) -> Result<Ino> { Err(EPERM) }
    fn readlink(&self, _: Ino) -> Result<String> { Err(EINVAL) }
    fn link(&self, _: Ino, _: Ino, _: &str) -> Result<()> { Err(EPERM) }
    fn setattr(&self, ino: Ino, attr: &SetAttr) -> Result<()> {
        match ino {
            1 => Ok(()),
            2 => {
                if let Some(m) = attr.mode {
                    DEVPTS_PTMX_MODE.store(m & 0o7777);
                }
                Ok(())
            }
            n if n >= 10 => {
                let Some(id) = devpts_ino_to_id(n) else { return Err(ENOENT); };
                let Some(pair) = DEVPTS_SLAVES.lock_irqsave().get(&id).cloned() else { return Err(ENOENT); };
                if let Some(u) = attr.uid { pair.uid.store(u); }
                if let Some(g) = attr.gid { pair.gid.store(g); }
                if let Some(m) = attr.mode { pair.mode.store(m & 0o7777); }
                Ok(())
            }
            _ => Err(ENOENT),
        }
    }
    fn statfs(&self) -> StatFs {
        StatFs { fs_type: DEVPTS_SUPER_MAGIC, bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255 }
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = {
    assert!(core::mem::size_of::<KbEntry>() == 4);
    assert!(core::mem::size_of::<ConsoleFontDesc>() == 16);
};
