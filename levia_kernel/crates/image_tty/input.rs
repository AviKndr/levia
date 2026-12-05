// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Linux evdev ring, bitsets, clock timestamps, and VT scancode-to-ASCII/ANSI keymap.
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const EV_SYN: u16 = 0x00;
pub const EV_KEY: u16 = 0x01;
pub const EV_REL: u16 = 0x02;
pub const EV_ABS: u16 = 0x03;
pub const EV_MSC: u16 = 0x04;
pub const EV_SW: u16 = 0x05;
pub const EV_LED: u16 = 0x11;
pub const EV_REP: u16 = 0x14;

pub const SYN_REPORT: u16 = 0;
pub const SYN_DROPPED: u16 = 3;

pub const EVDEV_RING_CAP: usize = 256;
pub const EVDEV_INPUT_EVENT_SIZE: usize = 24;

pub const CLOCK_REALTIME_ID: u32 = 0;
pub const CLOCK_MONOTONIC_ID: u32 = 1;
pub const CLOCK_BOOTTIME_ID: u32 = 7;

pub const K_RAW: u32 = 0;
pub const K_XLATE: u32 = 1;
pub const K_MEDIUMRAW: u32 = 2;
pub const K_UNICODE: u32 = 3;
pub const K_OFF: u32 = 4;

pub const K_NORMTAB: u8 = 0;
pub const K_SHIFTTAB: u8 = 1;
pub const K_ALTTAB: u8 = 2;
pub const K_ALTSHIFTTAB: u8 = 3;
pub const KEYMAP_SLOTS: usize = 128;

pub const KT_LATIN: u16 = 0x0000;
pub const KT_FN: u16 = 0x0100;
pub const KT_SPEC: u16 = 0x0200;
pub const KT_PAD: u16 = 0x0300;
pub const KT_CONS: u16 = 0x0500;
pub const KT_CUR: u16 = 0x0600;
pub const KT_SHIFT: u16 = 0x0700;
pub const KT_LOCK: u16 = 0x0a00;
pub const KT_LETTER: u16 = 0x0b00;

pub const K_HOLE: u16 = 0x0200;

pub const LED_SCR_BIT: u8 = 0x01;
pub const LED_NUM_BIT: u8 = 0x02;
pub const LED_CAP_BIT: u8 = 0x04;

pub const fn validate_evdev_clockid(id: i32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> (id == 0i32 || id == 1i32 || id == 7i32),
        res.is_ok() ==> res.unwrap() == id as u32,
{
    if id == 0 || id == 1 || id == 7 {
        Ok(id as u32)
    } else {
        Err(EINVAL)
    }
}

pub const fn evdev_event_time(clock_id: u32, mono_ns: u64, real_ns: u64) -> (res: (i64, i64))
    ensures
        0 <= res.1 && res.1 < 1_000_000i64,
{
    let ns = if clock_id == CLOCK_REALTIME_ID { real_ns } else { mono_ns };
    let sec = (ns / 1_000_000_000u64) as i64;
    let usec = ((ns % 1_000_000_000u64) / 1_000u64) as i64;
    (sec, usec)
}

pub const fn validate_kbd_mode(mode: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> mode <= K_OFF,
        res.is_ok() ==> res.unwrap() == mode,
{
    if mode <= K_OFF {
        Ok(mode)
    } else {
        Err(EINVAL)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EvdevEventItem {
    pub sec: i64,
    pub usec: i64,
    pub ty: u16,
    pub code: u16,
    pub value: i32,
}

pub fn serialize_evdev_event(ev: &EvdevEventItem, dst: &mut [u8]) -> (n: usize)
    requires
        old(dst)@.len() >= EVDEV_INPUT_EVENT_SIZE,
    ensures
        n == EVDEV_INPUT_EVENT_SIZE,
        final(dst)@.len() == old(dst)@.len(),
{
    let s = ev.sec as u64;
    let u = ev.usec as u64;
    let v = ev.value as u32;
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            dst@.len() == old(dst)@.len(),
            dst@.len() >= EVDEV_INPUT_EVENT_SIZE,
        decreases 8 - i,
    {
        let sh = (i * 8) as u64;
        dst[i] = ((s >> sh) & 0xffu64) as u8;
        dst[8 + i] = ((u >> sh) & 0xffu64) as u8;
        i += 1;
    }
    dst[16] = (ev.ty & 0xffu16) as u8;
    dst[17] = ((ev.ty >> 8u16) & 0xffu16) as u8;
    dst[18] = (ev.code & 0xffu16) as u8;
    dst[19] = ((ev.code >> 8u16) & 0xffu16) as u8;
    dst[20] = (v & 0xffu32) as u8;
    dst[21] = ((v >> 8u32) & 0xffu32) as u8;
    dst[22] = ((v >> 16u32) & 0xffu32) as u8;
    dst[23] = ((v >> 24u32) & 0xffu32) as u8;
    EVDEV_INPUT_EVENT_SIZE
}

pub struct EvdevEventRing {
    pub buf: Vec<EvdevEventItem>,
    pub head: usize,
    pub len: usize,
    pub dropped: bool,
}

impl EvdevEventRing {
    pub open spec fn wf(&self) -> bool {
        self.buf@.len() == EVDEV_RING_CAP
            && self.head < EVDEV_RING_CAP
            && self.len <= EVDEV_RING_CAP
    }

    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            r.len == 0usize,
    {
        let zero = EvdevEventItem { sec: 0, usec: 0, ty: 0, code: 0, value: 0 };
        let mut buf: Vec<EvdevEventItem> = Vec::with_capacity(EVDEV_RING_CAP);
        let mut i: usize = 0;
        while i < EVDEV_RING_CAP
            invariant
                0 <= i <= EVDEV_RING_CAP,
                buf@.len() == i,
            decreases EVDEV_RING_CAP - i,
        {
            buf.push(zero);
            i += 1;
        }
        EvdevEventRing { buf, head: 0, len: 0, dropped: false }
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty <==> self.len == 0usize,
    {
        self.len == 0
    }

    pub fn push(&mut self, ev: EvdevEventItem) -> (overflow: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if self.len >= EVDEV_RING_CAP {
            let last = (self.head + EVDEV_RING_CAP - 1) % EVDEV_RING_CAP;
            let dropped_ev = EvdevEventItem {
                sec: ev.sec,
                usec: ev.usec,
                ty: EV_SYN,
                code: SYN_DROPPED,
                value: 0,
            };
            vfs::vops::vec_set(&mut self.buf, last, dropped_ev);
            self.dropped = true;
            return true;
        }
        let slot = (self.head + self.len) % EVDEV_RING_CAP;
        vfs::vops::vec_set(&mut self.buf, slot, ev);
        self.len += 1;
        false
    }

    pub fn pop(&mut self) -> (ev: Option<EvdevEventItem>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).len == 0usize ==> ev.is_none() && final(self).len == 0usize,
            old(self).len > 0usize ==> ev.is_some() && final(self).len == old(self).len - 1usize,
    {
        if self.len == 0 {
            return None;
        }
        let ev = self.buf[self.head];
        self.head = (self.head + 1) % EVDEV_RING_CAP;
        self.len -= 1;
        if self.len == 0 {
            self.dropped = false;
        }
        Some(ev)
    }

    pub fn clear(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).len == 0usize,
    {
        self.head = 0;
        self.len = 0;
        self.dropped = false;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyAction {
    None,
    Bytes,
    SwitchVt(u32),
}

pub struct KeymapState {
    pub norm: Vec<u16>,
    pub shift: Vec<u16>,
    pub alt: Vec<u16>,
    pub altshift: Vec<u16>,
    pub kbd_mode: u32,
    pub lshift: bool,
    pub rshift: bool,
    pub lctrl: bool,
    pub rctrl: bool,
    pub lalt: bool,
    pub ralt: bool,
    pub caps_lock: bool,
    pub num_lock: bool,
    pub scroll_lock: bool,
}

impl KeymapState {
    pub open spec fn wf(&self) -> bool {
        self.norm@.len() == KEYMAP_SLOTS
            && self.shift@.len() == KEYMAP_SLOTS
            && self.alt@.len() == KEYMAP_SLOTS
            && self.altshift@.len() == KEYMAP_SLOTS
            && self.kbd_mode <= K_OFF
    }

    pub fn set_pair(
        &mut self,
        code: usize,
        norm_v: u16,
        shift_v: u16,
        alt_v: u16,
        altshift_v: u16,
    )
        requires
            old(self).wf(),
            code < KEYMAP_SLOTS,
        ensures
            final(self).wf(),
    {
        vfs::vops::vec_set(&mut self.norm, code, norm_v);
        vfs::vops::vec_set(&mut self.shift, code, shift_v);
        vfs::vops::vec_set(&mut self.alt, code, alt_v);
        vfs::vops::vec_set(&mut self.altshift, code, altshift_v);
    }

    pub fn set_ascii_pair(&mut self, code: usize, lo: u8, hi: u8, is_letter: bool)
        requires
            old(self).wf(),
            code < KEYMAP_SLOTS,
        ensures
            final(self).wf(),
    {
        let typ = if is_letter { KT_LETTER } else { KT_LATIN };
        let n = typ | (lo as u16);
        let s = typ | (hi as u16);
        let a = KT_LATIN | 0x0800u16 | (lo as u16);
        let as_v = KT_LATIN | 0x0800u16 | (hi as u16);
        self.set_pair(code, n, s, a, as_v);
    }

    pub fn new() -> (km: Self)
        ensures
            km.wf(),
    {
        let mut norm: Vec<u16> = Vec::with_capacity(KEYMAP_SLOTS);
        let mut shift: Vec<u16> = Vec::with_capacity(KEYMAP_SLOTS);
        let mut alt: Vec<u16> = Vec::with_capacity(KEYMAP_SLOTS);
        let mut altshift: Vec<u16> = Vec::with_capacity(KEYMAP_SLOTS);
        let mut i: usize = 0;
        while i < KEYMAP_SLOTS
            invariant
                0 <= i <= KEYMAP_SLOTS,
                norm@.len() == i,
                shift@.len() == i,
                alt@.len() == i,
                altshift@.len() == i,
            decreases KEYMAP_SLOTS - i,
        {
            norm.push(K_HOLE);
            shift.push(K_HOLE);
            alt.push(K_HOLE);
            altshift.push(K_HOLE);
            i += 1;
        }
        let mut km = KeymapState {
            norm,
            shift,
            alt,
            altshift,
            kbd_mode: K_UNICODE,
            lshift: false,
            rshift: false,
            lctrl: false,
            rctrl: false,
            lalt: false,
            ralt: false,
            caps_lock: false,
            num_lock: false,
            scroll_lock: false,
        };
        // Row 1: Esc, 1..0, -, =, Backspace
        km.set_ascii_pair(1, 0x1b, 0x1b, false);
        km.set_ascii_pair(2, b'1', b'!', false);
        km.set_ascii_pair(3, b'2', b'@', false);
        km.set_ascii_pair(4, b'3', b'#', false);
        km.set_ascii_pair(5, b'4', b'$', false);
        km.set_ascii_pair(6, b'5', b'%', false);
        km.set_ascii_pair(7, b'6', b'^', false);
        km.set_ascii_pair(8, b'7', b'&', false);
        km.set_ascii_pair(9, b'8', b'*', false);
        km.set_ascii_pair(10, b'9', b'(', false);
        km.set_ascii_pair(11, b'0', b')', false);
        km.set_ascii_pair(12, b'-', b'_', false);
        km.set_ascii_pair(13, b'=', b'+', false);
        km.set_ascii_pair(14, 0x7f, 0x7f, false);
        // Row 2: Tab, q..p, [, ], Enter
        km.set_ascii_pair(15, b'\t', b'\t', false);
        km.set_ascii_pair(16, b'q', b'Q', true);
        km.set_ascii_pair(17, b'w', b'W', true);
        km.set_ascii_pair(18, b'e', b'E', true);
        km.set_ascii_pair(19, b'r', b'R', true);
        km.set_ascii_pair(20, b't', b'T', true);
        km.set_ascii_pair(21, b'y', b'Y', true);
        km.set_ascii_pair(22, b'u', b'U', true);
        km.set_ascii_pair(23, b'i', b'I', true);
        km.set_ascii_pair(24, b'o', b'O', true);
        km.set_ascii_pair(25, b'p', b'P', true);
        km.set_ascii_pair(26, b'[', b'{', false);
        km.set_ascii_pair(27, b']', b'}', false);
        km.set_ascii_pair(28, b'\r', b'\r', false);
        // Row 3: a..l, ;, ', `
        km.set_ascii_pair(30, b'a', b'A', true);
        km.set_ascii_pair(31, b's', b'S', true);
        km.set_ascii_pair(32, b'd', b'D', true);
        km.set_ascii_pair(33, b'f', b'F', true);
        km.set_ascii_pair(34, b'g', b'G', true);
        km.set_ascii_pair(35, b'h', b'H', true);
        km.set_ascii_pair(36, b'j', b'J', true);
        km.set_ascii_pair(37, b'k', b'K', true);
        km.set_ascii_pair(38, b'l', b'L', true);
        km.set_ascii_pair(39, b';', b':', false);
        km.set_ascii_pair(40, b'\'', b'"', false);
        km.set_ascii_pair(41, b'`', b'~', false);
        km.set_ascii_pair(43, b'\\', b'|', false);
        // Row 4: z..m, ,, ., /
        km.set_ascii_pair(44, b'z', b'Z', true);
        km.set_ascii_pair(45, b'x', b'X', true);
        km.set_ascii_pair(46, b'c', b'C', true);
        km.set_ascii_pair(47, b'v', b'V', true);
        km.set_ascii_pair(48, b'b', b'B', true);
        km.set_ascii_pair(49, b'n', b'N', true);
        km.set_ascii_pair(50, b'm', b'M', true);
        km.set_ascii_pair(51, b',', b'<', false);
        km.set_ascii_pair(52, b'.', b'>', false);
        km.set_ascii_pair(53, b'/', b'?', false);
        km.set_ascii_pair(57, b' ', b' ', false);
        // Modifiers
        km.set_pair(42, KT_SHIFT, KT_SHIFT, KT_SHIFT, KT_SHIFT);
        km.set_pair(54, KT_SHIFT | 1, KT_SHIFT | 1, KT_SHIFT | 1, KT_SHIFT | 1);
        km.set_pair(29, KT_SHIFT | 2, KT_SHIFT | 2, KT_SHIFT | 2, KT_SHIFT | 2);
        km.set_pair(97, KT_SHIFT | 2, KT_SHIFT | 2, KT_SHIFT | 2, KT_SHIFT | 2);
        km.set_pair(56, KT_SHIFT | 3, KT_SHIFT | 3, KT_SHIFT | 3, KT_SHIFT | 3);
        km.set_pair(100, KT_SHIFT | 3, KT_SHIFT | 3, KT_SHIFT | 3, KT_SHIFT | 3);
        km.set_pair(58, KT_LOCK, KT_LOCK, KT_LOCK, KT_LOCK);
        km.set_pair(69, KT_LOCK | 1, KT_LOCK | 1, KT_LOCK | 1, KT_LOCK | 1);
        km.set_pair(70, KT_LOCK | 2, KT_LOCK | 2, KT_LOCK | 2, KT_LOCK | 2);
        // Function keys F1..F10 (59..68), F11(87), F12(88) with Alt -> KT_CONS VT 0..11
        km.set_pair(59, KT_FN | 0, KT_FN | 0, KT_CONS | 0, KT_CONS | 0);
        km.set_pair(60, KT_FN | 1, KT_FN | 1, KT_CONS | 1, KT_CONS | 1);
        km.set_pair(61, KT_FN | 2, KT_FN | 2, KT_CONS | 2, KT_CONS | 2);
        km.set_pair(62, KT_FN | 3, KT_FN | 3, KT_CONS | 3, KT_CONS | 3);
        km.set_pair(63, KT_FN | 4, KT_FN | 4, KT_CONS | 4, KT_CONS | 4);
        km.set_pair(64, KT_FN | 5, KT_FN | 5, KT_CONS | 5, KT_CONS | 5);
        km.set_pair(65, KT_FN | 6, KT_FN | 6, KT_CONS | 6, KT_CONS | 6);
        km.set_pair(66, KT_FN | 7, KT_FN | 7, KT_CONS | 7, KT_CONS | 7);
        km.set_pair(67, KT_FN | 8, KT_FN | 8, KT_CONS | 8, KT_CONS | 8);
        km.set_pair(68, KT_FN | 9, KT_FN | 9, KT_CONS | 9, KT_CONS | 9);
        km.set_pair(87, KT_FN | 10, KT_FN | 10, KT_CONS | 10, KT_CONS | 10);
        km.set_pair(88, KT_FN | 11, KT_FN | 11, KT_CONS | 11, KT_CONS | 11);
        // Keypad basic
        km.set_ascii_pair(55, b'*', b'*', false);
        km.set_ascii_pair(74, b'-', b'-', false);
        km.set_ascii_pair(78, b'+', b'+', false);
        km.set_ascii_pair(96, b'\r', b'\r', false);
        km.set_ascii_pair(98, b'/', b'/', false);
        // Navigation: Home(102), Up(103), PgUp(104), Left(105), Right(106), End(107), Down(108), PgDn(109), Ins(110), Del(111)
        km.set_pair(102, KT_FN | 20, KT_FN | 20, KT_FN | 20, KT_FN | 20);
        km.set_pair(103, KT_CUR | 3, KT_CUR | 3, KT_CUR | 3, KT_CUR | 3);
        km.set_pair(104, KT_FN | 24, KT_FN | 24, KT_FN | 24, KT_FN | 24);
        km.set_pair(105, KT_CUR | 1, KT_CUR | 1, KT_CUR | 1, KT_CUR | 1);
        km.set_pair(106, KT_CUR | 2, KT_CUR | 2, KT_CUR | 2, KT_CUR | 2);
        km.set_pair(107, KT_FN | 23, KT_FN | 23, KT_FN | 23, KT_FN | 23);
        km.set_pair(108, KT_CUR | 0, KT_CUR | 0, KT_CUR | 0, KT_CUR | 0);
        km.set_pair(109, KT_FN | 25, KT_FN | 25, KT_FN | 25, KT_FN | 25);
        km.set_pair(110, KT_FN | 21, KT_FN | 21, KT_FN | 21, KT_FN | 21);
        km.set_pair(111, KT_FN | 22, KT_FN | 22, KT_FN | 22, KT_FN | 22);
        km
    }

    pub fn led_mask(&self) -> (m: u8) {
        let mut m = 0u8;
        if self.scroll_lock { m = m | LED_SCR_BIT; }
        if self.num_lock { m = m | LED_NUM_BIT; }
        if self.caps_lock { m = m | LED_CAP_BIT; }
        m
    }

    pub fn get_entry(&self, table: u8, index: u8) -> (res: Result<u16, i32>)
        requires
            self.wf(),
    {
        if (index as usize) >= KEYMAP_SLOTS {
            return Err(EINVAL);
        }
        let idx = index as usize;
        if table == K_NORMTAB {
            Ok(self.norm[idx])
        } else if table == K_SHIFTTAB {
            Ok(self.shift[idx])
        } else if table == K_ALTTAB {
            Ok(self.alt[idx])
        } else if table == K_ALTSHIFTTAB {
            Ok(self.altshift[idx])
        } else {
            Err(EINVAL)
        }
    }

    pub fn set_entry(&mut self, table: u8, index: u8, val: u16) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        if (index as usize) >= KEYMAP_SLOTS {
            return Err(EINVAL);
        }
        let idx = index as usize;
        if table == K_NORMTAB {
            vfs::vops::vec_set(&mut self.norm, idx, val);
            Ok(())
        } else if table == K_SHIFTTAB {
            vfs::vops::vec_set(&mut self.shift, idx, val);
            Ok(())
        } else if table == K_ALTTAB {
            vfs::vops::vec_set(&mut self.alt, idx, val);
            Ok(())
        } else if table == K_ALTSHIFTTAB {
            vfs::vops::vec_set(&mut self.altshift, idx, val);
            Ok(())
        } else {
            Err(EINVAL)
        }
    }

    pub fn push_csi_tilde(out: &mut Vec<u8>, d1: u8, d2: u8) {
        out.push(0x1b);
        out.push(b'[');
        out.push(d1);
        if d2 != 0 {
            out.push(d2);
        }
        out.push(b'~');
    }

    pub fn process_key(&mut self, code: u16, value: i32, out: &mut Vec<u8>) -> (act: KeyAction)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let held = value != 0;
        if code == 42 { self.lshift = held; return KeyAction::None; }
        if code == 54 { self.rshift = held; return KeyAction::None; }
        if code == 29 { self.lctrl = held; return KeyAction::None; }
        if code == 97 { self.rctrl = held; return KeyAction::None; }
        if code == 56 { self.lalt = held; return KeyAction::None; }
        if code == 100 { self.ralt = held; return KeyAction::None; }
        if code == 58 {
            if value == 1 { self.caps_lock = !self.caps_lock; }
            return KeyAction::None;
        }
        if code == 69 {
            if value == 1 { self.num_lock = !self.num_lock; }
            return KeyAction::None;
        }
        if code == 70 {
            if value == 1 { self.scroll_lock = !self.scroll_lock; }
            return KeyAction::None;
        }

        if value == 0 {
            return KeyAction::None;
        }
        if self.kbd_mode == K_OFF {
            return KeyAction::None;
        }
        if (code as usize) >= KEYMAP_SLOTS {
            return KeyAction::None;
        }
        let idx = code as usize;
        if self.kbd_mode == K_RAW || self.kbd_mode == K_MEDIUMRAW {
            out.push(code as u8);
            return KeyAction::Bytes;
        }

        let shift_on = self.lshift || self.rshift;
        let ctrl_on = self.lctrl || self.rctrl;
        let alt_on = self.lalt || self.ralt;

        let raw_val = if alt_on && shift_on {
            self.altshift[idx]
        } else if alt_on {
            self.alt[idx]
        } else if shift_on {
            self.shift[idx]
        } else {
            self.norm[idx]
        };

        // Handle letter CapsLock XOR shift for unmodified letter entries.
        let val = if self.norm[idx] >= KT_LETTER && (self.norm[idx] & 0xff00u16) == KT_LETTER && self.caps_lock {
            let eff_shift = shift_on ^ self.caps_lock;
            if alt_on && eff_shift {
                self.altshift[idx]
            } else if alt_on {
                self.alt[idx]
            } else if eff_shift {
                self.shift[idx]
            } else {
                self.norm[idx]
            }
        } else {
            raw_val
        };

        if val == K_HOLE {
            return KeyAction::None;
        }

        let typ = val & 0xff00u16;
        let kval = (val & 0xffu16) as u8;

        if typ == KT_CONS {
            let vt = (kval as u32) + 1;
            if vt >= 1 && vt <= 12 {
                return KeyAction::SwitchVt(vt);
            }
            return KeyAction::None;
        }
        if typ == KT_CUR {
            out.push(0x1b);
            out.push(b'[');
            if kval == 0 {
                out.push(b'B'); // Down
            } else if kval == 1 {
                out.push(b'D'); // Left
            } else if kval == 2 {
                out.push(b'C'); // Right
            } else {
                out.push(b'A'); // Up
            }
            return KeyAction::Bytes;
        }
        if typ == KT_FN {
            if kval == 20 { Self::push_csi_tilde(out, b'1', 0); }
            else if kval == 21 { Self::push_csi_tilde(out, b'2', 0); }
            else if kval == 22 { Self::push_csi_tilde(out, b'3', 0); }
            else if kval == 23 { Self::push_csi_tilde(out, b'4', 0); }
            else if kval == 24 { Self::push_csi_tilde(out, b'5', 0); }
            else if kval == 25 { Self::push_csi_tilde(out, b'6', 0); }
            else if kval <= 4 {
                out.push(0x1b);
                out.push(b'[');
                out.push(b'[');
                out.push(b'A' + kval);
            } else if kval == 5 { Self::push_csi_tilde(out, b'1', b'7'); }
            else if kval == 6 { Self::push_csi_tilde(out, b'1', b'8'); }
            else if kval == 7 { Self::push_csi_tilde(out, b'1', b'9'); }
            else if kval == 8 { Self::push_csi_tilde(out, b'2', b'0'); }
            else if kval == 9 { Self::push_csi_tilde(out, b'2', b'1'); }
            else if kval == 10 { Self::push_csi_tilde(out, b'2', b'3'); }
            else if kval == 11 { Self::push_csi_tilde(out, b'2', b'4'); }
            else { return KeyAction::None; }
            return KeyAction::Bytes;
        }
        // KT_LATIN, KT_LETTER, or KT_META (alt sets 0x0800 in `alt` table above)
        let is_meta = (val & 0x0f00u16) == 0x0800u16;
        if typ == KT_LATIN || typ == KT_LETTER || is_meta {
            let mut ch = kval;
            if ctrl_on {
                if (ch >= b'a' && ch <= b'z') || (ch >= b'A' && ch <= b'Z') {
                    ch = ch & 0x1fu8;
                } else if ch == b'[' || ch == b'\\' || ch == b']' || ch == b'^' || ch == b'_' {
                    ch = ch & 0x1fu8;
                } else if ch == b' ' || ch == b'@' {
                    ch = 0u8;
                }
            }
            if is_meta || alt_on {
                out.push(0x1b);
            }
            out.push(ch);
            return KeyAction::Bytes;
        }
        KeyAction::None
    }
}

} // verus!
