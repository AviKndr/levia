// SPDX-License-Identifier: Apache-2.0
//! virtio-input (`0x1af4:0x1052` / `0x1012`) + Linux evdev (`/dev/input/event0..N`).
//! Compare drivers/virtio/virtio_input.c and drivers/input/evdev.c.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::sched::WaitQueue;
use crate::sysreg::{mmio_read8, mmio_write8};
use crate::virtio::{Queue, Transport};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use image_tty::input::{
    evdev_event_time, serialize_evdev_event, validate_evdev_clockid, EvdevEventItem, EvdevEventRing,
    EVDEV_INPUT_EVENT_SIZE, EV_KEY, EV_LED, EV_SW,
};
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;
use vfs::{CharDevice, CharDeviceNode};

verus! {

const SELECT_UNSET: u8 = 0x00;
const SELECT_ID_NAME: u8 = 0x01;
const SELECT_ID_SERIAL: u8 = 0x02;
const SELECT_ID_DEVIDS: u8 = 0x03;
const SELECT_PROP_BITS: u8 = 0x10;
const SELECT_EV_BITS: u8 = 0x11;
const SELECT_ABS_INFO: u8 = 0x12;

#[allow(dead_code)]
pub const EVDEV_BUF_SIZE: usize = 256;
#[allow(dead_code)]
pub const EVDEV_BUF_MASK: u32 = 255;
pub const EVIOC_MAX_SIZE: usize = 0x3fff;

pub const EV_ABS: u16 = 3;
pub const INPUT_PROP_DIRECT: u8 = 1;
pub const ABS_MT_SLOT: u16 = 0x2f;
pub const ABS_MT_TOUCH_MAJOR: u16 = 0x30;
pub const ABS_MT_POSITION_X: u16 = 0x35;
#[allow(dead_code)]
pub const ABS_MT_POSITION_Y: u16 = 0x36;
pub const ABS_MT_TRACKING_ID: u16 = 0x39;
#[allow(dead_code)]
pub const ABS_MT_PRESSURE: u16 = 0x3a;
pub const MT_AXIS_BASE: u16 = ABS_MT_TOUCH_MAJOR;
pub const MT_AXIS_COUNT: usize = 16;
pub const MAX_MT_SLOTS: usize = 16;

#[derive(Clone, Copy)]
pub struct MtState {
    pub num_slots: usize,
    pub current_slot: usize,
    pub values: [[i32; MT_AXIS_COUNT]; MAX_MT_SLOTS],
}

impl MtState {
    pub fn new(num_slots: usize) -> Self {
        let mut values = [[0i32; MT_AXIS_COUNT]; MAX_MT_SLOTS];
        let mut s: usize = 0;
        while s < MAX_MT_SLOTS
            invariant 0 <= s <= MAX_MT_SLOTS,
            decreases MAX_MT_SLOTS - s,
        {
            values[s][(ABS_MT_TRACKING_ID - MT_AXIS_BASE) as usize] = -1;
            s += 1;
        }
        MtState { num_slots, current_slot: 0, values }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct AbsInfo {
    pub value: i32,
    pub minimum: i32,
    pub maximum: i32,
    pub fuzz: i32,
    pub flat: i32,
    pub resolution: i32,
}

impl crate::uaccess::UserBytes for AbsInfo {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 24];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(AbsInfo {
            value: crate::uaccess::ub_get_i32(&b, 0),
            minimum: crate::uaccess::ub_get_i32(&b, 4),
            maximum: crate::uaccess::ub_get_i32(&b, 8),
            fuzz: crate::uaccess::ub_get_i32(&b, 12),
            flat: crate::uaccess::ub_get_i32(&b, 16),
            resolution: crate::uaccess::ub_get_i32(&b, 20),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 24];
        crate::uaccess::ub_put_i32(&mut b, 0, self.value);
        crate::uaccess::ub_put_i32(&mut b, 4, self.minimum);
        crate::uaccess::ub_put_i32(&mut b, 8, self.maximum);
        crate::uaccess::ub_put_i32(&mut b, 12, self.fuzz);
        crate::uaccess::ub_put_i32(&mut b, 16, self.flat);
        crate::uaccess::ub_put_i32(&mut b, 20, self.resolution);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

#[allow(dead_code)]
#[repr(C)]
#[derive(Clone, Copy)]
pub struct InputEvent {
    pub tv_sec: i64,
    pub tv_usec: i64,
    pub ty: u16,
    pub code: u16,
    pub value: i32,
}

#[allow(dead_code)]
impl InputEvent {
    pub fn zero() -> (ev: Self) {
        InputEvent { tv_sec: 0, tv_usec: 0, ty: 0, code: 0, value: 0 }
    }
}

pub open spec fn spec_evdev_slot(pos: u32) -> usize {
    (pos & EVDEV_BUF_MASK) as usize
}

pub proof fn lemma_evdev_slot_bounds(pos: u32)
    ensures
        spec_evdev_slot(pos) < EVDEV_BUF_SIZE,
        (spec_evdev_slot(pos) as nat) == (pos as nat) % (EVDEV_BUF_SIZE as nat),
        (spec_evdev_slot(pos.wrapping_add(1u32)) as nat)
            == ((spec_evdev_slot(pos) as nat) + 1) % (EVDEV_BUF_SIZE as nat),
{
    let next = pos.wrapping_add(1u32);
    assert(
        (pos & 255u32) < 256u32
            && (pos & 255u32) == pos % 256u32
            && (next & 255u32) < 256u32
            && (next & 255u32) == (((pos & 255u32) + 1u32) as u32) % 256u32
    ) by (bit_vector)
        requires next == pos.wrapping_add(1u32);
}

#[allow(dead_code)]
pub struct EvdevRing {
    pub buf: Vec<InputEvent>,
    pub head: u32,
    pub tail: u32,
}

#[allow(dead_code)]
impl EvdevRing {
    pub open spec fn spec_count(&self) -> usize {
        self.head.wrapping_sub(self.tail) as usize
    }

    pub open spec fn wf(&self) -> bool {
        self.buf@.len() == EVDEV_BUF_SIZE
            && self.head.wrapping_sub(self.tail) <= EVDEV_BUF_SIZE as u32
    }

    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            r.spec_count() == 0usize,
    {
        let mut buf: Vec<InputEvent> = Vec::with_capacity(EVDEV_BUF_SIZE);
        let mut i: usize = 0;
        while i < EVDEV_BUF_SIZE
            invariant
                0usize <= i <= EVDEV_BUF_SIZE,
                buf@.len() == i as int,
            decreases EVDEV_BUF_SIZE - i,
        {
            buf.push(InputEvent::zero());
            i += 1;
        }
        EvdevRing { buf, head: 0, tail: 0 }
    }

    pub fn is_empty(&self) -> (empty: bool)
        requires
            self.wf(),
        ensures
            empty <==> self.spec_count() == 0usize,
    {
        self.head == self.tail
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.spec_count(),
            n <= EVDEV_BUF_SIZE,
    {
        self.head.wrapping_sub(self.tail) as usize
    }

    pub fn push(&mut self, ev: InputEvent)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).spec_count() < EVDEV_BUF_SIZE
                ==> final(self).spec_count() == old(self).spec_count() + 1usize,
            old(self).spec_count() == EVDEV_BUF_SIZE
                ==> final(self).spec_count() == EVDEV_BUF_SIZE,
    {
        let old_tail = self.tail;
        let cnt = self.head.wrapping_sub(old_tail);
        if cnt >= EVDEV_BUF_SIZE as u32 {
            self.tail = old_tail.wrapping_add(1);
        }
        let slot = (self.head & EVDEV_BUF_MASK) as usize;
        proof {
            lemma_evdev_slot_bounds(self.head);
        }
        vfs::vops::vec_set(&mut self.buf, slot, ev);
        self.head = self.head.wrapping_add(1);
        proof {
            let old_head = old(self).head;
            let cur_tail = self.tail;
            let new_head = self.head;
            assert(
                (cnt < 256u32 ==> new_head.wrapping_sub(cur_tail) == (cnt + 1u32) as u32)
                    && (cnt >= 256u32 ==> new_head.wrapping_sub(cur_tail) == cnt)
            ) by (bit_vector)
                requires
                    cnt <= 256u32,
                    cnt == old_head.wrapping_sub(old_tail),
                    cnt < 256u32 ==> cur_tail == old_tail,
                    cnt >= 256u32 ==> cur_tail == old_tail.wrapping_add(1u32),
                    new_head == old_head.wrapping_add(1u32);
        }
    }

    pub fn pop(&mut self) -> (res: Option<InputEvent>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_none() <==> old(self).spec_count() == 0usize,
            res.is_some() ==> final(self).spec_count() + 1usize == old(self).spec_count(),
    {
        if self.head == self.tail {
            return None;
        }
        let slot = (self.tail & EVDEV_BUF_MASK) as usize;
        proof {
            lemma_evdev_slot_bounds(self.tail);
        }
        let ev = self.buf[slot];
        self.tail = self.tail.wrapping_add(1);
        proof {
            let cur_head = self.head;
            let old_tail = old(self).tail;
            let new_tail = self.tail;
            assert(
                cur_head.wrapping_sub(new_tail) + 1u32 == cur_head.wrapping_sub(old_tail)
            ) by (bit_vector)
                requires
                    cur_head != old_tail,
                    cur_head.wrapping_sub(old_tail) <= 256u32,
                    new_tail == old_tail.wrapping_add(1u32);
        }
        Some(ev)
    }
}

pub fn read_cfg_copy_len(sz: usize, out_len: usize) -> (n: usize)
    ensures
        n <= sz,
        n <= out_len,
{
    if sz < out_len { sz } else { out_len }
}

pub fn set_bitset_bit(bits: &mut [u8], bit: u8)
    requires
        ((bit as usize) / 8usize) < old(bits)@.len(),
    ensures
        final(bits)@.len() == old(bits)@.len(),
{
    let idx = (bit as usize) / 8;
    let shift = bit % 8;
    let cur = bits[idx];
    bits[idx] = cur | (1u8 << shift);
}

pub fn test_bitset_bit(bits: &[u8], bit: u8) -> (set: bool)
    requires
        ((bit as usize) / 8usize) < bits@.len(),
{
    let idx = (bit as usize) / 8;
    let shift = bit % 8;
    (bits[idx] & (1u8 << shift)) != 0
}

pub fn decode_evdev_ioctl(cmd: u32) -> (res: (u8, usize, u8, u8))
    ensures
        res.1 <= EVIOC_MAX_SIZE,
{
    let dir = ((cmd >> 30) & 3) as u8;
    let size = ((cmd >> 16) & 0x3fff) as usize;
    let ty = ((cmd >> 8) & 0xff) as u8;
    let nr = (cmd & 0xff) as u8;
    proof {
        assert((((cmd >> 16u32) & 0x3fffu32) as usize) <= 0x3fffusize) by (bit_vector);
    }
    (dir, size, ty, nr)
}

pub fn copy_bitset_padded(bits: &[u8], req_size: usize) -> (out: Vec<u8>)
    requires
        req_size <= EVIOC_MAX_SIZE,
    ensures
        out@.len() == req_size,
        forall|i: int| 0 <= i < (if bits@.len() < (req_size as nat) { bits@.len() } else { req_size as nat })
            ==> out@[i] == bits@[i],
        forall|i: int| (if bits@.len() < (req_size as nat) { bits@.len() } else { req_size as nat }) <= i < (req_size as int)
            ==> out@[i] == 0u8,
{
    let n = if bits.len() < req_size { bits.len() } else { req_size };
    let mut out: Vec<u8> = Vec::with_capacity(req_size);
    let mut i: usize = 0;
    while i < n
        invariant
            0usize <= i <= n,
            n <= bits@.len(),
            n <= req_size,
            out@.len() == i as int,
            forall|k: int| 0 <= k < i ==> out@[k] == bits@[k],
        decreases n - i,
    {
        out.push(bits[i]);
        i += 1;
    }
    while i < req_size
        invariant
            n <= i <= req_size,
            n <= bits@.len(),
            out@.len() == i as int,
            forall|k: int| 0 <= k < n ==> out@[k] == bits@[k],
            forall|k: int| n <= k < i ==> out@[k] == 0u8,
        decreases req_size - i,
    {
        out.push(0);
        i += 1;
    }
    out
}

pub fn copy_str_nul_padded(s: &[u8], req_size: usize) -> (out: Vec<u8>)
    requires
        req_size <= EVIOC_MAX_SIZE,
        s@.len() < usize::MAX,
    ensures
        out@.len() <= req_size,
        out@.len() <= s@.len() + 1usize,
{
    let total = s.len() + 1;
    let n = if total < req_size { total } else { req_size };
    let mut out: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0usize <= i <= n,
            n <= total,
            n <= req_size,
            total == s@.len() + 1usize,
            out@.len() == i as int,
        decreases n - i,
    {
        if i < s.len() {
            out.push(s[i]);
        } else {
            out.push(0);
        }
        i += 1;
    }
    out
}

pub fn format_bitmap_words(bytes: &[u8]) -> (words: Vec<u64>)
    ensures
        bytes@.len() > 0 ==> words@.len() >= 1,
{
    let blen = bytes.len();
    let words_cnt = (blen / 8) + if blen % 8 != 0 { 1usize } else { 0usize };
    let mut words: Vec<u64> = Vec::with_capacity(words_cnt);
    let mut w: usize = 0;
    while w < words_cnt
        invariant
            0usize <= w <= words_cnt,
            words@.len() == w as int,
            blen == bytes@.len(),
            words_cnt == (bytes@.len() / 8nat) + (if bytes@.len() % 8nat != 0nat { 1nat } else { 0nat }),
        decreases words_cnt - w,
    {
        proof {
            assert(w * 8usize <= blen);
        }
        let base = w * 8;
        let mut val: u64 = 0;
        let mut b: usize = 0;
        while b < 8
            invariant
                0usize <= b <= 8usize,
                base <= bytes@.len(),
            decreases 8usize - b,
        {
            if b < bytes.len() - base {
                let idx = base + b;
                val = val | ((bytes[idx] as u64) << ((b * 8) as u64));
            }
            b += 1;
        }
        words.push(val);
        w += 1;
    }
    while words.len() > 1 && words[words.len() - 1] == 0
        invariant
            bytes@.len() > 0 ==> words@.len() >= 1,
        decreases words@.len(),
    {
        let _ = words.pop();
    }
    words
}

pub fn decode_u16_le(b: &[u8], off: usize) -> (v: u16)
    requires
        off + 2usize <= b@.len(),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

pub fn decode_i32_le(b: &[u8], off: usize) -> (v: i32)
    requires
        off + 4usize <= b@.len(),
{
    let u = (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24);
    #[verifier::truncate]
    let s = u as i32;
    s
}

pub fn parse_dev_ids(ibuf: &[u8], isz: usize) -> (res: Option<[u16; 4]>)
    requires
        isz <= ibuf@.len(),
{
    if isz < 8 {
        return None;
    }
    Some([
        decode_u16_le(ibuf, 0),
        decode_u16_le(ibuf, 2),
        decode_u16_le(ibuf, 4),
        decode_u16_le(ibuf, 6),
    ])
}

pub fn parse_abs_info(abuf: &[u8], asz: usize) -> (res: Option<AbsInfo>)
    requires
        asz <= abuf@.len(),
{
    if asz < 20 {
        return None;
    }
    Some(AbsInfo {
        minimum: decode_i32_le(abuf, 0),
        maximum: decode_i32_le(abuf, 4),
        fuzz: decode_i32_le(abuf, 8),
        flat: decode_i32_le(abuf, 12),
        resolution: decode_i32_le(abuf, 16),
        value: 0,
    })
}

exec static INPUT_DEV_CLASS: LockClass = LockClass::new("virtio_input_dev");
exec static INPUT_VQ_CLASS: LockClass = LockClass::new("virtio_input_vq");
exec static INPUT_STATUS_VQ_CLASS: LockClass = LockClass::new("virtio_input_status_vq");
exec static INPUT_CLIENTS_CLASS: LockClass = LockClass::new("virtio_input_clients");
exec static INPUT_CLIENT_Q_CLASS: LockClass = LockClass::new("virtio_input_client_q");
exec static INPUT_CLIENT_WQ_CLASS: LockClass = LockClass::new("virtio_input_client_wq");
exec static INPUT_STATE_CLASS: LockClass = LockClass::new("virtio_input_state");
exec static INPUT_GRAB_CLASS: LockClass = LockClass::new("virtio_input_grab");

pub(crate) struct InputQueueInv;
impl LockInv<(Queue, BTreeMap<u16, u64>)> for InputQueueInv {
    open spec fn inv(v: &(Queue, BTreeMap<u16, u64>)) -> bool {
        v.0.spec_wf()
    }
}

pub(crate) struct InputStatusInv;
impl LockInv<(Queue, BTreeMap<u16, u64>, Vec<u64>)> for InputStatusInv {
    open spec fn inv(v: &(Queue, BTreeMap<u16, u64>, Vec<u64>)) -> bool {
        v.0.spec_wf()
    }
}

pub struct VirtioInput {
    pub idx: usize,
    pub name: String,
    pub phys: String,
    pub uniq: String,
    pub ids: [u16; 4], // bustype, vendor, product, version
    pub prop_bits: [u8; 8],
    pub ev_bits: [u8; 4],
    pub key_bits: [u8; 96],
    pub rel_bits: [u8; 4],
    pub abs_bits: [u8; 8],
    pub msc_bits: [u8; 4],
    pub led_bits: [u8; 4],
    pub sw_bits: [u8; 4],
    pub abs_info: BTreeMap<u8, AbsInfo>,
    pub(crate) t: Transport,
    pub(crate) using_msix: AtomicBoolCell,
    pub(crate) eventq: SpinLock<(Queue, BTreeMap<u16, u64>), InputQueueInv>,
    pub(crate) statusq: SpinLock<(Queue, BTreeMap<u16, u64>, Vec<u64>), InputStatusInv>,
    pub(crate) key_state: SpinLock<[u8; 96]>,
    pub(crate) led_state: SpinLock<[u8; 4]>,
    pub(crate) sw_state: SpinLock<[u8; 4]>,
    pub(crate) abs_values: SpinLock<[i32; 64]>,
    pub(crate) mt_state: SpinLock<MtState>,
    pub(crate) rep: SpinLock<[u32; 2]>,
    pub(crate) keymap: SpinLock<BTreeMap<u32, u32>>,
    pub(crate) grabbed_by: SpinLock<Option<u64>>,
    pub(crate) next_client_id: AtomicU64Cell,
    pub(crate) clients: SpinLock<Vec<WeakShared<EvdevClient>>>,
}

exec static DEVS: SpinLock<Vec<Arc<VirtioInput>>> = SpinLock::new(&INPUT_DEV_CLASS, Vec::new());

pub fn devices() -> Vec<Arc<VirtioInput>> { DEVS.lock_irqsave().clone() }

fn read_cfg(t: &Transport, select: u8, subsel: u8) -> (res: (usize, [u8; 128]))
    ensures
        res.0 <= 128usize,
        res.1@.len() == 128usize,
{
    mmio_write8(t.device, select);
    mmio_write8(t.device.wrapping_add(1), subsel);
    let raw_sz = mmio_read8(t.device.wrapping_add(2)) as usize;
    let sz = if raw_sz < 128 { raw_sz } else { 128 };
    let mut buf = [0u8; 128];
    let mut i: usize = 0;
    while i < sz
        invariant
            0 <= i <= sz,
            sz <= 128,
        decreases sz - i,
    {
        buf[i] = mmio_read8(t.device.wrapping_add(8u64 + i as u64));
        i += 1;
    }
    mmio_write8(t.device, SELECT_UNSET);
    (sz, buf)
}

fn read_bits(t: &Transport, select: u8, subsel: u8, out: &mut [u8]) {
    let (sz, buf) = read_cfg(t, select, subsel);
    let n = read_cfg_copy_len(sz, out.len());
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n <= out@.len(),
            n <= 128,
            out@.len() == old(out)@.len(),
        decreases n - i,
    {
        out[i] = buf[i];
        i += 1;
    }
}

fn decode_cstr_ascii(buf: &[u8], nsz: usize) -> String {
    let mut end = if nsz < buf.len() { nsz } else { buf.len() };
    while end > 0 && buf[end - 1] == 0
        invariant
            0 <= end <= buf@.len(),
        decreases end,
    {
        end -= 1;
    }
    if end == 0 {
        return String::new();
    }
    if vfs::vops::is_valid_utf8(&buf[..end]) {
        if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(&buf[..end]) {
            return s;
        }
    }
    let mut s = String::new();
    let mut i: usize = 0;
    while i < end
        invariant
            0 <= i <= end,
            end <= buf@.len(),
        decreases end - i,
    {
        let b = buf[i];
        if b >= 0x20 && b <= 0x7e {
            s.push(b as char);
        } else {
            s.push('?');
        }
        i += 1;
    }
    s
}

fn query_ev_bits(t: &Transport, ev: u8, out: &mut [u8], ev_bits: &mut [u8; 4]) {
    let (sz, buf) = read_cfg(t, SELECT_EV_BITS, ev);
    let n = read_cfg_copy_len(sz, out.len());
    if n > 0 {
        let mut any = false;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n <= out@.len(),
                n <= 128,
                out@.len() == old(out)@.len(),
            decreases n - i,
        {
            let b = buf[i];
            out[i] = b;
            if b != 0 {
                any = true;
            }
            i += 1;
        }
        if any && ev < 32 {
            set_bitset_bit(ev_bits, ev);
        }
    }
}

pub fn format_bitmap(bytes: &[u8]) -> String {
    let words = format_bitmap_words(bytes);
    if words.is_empty() {
        return String::from("0");
    }
    let mut out = String::new();
    let mut i = words.len();
    while i > 0
        invariant
            0 <= i <= words@.len(),
        decreases i,
    {
        i -= 1;
        if !out.is_empty() {
            out.push_str(" ");
        }
        vfs::vops::push_hex_u64(&mut out, words[i]);
    }
    out
}

impl VirtioInput {
    pub fn probe(d: &crate::pci::Dev, virt_dp: &str) -> Option<Arc<VirtioInput>> {
        let mut t = Transport::new(d)?;
        if t.negotiate(0).is_none() {
            return None;
        }
        let (nsz, nbuf) = read_cfg(&t, SELECT_ID_NAME, 0);
        let name = if nsz > 0 {
            decode_cstr_ascii(&nbuf, nsz)
        } else {
            String::from("Virtio Input")
        };
        let (ssz, sbuf) = read_cfg(&t, SELECT_ID_SERIAL, 0);
        let uniq = if ssz > 0 {
            decode_cstr_ascii(&sbuf, ssz)
        } else {
            String::new()
        };
        let (isz, ibuf) = read_cfg(&t, SELECT_ID_DEVIDS, 0);
        let ids = match parse_dev_ids(&ibuf, isz) {
            Some(v) => v,
            None => [0x06, d.vendor, d.device, 1],
        };
        let mut prop_bits = [0u8; 8];
        read_bits(&t, SELECT_PROP_BITS, 0, &mut prop_bits);
        let mut ev_bits = [0u8; 4];
        set_bitset_bit(&mut ev_bits, 0); // EV_SYN
        let mut key_bits = [0u8; 96];
        let mut rel_bits = [0u8; 4];
        let mut abs_bits = [0u8; 8];
        let mut msc_bits = [0u8; 4];
        let mut led_bits = [0u8; 4];
        let mut sw_bits = [0u8; 4];
        let mut rep_bits = [0u8; 4];
        query_ev_bits(&t, 1, &mut key_bits, &mut ev_bits);
        query_ev_bits(&t, 2, &mut rel_bits, &mut ev_bits);
        query_ev_bits(&t, 3, &mut abs_bits, &mut ev_bits);
        query_ev_bits(&t, 4, &mut msc_bits, &mut ev_bits);
        query_ev_bits(&t, 5, &mut sw_bits, &mut ev_bits);
        query_ev_bits(&t, 17, &mut led_bits, &mut ev_bits);
        query_ev_bits(&t, 20, &mut rep_bits, &mut ev_bits);

        let mut abs_info = BTreeMap::new();
        let mut axis: u8 = 0;
        while axis < 64
            invariant
                0 <= axis <= 64,
            decreases 64 - axis,
        {
            if test_bitset_bit(&abs_bits, axis) {
                let (asz, abuf) = read_cfg(&t, SELECT_ABS_INFO, axis);
                if let Some(info) = parse_abs_info(&abuf, asz) {
                    abs_info.insert(axis, info);
                }
            }
            axis += 1;
        }

        let mut eventq = Queue::new(&t, 0, 32)?;
        let statusq = Queue::new(&t, 1, 16)?;
        let ev_page = crate::memory::alloc_pages(0)?;
        let st_page = match crate::memory::alloc_pages(0) {
            Some(p) => p,
            None => {
                crate::memory::free_pages(ev_page, 0);
                return None;
            }
        };
        let mut bufs: BTreeMap<u16, u64> = BTreeMap::new();
        let eq_sz = eventq.queue_size();
        let cap = if eq_sz < 32 { eq_sz } else { 32 };
        let mut ei: u16 = 0;
        while ei < cap
            invariant
                0 <= ei <= cap,
                eventq.spec_wf(),
            decreases cap - ei,
        {
            let va = ev_page.wrapping_add((ei as u64) * 64);
            let Some(id) = eventq.submit(&[(crate::memory::v2p(va), 8, true)]) else { break };
            bufs.insert(id, va);
            ei += 1;
        }
        let mut st_free: Vec<u64> = Vec::with_capacity(64);
        let mut si: u64 = 0;
        while si < 64
            invariant
                0 <= si <= 64,
            decreases 64 - si,
        {
            st_free.push(st_page.wrapping_add(si * 64));
            si += 1;
        }
        let msix = t.enable_msix(d, 0, &[0, 0]);
        let irq = if msix && t.msix_irqs.len() > 0 { t.msix_irqs[0] } else { t.irq };
        t.driver_ok();

        let idx = DEVS.lock_irqsave().len();
        let mut phys = String::new();
        phys.push_str(virt_dp);
        phys.push_str("/input0");
        let mt_slots: usize = if let Some(si) = abs_info.get(&(ABS_MT_SLOT as u8)) {
            let span = (si.maximum as i64) - (si.minimum as i64) + 1;
            if span < 1 { 1 } else if span > (MAX_MT_SLOTS as i64) { MAX_MT_SLOTS } else { span as usize }
        } else if test_bitset_bit(&abs_bits, ABS_MT_POSITION_X as u8)
            || test_bitset_bit(&abs_bits, ABS_MT_TRACKING_ID as u8)
        {
            MAX_MT_SLOTS
        } else {
            0
        };
        if mt_slots > 0 && !test_bitset_bit(&prop_bits, INPUT_PROP_DIRECT) {
            set_bitset_bit(&mut prop_bits, INPUT_PROP_DIRECT);
        }
        let dev = Arc::new(VirtioInput {
            idx,
            name,
            phys,
            uniq,
            ids,
            prop_bits,
            ev_bits,
            key_bits,
            rel_bits,
            abs_bits,
            msc_bits,
            led_bits,
            sw_bits,
            abs_info,
            t,
            using_msix: AtomicBoolCell::new(msix),
            eventq: SpinLock::new_inv(&INPUT_VQ_CLASS, (eventq, bufs)),
            statusq: SpinLock::new_inv(&INPUT_STATUS_VQ_CLASS, (statusq, BTreeMap::new(), st_free)),
            key_state: SpinLock::new(&INPUT_STATE_CLASS, [0u8; 96]),
            led_state: SpinLock::new(&INPUT_STATE_CLASS, [0u8; 4]),
            sw_state: SpinLock::new(&INPUT_STATE_CLASS, [0u8; 4]),
            abs_values: SpinLock::new(&INPUT_STATE_CLASS, [0i32; 64]),
            mt_state: SpinLock::new(&INPUT_STATE_CLASS, MtState::new(mt_slots)),
            rep: SpinLock::new(&INPUT_STATE_CLASS, [250, 33]),
            keymap: SpinLock::new(&INPUT_STATE_CLASS, BTreeMap::new()),
            grabbed_by: SpinLock::new(&INPUT_GRAB_CLASS, None),
            next_client_id: AtomicU64Cell::new(1),
            clients: SpinLock::new(&INPUT_CLIENTS_CLASS, Vec::new()),
        });
        DEVS.lock_irqsave().push(dev.clone());
        crate::gic::register_irq(irq, "virtio_input", &INPUT_IRQ);
        let bmap_str = format_bitmap(&dev.ev_bits);
        let mut kl = crate::console::KLine::new();
        kl.push_str("input: ");
        kl.push_str(&dev.name);
        kl.push_str(" as /dev/input/event");
        kl.push_dec_u64(idx as u64);
        kl.push_str(", irq ");
        kl.push_dec_u64(irq as u64);
        kl.push_str(if msix { " (MSI-X)" } else { " (INTx)" });
        kl.push_str(", ev=");
        kl.push_str(&bmap_str);
        kl.print_line();
        Some(dev)
    }

    fn drain_events(&self) {
        let mut g = self.eventq.lock_irqsave_inv();
        let used = g.borrow_mut().0.poll();
        if used.is_empty() {
            g.unlock();
            return;
        }
        let mut done: Vec<(u64, u32)> = Vec::with_capacity(used.len());
        let mut ui: usize = 0;
        while ui < used.len()
            invariant
                0 <= ui <= used@.len(),
                g@.0.spec_wf(),
            decreases used@.len() - ui,
        {
            let (id, len) = used[ui];
            if let Some(va) = g.borrow_mut().1.remove(&id) {
                done.push((va, len));
            }
            ui += 1;
        }
        let mono_ns = crate::time::now_ns();
        let real_ns = crate::time::realtime_ns();
        let mut raw_evs: Vec<(u16, u16, i32)> = Vec::with_capacity(done.len());
        let mut di: usize = 0;
        while di < done.len()
            invariant
                0 <= di <= done@.len(),
                g@.0.spec_wf(),
            decreases done@.len() - di,
        {
            let (va, len) = done[di];
            if len >= 8 {
                let mut b = [0u8; 8];
                crate::memory::read_virt_bytes(va, &mut b);
                let ty = vfs::vops::u16_from_le([b[0], b[1]]);
                let code = vfs::vops::u16_from_le([b[2], b[3]]);
                let value = vfs::vops::i32_from_le([b[4], b[5], b[6], b[7]]);
                raw_evs.push((ty, code, value));
            }
            if let Some(nid) = g.borrow_mut().0.submit(&[(crate::memory::v2p(va), 8, true)]) {
                g.borrow_mut().1.insert(nid, va);
            }
            di += 1;
        }
        g.unlock();
        if raw_evs.is_empty() { return; }
        self.dispatch_events(raw_evs.as_slice(), mono_ns, real_ns);
    }

    fn dispatch_events(&self, raw_evs: &[(u16, u16, i32)], mono_ns: u64, real_ns: u64) {
        if raw_evs.is_empty() { return; }

        let mut parsed: Vec<(u16, u16, i32)> = Vec::with_capacity(raw_evs.len());
        let mut ri: usize = 0;
        while ri < raw_evs.len()
            invariant
                0 <= ri <= raw_evs@.len(),
            decreases raw_evs@.len() - ri,
        {
            let (ty, raw_code, value) = raw_evs[ri];
            let code = if ty == EV_KEY {
                let km = self.keymap.lock_irqsave();
                match km.get(&(raw_code as u32)) {
                    Some(k) => *k as u16,
                    None => raw_code,
                }
            } else {
                raw_code
            };
            if ty == EV_KEY {
                let bit = code as usize;
                let byte_i = bit / 8;
                if byte_i < 96 {
                    let mask = 1u8 << ((bit % 8) as u8);
                    let mut ks = self.key_state.lock_irqsave();
                    if value != 0 { ks[byte_i] |= mask; } else { ks[byte_i] &= !mask; }
                }
            } else if ty == EV_SW {
                let bit = code as usize;
                let byte_i = bit / 8;
                if byte_i < 4 {
                    let mask = 1u8 << ((bit % 8) as u8);
                    let mut ss = self.sw_state.lock_irqsave();
                    if value != 0 { ss[byte_i] |= mask; } else { ss[byte_i] &= !mask; }
                }
            } else if ty == EV_LED {
                let bit = code as usize;
                let byte_i = bit / 8;
                if byte_i < 4 {
                    let mask = 1u8 << ((bit % 8) as u8);
                    let mut ls = self.led_state.lock_irqsave();
                    if value != 0 { ls[byte_i] |= mask; } else { ls[byte_i] &= !mask; }
                }
            } else if ty == EV_ABS {
                let ax = code as usize;
                if ax < 64 {
                    self.abs_values.lock_irqsave()[ax] = value;
                }
                let mut mt = self.mt_state.lock_irqsave();
                if mt.num_slots > 0 {
                    if code == ABS_MT_SLOT {
                        if value >= 0 && (value as usize) < mt.num_slots && (value as usize) < MAX_MT_SLOTS {
                            mt.current_slot = value as usize;
                        }
                    } else if code >= MT_AXIS_BASE {
                        let mt_off = (code - MT_AXIS_BASE) as usize;
                        let slot = mt.current_slot;
                        if mt_off < MT_AXIS_COUNT && slot < MAX_MT_SLOTS {
                            mt.values[slot][mt_off] = value;
                        }
                    }
                }
            }
            parsed.push((ty, code, value));
            ri += 1;
        }

        let grabber = *self.grabbed_by.lock_irqsave();
        if grabber.is_none() {
            let mut pi: usize = 0;
            while pi < parsed.len()
                invariant
                    0 <= pi <= parsed@.len(),
                decreases parsed@.len() - pi,
            {
                let (ty, code, value) = parsed[pi];
                if ty == EV_KEY {
                    crate::tty::vt_handle_key_event(code, value);
                }
                pi += 1;
            }
        }

        let targets: Vec<Shared<EvdevClient>> = {
            let mut clg = self.clients.lock_irqsave();
            let cl = clg.borrow_mut();
            let mut kept: Vec<WeakShared<EvdevClient>> = Vec::new();
            let mut res: Vec<Shared<EvdevClient>> = Vec::new();
            let mut ci: usize = 0;
            while ci < cl.len()
                invariant
                    0 <= ci <= cl@.len(),
                decreases cl@.len() - ci,
            {
                if let Some(c) = cl[ci].upgrade() {
                    kept.push(cl[ci].clone());
                    res.push(c);
                }
                ci += 1;
            }
            *cl = kept;
            res
        };
        let mut ti: usize = 0;
        while ti < targets.len()
            invariant
                0 <= ti <= targets@.len(),
            decreases targets@.len() - ti,
        {
            let c = &targets[ti];
            if c.revoked.load() {
                ti += 1;
                continue;
            }
            if let Some(gid) = grabber {
                if c.id != gid {
                    ti += 1;
                    continue;
                }
            }
            let cid = c.clock_id.load();
            let (sec, usec) = evdev_event_time(cid, mono_ns, real_ns);
            {
                let mut qg = c.queue.lock_irqsave_inv();
                let q = qg.borrow_mut();
                let mut pi: usize = 0;
                while pi < parsed.len()
                    invariant
                        0 <= pi <= parsed@.len(),
                        q.wf(),
                    decreases parsed@.len() - pi,
                {
                    let (ty, code, value) = parsed[pi];
                    let _ = q.push(EvdevEventItem { sec, usec, ty, code, value });
                    pi += 1;
                }
                qg.unlock();
            }
            c.wq.wake_all();
            ti += 1;
        }
        crate::anon::global_poll_hub().notify();
    }
}

struct VirtioInputIrq;
exec static INPUT_IRQ: VirtioInputIrq = VirtioInputIrq;

impl crate::gic::IrqHandler for VirtioInputIrq {
fn handle(&self) {
    let list = devices();
    let mut di: usize = 0;
    while di < list.len()
        invariant
            0 <= di <= list@.len(),
        decreases list@.len() - di,
    {
        let d = &list[di];
        if !d.using_msix.load() && (d.t.ack_irq() & 1 == 0) {
            di += 1;
            continue;
        }
        d.drain_events();
        di += 1;
    }
}
}

pub struct Evdev(pub Arc<VirtioInput>);

pub(crate) struct EvdevRingInv;

impl LockInv<EvdevEventRing> for EvdevRingInv {
    open spec fn inv(r: &EvdevEventRing) -> bool {
        r.wf()
    }
}

pub struct EvdevClient {
    dev: Arc<VirtioInput>,
    id: u64,
    clock_id: AtomicU32Cell,
    revoked: AtomicBoolCell,
    queue: SpinLock<EvdevEventRing, EvdevRingInv>,
    wq: WaitQueue,
}

struct EvdevClientHandle(Shared<EvdevClient>);

#[repr(C)]
#[derive(Clone, Copy)]
struct EvdevKeymapEntry {
    flags: u8,
    len: u8,
    index: u16,
    keycode: u32,
    scancode: [u8; 32],
}

impl crate::uaccess::UserBytes for EvdevKeymapEntry {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 40];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        let mut scancode = [0u8; 32];
        crate::uaccess::ub_get_bytes(&b, 8, &mut scancode);
        Ok(EvdevKeymapEntry {
            flags: b[0],
            len: b[1],
            index: crate::uaccess::ub_get_u16(&b, 2),
            keycode: crate::uaccess::ub_get_u32(&b, 4),
            scancode,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 40];
        b[0] = self.flags;
        b[1] = self.len;
        crate::uaccess::ub_put_u16(&mut b, 2, self.index);
        crate::uaccess::ub_put_u32(&mut b, 4, self.keycode);
        crate::uaccess::ub_put_bytes(&mut b, 8, &self.scancode);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

fn copy_evdev_str(arg: u64, bytes: &[u8], size: usize) -> vfs::Result<i64> {
    if size > EVIOC_MAX_SIZE || bytes.len() >= usize::MAX {
        return Err(EINVAL);
    }
    let out = copy_str_nul_padded(bytes, size);
    if crate::uaccess::copy_to_user(arg, out.as_slice()).is_err() {
        return Err(EFAULT);
    }
    Ok(out.len() as i64)
}

fn copy_evdev_bits(arg: u64, bits: &[u8], size: usize) -> vfs::Result<i64> {
    if size > EVIOC_MAX_SIZE {
        return Err(EINVAL);
    }
    let out = copy_bitset_padded(bits, size);
    if crate::uaccess::copy_to_user(arg, out.as_slice()).is_err() {
        return Err(EFAULT);
    }
    Ok(size as i64)
}

impl Evdev {
    fn common_ioctl(dev: &VirtioInput, cmd: u32, arg: u64) -> vfs::Result<i64> {
        let (dir, size, ty, nr) = decode_evdev_ioctl(cmd);
        if ty != 0x45 { return Err(ENOTTY); }
        match (dir, nr) {
            (_, 0x01) => {
                if crate::uaccess::write_val(arg, &0x010001i32).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            (_, 0x02) => {
                if crate::uaccess::write_val(arg, &dev.ids).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            (_, 0x03) => {
                if (dir & 2) != 0 {
                    let r = *dev.rep.lock_irqsave();
                    if crate::uaccess::write_val(arg, &r).is_err() { return Err(EFAULT); }
                } else if (dir & 1) != 0 {
                    let Ok(r) = crate::uaccess::read_val::<[u32; 2]>(arg) else { return Err(EFAULT); };
                    *dev.rep.lock_irqsave() = r;
                } else {
                    return Err(ENOTTY);
                }
                Ok(0)
            }
            (_, 0x04) => {
                if size == 8 {
                    let Ok(mut pair) = crate::uaccess::read_val::<[u32; 2]>(arg) else { return Err(EFAULT); };
                    if (dir & 2) != 0 {
                        let mapped = match dev.keymap.lock_irqsave().get(&pair[0]) {
                            Some(k) => *k,
                            None => pair[0],
                        };
                        pair[1] = mapped;
                        if crate::uaccess::write_val(arg, &pair).is_err() { return Err(EFAULT); }
                    } else {
                        dev.keymap.lock_irqsave().insert(pair[0], pair[1]);
                    }
                    Ok(0)
                } else if size >= 40 {
                    let Ok(mut e) = crate::uaccess::read_val::<EvdevKeymapEntry>(arg) else { return Err(EFAULT); };
                    let sc = if (e.flags & 1) != 0 {
                        e.index as u32
                    } else {
                        vfs::vops::u32_from_le([e.scancode[0], e.scancode[1], e.scancode[2], e.scancode[3]])
                    };
                    if (dir & 2) != 0 {
                        e.keycode = match dev.keymap.lock_irqsave().get(&sc) {
                            Some(k) => *k,
                            None => sc,
                        };
                        if crate::uaccess::write_val(arg, &e).is_err() { return Err(EFAULT); }
                    } else {
                        dev.keymap.lock_irqsave().insert(sc, e.keycode);
                    }
                    Ok(0)
                } else {
                    Err(EINVAL)
                }
            }
            (_, 0x06) => copy_evdev_str(arg, dev.name.as_str().as_bytes(), size),
            (_, 0x07) => copy_evdev_str(arg, dev.phys.as_str().as_bytes(), size),
            (_, 0x08) => copy_evdev_str(arg, dev.uniq.as_str().as_bytes(), size),
            (_, 0x09) => copy_evdev_bits(arg, &dev.prop_bits, size),
            (_, 0x0a) => {
                // EVIOCGMTSLOTS(len): struct input_mt_request_layout { __u32 code; __s32 values[num_slots]; }
                if size < 4 || size > EVIOC_MAX_SIZE { return Err(EINVAL); }
                let Ok(code) = crate::uaccess::read_val::<u32>(arg) else { return Err(EFAULT); };
                if code < (MT_AXIS_BASE as u32) || code >= ((MT_AXIS_BASE as u32) + (MT_AXIS_COUNT as u32)) {
                    return Err(EINVAL);
                }
                let mt_off = (code - (MT_AXIS_BASE as u32)) as usize;
                let mt = dev.mt_state.lock_irqsave();
                if mt.num_slots == 0 { return Err(EINVAL); }
                let max_slots = (size - 4) / 4;
                let n = if max_slots < mt.num_slots { max_slots } else { mt.num_slots };
                let n = if n < MAX_MT_SLOTS { n } else { MAX_MT_SLOTS };
                let mut si: usize = 0;
                while si < n
                    invariant 0 <= si <= n <= MAX_MT_SLOTS, mt_off < MT_AXIS_COUNT,
                    decreases n - si,
                {
                    let val = mt.values[si][mt_off];
                    let off_bytes = 4u64.wrapping_add((si as u64) * 4u64);
                    if crate::uaccess::write_val(arg.wrapping_add(off_bytes), &val).is_err() {
                        return Err(EFAULT);
                    }
                    si += 1;
                }
                Ok(0)
            }
            (_, 0x18) => { let ks = *dev.key_state.lock_irqsave(); copy_evdev_bits(arg, &ks, size) }
            (_, 0x19) => { let ls = *dev.led_state.lock_irqsave(); copy_evdev_bits(arg, &ls, size) }
            (_, 0x1b) => { let ss = *dev.sw_state.lock_irqsave(); copy_evdev_bits(arg, &ss, size) }
            (_, 0x20..=0x3f) => match nr - 0x20 {
                0 => copy_evdev_bits(arg, &dev.ev_bits, size),
                1 => copy_evdev_bits(arg, &dev.key_bits, size),
                2 => copy_evdev_bits(arg, &dev.rel_bits, size),
                3 => copy_evdev_bits(arg, &dev.abs_bits, size),
                4 => copy_evdev_bits(arg, &dev.msc_bits, size),
                5 => copy_evdev_bits(arg, &dev.sw_bits, size),
                17 => copy_evdev_bits(arg, &dev.led_bits, size),
                _ => copy_evdev_bits(arg, &[], size),
            },
            (_, 0x40..=0x7f) => {
                let axis = nr - 0x40;
                let mut info = match dev.abs_info.get(&axis) {
                    Some(v) => *v,
                    None => AbsInfo::default(),
                };
                if (axis as usize) < 64 {
                    info.value = dev.abs_values.lock_irqsave()[axis as usize];
                }
                if (axis as u16) >= MT_AXIS_BASE && ((axis as u16) - MT_AXIS_BASE) < (MT_AXIS_COUNT as u16) {
                    let mt = *dev.mt_state.lock_irqsave();
                    if mt.num_slots > 0 && mt.current_slot < MAX_MT_SLOTS {
                        info.value = mt.values[mt.current_slot][((axis as u16) - MT_AXIS_BASE) as usize];
                    }
                }
                if crate::uaccess::write_val(arg, &info).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            (_, 0x90 | 0x91 | 0xa0) => Ok(0),
            _ => Err(ENOTTY),
        }
    }
}

impl CharDeviceNode for Evdev {
    fn open(&self, _flags: u32) -> vfs::Result<Option<vfs::CharDeviceHandle>> {
        let id = self.0.next_client_id.fetch_add(1);
        let c = Shared::new(EvdevClient {
            dev: self.0.clone(),
            id,
            clock_id: AtomicU32Cell::new(image_tty::input::CLOCK_MONOTONIC_ID),
            revoked: AtomicBoolCell::new(false),
            queue: SpinLock::new_inv(&INPUT_CLIENT_Q_CLASS, EvdevEventRing::new()),
            wq: WaitQueue::with_class(&INPUT_CLIENT_WQ_CLASS),
        });
        {
            let mut gg = self.0.clients.lock_irqsave();
            let g = gg.borrow_mut();
            let mut kept: Vec<WeakShared<EvdevClient>> = Vec::new();
            let mut i: usize = 0;
            while i < g.len()
                invariant
                    0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].strong_count() > 0 {
                    kept.push(g[i].clone());
                }
                i += 1;
            }
            kept.push(Shared::downgrade(&c));
            *g = kept;
        }
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(EvdevClientHandle(c)))))
    }
}

impl CharDevice for Evdev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, buf: &[u8]) -> vfs::Result<usize> { Ok(buf.len()) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> { Evdev::common_ioctl(&self.0, cmd, arg) }
}

impl EvdevClient {
    fn close_client(&self) {
        {
            let mut gb = self.dev.grabbed_by.lock_irqsave();
            if *gb == Some(self.id) { *gb = None; }
        }
        let mut gg = self.dev.clients.lock_irqsave();
        let g = gg.borrow_mut();
        let mut kept: Vec<WeakShared<EvdevClient>> = Vec::new();
        let mut i: usize = 0;
        while i < g.len()
            invariant
                0 <= i <= g@.len(),
            decreases g@.len() - i,
        {
            if g[i].strong_count() > 0 {
                kept.push(g[i].clone());
            }
            i += 1;
        }
        *g = kept;
    }

    fn poll_client(&self) -> u16 {
        if self.revoked.load() { return 0x19; }
        let qg = self.queue.lock_irqsave_inv();
        let empty = qg.borrow().is_empty();
        qg.unlock();
        4 | if empty { 0 } else { 1 }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read_client(&self, _off: u64, buf: &mut [u8], nb: bool) -> vfs::Result<usize> {
        if self.revoked.load() { return Err(ENODEV); }
        let ev_sz = EVDEV_INPUT_EVENT_SIZE;
        if buf.len() < ev_sz { return Err(EINVAL); }
        loop
            invariant
                buf@.len() == old(buf)@.len(),
                buf@.len() >= ev_sz,
                ev_sz == EVDEV_INPUT_EVENT_SIZE,
        {
            if self.revoked.load() { return Err(ENODEV); }
            {
                let mut qg = self.queue.lock_irqsave_inv();
                if !qg.borrow().is_empty() {
                    let mut n = 0usize;
                    while buf.len() - n >= ev_sz
                        invariant
                            0 <= n <= buf@.len(),
                            buf@.len() == old(buf)@.len(),
                            ev_sz == EVDEV_INPUT_EVENT_SIZE,
                            qg@.wf(),
                        decreases buf@.len() - n,
                    {
                        let Some(ev) = qg.borrow_mut().pop() else { break };
                        serialize_evdev_event(&ev, &mut buf[n..n + ev_sz]);
                        n += ev_sz;
                    }
                    qg.unlock();
                    return Ok(n);
                }
                qg.unlock();
            }
            if nb { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.wq.wait_until_interruptible(|| {
                let qg = self.queue.lock_irqsave_inv();
                let non_empty = !qg.borrow().is_empty();
                qg.unlock();
                non_empty || self.revoked.load() || crate::signal::pending_for_current()
            });
        }
    }

    fn write_client(&self, _: u64, buf: &[u8]) -> vfs::Result<usize> {
        if self.revoked.load() { return Err(ENODEV); }
        let ev_sz = EVDEV_INPUT_EVENT_SIZE;
        let _blen = buf.len();
        let mut injected: Vec<(u16, u16, i32)> = Vec::new();
        let mut off = 0usize;
        while buf.len() - off >= ev_sz
            invariant
                0 <= off <= buf@.len(),
                buf@.len() == _blen,
                _blen <= usize::MAX,
                ev_sz == EVDEV_INPUT_EVENT_SIZE,
            decreases buf@.len() - off,
        {
            let ty = vfs::vops::u16_from_le([buf[off + 16], buf[off + 17]]);
            let code = vfs::vops::u16_from_le([buf[off + 18], buf[off + 19]]);
            let val = vfs::vops::i32_from_le([buf[off + 20], buf[off + 21], buf[off + 22], buf[off + 23]]);
            if ty == EV_LED {
                let bit = code as usize;
                let byte_i = bit / 8;
                if byte_i < 4 {
                    let mask = 1u8 << ((bit % 8) as u8);
                    let mut ls = self.dev.led_state.lock_irqsave();
                    if val != 0 { ls[byte_i] |= mask; } else { ls[byte_i] &= !mask; }
                }
            } else {
                injected.push((ty, code, val));
            }
            let b0 = vfs::vops::u16_to_le(ty);
            let b1 = vfs::vops::u16_to_le(code);
            let b2 = vfs::vops::i32_to_le(val);
            let mut sg = self.dev.statusq.lock_irqsave_inv();
            let sq = sg.borrow_mut();
            let used = sq.0.poll();
            let mut ui: usize = 0;
            while ui < used.len()
                invariant
                    0 <= ui <= used@.len(),
                decreases used@.len() - ui,
            {
                if let Some(va) = sq.1.remove(&used[ui].0) {
                    sq.2.push(va);
                }
                ui += 1;
            }
            if let Some(va) = sq.2.pop() {
                mmio_write8(va, b0[0]);
                mmio_write8(va.wrapping_add(1), b0[1]);
                mmio_write8(va.wrapping_add(2), b1[0]);
                mmio_write8(va.wrapping_add(3), b1[1]);
                mmio_write8(va.wrapping_add(4), b2[0]);
                mmio_write8(va.wrapping_add(5), b2[1]);
                mmio_write8(va.wrapping_add(6), b2[2]);
                mmio_write8(va.wrapping_add(7), b2[3]);
                if let Some(id) = sq.0.submit(&[(crate::memory::v2p(va), 8, false)]) {
                    sq.1.insert(id, va);
                } else {
                    sq.2.push(va);
                }
            }
            sg.unlock();
            off += ev_sz;
        }
        if !injected.is_empty() {
            self.dev.dispatch_events(injected.as_slice(), crate::time::now_ns(), crate::time::realtime_ns());
        }
        Ok(buf.len())
    }

    fn ioctl_client(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        if self.revoked.load() { return Err(ENODEV); }
        let (dir, _, ty, nr) = decode_evdev_ioctl(cmd);
        if ty == 0x45 {
            match nr {
                0x90 => { // EVIOCGRAB
                    let grab: i32 = if arg == 0 {
                        0
                    } else {
                        match crate::uaccess::read_val::<i32>(arg) {
                            Ok(v) => v,
                            Err(_) => return Err(EFAULT),
                        }
                    };
                    let mut gb = self.dev.grabbed_by.lock_irqsave();
                    if grab != 0 {
                        if let Some(owner) = *gb {
                            if owner != self.id { return Err(EBUSY); }
                        }
                        *gb = Some(self.id);
                    } else if *gb == Some(self.id) {
                        *gb = None;
                    } else {
                        return Err(EINVAL);
                    }
                    return Ok(0);
                }
                0x91 => { // EVIOCREVOKE
                    self.revoked.store(true);
                    {
                        let mut gb = self.dev.grabbed_by.lock_irqsave();
                        if *gb == Some(self.id) { *gb = None; }
                    }
                    self.wq.wake_all();
                    crate::anon::global_poll_hub().notify();
                    return Ok(0);
                }
                0xa0 if (dir & 1) != 0 => { // EVIOCSCLOCKID
                    let Ok(raw_clk) = crate::uaccess::read_val::<i32>(arg) else { return Err(EFAULT); };
                    let cid = validate_evdev_clockid(raw_clk)?;
                    self.clock_id.store(cid);
                    return Ok(0);
                }
                _ => {}
            }
        }
        Evdev::common_ioctl(&self.dev, cmd, arg)
    }
}

impl CharDevice for EvdevClientHandle {
    fn close(&self) { self.0.close_client(); }
    fn poll(&self) -> u16 { self.0.poll_client() }
    fn read(&self, off: u64, buf: &mut [u8], nb: bool) -> vfs::Result<usize> { self.0.read_client(off, buf, nb) }
    fn write(&self, off: u64, buf: &[u8]) -> vfs::Result<usize> { self.0.write_client(off, buf) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> { self.0.ioctl_client(cmd, arg) }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = {
    use core::mem::size_of;
    assert!(size_of::<AbsInfo>() == 24);
    assert!(size_of::<EvdevKeymapEntry>() == 40);
};
