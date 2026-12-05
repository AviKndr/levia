// SPDX-License-Identifier: Apache-2.0
//! Pure-Rust VirtIO-snd (`0x1af4:0x1059`) ALSA PCM, Control, and Timer driver.
//! Compare `sound/virtio/virtio_snd*.c` and `sound/core/pcm_native.c`.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::anon::{global_poll_hub, POLLERR, POLLIN, POLLOUT};
use crate::sched::WaitQueue;
use crate::sysreg::{mmio_read8, mmio_write8};
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use crate::usermm::Frame;
use crate::virtio::{Queue, Transport};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::{Shared, WeakShared};
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;
use vfs::{CharDevice, CharDeviceHandle, CharDeviceNode};

pub use image_io::virtio_snd::*;

verus! {

const POLLRDNORM: u16 = 0x0040;
const POLLWRNORM: u16 = 0x0100;
const SND_DEV_ID_TAG: u64 = 1u64 << 61;
const EBADFD_ERR: i32 = 77;
const O_NONBLOCK_FLAG: u32 = 0o4000;

exec static SND_DEV_CLASS: LockClass = LockClass::new("virtio_snd_dev");
exec static SND_CMD_CLASS: LockClass = LockClass::new("virtio_snd_cmd");
exec static SND_CTRL_VQ_CLASS: LockClass = LockClass::new("virtio_snd_ctrl_vq");
exec static SND_EVT_VQ_CLASS: LockClass = LockClass::new("virtio_snd_evt_vq");
exec static SND_CTL_MUTEX_CLASS: LockClass = LockClass::new("virtio_snd_stream_ctl");
exec static SND_CAPS_CLASS: LockClass = LockClass::new("virtio_snd_caps");
exec static SND_STREAM_RT_CLASS: LockClass = LockClass::new("virtio_snd_stream_rt");
exec static SND_WQ_CLASS: LockClass = LockClass::new("virtio_snd_wq");
exec static SND_FILES_CLASS: LockClass = LockClass::new("virtio_snd_files");
exec static SND_IDLE_WQ_CLASS: LockClass = LockClass::new("virtio_snd_idle_wq");
exec static SND_TIMER_CLASS: LockClass = LockClass::new("virtio_snd_timer");

pub struct SndCtrlInflight {
    page_va: u64,
    extra_va: u64,
    extra_ord: usize,
    has_extra: bool,
    hdr_off: usize,
    data_off: usize,
    data_len: usize,
}

pub struct SndCtrlQueue {
    pub vq: Queue,
    pub inflight: BTreeMap<u16, SndCtrlInflight>,
    pub completed: BTreeMap<u16, Vec<u8>>,
    pub abandoned: BTreeMap<u16, bool>,
}

pub(crate) struct SndCtrlInv;
impl LockInv<SndCtrlQueue> for SndCtrlInv {
    open spec fn inv(c: &SndCtrlQueue) -> bool {
        c.vq.spec_wf()
    }
}

pub struct SndEventQueue {
    pub vq: Queue,
    pub page_va: u64,
    pub inflight: BTreeMap<u16, usize>,
}

pub(crate) struct SndEventInv;
impl LockInv<SndEventQueue> for SndEventInv {
    open spec fn inv(e: &SndEventQueue) -> bool {
        e.vq.spec_wf()
    }
}

#[derive(Clone, Copy)]
pub struct SndDmaSlot {
    hdr_va: u64,
    data_va: u64,
    data_ord: usize,
    data_cap: usize,
}

pub struct SndStreamRt {
    pub vq: Queue,
    pub owner_id: u32,
    pub params: ChosenPcmParams,
    pub ring: Option<PcmRingState>,
    pub pages: Option<Arc<Vec<Shared<Frame>>>>,
    pub status_page: Option<Arc<Vec<Shared<Frame>>>>,
    pub control_page: Option<Arc<Vec<Shared<Frame>>>>,
    pub dma_slots: Vec<SndDmaSlot>,
    pub free_slots: Vec<usize>,
    pub inflight: BTreeMap<u16, (usize, u32)>,
    pub virtio_prepared: bool,
    pub virtio_started: bool,
    pub tstamp_mode: i32,
    pub tstamp_type: u32,
    pub trigger_ns: u64,
    pub xrun_seen: bool,
}

pub(crate) struct SndStreamRtInv;
impl LockInv<SndStreamRt> for SndStreamRtInv {
    open spec fn inv(s: &SndStreamRt) -> bool {
        s.vq.spec_wf() && (s.ring.is_some() ==> s.ring.unwrap().spec_wf())
    }
}

pub struct SndStream {
    #[allow(dead_code)]
    pub is_capture: bool,
    pub enabled: AtomicBoolCell,
    pub stream_id: AtomicU32Cell,
    pub caps: SpinLock<VirtioPcmInfo>,
    pub ctl_lock: Mutex<()>,
    pub rt: SpinLock<SndStreamRt, SndStreamRtInv>,
    pub wq: WaitQueue,
}

pub struct VirtioSnd {
    pub bdf: String,
    #[allow(dead_code)]
    pub jacks: u32,
    pub streams: u32,
    #[allow(dead_code)]
    pub chmaps: u32,
    #[allow(dead_code)]
    pub controls: u32,
    pub(crate) t: Transport,
    pub(crate) using_msix: AtomicBoolCell,
    pub(crate) cmd_lock: Mutex<()>,
    pub(crate) ctrl: SpinLock<SndCtrlQueue, SndCtrlInv>,
    pub(crate) event: SpinLock<SndEventQueue, SndEventInv>,
    pub(crate) ctrl_wq: WaitQueue,
    pub playback: Arc<SndStream>,
    pub capture: Arc<SndStream>,
}

exec static SND: SpinLock<Option<Arc<VirtioSnd>>> = SpinLock::new(&SND_DEV_CLASS, None);
exec static SND_PCM_FILES: Mutex<BTreeMap<usize, WeakShared<SndPcmFile>>> =
    Mutex::new(&SND_FILES_CLASS, BTreeMap::new());
exec static NEXT_PCM_FILE_ID: AtomicU32Cell = AtomicU32Cell::new(1);
exec static IDLE_WQ: WaitQueue = WaitQueue::with_class(&SND_IDLE_WQ_CLASS);

pub fn get() -> Option<Arc<VirtioSnd>> {
    SND.lock_irqsave().clone()
}

pub fn present() -> bool {
    get().is_some()
}

pub fn has_capture() -> bool {
    if let Some(s) = get() {
        s.capture.enabled.load()
    } else {
        false
    }
}

pub fn proc_asound_cards() -> String {
    String::from(" 0 [VirtIOSound    ]: virtio_snd - VirtIO SoundCard\n                      VirtIO SoundCard\n")
}

pub fn proc_asound_pcm() -> String {
    let mut s = String::from("00-00: virtio-pcm-0 : VirtIO PCM 0 : playback 1");
    if has_capture() {
        s.push_str(" : capture 1");
    }
    s.push('\n');
    s
}

pub fn proc_asound_devices() -> String {
    let mut s = String::from("  0: [ 0]   : control\n 16: [ 0- 0]: digital audio playback\n");
    if has_capture() {
        s.push_str(" 24: [ 0- 0]: digital audio capture\n");
    }
    s.push_str(" 33:        : timer\n");
    s
}

fn snd_dma_order(n: usize) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() <= 6usize,
{
    let mut ord: usize = 0;
    let mut cap: usize = 4096;
    proof {
        assert((4096usize << 0usize) == 4096usize) by (bit_vector);
    }
    while ord <= 6
        invariant
            0 <= ord <= 6usize,
            cap == (4096usize << ord),
        decreases 7usize - ord,
    {
        if n <= cap {
            return Some(ord);
        }
        if ord == 6 {
            return None;
        }
        proof {
            assert((4096usize << ord) <= 131_072usize && (4096usize << ord) * 2usize == (4096usize << add(ord, 1usize))) by (bit_vector)
                requires 0 <= ord < 6usize;
        }
        ord += 1;
        cap *= 2;
    }
    None
}

fn write_virt_bytes_snd(va: u64, src: &[u8]) {
    let slen = src.len();
    let mut i: usize = 0;
    while i < slen
        invariant
            0 <= i <= slen,
            slen == src@.len(),
        decreases slen - i,
    {
        mmio_write8(va.wrapping_add(i as u64), src[i]);
        i += 1;
    }
}

fn zero_virt_bytes_snd(va: u64, n: usize) {
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
        decreases n - i,
    {
        mmio_write8(va.wrapping_add(i as u64), 0);
        i += 1;
    }
}

fn ring_pos_and_take(
    byte_off: usize,
    copied: usize,
    len: usize,
    buffer_bytes: usize,
    max_take: usize,
) -> (res: (usize, usize, usize))
    requires
        buffer_bytes > 0usize && buffer_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
        copied < len,
        max_take >= 1usize,
    ensures
        res.0 < n_u4096(),
        res.1 < 4096usize,
        res.2 >= 1usize && copied + res.2 <= len && res.2 <= max_take && res.1 + res.2 <= 4096usize,
{
    let bmod = byte_off % buffer_bytes;
    let cmod = copied % buffer_bytes;
    let sum = bmod + cmod;
    let ring_pos = if sum >= buffer_bytes { sum - buffer_bytes } else { sum };
    let page_idx = ring_pos / 4096;
    let page_off = ring_pos % 4096;
    let in_page = 4096 - page_off;
    let to_ring_end = buffer_bytes - ring_pos;
    let step_rem = len - copied;
    let mut take = step_rem;
    if in_page < take { take = in_page; }
    if to_ring_end < take { take = to_ring_end; }
    if max_take < take { take = max_take; }
    (page_idx, page_off, take)
}

pub open spec fn n_u4096() -> usize {
    1000usize
}

fn copy_ring_to_dma(pages: &[Shared<Frame>], byte_off: usize, buffer_bytes: usize, len: usize, dst_va: u64) {
    if buffer_bytes == 0 || buffer_bytes > VIRTIO_SND_MAX_BUFFER_BYTES as usize || len == 0 || pages.is_empty() {
        zero_virt_bytes_snd(dst_va, len);
        return;
    }
    let plen = pages.len();
    let mut chunk = [0u8; 256];
    let mut copied: usize = 0;
    while copied < len
        invariant
            0 <= copied <= len,
            buffer_bytes > 0usize && buffer_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
            plen == pages@.len(),
        decreases len - copied,
    {
        let (page_idx, page_off, take) = ring_pos_and_take(byte_off, copied, len, buffer_bytes, 256);
        if page_idx < plen {
            pages[page_idx].read_bytes(page_off, &mut chunk[..take]);
            write_virt_bytes_snd(dst_va.wrapping_add(copied as u64), &chunk[..take]);
        } else {
            zero_virt_bytes_snd(dst_va.wrapping_add(copied as u64), take);
        }
        copied += take;
    }
}

fn copy_dma_to_ring(src_va: u64, pages: &[Shared<Frame>], byte_off: usize, buffer_bytes: usize, len: usize) {
    if buffer_bytes == 0 || buffer_bytes > VIRTIO_SND_MAX_BUFFER_BYTES as usize || len == 0 || pages.is_empty() {
        return;
    }
    let plen = pages.len();
    let mut chunk = [0u8; 256];
    let mut copied: usize = 0;
    while copied < len
        invariant
            0 <= copied <= len,
            buffer_bytes > 0usize && buffer_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
            plen == pages@.len(),
        decreases len - copied,
    {
        let (page_idx, page_off, take) = ring_pos_and_take(byte_off, copied, len, buffer_bytes, 256);
        crate::memory::read_virt_bytes(src_va.wrapping_add(copied as u64), &mut chunk[..take]);
        if page_idx < plen {
            pages[page_idx].write_bytes(page_off, &chunk[..take]);
        }
        copied += take;
    }
}

fn copy_buf_to_ring(pages: &[Shared<Frame>], byte_off: usize, buffer_bytes: usize, src: &[u8]) {
    if buffer_bytes == 0 || buffer_bytes > VIRTIO_SND_MAX_BUFFER_BYTES as usize || src.is_empty() || pages.is_empty() {
        return;
    }
    let len = src.len();
    let plen = pages.len();
    let mut copied: usize = 0;
    while copied < len
        invariant
            0 <= copied <= len,
            len == src@.len(),
            buffer_bytes > 0usize && buffer_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
            plen == pages@.len(),
        decreases len - copied,
    {
        let (page_idx, page_off, take) = ring_pos_and_take(byte_off, copied, len, buffer_bytes, 4096);
        if page_idx < plen {
            pages[page_idx].write_bytes(page_off, &src[copied..copied + take]);
        }
        copied += take;
    }
}

fn zero_ring_range(pages: &[Shared<Frame>], byte_off: usize, buffer_bytes: usize, len: usize) {
    if buffer_bytes == 0 || buffer_bytes > VIRTIO_SND_MAX_BUFFER_BYTES as usize || len == 0 || pages.is_empty() {
        return;
    }
    let plen = pages.len();
    let z = [0u8; 256];
    let mut copied: usize = 0;
    while copied < len
        invariant
            0 <= copied <= len,
            buffer_bytes > 0usize && buffer_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
            plen == pages@.len(),
        decreases len - copied,
    {
        let (page_idx, page_off, take) = ring_pos_and_take(byte_off, copied, len, buffer_bytes, 256);
        if page_idx < plen {
            pages[page_idx].write_bytes(page_off, &z[..take]);
        }
        copied += take;
    }
}

fn copy_ring_to_buf(pages: &[Shared<Frame>], byte_off: usize, buffer_bytes: usize, dst: &mut [u8]) {
    if buffer_bytes == 0 || buffer_bytes > VIRTIO_SND_MAX_BUFFER_BYTES as usize || dst.is_empty() || pages.is_empty() {
        return;
    }
    let len = dst.len();
    let plen = pages.len();
    let mut copied: usize = 0;
    while copied < len
        invariant
            0 <= copied <= len,
            len == old(dst)@.len(),
            dst@.len() == len,
            buffer_bytes > 0usize && buffer_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
            plen == pages@.len(),
        decreases len - copied,
    {
        let (page_idx, page_off, take) = ring_pos_and_take(byte_off, copied, len, buffer_bytes, 4096);
        if page_idx < plen {
            pages[page_idx].read_bytes(page_off, &mut dst[copied..copied + take]);
        } else {
            let mut k: usize = 0;
            while k < take
                invariant
                    0 <= k <= take,
                    copied + take <= dst@.len(),
                    dst@.len() == len,
                decreases take - k,
            {
                dst[copied + k] = 0;
                k += 1;
            }
        }
        copied += take;
    }
}

fn free_ctrl_inf(inf: &SndCtrlInflight) {
    crate::memory::free_pages(inf.page_va, 0);
    if inf.has_extra {
        crate::memory::free_pages(inf.extra_va, inf.extra_ord);
    }
}

fn reap_snd_ctrl_queue(c: &mut SndCtrlQueue)
    requires
        old(c).vq.spec_wf(),
    ensures
        final(c).vq.spec_wf(),
{
    let used = c.vq.poll();
    let mut ui: usize = 0;
    while ui < used.len()
        invariant
            0 <= ui <= used@.len(),
        decreases used@.len() - ui,
    {
        let id = used[ui].0;
        if let Some(inf) = c.inflight.remove(&id) {
            if c.abandoned.remove(&id).is_none() && inf.data_len <= 16384 {
                let mut resp = vfs::vops::vec_zeroed(4 + inf.data_len);
                let mut hdr = [0u8; 4];
                crate::memory::read_virt_bytes(inf.page_va.wrapping_add(inf.hdr_off as u64), &mut hdr);
                resp[0] = hdr[0];
                resp[1] = hdr[1];
                resp[2] = hdr[2];
                resp[3] = hdr[3];
                if inf.data_len > 0 {
                    let src_va = if inf.has_extra {
                        inf.extra_va
                    } else {
                        inf.page_va.wrapping_add(inf.data_off as u64)
                    };
                    crate::memory::read_virt_bytes(src_va, &mut resp.as_mut_slice()[4..]);
                }
                c.completed.insert(id, resp);
            }
            free_ctrl_inf(&inf);
        }
        ui += 1;
    }
}

fn post_event_slot(ev: &mut SndEventQueue, slot: usize)
    requires
        old(ev).vq.spec_wf(),
        slot < 8usize,
    ensures
        final(ev).vq.spec_wf(),
{
    let va = ev.page_va.wrapping_add((slot * 64) as u64);
    zero_virt_bytes_snd(va, 8);
    if let Some(id) = ev.vq.submit(&[(crate::memory::v2p(va), 8, true)]) {
        ev.inflight.insert(id, slot);
    }
}

fn alloc_dma_slots(count: usize, period_bytes: usize) -> Vec<SndDmaSlot> {
    let mut out = Vec::new();
    let Some(data_ord) = snd_dma_order(if period_bytes < 64 { 64 } else { period_bytes }) else {
        return out;
    };
    let data_cap = 4096usize << data_ord;
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
        decreases count - i,
    {
        let Some(hdr_va) = crate::memory::alloc_pages(0) else { break };
        let Some(data_va) = crate::memory::alloc_pages(data_ord) else {
            crate::memory::free_pages(hdr_va, 0);
            break;
        };
        out.push(SndDmaSlot { hdr_va, data_va, data_ord, data_cap });
        i += 1;
    }
    out
}

fn free_dma_slots_vec(slots: &mut Vec<SndDmaSlot>) {
    while !slots.is_empty()
        decreases slots@.len(),
    {
        if let Some(s) = slots.pop() {
            crate::memory::free_pages(s.hdr_va, 0);
            crate::memory::free_pages(s.data_va, s.data_ord);
        }
    }
}

fn submit_ready_playback_periods(stream_id: u32, rt: &mut SndStreamRt)
    requires
        old(rt).vq.spec_wf(),
        old(rt).ring.is_some() ==> old(rt).ring.unwrap().spec_wf(),
    ensures
        final(rt).vq.spec_wf(),
        final(rt).ring.is_some() ==> final(rt).ring.unwrap().spec_wf(),
{
    let Some(mut ring) = rt.ring else { return };
    let Some(ref pages) = rt.pages else { return };
    proof { ring.lemma_ring_bounds(); }
    let buffer_bytes = (ring.buffer_frames as usize) * (ring.frame_bytes as usize);
    let period_bytes = (ring.period_frames as usize) * (ring.frame_bytes as usize);
    let pframes = ring.period_frames;
    let pframes_u32 = pframes as u32;
    let mut steps: usize = 0;
    while steps < 16
        invariant
            0 <= steps <= 16usize,
            rt.vq.spec_wf(),
            ring.spec_wf(),
            rt.ring.is_some() ==> rt.ring.unwrap().spec_wf(),
            pframes == ring.period_frames,
            buffer_bytes == (ring.buffer_frames as usize) * (ring.frame_bytes as usize),
            period_bytes == (ring.period_frames as usize) * (ring.frame_bytes as usize),
            period_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
        decreases 16usize - steps,
    {
        if ring.state != SNDRV_PCM_STATE_RUNNING && ring.state != SNDRV_PCM_STATE_DRAINING {
            break;
        }
        if !ring.can_submit_period() {
            break;
        }
        let Some(si) = rt.free_slots.pop() else {
            break;
        };
        if si >= rt.dma_slots.len() {
            break;
        }
        let slot = rt.dma_slots[si];
        if period_bytes > slot.data_cap {
            rt.free_slots.push(si);
            break;
        }
        let byte_off = ring.ring_byte_offset(ring.submitted_ptr);
        copy_ring_to_dma(pages.as_slice(), byte_off, buffer_bytes, period_bytes, slot.data_va);
        let xfer = encode_pcm_xfer(stream_id);
        write_virt_bytes_snd(slot.hdr_va, &xfer);
        zero_virt_bytes_snd(slot.hdr_va.wrapping_add(64), 8);
        let sub = rt.vq.submit(&[
            (crate::memory::v2p(slot.hdr_va), 4, false),
            (crate::memory::v2p(slot.data_va), period_bytes as u32, false),
            (crate::memory::v2p(slot.hdr_va.wrapping_add(64)), 8, true),
        ]);
        let Some(desc_id) = sub else {
            rt.free_slots.push(si);
            break;
        };
        rt.inflight.insert(desc_id, (si, pframes_u32));
        if ring.submitted_ptr <= u64::MAX - pframes {
            ring.on_period_submitted(pframes);
        }
        steps += 1;
    }
    rt.ring = Some(ring);
}

fn submit_ready_capture_periods(stream_id: u32, rt: &mut SndStreamRt)
    requires
        old(rt).vq.spec_wf(),
        old(rt).ring.is_some() ==> old(rt).ring.unwrap().spec_wf(),
    ensures
        final(rt).vq.spec_wf(),
        final(rt).ring.is_some() ==> final(rt).ring.unwrap().spec_wf(),
{
    let Some(mut ring) = rt.ring else { return };
    proof { ring.lemma_ring_bounds(); }
    let period_bytes = (ring.period_frames as usize) * (ring.frame_bytes as usize);
    let pframes = ring.period_frames;
    let pframes_u32 = pframes as u32;
    let mut steps: usize = 0;
    while steps < 16
        invariant
            0 <= steps <= 16usize,
            rt.vq.spec_wf(),
            ring.spec_wf(),
            rt.ring.is_some() ==> rt.ring.unwrap().spec_wf(),
            pframes == ring.period_frames,
            period_bytes == (ring.period_frames as usize) * (ring.frame_bytes as usize),
            period_bytes <= (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
        decreases 16usize - steps,
    {
        if ring.state != SNDRV_PCM_STATE_RUNNING {
            break;
        }
        if ring.submitted_ptr.saturating_sub(ring.hw_ptr) >= ring.buffer_frames {
            break;
        }
        let Some(si) = rt.free_slots.pop() else {
            break;
        };
        if si >= rt.dma_slots.len() {
            break;
        }
        let slot = rt.dma_slots[si];
        if period_bytes > slot.data_cap {
            rt.free_slots.push(si);
            break;
        }
        let xfer = encode_pcm_xfer(stream_id);
        write_virt_bytes_snd(slot.hdr_va, &xfer);
        zero_virt_bytes_snd(slot.hdr_va.wrapping_add(64), 8);
        let sub = rt.vq.submit(&[
            (crate::memory::v2p(slot.hdr_va), 4, false),
            (crate::memory::v2p(slot.data_va), period_bytes as u32, true),
            (crate::memory::v2p(slot.hdr_va.wrapping_add(64)), 8, true),
        ]);
        let Some(desc_id) = sub else {
            rt.free_slots.push(si);
            break;
        };
        rt.inflight.insert(desc_id, (si, pframes_u32));
        if ring.submitted_ptr <= u64::MAX - pframes {
            ring.on_period_submitted(pframes);
        }
        steps += 1;
    }
    rt.ring = Some(ring);
}

fn sync_mmap_status_and_control(rt: &SndStreamRt, now_ns: u64, write_ctrl: bool)
    requires
        rt.ring.is_some() ==> rt.ring.unwrap().spec_wf(),
{
    let Some(ring) = rt.ring else { return };
    if let Some(ref sp) = rt.status_page {
        if !sp.is_empty() {
            let mut st_buf = [0u8; 56];
            let sec = now_ns / 1_000_000_000u64;
            let nsec = now_ns % 1_000_000_000u64;
            let hw_u = ring.hw_ptr % ring.boundary;
            snd_w32(&mut st_buf, 0, ring.state);
            snd_w32(&mut st_buf, 4, 0);
            snd_w64(&mut st_buf, 8, hw_u);
            snd_w64(&mut st_buf, 16, sec);
            snd_w64(&mut st_buf, 24, nsec);
            snd_w32(&mut st_buf, 32, ring.state);
            snd_w32(&mut st_buf, 36, 0);
            snd_w64(&mut st_buf, 40, sec);
            snd_w64(&mut st_buf, 48, nsec);
            sp[0].write_bytes(0, &st_buf);
        }
    }
    if write_ctrl {
        if let Some(ref cp) = rt.control_page {
            if !cp.is_empty() {
                let mut ctrl_buf = [0u8; 16];
                let appl_u = ring.appl_ptr % ring.boundary;
                snd_w64(&mut ctrl_buf, 0, appl_u);
                snd_w64(&mut ctrl_buf, 8, ring.avail_min);
                cp[0].write_bytes(0, &ctrl_buf);
            }
        }
    }
}

fn ingest_mmap_control(rt: &mut SndStreamRt)
    requires
        old(rt).vq.spec_wf(),
        old(rt).ring.is_some() ==> old(rt).ring.unwrap().spec_wf(),
    ensures
        final(rt).vq.spec_wf(),
        final(rt).ring.is_some() ==> final(rt).ring.unwrap().spec_wf(),
{
    if rt.params.access != SNDRV_PCM_ACCESS_MMAP_INTERLEAVED {
        return;
    }
    let Some(ref cp) = rt.control_page else { return };
    if cp.is_empty() {
        return;
    }
    let mut ctrl_buf = [0u8; 16];
    cp[0].read_bytes(0, &mut ctrl_buf);
    if let Some(mut ring) = rt.ring {
        let user_appl = snd_r64(&ctrl_buf, 0);
        let user_avail_min = snd_r64(&ctrl_buf, 8);
        ring.appl_ptr = sync_user_appl_ptr(ring.appl_ptr, user_appl, ring.boundary);
        if user_avail_min > 0 {
            ring.avail_min = if user_avail_min > ring.buffer_frames {
                ring.buffer_frames
            } else {
                user_avail_min
            };
        }
        rt.ring = Some(ring);
    }
}

fn reap_stream_vq(stream_id: u32, is_capture: bool, rt: &mut SndStreamRt) -> (woke: bool)
    requires
        old(rt).vq.spec_wf(),
        old(rt).ring.is_some() ==> old(rt).ring.unwrap().spec_wf(),
    ensures
        final(rt).vq.spec_wf(),
        final(rt).ring.is_some() ==> final(rt).ring.unwrap().spec_wf(),
{
    let used = rt.vq.poll();
    if used.is_empty() {
        return false;
    }
    let mut ui: usize = 0;
    while ui < used.len()
        invariant
            0 <= ui <= used@.len(),
            rt.vq.spec_wf(),
            rt.ring.is_some() ==> rt.ring.unwrap().spec_wf(),
        decreases used@.len() - ui,
    {
        let desc_id = used[ui].0;
        if let Some((si, frames)) = rt.inflight.remove(&desc_id) {
            if si < rt.dma_slots.len() {
                let slot = rt.dma_slots[si];
                let mut st_bytes = [0u8; 8];
                crate::memory::read_virt_bytes(slot.hdr_va.wrapping_add(64), &mut st_bytes);
                let ok_status = parse_pcm_status(&st_bytes).is_ok();
                if let Some(mut ring) = rt.ring {
                    if is_capture && ok_status {
                        if let Some(ref pages) = rt.pages {
                            proof { ring.lemma_ring_bounds(); }
                            let buffer_bytes = (ring.buffer_frames as usize) * (ring.frame_bytes as usize);
                            let period_bytes = (ring.period_frames as usize) * (ring.frame_bytes as usize);
                            let byte_off = ring.ring_byte_offset(ring.hw_ptr);
                            copy_dma_to_ring(slot.data_va, pages.as_slice(), byte_off, buffer_bytes, period_bytes);
                        }
                    }
                    ring.on_period_completed(frames as u64);
                    if !ok_status {
                        rt.xrun_seen = true;
                    }
                    rt.ring = Some(ring);
                }
                rt.free_slots.push(si);
            }
        }
        ui += 1;
    }
    if is_capture {
        submit_ready_capture_periods(stream_id, rt);
    } else {
        ingest_mmap_control(rt);
        submit_ready_playback_periods(stream_id, rt);
    }
    sync_mmap_status_and_control(rt, crate::time::now_ns(), false);
    true
}

fn make_default_stream_caps(stream_id: u32, direction: u8) -> VirtioPcmInfo {
    VirtioPcmInfo {
        stream_id,
        features: 0,
        formats: (1u64 << (VIRTIO_SND_PCM_FMT_S16 as u64)) | (1u64 << (VIRTIO_SND_PCM_FMT_S32 as u64)),
        rates: (1u64 << 6u64) | (1u64 << 7u64),
        direction,
        channels_min: 1,
        channels_max: 2,
    }
}

fn new_stream_obj(stream_id: u32, is_capture: bool, enabled: bool, vq: Queue, caps: VirtioPcmInfo) -> Arc<SndStream>
    requires
        vq.spec_wf(),
{
    Arc::new(SndStream {
        is_capture,
        enabled: AtomicBoolCell::new(enabled),
        stream_id: AtomicU32Cell::new(stream_id),
        caps: SpinLock::new(&SND_CAPS_CLASS, caps),
        ctl_lock: Mutex::new(&SND_CTL_MUTEX_CLASS, ()),
        rt: SpinLock::new_inv(
            &SND_STREAM_RT_CLASS,
            SndStreamRt {
                vq,
                owner_id: 0,
                params: ChosenPcmParams::default_pcm(),
                ring: None,
                pages: None,
                status_page: None,
                control_page: None,
                dma_slots: Vec::new(),
                free_slots: Vec::new(),
                inflight: BTreeMap::new(),
                virtio_prepared: false,
                virtio_started: false,
                tstamp_mode: 0,
                tstamp_type: 1,
                trigger_ns: 0,
                xrun_seen: false,
            },
        ),
        wq: WaitQueue::with_class(&SND_WQ_CLASS),
    })
}

fn snd_bdf(pci_dp: &str) -> String {
    let b = pci_dp.as_bytes();
    let mut i = b.len();
    while i > 0
        invariant
            0 <= i <= b@.len(),
        decreases i,
    {
        i -= 1;
        if b[i] == b'/' {
            let tail = &b[i + 1..];
            if !tail.is_empty() {
                if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(tail) {
                    return s;
                }
            }
            return String::from("0000:00:07.0");
        }
    }
    if pci_dp.is_empty() { String::from("0000:00:07.0") } else { String::from(pci_dp) }
}

impl VirtioSnd {
    pub fn probe(d: &crate::pci::Dev, pci_dp: &str) -> Option<Arc<VirtioSnd>> {
        let mut t = Transport::new(d)?;
        let _ = t.negotiate(0)?;
        let controlq = Queue::new(&t, VIRTIO_SND_VQ_CONTROL, 64)?;
        let eventq = Queue::new(&t, VIRTIO_SND_VQ_EVENT, 64)?;
        let txq = Queue::new(&t, VIRTIO_SND_VQ_TX, 64)?;
        let rxq = Queue::new(&t, VIRTIO_SND_VQ_RX, 64)?;

        let jacks = t.device_read32(0);
        let raw_streams = t.device_read32(4);
        let chmaps = t.device_read32(8);
        let controls = t.device_read32(12);

        let msix = t.enable_msix(d, 0, &[0, 0, 0, 0]);
        let irq = if msix && !t.msix_irqs.is_empty() { t.msix_irqs[0] } else { t.irq };
        t.driver_ok();

        let evt_page = crate::memory::alloc_pages(0)?;
        let mut ev_q = SndEventQueue {
            vq: eventq,
            page_va: evt_page,
            inflight: BTreeMap::new(),
        };
        let mut ei: usize = 0;
        while ei < 4
            invariant
                0 <= ei <= 4usize,
                ev_q.vq.spec_wf(),
            decreases 4usize - ei,
        {
            post_event_slot(&mut ev_q, ei);
            ei += 1;
        }

        let pb_stream = new_stream_obj(0, false, true, txq, make_default_stream_caps(0, VIRTIO_SND_D_OUTPUT));
        let cap_stream = new_stream_obj(1, true, false, rxq, make_default_stream_caps(1, VIRTIO_SND_D_INPUT));
        let snd = Arc::new(VirtioSnd {
            bdf: snd_bdf(pci_dp),
            jacks,
            streams: raw_streams,
            chmaps,
            controls,
            t,
            using_msix: AtomicBoolCell::new(msix),
            cmd_lock: Mutex::new(&SND_CMD_CLASS, ()),
            ctrl: SpinLock::new_inv(
                &SND_CTRL_VQ_CLASS,
                SndCtrlQueue {
                    vq: controlq,
                    inflight: BTreeMap::new(),
                    completed: BTreeMap::new(),
                    abandoned: BTreeMap::new(),
                },
            ),
            event: SpinLock::new_inv(&SND_EVT_VQ_CLASS, ev_q),
            ctrl_wq: WaitQueue::with_class(&SND_WQ_CLASS),
            playback: pb_stream,
            capture: cap_stream,
        });

        *SND.lock_irqsave() = Some(snd.clone());
        crate::gic::register_irq(irq, "virtio_snd", &SND_IRQ);

        let query_cnt = if raw_streams == 0 {
            0
        } else if raw_streams > 8 {
            8
        } else {
            raw_streams
        };
        if query_cnt > 0 {
            let qreq = encode_query_info(
                VIRTIO_SND_R_PCM_INFO,
                0,
                query_cnt,
                VIRTIO_SND_PCM_INFO_SIZE as u32,
            );
            let pay_len = (query_cnt as usize) * VIRTIO_SND_PCM_INFO_SIZE;
            if let Ok(resp) = snd.ctrl_exec(&qreq, pay_len) {
                let mut found_pb = false;
                let mut found_cap = false;
                let mut si: u32 = 0;
                while si < query_cnt
                    invariant
                        0 <= si <= query_cnt,
                    decreases query_cnt - si,
                {
                    let off = 4 + (si as usize) * VIRTIO_SND_PCM_INFO_SIZE;
                    if off + VIRTIO_SND_INFO_MIN <= resp.len() {
                        let info = parse_pcm_info(resp.as_slice(), off, si);
                        if info.direction == VIRTIO_SND_D_OUTPUT && !found_pb {
                            snd.playback.stream_id.store(info.stream_id);
                            *snd.playback.caps.lock_irqsave() = info;
                            found_pb = true;
                        } else if info.direction == VIRTIO_SND_D_INPUT && !found_cap {
                            snd.capture.stream_id.store(info.stream_id);
                            *snd.capture.caps.lock_irqsave() = info;
                            snd.capture.enabled.store(true);
                            found_cap = true;
                        }
                    }
                    si += 1;
                }
            }
        }

        let mut kl = crate::console::KLine::new();
        kl.push_str("virtio-snd: pci ");
        kl.push_str(&snd.bdf);
        kl.push_str(" streams=");
        kl.push_dec_u64(snd.streams as u64);
        kl.push_str(" playback=");
        kl.push_dec_u64(snd.playback.stream_id.load() as u64);
        kl.push_str(" capture=");
        if snd.capture.enabled.load() {
            kl.push_dec_u64(snd.capture.stream_id.load() as u64);
        } else {
            kl.push_str("none");
        }
        kl.push_str(", irq ");
        kl.push_dec_u64(irq as u64);
        kl.push_str(if msix { " (MSI-X)" } else { " (INTx)" });
        kl.print_line();
        Some(snd)
    }

    pub fn ctrl_exec(&self, req: &[u8], payload_resp_len: usize) -> Result<Vec<u8>, i32> {
        if req.is_empty() || req.len() > 512 || payload_resp_len > 16384 {
            return Err(EINVAL);
        }
        let Some(page_va) = crate::memory::alloc_pages(0) else { return Err(ENOMEM); };
        write_virt_bytes_snd(page_va, req);
        let hdr_off: usize = 512;
        zero_virt_bytes_snd(page_va.wrapping_add(hdr_off as u64), 4);

        let (has_extra, extra_va, extra_ord, data_off) = if payload_resp_len > 3072 {
            let Some(eo) = snd_dma_order(payload_resp_len) else {
                crate::memory::free_pages(page_va, 0);
                return Err(ENOMEM);
            };
            let Some(eva) = crate::memory::alloc_pages(eo) else {
                crate::memory::free_pages(page_va, 0);
                return Err(ENOMEM);
            };
            zero_virt_bytes_snd(eva, payload_resp_len);
            (true, eva, eo, 0usize)
        } else {
            let doff: usize = 1024;
            if payload_resp_len > 0 {
                zero_virt_bytes_snd(page_va.wrapping_add(doff as u64), payload_resp_len);
            }
            (false, 0u64, 0usize, doff)
        };

        let _cmd_guard = self.cmd_lock.lock();
        let mut bufs: Vec<(u64, u32, bool)> = Vec::with_capacity(3);
        bufs.push((crate::memory::v2p(page_va), req.len() as u32, false));
        bufs.push((crate::memory::v2p(page_va.wrapping_add(hdr_off as u64)), 4, true));
        if payload_resp_len > 0 {
            let dva = if has_extra { extra_va } else { page_va.wrapping_add(data_off as u64) };
            bufs.push((crate::memory::v2p(dva), payload_resp_len as u32, true));
        }

        let head = {
            let mut cg = self.ctrl.lock_irqsave_inv();
            let c = cg.borrow_mut();
            reap_snd_ctrl_queue(c);
            let sub = c.vq.submit(bufs.as_slice());
            let Some(id) = sub else {
                cg.unlock();
                crate::memory::free_pages(page_va, 0);
                if has_extra {
                    crate::memory::free_pages(extra_va, extra_ord);
                }
                return Err(ENOMEM);
            };
            c.inflight.insert(id, SndCtrlInflight {
                page_va,
                extra_va,
                extra_ord,
                has_extra,
                hdr_off,
                data_off,
                data_len: payload_resp_len,
            });
            cg.unlock();
            id
        };

        let total_deadline = crate::time::now_ns().saturating_add(5_000_000_000);
        let mut out_resp: Vec<u8> = Vec::new();
        let mut got_resp = false;
        let mut iter: usize = 0;
        while iter < 600
            invariant
                0 <= iter <= 600usize,
            decreases 600usize - iter,
        {
            let now = crate::time::now_ns();
            let n1 = now.saturating_add(10_000_000);
            let step = if n1 < total_deadline { n1 } else { total_deadline };
            let done = self.ctrl_wq.wait_until_deadline(
                || {
                    let mut cg = self.ctrl.lock_irqsave_inv();
                    let c = cg.borrow_mut();
                    reap_snd_ctrl_queue(c);
                    let res = c.completed.contains_key(&head);
                    cg.unlock();
                    res
                },
                Some(step),
                false,
            );
            if done {
                let mut cg = self.ctrl.lock_irqsave_inv();
                let c = cg.borrow_mut();
                reap_snd_ctrl_queue(c);
                let removed = c.completed.remove(&head);
                cg.unlock();
                if let Some(v) = removed {
                    out_resp = v;
                    got_resp = true;
                    break;
                }
            }
            if crate::time::now_ns() >= total_deadline {
                break;
            }
            iter += 1;
        }
        if !got_resp {
            let mut cg = self.ctrl.lock_irqsave_inv();
            let c = cg.borrow_mut();
            if let Some(v) = c.completed.remove(&head) {
                cg.unlock();
                out_resp = v;
            } else {
                c.abandoned.insert(head, true);
                cg.unlock();
                return Err(ETIMEDOUT);
            }
        }
        if out_resp.len() < 4 {
            return Err(EIO);
        }
        let code = snd_r32(out_resp.as_slice(), 0);
        if code != VIRTIO_SND_S_OK {
            return Err(virtio_status_to_errno(code));
        }
        Ok(out_resp)
    }

    pub fn pcm_cmd(&self, code: u32, stream_id: u32) -> Result<(), i32> {
        let req = encode_pcm_hdr(code, stream_id);
        let _ = self.ctrl_exec(&req, 0)?;
        Ok(())
    }
}

struct VirtioSndIrq;
exec static SND_IRQ: VirtioSndIrq = VirtioSndIrq;

impl crate::gic::IrqHandler for VirtioSndIrq {
    fn handle(&self) {
        let Some(snd) = get() else { return };
        if !snd.using_msix.load() && snd.t.ack_irq() == 0 {
            return;
        }
        if mmio_read8(snd.t.common.wrapping_add(0x14)) & 4 == 0 {
            return;
        }
        let ctrl_woke = {
            let mut cg = snd.ctrl.lock_irqsave_inv();
            let c = cg.borrow_mut();
            reap_snd_ctrl_queue(c);
            let any = !c.completed.is_empty();
            cg.unlock();
            any
        };
        if ctrl_woke {
            snd.ctrl_wq.wake_all();
        }
        {
            let mut eg = snd.event.lock_irqsave_inv();
            let ev = eg.borrow_mut();
            let used = ev.vq.poll();
            let mut ui: usize = 0;
            while ui < used.len()
                invariant
                    0 <= ui <= used@.len(),
                    ev.vq.spec_wf(),
                decreases used@.len() - ui,
            {
                if let Some(slot) = ev.inflight.remove(&used[ui].0) {
                    if slot < 8 {
                        post_event_slot(ev, slot);
                    }
                }
                ui += 1;
            }
            eg.unlock();
        }
        let pb_sid = snd.playback.stream_id.load();
        let pb_woke = {
            let mut rg = snd.playback.rt.lock_irqsave_inv();
            let w = reap_stream_vq(pb_sid, false, rg.borrow_mut());
            rg.unlock();
            w
        };
        if pb_woke {
            snd.playback.wq.wake_all();
        }
        let cap_woke = if snd.capture.enabled.load() {
            let cap_sid = snd.capture.stream_id.load();
            let mut rg = snd.capture.rt.lock_irqsave_inv();
            let w = reap_stream_vq(cap_sid, true, rg.borrow_mut());
            rg.unlock();
            w
        } else {
            false
        };
        if cap_woke {
            snd.capture.wq.wake_all();
        }
        if pb_woke || cap_woke {
            global_poll_hub().notify();
        }
    }
}

fn fill_pcm_info_buf(buf: &mut [u8], is_capture: bool, caps: VirtioPcmInfo)
    requires
        old(buf)@.len() >= PCM_INFO_SIZE,
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let _ = caps;
    snd_w32(buf, 0, 0);
    snd_w32(buf, 4, 0);
    snd_w32(
        buf,
        8,
        if is_capture { SNDRV_PCM_STREAM_CAPTURE as u32 } else { SNDRV_PCM_STREAM_PLAYBACK as u32 },
    );
    snd_w32(buf, 12, 0);
    snd_w_cstr(buf, 16, 64, b"virtio-pcm-0");
    snd_w_cstr(buf, 80, 80, b"VirtIO PCM 0");
    snd_w_cstr(buf, 160, 32, b"subdevice #0");
    snd_w32(buf, 192, 0);
    snd_w32(buf, 196, 0);
    snd_w32(buf, 200, 1);
    snd_w32(buf, 204, 1);
}

fn fill_pcm_sync_ptr_buf(
    buf: &mut [u8],
    ring: PcmRingState,
    state_override: Option<u32>,
    now_ns: u64,
    trig_ns: u64,
)
    requires
        old(buf)@.len() >= PCM_SYNC_PTR_SIZE,
        ring.spec_wf(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let _ = trig_ns;
    let st = match state_override {
        Some(v) => v,
        None => ring.state,
    };
    let hw_u = ring.hw_ptr % ring.boundary;
    let appl_u = ring.appl_ptr % ring.boundary;
    let sec = (now_ns / 1_000_000_000u64) as u64;
    let nsec = (now_ns % 1_000_000_000u64) as u64;
    snd_w32(buf, 8, st);
    snd_w32(buf, 12, 0);
    snd_w64(buf, 16, hw_u);
    snd_w64(buf, 24, sec);
    snd_w64(buf, 32, nsec);
    snd_w32(buf, 40, st);
    snd_w32(buf, 44, 0);
    snd_w64(buf, 48, sec);
    snd_w64(buf, 56, nsec);
    snd_w64(buf, 72, appl_u);
    snd_w64(buf, 80, ring.avail_min);
}

fn fill_pcm_status_buf(
    buf: &mut [u8],
    ring: PcmRingState,
    is_capture: bool,
    now_ns: u64,
    trig_ns: u64,
)
    requires
        old(buf)@.len() >= PCM_STATUS_SIZE,
        ring.spec_wf(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let hw_u = ring.hw_ptr % ring.boundary;
    let appl_u = ring.appl_ptr % ring.boundary;
    let avail = if is_capture { ring.capture_avail() } else { ring.playback_avail() };
    let delay: u64 = if is_capture {
        avail
    } else {
        ring.appl_ptr.saturating_sub(ring.hw_ptr)
    };
    let nsec_now = now_ns % 1_000_000_000u64;
    let sec_now = now_ns / 1_000_000_000u64;
    let nsec_tr = trig_ns % 1_000_000_000u64;
    let sec_tr = trig_ns / 1_000_000_000u64;

    snd_w32(buf, 0, ring.state);
    snd_w32(buf, 4, 0);
    snd_w64(buf, 8, sec_tr);
    snd_w64(buf, 16, nsec_tr);
    snd_w64(buf, 24, sec_now);
    snd_w64(buf, 32, nsec_now);
    snd_w64(buf, 40, appl_u);
    snd_w64(buf, 48, hw_u);
    snd_w64(buf, 56, delay);
    snd_w64(buf, 64, avail);
    snd_w64(buf, 72, ring.buffer_frames);
    snd_w64(buf, 80, 0);
    snd_w32(buf, 88, ring.state);
    snd_w32(buf, 92, 0);
    snd_w64(buf, 96, sec_now);
    snd_w64(buf, 104, nsec_now);
    snd_w64(buf, 112, sec_now);
    snd_w64(buf, 120, nsec_now);
}

pub struct SndPcmFile {
    pub file_id: u32,
    pub is_capture: bool,
    pub nonblock: AtomicBoolCell,
    pub snd: Arc<VirtioSnd>,
    pub stream: Arc<SndStream>,
}

struct SndPcmHandle(Shared<SndPcmFile>);

impl SndPcmFile {
    fn is_owner_or_claim(&self, rt: &mut SndStreamRt, claim: bool) -> bool
        requires
            old(rt).vq.spec_wf(),
            old(rt).ring.is_some() ==> old(rt).ring.unwrap().spec_wf(),
        ensures
            final(rt).vq.spec_wf(),
            final(rt).ring.is_some() ==> final(rt).ring.unwrap().spec_wf(),
    {
        if rt.owner_id == 0 {
            if claim {
                rt.owner_id = self.file_id;
                true
            } else {
                false
            }
        } else {
            rt.owner_id == self.file_id
        }
    }

    fn stop_and_free_hw_locked(&self, release_virtio: bool) {
        let sid = self.stream.stream_id.load();
        let (was_started, was_prepared) = {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            let r = (rt.virtio_started, rt.virtio_prepared);
            rg.unlock();
            r
        };
        if was_started {
            let _ = self.snd.pcm_cmd(VIRTIO_SND_R_PCM_STOP, sid);
            let dl = crate::time::now_ns().saturating_add(300_000_000);
            let _ = self.stream.wq.wait_until_deadline(
                || {
                    let mut rg = self.stream.rt.lock_irqsave_inv();
                    let rt = rg.borrow_mut();
                    let _ = reap_stream_vq(sid, self.is_capture, rt);
                    let empty = rt.inflight.is_empty();
                    rg.unlock();
                    empty
                },
                Some(dl),
                false,
            );
        }
        if release_virtio && was_prepared {
            let _ = self.snd.pcm_cmd(VIRTIO_SND_R_PCM_RELEASE, sid);
        }

        let (old_pages, old_status, old_control, mut old_slots) = {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            let _ = reap_stream_vq(sid, self.is_capture, rt);
            rt.virtio_started = false;
            if release_virtio {
                rt.virtio_prepared = false;
                rt.ring = None;
                rt.owner_id = 0;
                rt.free_slots.clear();
                rt.inflight.clear();
                let p = rt.pages.take();
                let sp = rt.status_page.take();
                let cp = rt.control_page.take();
                let sl = vfs::vops::mem_replace(&mut rt.dma_slots, Vec::new());
                rg.unlock();
                (p, sp, cp, sl)
            } else {
                if let Some(mut r) = rt.ring {
                    r.reset_ptrs(SNDRV_PCM_STATE_SETUP);
                    rt.ring = Some(r);
                }
                sync_mmap_status_and_control(rt, crate::time::now_ns(), true);
                rg.unlock();
                (None, None, None, Vec::new())
            }
        };
        free_dma_slots_vec(&mut old_slots);
        vfs::vops::drop_val(old_pages);
        vfs::vops::drop_val(old_status);
        vfs::vops::drop_val(old_control);
        self.stream.wq.wake_all();
        global_poll_hub().notify();
    }

    fn ensure_prepared_locked(&self) -> Result<(), i32> {
        let sid = self.stream.stream_id.load();
        let params = {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            if rt.owner_id != self.file_id {
                rg.unlock();
                return Err(EBADFD_ERR);
            }
            if rt.ring.is_none() {
                rg.unlock();
                return Err(EINVAL);
            }
            if rt.virtio_started {
                rg.unlock();
                return Err(EBUSY);
            }
            let p = rt.params;
            rg.unlock();
            p
        };
        let sp = encode_pcm_set_params(
            sid,
            params.buffer_bytes,
            params.period_bytes,
            0,
            params.channels as u8,
            params.virtio_format,
            params.virtio_rate,
        );
        self.snd.ctrl_exec(&sp, 0)?;
        self.snd.pcm_cmd(VIRTIO_SND_R_PCM_PREPARE, sid)?;
        {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            if rt.owner_id == self.file_id {
                rt.virtio_prepared = true;
                rt.virtio_started = false;
                rt.xrun_seen = false;
                if let Some(mut r) = rt.ring {
                    r.reset_ptrs(SNDRV_PCM_STATE_PREPARED);
                    rt.ring = Some(r);
                }
                sync_mmap_status_and_control(rt, crate::time::now_ns(), true);
            }
            rg.unlock();
        }
        global_poll_hub().notify();
        Ok(())
    }

    fn start_stream_locked(&self) -> Result<(), i32> {
        let sid = self.stream.stream_id.load();
        let need_start = {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            if rt.owner_id != self.file_id {
                rg.unlock();
                return Err(EBADFD_ERR);
            }
            let st = match rt.ring {
                Some(r) => r.state,
                None => {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                }
            };
            if st == SNDRV_PCM_STATE_RUNNING {
                rg.unlock();
                return Ok(());
            }
            if st != SNDRV_PCM_STATE_PREPARED {
                rg.unlock();
                return Err(EBADFD_ERR);
            }
            let started = rt.virtio_started;
            rg.unlock();
            !started
        };
        if need_start {
            self.snd.pcm_cmd(VIRTIO_SND_R_PCM_START, sid)?;
        }
        let now = crate::time::now_ns();
        {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            if rt.owner_id == self.file_id {
                rt.virtio_started = true;
                rt.trigger_ns = now;
                if let Some(mut r) = rt.ring {
                    r.state = SNDRV_PCM_STATE_RUNNING;
                    rt.ring = Some(r);
                }
                ingest_mmap_control(rt);
                if self.is_capture {
                    submit_ready_capture_periods(sid, rt);
                } else {
                    submit_ready_playback_periods(sid, rt);
                }
                sync_mmap_status_and_control(rt, now, false);
            }
            rg.unlock();
        }
        self.stream.wq.wake_all();
        global_poll_hub().notify();
        Ok(())
    }

    fn drain_playback(&self) -> Result<(), i32> {
        if self.is_capture {
            let _cg = self.stream.ctl_lock.lock();
            self.stop_and_free_hw_locked(false);
            return Ok(());
        }
        let _cg = self.stream.ctl_lock.lock();
        let sid = self.stream.stream_id.load();
        let should_start = {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            if rt.owner_id != self.file_id {
                rg.unlock();
                return Err(EBADFD_ERR);
            }
            ingest_mmap_control(rt);
            let Some(mut ring) = rt.ring else {
                rg.unlock();
                return Ok(());
            };
            let has_data = ring.appl_ptr > ring.submitted_ptr
                || !rt.inflight.is_empty()
                || ring.in_flight_periods() > 0;
            if !has_data {
                rg.unlock();
                return Ok(());
            }
            let rem = ring.appl_ptr % ring.period_frames;
            if rem != 0 {
                let pad_frames = ring.period_frames - rem;
                proof {
                    ring.lemma_ring_bounds();
                    assert((pad_frames as int) * (ring.frame_bytes as int) <= (ring.period_frames as int) * (ring.frame_bytes as int)) by (nonlinear_arith)
                        requires pad_frames < ring.period_frames;
                }
                let buffer_bytes = (ring.buffer_frames as usize) * (ring.frame_bytes as usize);
                let pad_bytes = (pad_frames as usize) * (ring.frame_bytes as usize);
                let byte_off = ring.ring_byte_offset(ring.appl_ptr);
                if let Some(ref pages) = rt.pages {
                    zero_ring_range(pages.as_slice(), byte_off, buffer_bytes, pad_bytes);
                }
                ring.appl_ptr = ring.appl_ptr.saturating_add(pad_frames);
            }
            ring.state = SNDRV_PCM_STATE_DRAINING;
            rt.ring = Some(ring);
            sync_mmap_status_and_control(rt, crate::time::now_ns(), false);
            let ns = !rt.virtio_started;
            rg.unlock();
            ns
        };
        if should_start {
            self.snd.pcm_cmd(VIRTIO_SND_R_PCM_START, sid)?;
            let now = crate::time::now_ns();
            let mut rg = self.stream.rt.lock_irqsave_inv();
            let rt = rg.borrow_mut();
            rt.virtio_started = true;
            rt.trigger_ns = now;
            rg.unlock();
        }
        {
            let mut rg = self.stream.rt.lock_irqsave_inv();
            submit_ready_playback_periods(sid, rg.borrow_mut());
            rg.unlock();
        }
        let dl = crate::time::now_ns().saturating_add(5_000_000_000);
        let mut iter: usize = 0;
        while iter < 600
            invariant
                0 <= iter <= 600usize,
            decreases 600usize - iter,
        {
            let finished = self.stream.wq.wait_until_deadline(
                || {
                    let mut rg = self.stream.rt.lock_irqsave_inv();
                    let rt = rg.borrow_mut();
                    let _ = reap_stream_vq(sid, false, rt);
                    let more = match rt.ring {
                        Some(r) => r.can_submit_period(),
                        None => false,
                    };
                    let done = rt.inflight.is_empty() && !more;
                    rg.unlock();
                    done
                },
                Some(dl),
                true,
            );
            if finished || crate::time::now_ns() >= dl || crate::signal::pending_for_current() {
                break;
            }
            iter += 1;
        }
        self.stop_and_free_hw_locked(false);
        if crate::signal::pending_for_current() {
            Err(crate::signal::ERESTARTSYS)
        } else {
            Ok(())
        }
    }

    fn writei_frames(&self, arg: u64, nonblock: bool) -> Result<i64, i32> {
        if self.is_capture {
            return Err(EINVAL);
        }
        let mut xfer = [0u8; PCM_XFERI_SIZE];
        copy_from_user(&mut xfer, arg).map_err(|_| EFAULT)?;
        let user_buf = snd_r64(&xfer, 8);
        let total_frames = snd_r64(&xfer, 16);
        if total_frames == 0 {
            let zero_res = 0i64;
            write_val(arg, &zero_res).map_err(|_| EFAULT)?;
            return Ok(0);
        }

        let sid = self.stream.stream_id.load();
        let mut written: u64 = 0;
        let mut tmp: Vec<u8> = Vec::new();
        let max_iter = total_frames.saturating_add(1024);
        let mut iter: u64 = 0;
        while written < total_frames && iter < max_iter
            invariant
                0 <= iter <= max_iter,
                written <= total_frames,
            decreases max_iter - iter,
        {
            iter += 1;
            let (avail_opt, fbytes, bbytes, pages_opt) = {
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                let _ = reap_stream_vq(sid, false, rt);
                if rt.owner_id != self.file_id {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                }
                let Some(ring) = rt.ring else {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                };
                if ring.state == SNDRV_PCM_STATE_XRUN {
                    rg.unlock();
                    return Err(EPIPE);
                }
                if ring.state != SNDRV_PCM_STATE_PREPARED && ring.state != SNDRV_PCM_STATE_RUNNING {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                }
                let av = ring.playback_avail();
                let fb = ring.frame_bytes;
                let bb = (ring.buffer_frames as usize) * (ring.frame_bytes as usize);
                let p = rt.pages.clone();
                rg.unlock();
                (av, fb, bb, p)
            };

            if avail_opt == 0 {
                if nonblock {
                    if written > 0 {
                        break;
                    }
                    return Err(EAGAIN);
                }
                let dl = crate::time::now_ns().saturating_add(2_000_000_000);
                let ready = self.stream.wq.wait_until_deadline(
                    || {
                        let mut rg = self.stream.rt.lock_irqsave_inv();
                        let rt = rg.borrow_mut();
                        let _ = reap_stream_vq(sid, false, rt);
                        let av = match rt.ring {
                            Some(r) => r.playback_avail() > 0,
                            None => true,
                        };
                        rg.unlock();
                        av
                    },
                    Some(dl),
                    true,
                );
                if !ready && crate::signal::pending_for_current() {
                    if written > 0 {
                        break;
                    }
                    return Err(crate::signal::ERESTARTSYS);
                }
                continue;
            }

            let Some(pages) = pages_opt else { return Err(EBADFD_ERR); };
            let rem = total_frames - written;
            let mut take = if rem < avail_opt { rem } else { avail_opt };
            if take > 4096 { take = 4096; }
            let chunk_bytes = (take as usize).saturating_mul(fbytes as usize);
            if chunk_bytes == 0 || chunk_bytes > VIRTIO_SND_MAX_BUFFER_BYTES as usize {
                return Err(EINVAL);
            }
            if tmp.len() < chunk_bytes {
                tmp = vfs::vops::vec_zeroed(chunk_bytes);
            }
            let src_ptr = user_buf.wrapping_add(written.saturating_mul(fbytes as u64));
            if copy_from_user(&mut tmp.as_mut_slice()[..chunk_bytes], src_ptr).is_err() {
                return Err(EFAULT);
            }

            let need_auto_start = {
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                if rt.owner_id != self.file_id {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                }
                let Some(mut ring) = rt.ring else {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                };
                let boff = ring.ring_byte_offset(ring.appl_ptr);
                copy_buf_to_ring(pages.as_slice(), boff, bbytes, &tmp.as_slice()[..chunk_bytes]);
                ring.appl_ptr = ring.appl_ptr.saturating_add(take);
                let st_auto = ring.state == SNDRV_PCM_STATE_PREPARED && ring.appl_ptr >= ring.start_threshold;
                rt.ring = Some(ring);
                if !st_auto {
                    submit_ready_playback_periods(sid, rt);
                }
                rg.unlock();
                st_auto
            };
            written = written.saturating_add(take);
            if need_auto_start {
                let _cg = self.stream.ctl_lock.lock();
                self.start_stream_locked()?;
            }
        }

        let res_frames = written as i64;
        write_val(arg, &res_frames).map_err(|_| EFAULT)?;
        Ok(0)
    }

    fn readi_frames(&self, arg: u64, nonblock: bool) -> Result<i64, i32> {
        if !self.is_capture {
            return Err(EINVAL);
        }
        let mut xfer = [0u8; PCM_XFERI_SIZE];
        copy_from_user(&mut xfer, arg).map_err(|_| EFAULT)?;
        let user_buf = snd_r64(&xfer, 8);
        let total_frames = snd_r64(&xfer, 16);
        if total_frames == 0 {
            let zero_res = 0i64;
            write_val(arg, &zero_res).map_err(|_| EFAULT)?;
            return Ok(0);
        }

        let sid = self.stream.stream_id.load();
        let mut got: u64 = 0;
        let mut tmp: Vec<u8> = Vec::new();
        let max_iter = total_frames.saturating_add(1024);
        let mut iter: u64 = 0;
        while got < total_frames && iter < max_iter
            invariant
                0 <= iter <= max_iter,
                got <= total_frames,
            decreases max_iter - iter,
        {
            iter += 1;
            let (avail_opt, fbytes, bbytes, pages_opt) = {
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                let _ = reap_stream_vq(sid, true, rt);
                if rt.owner_id != self.file_id {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                }
                let Some(ring) = rt.ring else {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                };
                let av = ring.capture_avail();
                let fb = ring.frame_bytes;
                let bb = (ring.buffer_frames as usize) * (ring.frame_bytes as usize);
                let p = rt.pages.clone();
                rg.unlock();
                (av, fb, bb, p)
            };

            if avail_opt == 0 {
                if nonblock {
                    if got > 0 { break; }
                    return Err(EAGAIN);
                }
                let dl = crate::time::now_ns().saturating_add(2_000_000_000);
                let _ = self.stream.wq.wait_until_deadline(
                    || {
                        let mut rg = self.stream.rt.lock_irqsave_inv();
                        let rt = rg.borrow_mut();
                        let _ = reap_stream_vq(sid, true, rt);
                        let av = match rt.ring {
                            Some(r) => r.capture_avail() > 0,
                            None => true,
                        };
                        rg.unlock();
                        av
                    },
                    Some(dl),
                    true,
                );
                if crate::signal::pending_for_current() {
                    if got > 0 { break; }
                    return Err(crate::signal::ERESTARTSYS);
                }
                continue;
            }

            let Some(pages) = pages_opt else { return Err(EBADFD_ERR); };
            let rem = total_frames - got;
            let mut take = if rem < avail_opt { rem } else { avail_opt };
            if take > 4096 { take = 4096; }
            let chunk_bytes = (take as usize).saturating_mul(fbytes as usize);
            if chunk_bytes == 0 || chunk_bytes > VIRTIO_SND_MAX_BUFFER_BYTES as usize {
                return Err(EINVAL);
            }
            if tmp.len() < chunk_bytes {
                tmp = vfs::vops::vec_zeroed(chunk_bytes);
            }
            {
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                if let Some(mut ring) = rt.ring {
                    let boff = ring.ring_byte_offset(ring.appl_ptr);
                    copy_ring_to_buf(pages.as_slice(), boff, bbytes, &mut tmp.as_mut_slice()[..chunk_bytes]);
                    ring.appl_ptr = ring.appl_ptr.saturating_add(take);
                    rt.ring = Some(ring);
                }
                submit_ready_capture_periods(sid, rt);
                rg.unlock();
            }
            let dst_ptr = user_buf.wrapping_add(got.saturating_mul(fbytes as u64));
            if copy_to_user(dst_ptr, &tmp.as_slice()[..chunk_bytes]).is_err() {
                return Err(EFAULT);
            }
            got = got.saturating_add(take);
        }

        let res_frames = got as i64;
        write_val(arg, &res_frames).map_err(|_| EFAULT)?;
        Ok(0)
    }

    fn close_inner(&self) {
        let is_owner = {
            let rg = self.stream.rt.lock_irqsave_inv();
            let own = rg.borrow().owner_id == self.file_id;
            rg.unlock();
            own
        };
        if is_owner {
            let _cg = self.stream.ctl_lock.lock();
            self.stop_and_free_hw_locked(true);
        }
        let key = self.file_id as usize;
        let _ = SND_PCM_FILES.lock().remove(&key);
    }

    fn poll_inner(&self) -> u16 {
        let sid = self.stream.stream_id.load();
        let mut rg = self.stream.rt.lock_irqsave_inv();
        let rt = rg.borrow_mut();
        let _ = reap_stream_vq(sid, self.is_capture, rt);
        ingest_mmap_control(rt);
        if !self.is_capture && rt.virtio_started {
            submit_ready_playback_periods(sid, rt);
        }
        sync_mmap_status_and_control(rt, crate::time::now_ns(), false);
        let mask = if let Some(ring) = rt.ring {
            if ring.state == SNDRV_PCM_STATE_XRUN {
                POLLERR
            } else if self.is_capture {
                if ring.state == SNDRV_PCM_STATE_RUNNING && ring.capture_avail() >= ring.avail_min {
                    POLLIN | POLLRDNORM
                } else {
                    0
                }
            } else if ring.state == SNDRV_PCM_STATE_RUNNING {
                if ring.playback_avail() >= ring.avail_min { POLLOUT | POLLWRNORM } else { 0 }
            } else if ring.state == SNDRV_PCM_STATE_PREPARED {
                POLLOUT | POLLWRNORM
            } else {
                0
            }
        } else {
            if self.is_capture { 0 } else { POLLOUT | POLLWRNORM }
        };
        rg.unlock();
        mask
    }

    fn ioctl_inner(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        let sid = self.stream.stream_id.load();
        match cmd {
            SNDRV_PCM_IOCTL_PVERSION => {
                write_val(arg, &SNDRV_PCM_VERSION).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_USER_PVERSION => {
                let _v: u32 = read_val(arg).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_TSTAMP => {
                let m: i32 = read_val(arg).map_err(|_| EFAULT)?;
                let mut rg = self.stream.rt.lock_irqsave_inv();
                rg.borrow_mut().tstamp_mode = m;
                rg.unlock();
                Ok(0)
            }
            SNDRV_PCM_IOCTL_TTSTAMP => {
                let tt: u32 = read_val(arg).map_err(|_| EFAULT)?;
                let mut rg = self.stream.rt.lock_irqsave_inv();
                rg.borrow_mut().tstamp_type = tt;
                rg.unlock();
                Ok(0)
            }
            SNDRV_PCM_IOCTL_INFO => {
                let caps = *self.stream.caps.lock_irqsave();
                let mut buf = [0u8; PCM_INFO_SIZE];
                fill_pcm_info_buf(&mut buf, self.is_capture, caps);
                copy_to_user(arg, &buf).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_HW_REFINE => {
                let mut buf = vfs::vops::vec_zeroed(PCM_HW_PARAMS_SIZE);
                copy_from_user(buf.as_mut_slice(), arg).map_err(|_| EFAULT)?;
                let caps = *self.stream.caps.lock_irqsave();
                let _ = refine_hw_params(buf.as_mut_slice(), &caps, false)?;
                copy_to_user(arg, buf.as_slice()).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_HW_PARAMS => {
                let mut buf = vfs::vops::vec_zeroed(PCM_HW_PARAMS_SIZE);
                copy_from_user(buf.as_mut_slice(), arg).map_err(|_| EFAULT)?;
                let caps = *self.stream.caps.lock_irqsave();
                let chosen = refine_hw_params(buf.as_mut_slice(), &caps, true)?;
                let Some(ring) = PcmRingState::new(&chosen) else { return Err(EINVAL); };

                let _cg = self.stream.ctl_lock.lock();
                {
                    let mut rg = self.stream.rt.lock_irqsave_inv();
                    let ok = self.is_owner_or_claim(rg.borrow_mut(), true);
                    rg.unlock();
                    if !ok {
                        return Err(EBUSY);
                    }
                }
                self.stop_and_free_hw_locked(true);
                {
                    let mut rg = self.stream.rt.lock_irqsave_inv();
                    let ok = self.is_owner_or_claim(rg.borrow_mut(), true);
                    rg.unlock();
                    if !ok {
                        return Err(EBUSY);
                    }
                }

                let npages = ((chosen.buffer_bytes as usize) + 4095) / 4096;
                let mut pages_vec: Vec<Shared<Frame>> = Vec::with_capacity(npages);
                let mut pi: usize = 0;
                while pi < npages
                    invariant 0 <= pi <= npages,
                    decreases npages - pi,
                {
                    let Some(fr) = Frame::new_zeroed() else { return Err(ENOMEM); };
                    pages_vec.push(Shared::new(fr));
                    pi += 1;
                }
                let pages = Arc::new(pages_vec);
                let Some(st_fr) = Frame::new_zeroed() else { return Err(ENOMEM); };
                let Some(ct_fr) = Frame::new_zeroed() else { return Err(ENOMEM); };
                let mut sp_vec: Vec<Shared<Frame>> = Vec::with_capacity(1);
                sp_vec.push(Shared::new(st_fr));
                let mut cp_vec: Vec<Shared<Frame>> = Vec::with_capacity(1);
                cp_vec.push(Shared::new(ct_fr));
                let status_page = Arc::new(sp_vec);
                let control_page = Arc::new(cp_vec);
                let nslots = chosen.periods as usize;
                let mut slots = alloc_dma_slots(nslots, chosen.period_bytes as usize);
                if slots.len() < nslots {
                    free_dma_slots_vec(&mut slots);
                    return Err(ENOMEM);
                }
                let mut free_q: Vec<usize> = Vec::with_capacity(nslots);
                let mut si: usize = 0;
                while si < nslots
                    invariant 0 <= si <= nslots,
                    decreases nslots - si,
                {
                    free_q.push(si);
                    si += 1;
                }
                let file_id = self.file_id;
                {
                    let mut rg = self.stream.rt.lock_irqsave_inv();
                    let rt = rg.borrow_mut();
                    rt.owner_id = file_id;
                    rt.params = chosen;
                    rt.ring = Some(ring);
                    rt.pages = Some(pages);
                    rt.status_page = Some(status_page);
                    rt.control_page = Some(control_page);
                    rt.dma_slots = slots;
                    rt.free_slots = free_q;
                    rt.inflight.clear();
                    rt.virtio_prepared = false;
                    rt.virtio_started = false;
                    rt.xrun_seen = false;
                    sync_mmap_status_and_control(rt, crate::time::now_ns(), true);
                    rg.unlock();
                }
                copy_to_user(arg, buf.as_slice()).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_HW_FREE => {
                let _cg = self.stream.ctl_lock.lock();
                let is_owner = {
                    let rg = self.stream.rt.lock_irqsave_inv();
                    let own = rg.borrow().owner_id == self.file_id;
                    rg.unlock();
                    own
                };
                if is_owner {
                    self.stop_and_free_hw_locked(true);
                }
                Ok(0)
            }
            SNDRV_PCM_IOCTL_SW_PARAMS => {
                let mut sw = [0u8; PCM_SW_PARAMS_SIZE];
                copy_from_user(&mut sw, arg).map_err(|_| EFAULT)?;
                let avail_min_raw = snd_r64(&sw, 16);
                let start_th_raw = snd_r64(&sw, 32);
                let stop_th_raw = snd_r64(&sw, 40);
                let boundary_out: u64 = {
                    let mut rg = self.stream.rt.lock_irqsave_inv();
                    let rt = rg.borrow_mut();
                    if rt.owner_id != self.file_id {
                        rg.unlock();
                        return Err(EBADFD_ERR);
                    }
                    let Some(mut ring) = rt.ring else {
                        rg.unlock();
                        return Err(EBADFD_ERR);
                    };
                    ring.avail_min = if avail_min_raw == 0 {
                        1
                    } else if avail_min_raw > ring.buffer_frames {
                        ring.buffer_frames
                    } else {
                        avail_min_raw
                    };
                    ring.start_threshold = if start_th_raw == 0 { 1 } else { start_th_raw };
                    ring.stop_threshold = if stop_th_raw == 0 { ring.buffer_frames } else { stop_th_raw };
                    let b = ring.boundary;
                    rt.ring = Some(ring);
                    sync_mmap_status_and_control(rt, crate::time::now_ns(), true);
                    rg.unlock();
                    b
                };
                snd_w64(&mut sw, 64, boundary_out);
                copy_to_user(arg, &sw).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_CHANNEL_INFO => {
                let mut ci = [0u8; PCM_CHANNEL_INFO_SIZE];
                copy_from_user(&mut ci, arg).map_err(|_| EFAULT)?;
                let ch_idx = snd_r32(&ci, 0);
                let (sbits, fbits, nch) = {
                    let rg = self.stream.rt.lock_irqsave_inv();
                    let p = rg.borrow().params;
                    rg.unlock();
                    (p.sample_bits, p.frame_bits, p.channels)
                };
                if ch_idx >= nch {
                    return Err(EINVAL);
                }
                snd_w64(&mut ci, 8, 0);
                snd_w32(&mut ci, 16, ch_idx.saturating_mul(sbits));
                snd_w32(&mut ci, 20, fbits);
                copy_to_user(arg, &ci).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_PREPARE => {
                let _cg = self.stream.ctl_lock.lock();
                self.ensure_prepared_locked()?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_RESET => {
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                if rt.owner_id != self.file_id {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                }
                if let Some(mut r) = rt.ring {
                    let st = r.state;
                    r.reset_ptrs(st);
                    rt.ring = Some(r);
                }
                sync_mmap_status_and_control(rt, crate::time::now_ns(), true);
                rg.unlock();
                Ok(0)
            }
            SNDRV_PCM_IOCTL_START => {
                let _cg = self.stream.ctl_lock.lock();
                self.start_stream_locked()?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_DROP => {
                let _cg = self.stream.ctl_lock.lock();
                let own = {
                    let rg = self.stream.rt.lock_irqsave_inv();
                    let ok = rg.borrow().owner_id == self.file_id;
                    rg.unlock();
                    ok
                };
                if own {
                    self.stop_and_free_hw_locked(false);
                }
                Ok(0)
            }
            SNDRV_PCM_IOCTL_DRAIN => {
                self.drain_playback()?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_PAUSE => {
                let enable: i32 = read_val(arg).map_err(|_| EFAULT)?;
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                if rt.owner_id == self.file_id {
                    if let Some(mut r) = rt.ring {
                        r.state = if enable != 0 { SNDRV_PCM_STATE_PAUSED } else { SNDRV_PCM_STATE_RUNNING };
                        rt.ring = Some(r);
                    }
                    sync_mmap_status_and_control(rt, crate::time::now_ns(), false);
                }
                rg.unlock();
                Ok(0)
            }
            SNDRV_PCM_IOCTL_RESUME => {
                let _cg = self.stream.ctl_lock.lock();
                self.start_stream_locked()?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_HWSYNC => {
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                let _ = reap_stream_vq(sid, self.is_capture, rt);
                ingest_mmap_control(rt);
                if !self.is_capture && rt.virtio_started {
                    submit_ready_playback_periods(sid, rt);
                }
                sync_mmap_status_and_control(rt, crate::time::now_ns(), false);
                rg.unlock();
                Ok(0)
            }
            SNDRV_PCM_IOCTL_DELAY => {
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                let _ = reap_stream_vq(sid, self.is_capture, rt);
                ingest_mmap_control(rt);
                if !self.is_capture && rt.virtio_started {
                    submit_ready_playback_periods(sid, rt);
                }
                sync_mmap_status_and_control(rt, crate::time::now_ns(), false);
                let delay: i64 = match rt.ring {
                    Some(r) => {
                        let d_u64 = if self.is_capture {
                            r.capture_avail()
                        } else {
                            r.appl_ptr.saturating_sub(r.hw_ptr)
                        };
                        if d_u64 <= (i64::MAX as u64) { d_u64 as i64 } else { i64::MAX }
                    }
                    None => 0,
                };
                rg.unlock();
                write_val(arg, &delay).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_REWIND | SNDRV_PCM_IOCTL_FORWARD => {
                let frames: u64 = read_val(arg).map_err(|_| EFAULT)?;
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                if rt.owner_id != self.file_id {
                    rg.unlock();
                    return Err(EBADFD_ERR);
                }
                if let Some(mut r) = rt.ring {
                    if cmd == SNDRV_PCM_IOCTL_REWIND {
                        r.appl_ptr = r.appl_ptr.saturating_sub(frames);
                    } else {
                        r.appl_ptr = r.appl_ptr.saturating_add(frames);
                    }
                    rt.ring = Some(r);
                }
                sync_mmap_status_and_control(rt, crate::time::now_ns(), true);
                rg.unlock();
                Ok(0)
            }
            SNDRV_PCM_IOCTL_XRUN => Ok(0),
            SNDRV_PCM_IOCTL_STATUS | SNDRV_PCM_IOCTL_STATUS_EXT => {
                let now = crate::time::now_ns();
                let mut sb = [0u8; PCM_STATUS_SIZE];
                let mut rg = self.stream.rt.lock_irqsave_inv();
                let rt = rg.borrow_mut();
                let _ = reap_stream_vq(sid, self.is_capture, rt);
                ingest_mmap_control(rt);
                if !self.is_capture && rt.virtio_started {
                    submit_ready_playback_periods(sid, rt);
                }
                sync_mmap_status_and_control(rt, now, false);
                if let Some(r) = rt.ring {
                    fill_pcm_status_buf(&mut sb, r, self.is_capture, now, rt.trigger_ns);
                }
                rg.unlock();
                copy_to_user(arg, &sb).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_SYNC_PTR => {
                let mut sp = [0u8; PCM_SYNC_PTR_SIZE];
                copy_from_user(&mut sp, arg).map_err(|_| EFAULT)?;
                let flags = snd_r32(&sp, 0);
                let user_appl = snd_r64(&sp, 72);
                let user_avail_min = snd_r64(&sp, 80);
                let now = crate::time::now_ns();

                let (ring_opt, trig_ns, need_auto_start) = {
                    let mut rg = self.stream.rt.lock_irqsave_inv();
                    let rt = rg.borrow_mut();
                    let _ = reap_stream_vq(sid, self.is_capture, rt);
                    if (flags & SNDRV_PCM_SYNC_PTR_APPL) != 0 {
                        ingest_mmap_control(rt);
                    }
                    let res = if let Some(mut r) = rt.ring {
                        if (flags & SNDRV_PCM_SYNC_PTR_APPL) == 0 {
                            r.appl_ptr = sync_user_appl_ptr(r.appl_ptr, user_appl, r.boundary);
                        }
                        if (flags & SNDRV_PCM_SYNC_PTR_AVAIL_MIN) == 0 && user_avail_min > 0 {
                            r.avail_min = if user_avail_min > r.buffer_frames {
                                r.buffer_frames
                            } else {
                                user_avail_min
                            };
                        }
                        let auto = !self.is_capture
                            && r.state == SNDRV_PCM_STATE_PREPARED
                            && r.appl_ptr >= r.start_threshold
                            && rt.owner_id == self.file_id;
                        rt.ring = Some(r);
                        if !auto && !self.is_capture {
                            submit_ready_playback_periods(sid, rt);
                        }
                        let write_ctrl = (flags & SNDRV_PCM_SYNC_PTR_APPL) == 0
                            || (flags & SNDRV_PCM_SYNC_PTR_AVAIL_MIN) == 0;
                        sync_mmap_status_and_control(rt, now, write_ctrl);
                        (Some(r), rt.trigger_ns, auto)
                    } else {
                        (None, rt.trigger_ns, false)
                    };
                    rg.unlock();
                    res
                };

                if need_auto_start {
                    let _cg = self.stream.ctl_lock.lock();
                    let _ = self.start_stream_locked();
                }

                if let Some(r) = ring_opt {
                    let st_ov = if need_auto_start { Some(SNDRV_PCM_STATE_RUNNING) } else { None };
                    fill_pcm_sync_ptr_buf(&mut sp, r, st_ov, now, trig_ns);
                }
                copy_to_user(arg, &sp).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_PCM_IOCTL_WRITEI_FRAMES => {
                self.writei_frames(arg, self.nonblock.load())
            }
            SNDRV_PCM_IOCTL_READI_FRAMES => {
                self.readi_frames(arg, self.nonblock.load())
            }
            _ => Err(ENOTTY),
        }
    }
}

impl CharDevice for SndPcmHandle {
    fn close(&self) { self.0.close_inner(); }
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn poll(&self) -> u16 { self.0.poll_inner() }
    fn dev_id(&self) -> Option<u64> { Some(SND_DEV_ID_TAG | (self.0.file_id as u64)) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> { self.0.ioctl_inner(cmd, arg) }
}

pub struct SndPcmNode {
    pub is_capture: bool,
}

impl CharDevice for SndPcmNode {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
}

impl CharDeviceNode for SndPcmNode {
    fn open(&self, flags: u32) -> vfs::Result<Option<CharDeviceHandle>> {
        let Some(snd) = get() else { return Err(ENODEV) };
        let stream = if self.is_capture {
            if !snd.capture.enabled.load() {
                return Err(ENODEV);
            }
            snd.capture.clone()
        } else {
            snd.playback.clone()
        };
        let fid = NEXT_PCM_FILE_ID.fetch_add(1);
        let f = Shared::new(SndPcmFile {
            file_id: fid,
            is_capture: self.is_capture,
            nonblock: AtomicBoolCell::new((flags & O_NONBLOCK_FLAG) != 0),
            snd,
            stream,
        });
        let _ = SND_PCM_FILES.lock().insert(fid as usize, Shared::downgrade(&f));
        Ok(Some(CharDeviceHandle::new(Arc::new(SndPcmHandle(f)))))
    }
}

pub fn mmap_chr(
    dev: &CharDeviceHandle,
    off: u64,
    len: u64,
) -> Option<vfs::Result<(&'static str, Arc<Vec<Shared<Frame>>>, usize)>> {
    let id = dev.dev_id()?;
    if (id & SND_DEV_ID_TAG) == 0 {
        return None;
    }
    let key = (id & !SND_DEV_ID_TAG) as usize;
    let f = {
        let map = SND_PCM_FILES.lock();
        match map.get(&key) {
            Some(w) => w.upgrade(),
            None => None,
        }
    }?;
    let (pages_opt, status_opt, control_opt) = {
        let rg = f.stream.rt.lock_irqsave_inv();
        let rt = rg.borrow();
        let res = (rt.pages.clone(), rt.status_page.clone(), rt.control_page.clone());
        rg.unlock();
        res
    };
    let Some(pages) = pages_opt else { return Some(Err(EINVAL)); };
    Some(match validate_pcm_mmap(off, len, pages.len()) {
        Ok(PcmMmapKind::Data(start_page)) => Ok(("[snd-pcm]", pages, start_page)),
        Ok(PcmMmapKind::Status) => match status_opt {
            Some(p) => Ok(("[snd-pcm-status]", p, 0)),
            None => Err(EINVAL),
        },
        Ok(PcmMmapKind::Control) => match control_opt {
            Some(p) => Ok(("[snd-pcm-control]", p, 0)),
            None => Err(EINVAL),
        },
        Err(e) => Err(e),
    })
}

pub struct SndCtlDev;

impl SndCtlDev {
    fn read_idle(nonblock: bool) -> vfs::Result<usize> {
        if nonblock {
            return Err(EAGAIN);
        }
        let dl = crate::time::now_ns().saturating_add(1_000_000_000);
        let _ = IDLE_WQ.wait_until_deadline(|| crate::signal::pending_for_current(), Some(dl), true);
        if crate::signal::pending_for_current() {
            Err(crate::signal::ERESTARTSYS)
        } else {
            Err(EAGAIN)
        }
    }
}

impl CharDevice for SndCtlDev {
    fn read(&self, _: u64, _: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        Self::read_idle(nonblock)
    }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn poll(&self) -> u16 { 0 }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        let Some(snd) = get() else { return Err(ENODEV) };
        match cmd {
            SNDRV_CTL_IOCTL_PVERSION => {
                write_val(arg, &SNDRV_CTL_VERSION).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_CTL_IOCTL_CARD_INFO => {
                let mut ci = [0u8; CTL_CARD_INFO_SIZE];
                snd_w32(&mut ci, 0, 0);
                snd_w_cstr(&mut ci, 8, 16, b"VirtIOSound");
                snd_w_cstr(&mut ci, 24, 16, b"virtio_snd");
                snd_w_cstr(&mut ci, 40, 32, b"VirtIO SoundCard");
                snd_w_cstr(&mut ci, 72, 80, b"VirtIO SoundCard");
                snd_w_cstr(&mut ci, 168, 80, b"VirtIO SoundCard");
                snd_w_cstr(&mut ci, 248, 128, b"virtio-snd");
                copy_to_user(arg, &ci).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_CTL_IOCTL_ELEM_LIST => {
                let mut el = [0u8; CTL_ELEM_LIST_SIZE];
                copy_from_user(&mut el, arg).map_err(|_| EFAULT)?;
                snd_w32(&mut el, 8, 0);
                snd_w32(&mut el, 12, 0);
                copy_to_user(arg, &el).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_CTL_IOCTL_ELEM_INFO | SNDRV_CTL_IOCTL_ELEM_READ | SNDRV_CTL_IOCTL_ELEM_WRITE => {
                Err(ENOENT)
            }
            SNDRV_CTL_IOCTL_SUBSCRIBE_EVENTS => {
                let sub: i32 = read_val(arg).map_err(|_| EFAULT)?;
                let ret: i32 = if sub != 0 { 1 } else { 0 };
                write_val(arg, &ret).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_CTL_IOCTL_HWDEP_NEXT_DEVICE | SNDRV_CTL_IOCTL_RAWMIDI_NEXT_DEVICE => {
                let _cur: i32 = read_val(arg).map_err(|_| EFAULT)?;
                let next: i32 = -1;
                write_val(arg, &next).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_CTL_IOCTL_PCM_NEXT_DEVICE => {
                let cur: i32 = read_val(arg).map_err(|_| EFAULT)?;
                let next: i32 = if cur < 0 { 0 } else { -1 };
                write_val(arg, &next).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_CTL_IOCTL_PCM_INFO => {
                let mut pi = [0u8; PCM_INFO_SIZE];
                copy_from_user(&mut pi, arg).map_err(|_| EFAULT)?;
                let dev = snd_r32(&pi, 0);
                let subdev = snd_r32(&pi, 4);
                let stream = snd_r32(&pi, 8) as i32;
                if dev != 0 || subdev != 0 {
                    return Err(ENXIO);
                }
                if stream == SNDRV_PCM_STREAM_CAPTURE {
                    if !snd.capture.enabled.load() {
                        return Err(ENXIO);
                    }
                    let caps = *snd.capture.caps.lock_irqsave();
                    fill_pcm_info_buf(&mut pi, true, caps);
                } else if stream == SNDRV_PCM_STREAM_PLAYBACK {
                    let caps = *snd.playback.caps.lock_irqsave();
                    fill_pcm_info_buf(&mut pi, false, caps);
                } else {
                    return Err(ENXIO);
                }
                copy_to_user(arg, &pi).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_CTL_IOCTL_PCM_PREFER_SUBDEVICE => {
                let _sub: i32 = read_val(arg).map_err(|_| EFAULT)?;
                Ok(0)
            }
            _ => Err(ENOENT),
        }
    }
}

impl CharDeviceNode for SndCtlDev {
    fn open(&self, _flags: u32) -> vfs::Result<Option<CharDeviceHandle>> {
        if !present() { return Err(ENODEV); }
        Ok(Some(CharDeviceHandle::new(Arc::new(SndCtlDev))))
    }
}

pub struct SndTimerNode;

struct SndTimerFile {
    running: AtomicBoolCell,
    ticks: AtomicU32Cell,
}

impl CharDevice for SndTimerFile {
    fn read(&self, _: u64, _: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        SndCtlDev::read_idle(nonblock)
    }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn poll(&self) -> u16 { 0 }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        match cmd {
            SNDRV_TIMER_IOCTL_PVERSION => {
                write_val(arg, &SNDRV_TIMER_VERSION).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_NEXT_DEVICE => {
                let mut tid = [0u8; TIMER_ID_SIZE];
                copy_from_user(&mut tid, arg).map_err(|_| EFAULT)?;
                let cls = snd_r32(&tid, 0) as i32;
                if cls < 0 {
                    snd_w32(&mut tid, 0, 1);
                    snd_w32(&mut tid, 4, 0);
                    snd_w32(&mut tid, 8, (-1i32) as u32);
                    snd_w32(&mut tid, 12, 0);
                    snd_w32(&mut tid, 16, 0);
                } else {
                    snd_w32(&mut tid, 0, (-1i32) as u32);
                }
                copy_to_user(arg, &tid).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_GINFO => {
                let mut gi = [0u8; TIMER_GINFO_SIZE];
                copy_from_user(&mut gi, arg).map_err(|_| EFAULT)?;
                snd_w32(&mut gi, 20, 0);
                snd_w32(&mut gi, 24, (-1i32) as u32);
                snd_w_cstr(&mut gi, 28, 64, b"timer");
                snd_w_cstr(&mut gi, 92, 80, b"system timer");
                snd_w64(&mut gi, 184, 4_000_000);
                snd_w64(&mut gi, 192, 1_000_000);
                snd_w64(&mut gi, 200, 10_000_000);
                copy_to_user(arg, &gi).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_SELECT => {
                let mut sel = [0u8; TIMER_SELECT_SIZE];
                copy_from_user(&mut sel, arg).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_INFO => {
                let mut ti = [0u8; TIMER_INFO_SIZE];
                snd_w32(&mut ti, 0, 0);
                snd_w32(&mut ti, 4, (-1i32) as u32);
                snd_w_cstr(&mut ti, 8, 64, b"timer");
                snd_w_cstr(&mut ti, 72, 80, b"system timer");
                snd_w64(&mut ti, 160, 4_000_000);
                copy_to_user(arg, &ti).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_PARAMS => {
                let mut tp = [0u8; TIMER_PARAMS_SIZE];
                copy_from_user(&mut tp, arg).map_err(|_| EFAULT)?;
                let ticks = snd_r32(&tp, 4);
                self.ticks.store(if ticks == 0 { 1 } else { ticks });
                let _ = &SND_TIMER_CLASS;
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_STATUS => {
                let now = crate::time::now_ns();
                let mut ts = [0u8; TIMER_STATUS_SIZE];
                snd_w64(&mut ts, 0, now / 1_000_000_000);
                snd_w64(&mut ts, 8, now % 1_000_000_000);
                snd_w32(&mut ts, 16, 4_000_000);
                copy_to_user(arg, &ts).map_err(|_| EFAULT)?;
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_START => {
                self.running.store(true);
                Ok(0)
            }
            SNDRV_TIMER_IOCTL_STOP => {
                self.running.store(false);
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

impl CharDevice for SndTimerNode {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
}

impl CharDeviceNode for SndTimerNode {
    fn open(&self, _flags: u32) -> vfs::Result<Option<CharDeviceHandle>> {
        Ok(Some(CharDeviceHandle::new(Arc::new(SndTimerFile {
            running: AtomicBoolCell::new(false),
            ticks: AtomicU32Cell::new(1),
        }))))
    }
}

} // verus!
