// SPDX-License-Identifier: Apache-2.0 OR MIT
//! virtio-net: frames in and out. Compare drivers/net/virtio_net.c. One
//! receive queue kept full of 2 KiB buffers, one transmit queue; every
//! frame carries the 12-byte virtio_net_hdr (VERSION_1), all zero both ways
//! since no offload is negotiated. Received frames go to the network
//! thread; nothing protocol-side runs in the interrupt.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::virtio::{Queue, Transport};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::AtomicU32Cell;
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};

verus! {

pub const F_CSUM: u64 = 1 << 0;
const F_GUEST_CSUM: u64 = 1 << 1;
const F_MAC: u64 = 1 << 5;
const F_GUEST_TSO4: u64 = 1 << 7;
const F_GUEST_TSO6: u64 = 1 << 8;
pub const F_HOST_TSO4: u64 = 1 << 11;
pub const F_HOST_TSO6: u64 = 1 << 12;
const F_MRG_RXBUF: u64 = 1 << 15;
pub const F_MTU: u64 = 1 << 3;
pub const F_STATUS: u64 = 1 << 16;
const F_CTRL_VQ: u64 = 1 << 17;
const F_MQ: u64 = 1 << 22;
const WANTED_FEATS: u64 = F_CSUM | F_GUEST_CSUM | F_MTU | F_MAC | F_GUEST_TSO4 | F_GUEST_TSO6 | F_HOST_TSO4 | F_HOST_TSO6 | F_MRG_RXBUF | F_STATUS | F_CTRL_VQ | F_MQ;
pub const HDR: usize = 12;
pub const BUF: usize = 2048;
const RX_BUFS: usize = 128;
pub const ETH_HLEN: usize = 14;
#[allow(dead_code)]
pub const VLAN_HLEN: usize = 4;
#[allow(dead_code)]
pub const MIN_MTU: u32 = 68;
#[allow(dead_code)]
pub const DEFAULT_MTU: u32 = 1500;
pub const MAX_TX_FRAME: usize = 65535 + 18;
const TX_BACKLOG_MAX: usize = 512;

pub fn virtio_net_hdr() -> (hdr: [u8; 12])
    ensures
        hdr@.len() == HDR,
        forall|i: int| 0 <= i < 12 ==> hdr@[i] == 0u8,
{
    [0u8; 12]
}

pub fn virtio_net_tso_hdr(is_v6: bool, ip_hlen: u16, tcp_hlen: u16, mss: u16) -> (hdr: [u8; 12])
    ensures
        hdr@.len() == HDR,
{
    let total_hdr = (ETH_HLEN as u16).saturating_add(ip_hlen).saturating_add(tcp_hlen);
    let csum_start = (ETH_HLEN as u16).saturating_add(ip_hlen);
    let mut h = [0u8; 12];
    h[0] = 1u8; // VIRTIO_NET_HDR_F_NEEDS_CSUM
    h[1] = if is_v6 { 4u8 } else { 1u8 }; // TCPV6 : TCPV4
    h[2] = (total_hdr & 0xff) as u8;
    h[3] = (total_hdr >> 8) as u8;
    h[4] = (mss & 0xff) as u8;
    h[5] = (mss >> 8) as u8;
    h[6] = (csum_start & 0xff) as u8;
    h[7] = (csum_start >> 8) as u8;
    h[8] = 16u8; // TCP checksum offset
    h[9] = 0u8;
    h
}

pub fn rx_mrg_num_bufs(hdr: &[u8], mrg: bool) -> u16 {
    if !mrg || hdr.len() < HDR {
        return 1;
    }
    let nb = (hdr[10] as u16) | ((hdr[11] as u16) << 8);
    if nb == 0 { 1 } else { nb }
}

pub fn rx_cont_bounds(used_len: u32) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() > 0 && res.unwrap() <= BUF && res.unwrap() <= used_len as usize,
{
    let ul = used_len as usize;
    let n = if ul < BUF { ul } else { BUF };
    if n == 0 { None } else { Some(n) }
}

pub fn default_mac() -> (mac: [u8; 6])
    ensures
        mac@.len() == 6,
{
    [0x52, 0x54, 0, 0x12, 0x34, 0x56]
}

pub fn tx_total_len(frame_len: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> (1usize <= frame_len && frame_len <= MAX_TX_FRAME),
        res.is_some() ==> (
            res.unwrap() == HDR + frame_len
            && HDR < res.unwrap()
            && res.unwrap() <= HDR + MAX_TX_FRAME
            && res.unwrap() <= u32::MAX as usize
        ),
{
    if frame_len == 0 || frame_len > MAX_TX_FRAME {
        None
    } else {
        Some(HDR + frame_len)
    }
}

pub fn rx_frame_bounds(used_len: u32) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() <==> (used_len as usize > HDR),
        res.is_some() ==> ({
            let (start, end) = res.unwrap();
            start == HDR
                && start < end
                && end <= BUF
                && end <= used_len as usize
                && end - start <= BUF - HDR
        }),
{
    let ul = used_len as usize;
    let n = if ul < BUF { ul } else { BUF };
    if n > HDR {
        Some((HDR, n))
    } else {
        None
    }
}

pub proof fn lemma_default_mtu_fits()
    ensures
        (DEFAULT_MTU as usize) + ETH_HLEN + VLAN_HLEN + HDR <= BUF,
{
}

exec static RXQ_CLASS: LockClass = LockClass::new("virtio_net_rx");
exec static TXQ_CLASS: LockClass = LockClass::new("virtio_net_tx");
exec static DEVS_CLASS: LockClass = LockClass::new("virtio_net_devs");
exec static HOOK_CLASS: LockClass = LockClass::new("virtio_net_hook");
exec static TX_WQ_CLASS: LockClass = LockClass::new("virtio_net_tx_wq");

pub struct TxBuf {
    va: u64,
    order: usize,
    len: u32,
}

pub struct TxState {
    pub q: Queue,
    pub inflight: BTreeMap<u16, TxBuf>,
    pub backlog: VecDeque<TxBuf>,
}

pub(crate) struct RxInv;
impl LockInv<(Queue, BTreeMap<u16, u64>)> for RxInv {
    open spec fn inv(v: &(Queue, BTreeMap<u16, u64>)) -> bool {
        v.0.spec_wf()
    }
}

pub(crate) struct ExtraRxInv;
impl LockInv<Vec<(Queue, BTreeMap<u16, u64>)>> for ExtraRxInv {
    open spec fn inv(v: &Vec<(Queue, BTreeMap<u16, u64>)>) -> bool {
        forall|i: int| 0 <= i < v@.len() ==> v@[i].0.spec_wf()
    }
}

pub(crate) struct TxInv;
impl LockInv<TxState> for TxInv {
    open spec fn inv(v: &TxState) -> bool {
        v.q.spec_wf()
    }
}

pub(crate) struct ExtraTxInv;
impl LockInv<Vec<TxState>> for ExtraTxInv {
    open spec fn inv(v: &Vec<TxState>) -> bool {
        forall|i: int| 0 <= i < v@.len() ==> v@[i].q.spec_wf()
    }
}

pub struct VirtioNet {
    pub t: Transport,
    pub(crate) rx: SpinLock<(Queue, BTreeMap<u16, u64>), RxInv>,
    pub(crate) tx: SpinLock<TxState, TxInv>,
    pub(crate) extra_rx: SpinLock<Vec<(Queue, BTreeMap<u16, u64>)>, ExtraRxInv>,
    pub(crate) extra_tx: SpinLock<Vec<TxState>, ExtraTxInv>,
    pub tx_wq: crate::sched::WaitQueue,
    pub feats: u64,
    pub mtu: u32,
    pub queue_pairs: u16,
    pub mac: [u8; 6],
    pub ifindex: AtomicU32Cell,
    pub irq: u32,
}

pub trait VirtioWakeupHook: Send + Sync {
    fn wake(&self, idx: u32);
}

exec static DEVS: SpinLock<Vec<Arc<VirtioNet>>> = SpinLock::new(&DEVS_CLASS, Vec::new());
exec static WAKEUP_HOOK: SpinLock<Option<&'static dyn VirtioWakeupHook>> = SpinLock::new(&HOOK_CLASS, None);
pub fn devices() -> Vec<Arc<VirtioNet>> { DEVS.lock_irqsave().clone() }
pub fn register_wakeup_hook(cb: &'static dyn VirtioWakeupHook) { *WAKEUP_HOOK.lock_irqsave() = Some(cb); }

fn write_virt_bytes(va: u64, src: &[u8]) {
    let mut i: usize = 0;
    let n = src.len();
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
        decreases n - i,
    {
        crate::sysreg::mmio_write8(va.wrapping_add(i as u64), src[i]);
        i += 1;
    }
}

fn tx_alloc_order(total: usize) -> (ord: usize)
    ensures
        ord <= 5,
        total <= (4096usize << ord) || total > (4096usize << 5usize),
{
    let mut ord: usize = 0;
    let mut cap: usize = 4096;
    while ord < 5 && cap < total
        invariant
            0 <= ord <= 5,
            (ord == 0 ==> cap == 4096usize)
                && (ord == 1 ==> cap == 8192usize)
                && (ord == 2 ==> cap == 16384usize)
                && (ord == 3 ==> cap == 32768usize)
                && (ord == 4 ==> cap == 65536usize)
                && (ord == 5 ==> cap == 131072usize),
        decreases 5 - ord,
    {
        ord += 1;
        cap = cap * 2;
    }
    proof {
        assert((4096usize << 5usize) == 131072usize) by (bit_vector);
        if ord == 0 { assert((4096usize << 0usize) == 4096usize) by (bit_vector); }
        else if ord == 1 { assert((4096usize << 1usize) == 8192usize) by (bit_vector); }
        else if ord == 2 { assert((4096usize << 2usize) == 16384usize) by (bit_vector); }
        else if ord == 3 { assert((4096usize << 3usize) == 32768usize) by (bit_vector); }
        else if ord == 4 { assert((4096usize << 4usize) == 65536usize) by (bit_vector); }
        else { assert((4096usize << 5usize) == 131072usize) by (bit_vector); }
    }
    ord
}

fn alloc_tx_buf(hdr: &[u8; 12], frame: &[u8]) -> Option<TxBuf> {
    let total = tx_total_len(frame.len())?;
    let order = tx_alloc_order(total);
    let va = crate::memory::alloc_pages(order)?;
    write_virt_bytes(va, hdr);
    write_virt_bytes(va.wrapping_add(HDR as u64), frame);
    Some(TxBuf { va, order, len: total as u32 })
}

fn fill_net_rx(rq: &mut Queue, bmap: &mut BTreeMap<u16, u64>)
    requires
        old(rq).spec_wf(),
    ensures
        final(rq).spec_wf(),
{
    let qsz = rq.queue_size();
    let mut i: u16 = 0;
    while i < qsz
        invariant
            0 <= i <= qsz,
            rq.spec_wf(),
        decreases qsz - i,
    {
        let Some(va) = crate::memory::alloc_pages(0) else { break };
        if let Some(id) = rq.submit(&[(crate::memory::v2p(va), BUF as u32, true)]) {
            bmap.insert(id, va);
        } else {
            crate::memory::free_pages(va, 0);
            break;
        }
        i += 1;
    }
}

fn free_net_rx_map(bmap: &BTreeMap<u16, u64>) {
    let keys = vfs::vops::btree_keys(bmap);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some(va) = bmap.get(&keys[ki]) {
            crate::memory::free_pages(*va, 0);
        }
        ki += 1;
    }
}

fn free_tx_state_pages(ts: &mut TxState) {
    let keys = vfs::vops::btree_keys(&ts.inflight);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some(tb) = ts.inflight.get(&keys[ki]) {
            crate::memory::free_pages(tb.va, tb.order);
        }
        ki += 1;
    }
    while let Some(tb) = ts.backlog.pop_front()
        decreases ts.backlog@.len(),
    {
        crate::memory::free_pages(tb.va, tb.order);
    }
}

fn push_hex_byte(kl: &mut crate::console::KLine, b: u8)
    requires old(kl).spec_wf(),
    ensures final(kl).spec_wf(),
{
    let hi = (b >> 4) & 0xf;
    let lo = b & 0xf;
    proof {
        assert((((b >> 4u8) & 0xfu8) < 16u8) && ((b & 0xfu8) < 16u8)) by (bit_vector);
    }
    let d0: u8 = if hi < 10 { b'0' + hi } else { b'a' + (hi - 10) };
    let d1: u8 = if lo < 10 { b'0' + lo } else { b'a' + (lo - 10) };
    kl.push_byte(d0);
    kl.push_byte(d1);
}

fn submit_or_backlog_state(st: &mut TxState, tb: TxBuf) -> bool
    requires
        old(st).q.spec_wf(),
    ensures
        final(st).q.spec_wf(),
{
    let used = st.q.poll();
    let mut ui: usize = 0;
    while ui < used.len()
        invariant
            0 <= ui <= used@.len(),
        decreases used@.len() - ui,
    {
        if let Some(old_tb) = st.inflight.remove(&used[ui].0) {
            crate::memory::free_pages(old_tb.va, old_tb.order);
        }
        ui += 1;
    }
    while let Some(front) = st.backlog.pop_front()
        invariant
            st.q.spec_wf(),
        decreases st.backlog@.len(),
    {
        let p = crate::memory::v2p(front.va);
        if let Some(id) = st.q.submit(&[(p, front.len, false)]) {
            st.inflight.insert(id, front);
        } else {
            st.backlog.push_front(front);
            if st.backlog.len() >= TX_BACKLOG_MAX {
                crate::memory::free_pages(tb.va, tb.order);
                return false;
            }
            st.backlog.push_back(tb);
            return true;
        }
    }
    let p = crate::memory::v2p(tb.va);
    match st.q.submit(&[(p, tb.len, false)]) {
        Some(id) => {
            st.inflight.insert(id, tb);
            true
        }
        None => {
            if st.backlog.len() >= TX_BACKLOG_MAX {
                crate::memory::free_pages(tb.va, tb.order);
                false
            } else {
                st.backlog.push_back(tb);
                true
            }
        }
    }
}

fn flush_tx_state(st: &mut TxState) -> bool
    requires
        old(st).q.spec_wf(),
    ensures
        final(st).q.spec_wf(),
{
    let mut freed = false;
    let used = st.q.poll();
    let mut ui: usize = 0;
    while ui < used.len()
        invariant
            0 <= ui <= used@.len(),
        decreases used@.len() - ui,
    {
        if let Some(old_tb) = st.inflight.remove(&used[ui].0) {
            crate::memory::free_pages(old_tb.va, old_tb.order);
            freed = true;
        }
        ui += 1;
    }
    while let Some(front) = st.backlog.pop_front()
        invariant
            st.q.spec_wf(),
        decreases st.backlog@.len(),
    {
        let p = crate::memory::v2p(front.va);
        if let Some(id) = st.q.submit(&[(p, front.len, false)]) {
            st.inflight.insert(id, front);
        } else {
            st.backlog.push_front(front);
            break;
        }
    }
    freed
}

fn drain_rx_ring(rq: &mut Queue, bmap: &mut BTreeMap<u16, u64>, mrg: bool, out: &mut Vec<Vec<u8>>)
    requires
        old(rq).spec_wf(),
    ensures
        final(rq).spec_wf(),
{
    let used = rq.poll();
    let mut done: Vec<(u64, u32)> = Vec::with_capacity(used.len());
    let mut ui: usize = 0;
    while ui < used.len()
        invariant
            0 <= ui <= used@.len(),
        decreases used@.len() - ui,
    {
        let (id, len) = used[ui];
        if let Some(va) = bmap.remove(&id) {
            done.push((va, len));
        }
        ui += 1;
    }
    let mut rem_cont: u16 = 0;
    let mut di: usize = 0;
    while di < done.len()
        invariant
            0 <= di <= done@.len(),
            rq.spec_wf(),
        decreases done@.len() - di,
    {
        let (va, len) = done[di];
        if rem_cont > 0 {
            if let Some(n) = rx_cont_bounds(len) {
                let mut chunk = vfs::vops::vec_zeroed(n);
                crate::memory::read_virt_bytes(va, chunk.as_mut_slice());
                let olen = out.len();
                if olen > 0 {
                    vfs::vops::vec_extend_from_slice(&mut out[olen - 1], chunk.as_slice());
                }
            }
            rem_cont -= 1;
        } else if let Some((start, end)) = rx_frame_bounds(len) {
            let mut hdr_buf = [0u8; 12];
            crate::memory::read_virt_bytes(va, &mut hdr_buf);
            let nb = rx_mrg_num_bufs(&hdr_buf, mrg);
            let mut pkt = vfs::vops::vec_zeroed(end - start);
            crate::memory::read_virt_bytes(va.wrapping_add(start as u64), pkt.as_mut_slice());
            out.push(pkt);
            rem_cont = nb.saturating_sub(1);
        }
        if let Some(nid) = rq.submit(&[(crate::memory::v2p(va), BUF as u32, true)]) {
            bmap.insert(nid, va);
        } else {
            crate::memory::free_pages(va, 0);
        }
        di += 1;
    }
}

impl VirtioNet {
    pub fn probe_transport(t: Transport, _pci_dev: Option<&crate::pci::Dev>) -> Option<Arc<VirtioNet>> {
        let feats = t.negotiate(WANTED_FEATS)?;
        let mut rxq = Queue::new(&t, 0, RX_BUFS as u16)?;
        let txq = Queue::new(&t, 1, 128)?;
        let mut mac = default_mac();
        if feats & F_MAC != 0 {
            let mut mi: usize = 0;
            while mi < 6
                invariant
                    0 <= mi <= 6,
                decreases 6 - mi,
            {
                mac[mi] = t.device_read8(mi as u64);
                mi += 1;
            }
        }
        let raw_mtu = if feats & F_MTU != 0 { t.device_read16(10) as u32 } else { 1500 };
        let mtu = if raw_mtu >= 68 { raw_mtu } else { 1500 };
        let mut pairs = 1u16;
        let mut erx: Vec<(Queue, BTreeMap<u16, u64>)> = Vec::new();
        let mut etx: Vec<TxState> = Vec::new();
        if feats & F_MQ != 0 && feats & F_CTRL_VQ != 0 {
            let raw_p = t.device_read16(8);
            let max_p = if raw_p < 1 { 1 } else if raw_p > 4 { 4 } else { raw_p };
            if max_p > 1 {
                let mut p: u16 = 1;
                while p < max_p
                    invariant
                        1 <= p <= max_p,
                        max_p <= 4,
                        pairs <= p,
                        forall|i: int| 0 <= i < erx@.len() ==> erx@[i].0.spec_wf(),
                        forall|i: int| 0 <= i < etx@.len() ==> etx@[i].q.spec_wf(),
                    decreases max_p - p,
                {
                    if let (Some(mut rq), Some(tq)) = (Queue::new(&t, p * 2, RX_BUFS as u16), Queue::new(&t, p * 2 + 1, 128)) {
                        let mut bmap: BTreeMap<u16, u64> = BTreeMap::new();
                        fill_net_rx(&mut rq, &mut bmap);
                        erx.push((rq, bmap));
                        etx.push(TxState { q: tq, inflight: BTreeMap::new(), backlog: VecDeque::new() });
                        pairs += 1;
                    } else {
                        break;
                    }
                    p += 1;
                }
            }
        }
        let mut bufs: BTreeMap<u16, u64> = BTreeMap::new();
        fill_net_rx(&mut rxq, &mut bufs);
        let irq = t.irq;
        let dev = Arc::new(VirtioNet {
            t,
            rx: SpinLock::new_inv(&RXQ_CLASS, (rxq, bufs)),
            tx: SpinLock::new_inv(&TXQ_CLASS, TxState { q: txq, inflight: BTreeMap::new(), backlog: VecDeque::new() }),
            extra_rx: SpinLock::new_inv(&RXQ_CLASS, erx),
            extra_tx: SpinLock::new_inv(&TXQ_CLASS, etx),
            tx_wq: crate::sched::WaitQueue::with_class(&TX_WQ_CLASS),
            feats,
            mtu,
            queue_pairs: pairs,
            mac,
            ifindex: AtomicU32Cell::new(0),
            irq,
        });
        let eth_idx = {
            let mut ds = DEVS.lock_irqsave();
            let dsv = ds.borrow_mut();
            dsv.push(dev.clone());
            if dsv.len() > 0 { dsv.len() - 1 } else { 0 }
        };
        crate::gic::register_irq(irq, "virtio_net", &NET_IRQ);
        crate::gic::register_irq_name(irq, "virtio_net");
        dev.t.driver_ok();
        let mut kl = crate::console::KLine::new();
        kl.push_str("virtio_net: eth");
        kl.push_dec_u64(eth_idx as u64);
        kl.push_str(" ");
        let mut mi: usize = 0;
        while mi < 6
            invariant
                0 <= mi <= 6,
                kl.spec_wf(),
            decreases 6 - mi,
        {
            if mi > 0 {
                kl.push_byte(b':');
            }
            push_hex_byte(&mut kl, mac[mi]);
            mi += 1;
        }
        kl.push_str(", irq ");
        kl.push_dec_u64(irq as u64);
        kl.push_str(" feats=0x");
        kl.push_hex_u64(feats);
        kl.push_str(" qp=");
        kl.push_dec_u64(pairs as u64);
        kl.print_line();
        Some(dev)
    }

    /// Queue one pre-framed Virtio buffer (hdr + ethernet frame), using TX backlog on full ring.
    fn submit_or_backlog(&self, tb: TxBuf) -> bool {
        let mut tg = self.tx.lock_irqsave_inv();
        let ok = submit_or_backlog_state(tg.borrow_mut(), tb);
        tg.unlock();
        ok
    }

    /// Queue one ethernet frame. Buffers in TX backlog on full ring instead of immediate drop.
    pub fn send(&self, frame: &[u8]) -> bool {
        let hdr = virtio_net_hdr();
        let Some(tb) = alloc_tx_buf(&hdr, frame) else { return false; };
        self.submit_or_backlog(tb)
    }

    /// Send large TCP frame with hardware TSO if negotiated, else software GSO segmentation.
    pub fn send_gso(&self, frame: &[u8], mss: u16, is_v6: bool) -> bool {
        let can_tso = if is_v6 {
            self.feats & (F_CSUM | F_HOST_TSO6) == (F_CSUM | F_HOST_TSO6)
        } else {
            self.feats & (F_CSUM | F_HOST_TSO4) == (F_CSUM | F_HOST_TSO4)
        };
        if frame.len() >= 54 && can_tso {
            let ip_hlen = if is_v6 { 40u16 } else { ((frame[14] & 0x0f) as u16) * 4 };
            let tcp_off = 14 + ip_hlen as usize;
            if frame.len() >= tcp_off + 20 {
                let tcp_hlen = ((frame[tcp_off + 12] >> 4) as u16) * 4;
                let hdr = virtio_net_tso_hdr(is_v6, ip_hlen, tcp_hlen, mss);
                if let Some(tb) = alloc_tx_buf(&hdr, frame) {
                    return self.submit_or_backlog(tb);
                }
            }
        }
        let segs = if is_v6 { crate::net::ip::gso_segment_tcp6(frame, mss as usize) } else { crate::net::ip::gso_segment_tcp4(frame, mss as usize) };
        let mut ok = true;
        let mut si: usize = 0;
        while si < segs.len()
            invariant
                0 <= si <= segs@.len(),
            decreases segs@.len() - si,
        {
            if !self.send(&segs[si]) { ok = false; }
            si += 1;
        }
        ok
    }

    /// Reclaim completed TX descriptors and flush backlog; returns true if any descriptor completed.
    pub fn flush_tx(&self) -> bool {
        let mut tg = self.tx.lock_irqsave_inv();
        let mut freed = flush_tx_state(tg.borrow_mut());
        tg.unlock();
        let mut etg = self.extra_tx.lock_irqsave_inv();
        let etx = etg.borrow_mut();
        let mut ei: usize = 0;
        let n = etx.len();
        while ei < n
            invariant
                0 <= ei <= n,
                n == etx@.len(),
                forall|i: int| 0 <= i < etx@.len() ==> etx@[i].q.spec_wf(),
            decreases n - ei,
        {
            if flush_tx_state(&mut etx[ei]) {
                freed = true;
            }
            ei += 1;
        }
        etg.unlock();
        if freed { self.tx_wq.wake_all(); }
        freed
    }

    pub fn link_up(&self) -> bool {
        if (self.feats & F_STATUS) == 0 {
            true
        } else {
            (self.t.device_read16(6) & 1) != 0
        }
    }

    /// Received frames (handling MRG_RXBUF scatter reassembly), with buffers returned to device.
    fn drain_rx(&self) -> Vec<Vec<u8>> {
        let mrg = (self.feats & F_MRG_RXBUF) != 0;
        let mut out: Vec<Vec<u8>> = Vec::new();
        {
            let mut rg = self.rx.lock_irqsave_inv();
            let pair = rg.borrow_mut();
            drain_rx_ring(&mut pair.0, &mut pair.1, mrg, &mut out);
            rg.unlock();
        }
        let mut erg = self.extra_rx.lock_irqsave_inv();
        let erx = erg.borrow_mut();
        let mut ei: usize = 0;
        let n = erx.len();
        while ei < n
            invariant
                0 <= ei <= n,
                n == erx@.len(),
                forall|i: int| 0 <= i < erx@.len() ==> erx@[i].0.spec_wf(),
            decreases n - ei,
        {
            let pair = &mut erx[ei];
            drain_rx_ring(&mut pair.0, &mut pair.1, mrg, &mut out);
            ei += 1;
        }
        erg.unlock();
        out
    }
}

struct VirtioNetIrq;
exec static NET_IRQ: VirtioNetIrq = VirtioNetIrq;

impl crate::gic::IrqHandler for VirtioNetIrq {
fn handle(&self) {
    let list = devices();
    let mut di: usize = 0;
    while di < list.len()
        invariant
            0 <= di <= list@.len(),
        decreases list@.len() - di,
    {
        let d = &list[di];
        if crate::virtio::status_needs_reset(d.t.status()) {
            if d.t.recover_if_needed(WANTED_FEATS) {
                if let (Some(mut rxq), Some(txq)) = (Queue::new(&d.t, 0, RX_BUFS as u16), Queue::new(&d.t, 1, 128)) {
                    let mut bufs: BTreeMap<u16, u64> = BTreeMap::new();
                    fill_net_rx(&mut rxq, &mut bufs);
                    let old_rx = {
                        let mut rg = d.rx.lock_irqsave_inv();
                        let old = vfs::vops::mem_replace(rg.borrow_mut(), (rxq, bufs));
                        rg.unlock();
                        old.1
                    };
                    free_net_rx_map(&old_rx);
                    let mut old_tx = {
                        let mut tg = d.tx.lock_irqsave_inv();
                        let old = vfs::vops::mem_replace(
                            tg.borrow_mut(),
                            TxState { q: txq, inflight: BTreeMap::new(), backlog: VecDeque::new() },
                        );
                        tg.unlock();
                        old
                    };
                    free_tx_state_pages(&mut old_tx);
                    d.t.driver_ok();
                }
            }
            di += 1;
            continue;
        }
        let isr = d.t.ack_irq();
        if isr & 3 == 0 {
            di += 1;
            continue;
        }
        let frames = if isr & 1 != 0 { d.drain_rx() } else { Vec::new() };
        let idx = d.ifindex.load();
        let has_rx = !frames.is_empty();
        let mut fi: usize = 0;
        while fi < frames.len()
            invariant
                0 <= fi <= frames@.len(),
            decreases frames@.len() - fi,
        {
            crate::net::ip::rx_from_device(idx, frames[fi].clone());
            fi += 1;
        }
        let freed = d.flush_tx();
        if has_rx || freed || (isr & 2 != 0) {
            let h = *WAKEUP_HOOK.lock_irqsave();
            if let Some(cb) = h { cb.wake(idx); }
        }
        di += 1;
    }
}
}

} // verus!
