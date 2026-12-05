// SPDX-License-Identifier: Apache-2.0 OR MIT
//! virtio-balloon: inflate/deflate queues + config change handling.
//! Compare drivers/virtio/virtio_balloon.c.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::virtio::{Queue, Transport};
use alloc::vec::Vec;
use alloc::sync::Arc;
use sync::hooks::AtomicBoolCell;
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};

verus! {

pub const MAX_BATCH: usize = 64;
pub const PAGE_SHIFT: u64 = 12;
#[allow(dead_code)]
pub const PAGE_SIZE: u64 = 4096;

pub fn pa_to_pfn(pa: u64) -> (res: Option<u32>)
    ensures
        res.is_some() <==> ((pa % PAGE_SIZE) == 0u64 && (pa >> PAGE_SHIFT) <= (u32::MAX as u64)),
        res.is_some() ==> (
            ((res.unwrap() as u64) << PAGE_SHIFT) == pa
            && ((res.unwrap() as u64) * PAGE_SIZE) == pa
        ),
{
    proof {
        assert(((pa % 4096u64) == 0u64) <==> ((pa & 0xfffu64) == 0u64)) by (bit_vector);
    }
    if (pa & 0xfff) != 0 {
        return None;
    }
    let pfn64 = pa >> PAGE_SHIFT;
    if pfn64 > u32::MAX as u64 {
        return None;
    }
    #[verifier::truncate]
    let pfn = pfn64 as u32;
    proof {
        assert(
            ((pfn as u64) << 12u64) == pa
                && ((pfn as u64) * 4096u64) == pa
        ) by (bit_vector)
            requires
                (pa & 0xfffu64) == 0u64,
                pfn64 == (pa >> 12u64),
                pfn64 <= 0xffff_ffffu64,
                pfn == (pfn64 as u32);
    }
    Some(pfn)
}

pub fn inflate_batch_count(target: u32, actual: u32) -> (need: usize)
    ensures
        target <= actual ==> need == 0usize,
        target > actual ==> (
            1usize <= need
            && need <= MAX_BATCH
            && (actual as u64) + (need as u64) <= (target as u64)
        ),
{
    if target <= actual {
        return 0;
    }
    let diff = (target - actual) as usize;
    if diff < MAX_BATCH { diff } else { MAX_BATCH }
}

pub fn deflate_batch_count(target: u32, actual: u32, pages_len: usize) -> (drop_n: usize)
    ensures
        drop_n <= MAX_BATCH,
        drop_n <= pages_len,
        target >= actual ==> drop_n == 0usize,
        target < actual ==> (
            (actual as u64) >= (drop_n as u64)
            && (actual as u64) - (drop_n as u64) >= (target as u64)
        ),
{
    if target >= actual || pages_len == 0 {
        return 0;
    }
    let diff = (actual - target) as usize;
    let m0 = if diff < pages_len { diff } else { pages_len };
    if m0 < MAX_BATCH { m0 } else { MAX_BATCH }
}

pub fn pfn_payload_bytes(count: usize) -> (bytes: u32)
    requires
        count <= MAX_BATCH,
    ensures
        bytes == (count * 4usize) as u32,
        bytes <= 256u32,
{
    (count * 4) as u32
}

pub fn pages_actual_u32(pages_len: usize) -> (res: u32)
    ensures
        pages_len <= u32::MAX as usize ==> res as usize == pages_len,
        pages_len > u32::MAX as usize ==> res == u32::MAX,
{
    if pages_len > u32::MAX as usize { u32::MAX } else { pages_len as u32 }
}

exec static BLN_DEV_CLASS: LockClass = LockClass::new("virtio_balloon_dev");
exec static BLN_STATE_CLASS: LockClass = LockClass::new("virtio_balloon_state");

pub struct State {
    pub inflateq: Queue,
    pub deflateq: Queue,
    pub pages: Vec<u64>, // virtual addresses of 4 KiB pages currently inflated
    pub actual: u32,
    pub pfn_buf_va: u64,
}

pub(crate) struct BalloonStateInv;

impl LockInv<State> for BalloonStateInv {
    open spec fn inv(s: &State) -> bool {
        s.inflateq.spec_wf() && s.deflateq.spec_wf()
    }
}

pub struct VirtioBalloon {
    pub t: Transport,
    pub(crate) using_msix: AtomicBoolCell,
    pub(crate) state: SpinLock<State, BalloonStateInv>,
}

exec static DEV: SpinLock<Option<Arc<VirtioBalloon>>> = SpinLock::new(&BLN_DEV_CLASS, None);

pub fn get() -> Option<Arc<VirtioBalloon>> {
    DEV.lock_irqsave().clone()
}

impl VirtioBalloon {
    pub fn probe_transport(mut t: Transport, pci_dev: Option<&crate::pci::Dev>) -> Option<Arc<VirtioBalloon>> {
        if t.negotiate(0).is_none() {
            return None;
        }
        let inflateq = Queue::new(&t, 0, 16)?;
        let deflateq = Queue::new(&t, 1, 16)?;
        let pfn_buf_va = crate::memory::alloc_pages(0)?;
        let msix = match pci_dev {
            Some(d) => t.enable_msix(d, 0, &[0, 0]),
            None => false,
        };
        let irq = if msix && t.msix_irqs.len() > 0 { t.msix_irqs[0] } else { t.irq };
        let dev = Arc::new(VirtioBalloon {
            t,
            using_msix: AtomicBoolCell::new(msix),
            state: SpinLock::new_inv(
                &BLN_STATE_CLASS,
                State { inflateq, deflateq, pages: Vec::new(), actual: 0, pfn_buf_va },
            ),
        });
        *DEV.lock_irqsave() = Some(dev.clone());
        crate::gic::register_irq(irq, "virtio_balloon", &BALLOON_IRQ);
        crate::gic::register_irq_name(irq, "virtio_balloon");
        dev.t.driver_ok();
        dev.t.device_write32(4, 0);
        let mut kl = crate::console::KLine::new();
        kl.push_str("virtio_balloon: registered, irq ");
        kl.push_dec_u64(irq as u64);
        kl.push_str(if msix { " (MSI-X)" } else { " (INTx)" });
        kl.print_line();
        Some(dev)
    }

    fn sync_target(&self) {
        if crate::virtio::status_needs_reset(self.t.status()) {
            if !self.t.recover_if_needed(0) { return; }
            if let (Some(iq), Some(dq)) = (Queue::new(&self.t, 0, 16), Queue::new(&self.t, 1, 16)) {
                let mut sg = self.state.lock_irqsave_inv();
                let s = sg.borrow_mut();
                s.inflateq = iq;
                s.deflateq = dq;
                sg.unlock();
                self.t.driver_ok();
            } else {
                return;
            }
        }
        let target = self.t.device_read32(0);
        let mut sg = self.state.lock_irqsave_inv();
        let s = sg.borrow_mut();
        let _ = s.inflateq.poll();
        let _ = s.deflateq.poll();
        if target > s.actual {
            let need = inflate_batch_count(target, s.actual);
            let mut cnt: usize = 0;
            while cnt < need
                invariant
                    0 <= cnt <= need,
                    need <= MAX_BATCH,
                    s.inflateq.spec_wf(),
                    s.deflateq.spec_wf(),
                decreases need - cnt,
            {
                let Some(va) = crate::memory::alloc_pages(0) else { break };
                let Some(pfn) = pa_to_pfn(crate::memory::v2p(va)) else {
                    crate::memory::free_pages(va, 0);
                    break;
                };
                crate::sysreg::mmio_write(s.pfn_buf_va.wrapping_add((cnt as u64) * 4), pfn);
                s.pages.push(va);
                cnt += 1;
            }
            if cnt > 0 {
                let pa = crate::memory::v2p(s.pfn_buf_va);
                let _ = s.inflateq.submit(&[(pa, pfn_payload_bytes(cnt), false)]);
                s.actual = pages_actual_u32(s.pages.len());
                self.t.device_write32(4, s.actual);
            }
            sg.unlock();
        } else if target < s.actual {
            let drop_n = deflate_batch_count(target, s.actual, s.pages.len());
            let mut drained: Vec<u64> = Vec::with_capacity(drop_n);
            if drop_n > 0 {
                let mut cnt: usize = 0;
                let mut i: usize = 0;
                while i < drop_n
                    invariant
                        0 <= i <= drop_n,
                        cnt <= i,
                        drop_n <= MAX_BATCH,
                        s.inflateq.spec_wf(),
                        s.deflateq.spec_wf(),
                    decreases drop_n - i,
                {
                    if let Some(va) = s.pages.pop() {
                        if let Some(pfn) = pa_to_pfn(crate::memory::v2p(va)) {
                            crate::sysreg::mmio_write(s.pfn_buf_va.wrapping_add((cnt as u64) * 4), pfn);
                            cnt += 1;
                        }
                        drained.push(va);
                    }
                    i += 1;
                }
                if cnt > 0 {
                    let pa = crate::memory::v2p(s.pfn_buf_va);
                    let _ = s.deflateq.submit(&[(pa, pfn_payload_bytes(cnt), false)]);
                }
                s.actual = pages_actual_u32(s.pages.len());
                self.t.device_write32(4, s.actual);
            }
            sg.unlock();
            let mut di: usize = 0;
            while di < drained.len()
                invariant
                    0 <= di <= drained@.len(),
                decreases drained@.len() - di,
            {
                crate::memory::free_pages(drained[di], 0);
                di += 1;
            }
        } else {
            sg.unlock();
        }
    }
}

struct VirtioBalloonIrq;
exec static BALLOON_IRQ: VirtioBalloonIrq = VirtioBalloonIrq;

impl crate::gic::IrqHandler for VirtioBalloonIrq {
fn handle(&self) {
    let Some(d) = DEV.lock_irqsave().clone() else { return };
    if !d.using_msix.load() && (d.t.ack_irq() & 3 == 0) {
        return;
    }
    crate::workqueue::schedule_work(|| {
        if let Some(d) = DEV.lock_irqsave().clone() {
            d.sync_target();
        }
    });
}
}

} // verus!
