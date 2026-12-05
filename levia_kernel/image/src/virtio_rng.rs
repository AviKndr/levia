// SPDX-License-Identifier: Apache-2.0 OR MIT
//! virtio-rng: the host's entropy as /dev/hwrng. Compare
//! drivers/char/hw_random/virtio-rng.c and core.c. One request in flight:
//! a device-writable buffer, filled by the device, handed back on the
//! interrupt.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::sched::WaitQueue;
use crate::virtio::{Queue, Transport};
use alloc::sync::Arc;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::spin::{LockInv, SpinLock};

verus! {

pub const MAX_RNG_BUF: usize = 4096;

pub fn rng_req_len(out_len: usize) -> (n: usize)
    ensures
        n <= MAX_RNG_BUF,
        n <= out_len,
        n <= u32::MAX as usize,
{
    if out_len < MAX_RNG_BUF { out_len } else { MAX_RNG_BUF }
}

pub fn rng_copy_len(device_got: u32, req_len: usize, out_len: usize) -> (n: usize)
    requires
        req_len <= out_len,
        req_len <= MAX_RNG_BUF,
    ensures
        n <= req_len,
        n <= out_len,
        n <= device_got as usize,
{
    let _ = out_len;
    let g = device_got as usize;
    if g < req_len { g } else { req_len }
}

pub(crate) struct RngQueueInv;

impl LockInv<Queue> for RngQueueInv {
    open spec fn inv(q: &Queue) -> bool {
        q.spec_wf()
    }
}

exec static REQ_CLASS: LockClass = LockClass::new("virtio_rng_req");
exec static VQ_CLASS: LockClass = LockClass::new("virtio_rng_vq");
exec static RNG_WQ_CLASS: LockClass = LockClass::new("virtio_rng_wq");
exec static DEV_CLASS: LockClass = LockClass::new("virtio_rng_dev");

pub struct VirtioRng {
    pub t: Transport,
    pub(crate) q: SpinLock<Queue, RngQueueInv>,
    pub(crate) req: Mutex<()>,
    pub(crate) using_msix: AtomicBoolCell,
    pub(crate) done_cnt: AtomicU32Cell,
    pub(crate) wq: WaitQueue,
    pub(crate) got: AtomicU32Cell,
}

exec static DEV: SpinLock<Option<Arc<VirtioRng>>> = SpinLock::new(&DEV_CLASS, None);

pub fn get() -> Option<Arc<VirtioRng>> { DEV.lock_irqsave().clone() }

fn zero_page(va: u64) {
    let mut off: u64 = 0;
    while off < 4096
        invariant
            0 <= off <= 4096,
            off % 8 == 0,
        decreases 4096 - off,
    {
        crate::sysreg::mmio_write64(va.wrapping_add(off), 0);
        off += 8;
    }
}

impl VirtioRng {
    pub fn probe_transport(mut t: Transport, pci_dev: Option<&crate::pci::Dev>) -> Option<Arc<VirtioRng>> {
        if t.negotiate(0).is_none() {
            return None;
        }
        let q = Queue::new(&t, 0, 8)?;
        let msix = match pci_dev {
            Some(d) => t.enable_msix(d, 0, &[0]),
            None => false,
        };
        let irq = if msix && t.msix_irqs.len() > 0 { t.msix_irqs[0] } else { t.irq };
        let dev = Arc::new(VirtioRng {
            t,
            q: SpinLock::new_inv(&VQ_CLASS, q),
            req: Mutex::new(&REQ_CLASS, ()),
            using_msix: AtomicBoolCell::new(msix),
            done_cnt: AtomicU32Cell::new(0),
            wq: WaitQueue::with_class(&RNG_WQ_CLASS),
            got: AtomicU32Cell::new(0),
        });
        *DEV.lock_irqsave() = Some(dev.clone());
        crate::gic::register_irq(irq, "virtio_rng", &RNG_IRQ);
        crate::gic::register_irq_name(irq, "virtio_rng");
        dev.t.driver_ok();
        let mut seed = [0u8; 64];
        let got = dev.read_polled(&mut seed);
        if got > 0 && got <= 64 {
            crate::random::add_entropy(&seed[..got], (got as u32) * 8);
        }
        let mut kl = crate::console::KLine::new();
        kl.push_str("virtio_rng: hwrng registered, irq ");
        kl.push_dec_u64(irq as u64);
        if msix {
            kl.push_str(" (MSI-X)");
        }
        kl.push_str(", seeded ");
        kl.push_dec_u64(got as u64);
        kl.push_str(" bytes");
        kl.print_line();
        Some(dev)
    }

    /// Polled hardware RNG read usable during early boot before scheduling starts.
    pub fn read_polled(&self, out: &mut [u8]) -> (res: usize)
        ensures
            res <= old(out)@.len(),
            final(out)@.len() == old(out)@.len(),
    {
        if crate::virtio::status_needs_reset(self.t.status()) {
            if !self.t.recover_if_needed(0) { return 0; }
            if let Some(nq) = Queue::new(&self.t, 0, 8) {
                let mut qg = self.q.lock_irqsave_inv();
                *qg.borrow_mut() = nq;
                qg.unlock();
                self.t.driver_ok();
            } else { return 0; }
        }
        let n = rng_req_len(out.len());
        if n == 0 { return 0; }
        let _g = self.req.lock();
        let Some(buf_va) = crate::memory::alloc_pages(0) else { return 0; };
        zero_page(buf_va);
        let buf_pa = crate::memory::v2p(buf_va);
        let mut qg = self.q.lock_irqsave_inv();
        let sub = qg.borrow_mut().submit(&[(buf_pa, n as u32, true)]);
        qg.unlock();
        if sub.is_none() {
            crate::memory::free_pages(buf_va, 0);
            return 0;
        }
        let deadline = crate::time::now_ns().saturating_add(500_000_000);
        let mut tries: u32 = 0;
        while tries < 10_000_000u32
            invariant
                0 <= tries <= 10_000_000u32,
                n <= MAX_RNG_BUF,
                n <= out@.len(),
                out@.len() == old(out)@.len(),
            decreases 10_000_000u32 - tries,
        {
            let cur = self.done_cnt.load();
            if cur > 0
                && self.done_cnt.compare_exchange(cur, cur - 1).is_ok()
            {
                let got = rng_copy_len(self.got.load(), n, out.len());
                if got > 0 {
                    crate::memory::read_virt_bytes(buf_va, &mut out[..got]);
                }
                crate::memory::free_pages(buf_va, 0);
                return got;
            }
            let mut qg2 = self.q.lock_irqsave_inv();
            let used = qg2.borrow_mut().poll();
            qg2.unlock();
            if !used.is_empty() {
                let mut last_len = 0u32;
                let mut ui: usize = 0;
                while ui < used.len()
                    invariant
                        0 <= ui <= used@.len(),
                    decreases used@.len() - ui,
                {
                    last_len = used[ui].1;
                    ui += 1;
                }
                self.got.store(last_len);
                if used.len() > 1 {
                    self.done_cnt.fetch_add((used.len() - 1) as u32);
                }
                let got = rng_copy_len(last_len, n, out.len());
                if got > 0 {
                    crate::memory::read_virt_bytes(buf_va, &mut out[..got]);
                }
                crate::memory::free_pages(buf_va, 0);
                return got;
            }
            if crate::time::now_ns() >= deadline {
                break;
            }
            crate::sysreg::spin_loop_hint();
            tries += 1;
        }
        crate::memory::free_pages(buf_va, 0);
        0
    }

    /// Fill `out` from the device; returns how many bytes it gave.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn read(&self, out: &mut [u8]) -> (res: usize)
        ensures
            res <= old(out)@.len(),
            final(out)@.len() == old(out)@.len(),
    {
        if crate::virtio::status_needs_reset(self.t.status()) {
            if !self.t.recover_if_needed(0) { return 0; }
            if let Some(nq) = Queue::new(&self.t, 0, 8) {
                let mut qg = self.q.lock_irqsave_inv();
                *qg.borrow_mut() = nq;
                qg.unlock();
                self.t.driver_ok();
            } else { return 0; }
        }
        let n = rng_req_len(out.len());
        if n == 0 { return 0; }
        let _g = self.req.lock();
        let Some(buf_va) = crate::memory::alloc_pages(0) else { return 0; };
        zero_page(buf_va);
        let buf_pa = crate::memory::v2p(buf_va);
        let mut qg = self.q.lock_irqsave_inv();
        let sub = qg.borrow_mut().submit(&[(buf_pa, n as u32, true)]);
        qg.unlock();
        if sub.is_none() {
            crate::memory::free_pages(buf_va, 0);
            return 0;
        }
        loop
            invariant
                n <= MAX_RNG_BUF,
                n <= out@.len(),
                out@.len() == old(out)@.len(),
        {
            let step = crate::time::now_ns().saturating_add(10_000_000);
            let cond = || -> bool {
                let cur = self.done_cnt.load();
                if cur > 0
                    && self.done_cnt.compare_exchange(cur, cur - 1).is_ok()
                {
                    return true;
                }
                let mut qg2 = self.q.lock_irqsave_inv();
                let used = qg2.borrow_mut().poll();
                qg2.unlock();
                if !used.is_empty() {
                    let mut ui: usize = 0;
                    while ui < used.len()
                        invariant
                            0 <= ui <= used@.len(),
                        decreases used@.len() - ui,
                    {
                        self.got.store(used[ui].1);
                        ui += 1;
                    }
                    if used.len() > 1 {
                        self.done_cnt.fetch_add((used.len() - 1) as u32);
                    }
                    return true;
                }
                false
            };
            let ok = self.wq.wait_until_deadline(
                cond,
                Some(step),
                false,
            );
            if ok {
                break;
            }
        }
        let got = rng_copy_len(self.got.load(), n, out.len());
        if got > 0 {
            crate::memory::read_virt_bytes(buf_va, &mut out[..got]);
            crate::random::add_entropy(&out[..got], (got as u32) * 8);
        }
        crate::memory::free_pages(buf_va, 0);
        got
    }
}

struct VirtioRngIrq;
exec static RNG_IRQ: VirtioRngIrq = VirtioRngIrq;

impl crate::gic::IrqHandler for VirtioRngIrq {
fn handle(&self) {
    let Some(d) = get() else { return };
    if !d.using_msix.load() {
        let _ = d.t.ack_irq();
    }
    if crate::virtio::status_needs_reset(d.t.status()) {
        if d.t.recover_if_needed(0) {
            if let Some(nq) = Queue::new(&d.t, 0, 8) {
                let mut qg = d.q.lock_irqsave_inv();
                *qg.borrow_mut() = nq;
                qg.unlock();
                d.t.driver_ok();
            }
        }
        return;
    }
    let mut qg = d.q.lock_irqsave_inv();
    let used = qg.borrow_mut().poll();
    qg.unlock();
    if !used.is_empty() {
        let mut ui: usize = 0;
        while ui < used.len()
            invariant
                0 <= ui <= used@.len(),
            decreases used@.len() - ui,
        {
            d.got.store(used[ui].1);
            let ts = vfs::vops::u64_to_le(crate::time::now_ns());
            crate::random::add_entropy(&ts, 2);
            ui += 1;
        }
        d.done_cnt.fetch_add(used.len() as u32);
        d.wq.wake_all();
    }
}
}

} // verus!
