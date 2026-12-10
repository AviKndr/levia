// SPDX-License-Identifier: Apache-2.0
//! virtio-console: single-port `/dev/hvc0` over virtio-pci.
//! Compare drivers/char/virtio_console.c.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::devices::Termios2;
use crate::sched::WaitQueue;
use crate::virtio::{Queue, Transport};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU16Cell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::Shared;
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;
use vfs::{CharDevice, CharDeviceNode};

verus! {

pub const RX_BUF_SZ: usize = 4096;
const RX_BUFS: usize = 8;
pub const F_SIZE: u64 = 1 << 0;
pub const F_MULTIPORT: u64 = 1 << 1;
pub const F_EMERG_WRITE: u64 = 1 << 2;

pub fn console_clamp_ports(raw: u32) -> (n: u32)
    ensures
        1u32 <= n && n <= 8u32,
{
    if raw == 0 { 1 } else if raw > 8 { 8 } else { raw }
}

pub fn console_clamp_dim(v: u16, fallback: u16) -> (d: u16)
    requires fallback > 0,
    ensures d > 0,
{
    if v == 0 { fallback } else { v }
}

pub fn rx_chunk_len(used_len: u32) -> (n: usize)
    ensures
        n <= RX_BUF_SZ,
        n <= used_len as usize,
{
    let ul = used_len as usize;
    if ul < RX_BUF_SZ { ul } else { RX_BUF_SZ }
}

pub fn read_copy_len(buf_len: usize, q_len: usize) -> (n: usize)
    ensures
        n <= buf_len,
        n <= q_len,
        (buf_len > 0usize && q_len > 0usize) ==> n >= 1usize,
{
    if buf_len < q_len { buf_len } else { q_len }
}

pub fn write_chunk_len(total: usize, done: usize) -> (chunk: usize)
    requires
        done < total,
    ensures
        1usize <= chunk,
        chunk <= RX_BUF_SZ,
        done + chunk <= total,
        chunk <= u32::MAX as usize,
{
    let rem = total - done;
    if rem < RX_BUF_SZ { rem } else { RX_BUF_SZ }
}

pub fn fionread_count(q_len: usize) -> (n: i32)
    ensures
        0i32 <= n,
        q_len <= i32::MAX as usize ==> n as usize == q_len,
        q_len > i32::MAX as usize ==> n == i32::MAX,
{
    if q_len > i32::MAX as usize { i32::MAX } else { q_len as i32 }
}

pub fn default_termios_cc() -> (cc: [u8; 19])
    ensures
        cc@.len() == 19,
{
    [3, 28, 127, 21, 4, 0, 1, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0]
}

exec static RX_VQ_CLASS: LockClass = LockClass::new("virtio_con_rxq");
exec static RX_BUF_CLASS: LockClass = LockClass::new("virtio_con_rxbuf");
exec static TERM_CLASS: LockClass = LockClass::new("virtio_con_term");
exec static TX_VQ_CLASS: LockClass = LockClass::new("virtio_con_txq");
exec static TX_MUTEX_CLASS: LockClass = LockClass::new("virtio_con_txlock");
exec static DEV_CLASS: LockClass = LockClass::new("virtio_con_dev");

pub(crate) struct ConRxInv;
impl LockInv<(Queue, BTreeMap<u16, u64>)> for ConRxInv {
    open spec fn inv(v: &(Queue, BTreeMap<u16, u64>)) -> bool {
        v.0.spec_wf()
    }
}

pub(crate) struct ConTxInv;
impl LockInv<Queue> for ConTxInv {
    open spec fn inv(q: &Queue) -> bool {
        q.spec_wf()
    }
}

pub struct VirtioConsole {
    pub t: Shared<Transport>,
    pub port_id: u32,
    pub feats: u64,
    pub(crate) rows: AtomicU16Cell,
    pub(crate) cols: AtomicU16Cell,
    pub(crate) using_msix: AtomicBoolCell,
    pub(crate) rx: SpinLock<(Queue, BTreeMap<u16, u64>), ConRxInv>,
    pub(crate) rx_buf: SpinLock<VecDeque<u8>>,
    pub(crate) tx: SpinLock<Queue, ConTxInv>,
    pub(crate) tx_lock: Mutex<()>,
    pub(crate) wq: WaitQueue,
    pub(crate) termios: SpinLock<Termios2>,
}

exec static DEV: SpinLock<Option<Arc<VirtioConsole>>> = SpinLock::new(&DEV_CLASS, None);
exec static PORTS: SpinLock<Vec<Arc<VirtioConsole>>> = SpinLock::new(&DEV_CLASS, Vec::new());

pub fn get() -> Option<Arc<VirtioConsole>> { DEV.lock_irqsave().clone() }
pub fn ports() -> Vec<Arc<VirtioConsole>> { PORTS.lock_irqsave().clone() }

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

fn fill_rx_ring(rxq: &mut Queue, bmap: &mut BTreeMap<u16, u64>)
    requires
        old(rxq).spec_wf(),
    ensures
        final(rxq).spec_wf(),
{
    let qsz = rxq.queue_size();
    let cap = if qsz < RX_BUFS as u16 { qsz } else { RX_BUFS as u16 };
    let mut i: u16 = 0;
    while i < cap
        invariant
            0 <= i <= cap,
            rxq.spec_wf(),
        decreases cap - i,
    {
        let Some(va) = crate::memory::alloc_pages(0) else { break };
        if let Some(id) = rxq.submit(&[(crate::memory::v2p(va), RX_BUF_SZ as u32, true)]) {
            bmap.insert(id, va);
        } else {
            crate::memory::free_pages(va, 0);
            break;
        }
        i += 1;
    }
}

fn free_rx_map(bmap: &BTreeMap<u16, u64>) {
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

fn make_port(
    t_arc: Shared<Transport>,
    port_id: u32,
    feats: u64,
    rows: u16,
    cols: u16,
    msix: bool,
    r_q: Queue,
    bmap: BTreeMap<u16, u64>,
    t_q: Queue,
    cc: [u8; 19],
) -> Arc<VirtioConsole>
    requires
        r_q.spec_wf(),
        t_q.spec_wf(),
{
    Arc::new(VirtioConsole {
        t: t_arc,
        port_id,
        feats,
        rows: AtomicU16Cell::new(rows),
        cols: AtomicU16Cell::new(cols),
        using_msix: AtomicBoolCell::new(msix),
        rx: SpinLock::new_inv(&RX_VQ_CLASS, (r_q, bmap)),
        rx_buf: SpinLock::new(&RX_BUF_CLASS, VecDeque::new()),
        tx: SpinLock::new_inv(&TX_VQ_CLASS, t_q),
        tx_lock: Mutex::new(&TX_MUTEX_CLASS, ()),
        wq: WaitQueue::new(),
        termios: SpinLock::new(&TERM_CLASS, Termios2 { iflag: 0o400, oflag: 5, cflag: 0o2277, lflag: 0o73, line: 0, cc, ispeed: 38400, ospeed: 38400 }),
    })
}

impl VirtioConsole {
    pub fn probe_transport(mut t: Transport, pci_dev: Option<&crate::pci::Dev>) -> Option<Arc<VirtioConsole>> {
        let wanted = F_SIZE | F_MULTIPORT | F_EMERG_WRITE;
        let feats = t.negotiate(wanted)?;
        let cols = if feats & F_SIZE != 0 { console_clamp_dim(t.device_read16(0), 80) } else { 80 };
        let rows = if feats & F_SIZE != 0 { console_clamp_dim(t.device_read16(2), 25) } else { 25 };
        let max_ports = if feats & F_MULTIPORT != 0 { console_clamp_ports(t.device_read32(4)) } else { 1 };
        let mut rxq = Queue::new(&t, 0, RX_BUFS as u16)?;
        let txq = Queue::new(&t, 1, 16)?;
        let mut bufs: BTreeMap<u16, u64> = BTreeMap::new();
        fill_rx_ring(&mut rxq, &mut bufs);
        let msix = match pci_dev {
            Some(d) => t.enable_msix(d, 0, &[0, 0]),
            None => false,
        };
        let irq = if msix && t.msix_irqs.len() > 0 { t.msix_irqs[0] } else { t.irq };
        let t_arc = Shared::new(t);
        let cc = default_termios_cc();
        let dev0 = make_port(t_arc.clone(), 0, feats, rows, cols, msix, rxq, bufs, txq, cc);
        *DEV.lock_irqsave() = Some(dev0.clone());
        {
            let mut plist = PORTS.lock_irqsave();
            plist.push(dev0.clone());
            if feats & F_MULTIPORT != 0 && max_ports > 1 {
                let mut p: u32 = 1;
                while p < max_ports
                    invariant
                        1 <= p <= max_ports,
                        max_ports <= 8u32,
                    decreases max_ports - p,
                {
                    if p >= 8 { break; }
                    let rx_idx = ((p as u16) + 1) * 2;
                    let tx_idx = rx_idx + 1;
                    let (Some(mut r_q), Some(t_q)) = (Queue::new(&*t_arc, rx_idx, RX_BUFS as u16), Queue::new(&*t_arc, tx_idx, 16)) else {
                        break;
                    };
                    let mut pb: BTreeMap<u16, u64> = BTreeMap::new();
                    fill_rx_ring(&mut r_q, &mut pb);
                    plist.push(make_port(t_arc.clone(), p, feats, rows, cols, msix, r_q, pb, t_q, cc));
                    p += 1;
                }
            }
        }
        crate::gic::register_irq(irq, "virtio_console", &CONSOLE_IRQ);
        crate::gic::register_irq_name(irq, "virtio_console");
        t_arc.driver_ok();
        let nports = PORTS.lock_irqsave().len();
        let mut kl = crate::console::KLine::new();
        kl.push_str("virtio_console: /dev/hvc0 registered (");
        kl.push_dec_u64(cols as u64);
        kl.push_str("x");
        kl.push_dec_u64(rows as u64);
        kl.push_str(", ports=");
        kl.push_dec_u64(nports as u64);
        kl.push_str("), irq ");
        kl.push_dec_u64(irq as u64);
        kl.push_str(if msix { " (MSI-X)" } else { " (INTx)" });
        kl.print_line();
        Some(dev0)
    }

    fn drain_rx(&self) -> bool {
        let mut g = self.rx.lock_irqsave_inv();
        let used = g.borrow_mut().0.poll();
        if used.is_empty() {
            g.unlock();
            return false;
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
        let mut got: Vec<u8> = Vec::new();
        let mut di: usize = 0;
        while di < done.len()
            invariant
                0 <= di <= done@.len(),
                g@.0.spec_wf(),
            decreases done@.len() - di,
        {
            let (va, len) = done[di];
            let n = rx_chunk_len(len);
            if n > 0 {
                let mut tmp = vfs::vops::vec_zeroed(n);
                crate::memory::read_virt_bytes(va, tmp.as_mut_slice());
                vfs::vops::vec_extend_from_slice(&mut got, tmp.as_slice());
            }
            let sub = g.borrow_mut().0.submit(&[(crate::memory::v2p(va), RX_BUF_SZ as u32, true)]);
            if let Some(nid) = sub {
                g.borrow_mut().1.insert(nid, va);
            } else {
                crate::memory::free_pages(va, 0);
            }
            di += 1;
        }
        g.unlock();
        if !got.is_empty() {
            let mut q = self.rx_buf.lock_irqsave();
            let mut gi: usize = 0;
            while gi < got.len()
                invariant
                    0 <= gi <= got@.len(),
                decreases got@.len() - gi,
            {
                q.push_back(got[gi]);
                gi += 1;
            }
            true
        } else {
            false
        }
    }
}

struct VirtioConsoleIrq;
exec static CONSOLE_IRQ: VirtioConsoleIrq = VirtioConsoleIrq;

impl crate::gic::IrqHandler for VirtioConsoleIrq {
fn handle(&self) {
    let list = ports();
    if list.is_empty() { return; }
    let mut acked_id: u64 = 0;
    let mut isr = 1u8;
    let mut li: usize = 0;
    while li < list.len()
        invariant
            0 <= li <= list@.len(),
        decreases list@.len() - li,
    {
        let d = &list[li];
        if crate::virtio::status_needs_reset(d.t.status()) {
            let wanted = F_SIZE | F_MULTIPORT | F_EMERG_WRITE;
            if d.port_id == 0 && d.t.recover_if_needed(wanted) {
                if let (Some(mut rxq), Some(txq)) = (Queue::new(&*d.t, 0, RX_BUFS as u16), Queue::new(&*d.t, 1, 16)) {
                    let mut bufs: BTreeMap<u16, u64> = BTreeMap::new();
                    fill_rx_ring(&mut rxq, &mut bufs);
                    let old_map = {
                        let mut rg = d.rx.lock_irqsave_inv();
                        let old = vfs::vops::mem_replace(rg.borrow_mut(), (rxq, bufs));
                        rg.unlock();
                        old.1
                    };
                    free_rx_map(&old_map);
                    let mut tg = d.tx.lock_irqsave_inv();
                    *tg.borrow_mut() = txq;
                    tg.unlock();
                    d.t.driver_ok();
                }
            }
            li += 1;
            continue;
        }
        let tid = Shared::id(&d.t);
        if acked_id != tid {
            isr = if d.using_msix.load() { 1 } else { d.t.ack_irq() };
            acked_id = tid;
        }
        if !d.using_msix.load() && (isr & 3 == 0) {
            li += 1;
            continue;
        }
        if isr & 2 != 0 && d.feats & F_SIZE != 0 {
            d.cols.store(console_clamp_dim(d.t.device_read16(0), 80));
            d.rows.store(console_clamp_dim(d.t.device_read16(2), 25));
        }
        let rx = d.drain_rx();
        let mut tg = d.tx.lock_irqsave_inv();
        let tx_done = !tg.borrow_mut().poll().is_empty();
        tg.unlock();
        if rx || tx_done || (isr & 2 != 0) {
            d.wq.wake_all();
        }
        li += 1;
    }
}
}

impl CharDeviceNode for VirtioConsole {}

impl CharDevice for VirtioConsole {
    fn poll(&self) -> u16 {
        4 | if self.rx_buf.lock_irqsave().len() == 0 { 0 } else { 1 }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _off: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        if buf.is_empty() { return Ok(0); }
        loop
            invariant
                buf@.len() > 0,
        {
            {
                let mut q = self.rx_buf.lock_irqsave();
                if q.len() != 0 {
                    let n = read_copy_len(buf.len(), q.len());
                    let mut i: usize = 0;
                    while i < n
                        invariant
                            0 <= i <= n,
                            n <= buf@.len(),
                            buf@.len() > 0,
                        decreases n - i,
                    {
                        if let Some(b) = q.pop_front() {
                            buf[i] = b;
                        } else {
                            return Ok(i);
                        }
                        i += 1;
                    }
                    return Ok(n);
                }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            let cond = || -> bool {
                !vfs::vops::vecdeque_is_empty(self.rx_buf.lock_irqsave().borrow()) || crate::signal::pending_for_current()
            };
            self.wq.wait_until_interruptible(cond);
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn write(&self, _off: u64, buf: &[u8]) -> vfs::Result<usize> {
        if buf.is_empty() { return Ok(0); }
        let _guard = self.tx_lock.lock();
        let Some(tx_va) = crate::memory::alloc_pages(0) else { return Err(ENOMEM); };
        let pa = crate::memory::v2p(tx_va);
        let mut done: usize = 0;
        while done < buf.len()
            invariant
                0 <= done <= buf@.len(),
        {
            let chunk = write_chunk_len(buf.len(), done);
            write_virt_bytes(tx_va, &buf[done..done + chunk]);
            let head = {
                let mut qg = self.tx.lock_irqsave_inv();
                let _ = qg.borrow_mut().poll();
                let res = qg.borrow_mut().submit(&[(pa, chunk as u32, false)]);
                qg.unlock();
                res
            };
            let Some(head) = head else {
                crate::memory::free_pages(tx_va, 0);
                return Err(EAGAIN);
            };
            let deadline = crate::time::now_ns().saturating_add(200_000_000);
            loop {
                let mut qg = self.tx.lock_irqsave_inv();
                let used = qg.borrow_mut().poll();
                qg.unlock();
                let mut finished = false;
                let mut ui: usize = 0;
                while ui < used.len()
                    invariant
                        0 <= ui <= used@.len(),
                    decreases used@.len() - ui,
                {
                    if used[ui].0 == head {
                        finished = true;
                        break;
                    }
                    ui += 1;
                }
                if finished || crate::time::now_ns() >= deadline { break; }
                crate::sysreg::spin_loop_hint();
                crate::sched::cond_resched();
            }
            done += chunk;
        }
        crate::memory::free_pages(tx_va, 0);
        Ok(done)
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        if let Some(res) = crate::devices::common_tty_ioctl(
            &self.termios,
            || self.rx_buf.lock_irqsave().clear(),
            vfs::mkdev(229, self.port_id),
            cmd,
            arg,
        ) {
            return res;
        }
        const TIOCGWINSZ: u32 = 0x5413;
        const TIOCSWINSZ: u32 = 0x5414;
        const FIONREAD: u32 = 0x541b;
        match cmd {
            TIOCGWINSZ => {
                if self.feats & F_SIZE != 0 {
                    self.cols.store(console_clamp_dim(self.t.device_read16(0), 80));
                    self.rows.store(console_clamp_dim(self.t.device_read16(2), 25));
                }
                let ws: [u16; 4] = [self.rows.load(), self.cols.load(), 0, 0];
                if crate::uaccess::write_val(arg, &ws).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            TIOCSWINSZ => {
                let ws: [u16; 4] = match crate::uaccess::read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                self.rows.store(console_clamp_dim(ws[0], 25));
                self.cols.store(console_clamp_dim(ws[1], 80));
                Ok(0)
            }
            FIONREAD => {
                let n = fionread_count(self.rx_buf.lock_irqsave().len());
                if crate::uaccess::write_val(arg, &n).is_err() {
                    return Err(EFAULT);
                }
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

} // verus!
