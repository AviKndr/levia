// SPDX-License-Identifier: Apache-2.0
//! AF_VSOCK sockets (net/vmw_vsock/af_vsock.c): local CID loopback + protocol registration.
extern crate alloc;

use super::{
    ByteQueue, Common, Socket, AF_VSOCK, EADDRINUSE, ECONNREFUSED, ECONNRESET,
    EISCONN, ENOTCONN, EOPNOTSUPP_, EPIPE, EPROTONOSUPPORT, ESOCKTNOSUPPORT, POLLERR,
    POLLHUP, POLLIN, POLLOUT, SOCK_DGRAM, SOCK_SEQPACKET, SOCK_STREAM,
};
use crate::process::File;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::vec::Vec;
use sync::hooks::AtomicU32Cell;
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::{LockInv, SpinLock};
use vfs::errno::{EFAULT, EINVAL, ENODEV};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::vsock::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum State {
    Unbound,
    Bound,
    Listening,
    Connected,
    Closed,
}

pub struct Inner {
    pub state: State,
    pub local: Option<VsockAddr>,
    pub remote: Option<VsockAddr>,
    pub peer: Option<WeakShared<VsockSocket>>,
    pub accept_q: VecDeque<Shared<VsockSocket>>,
    pub backlog: usize,
    pub rx_stream: ByteQueue,
    pub rx_dgram: VecDeque<(VsockAddr, Vec<u8>)>,
    pub shut_rd: bool,
    pub shut_wr: bool,
}

exec static VSOCK_STATE_CLASS: LockClass = LockClass::new("vsock_state");
exec static VSOCK_TABLE_CLASS: LockClass = LockClass::new("vsock_table");
exec static TABLE: SpinLock<BTreeMap<(u32, u32, u32), WeakShared<VsockSocket>>> =
    SpinLock::new(&VSOCK_TABLE_CLASS, BTreeMap::new());
exec static NEXT_PORT: AtomicU32Cell = AtomicU32Cell::new(1024);

pub(crate) struct VsockInv;
impl LockInv<Inner> for VsockInv {
    open spec fn inv(v: &Inner) -> bool {
        v.rx_stream.inv()
    }
}

pub struct VsockSocket {
    common: Common,
    ty: u32,
    proto: u32,
    inner: SpinLock<Inner, VsockInv>,
    me: WeakShared<VsockSocket>,
}

fn table_prune_dead(tbl: &mut BTreeMap<(u32, u32, u32), WeakShared<VsockSocket>>) {
    let keys = vfs::vops::btree_keys(tbl);
    let mut dead: Vec<(u32, u32, u32)> = Vec::new();
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if let Some(w) = tbl.get(&k) {
            if w.strong_count() == 0 {
                dead.push(k);
            }
        }
        ki += 1;
    }
    let mut i: usize = 0;
    while i < dead.len()
        invariant i <= dead@.len(),
        decreases dead@.len() - i,
    {
        tbl.remove(&dead[i]);
        i += 1;
    }
}

fn table_lookup(ty: u32, cid: u32, port: u32) -> Option<Shared<VsockSocket>> {
    let tbl = TABLE.lock_irqsave();
    match tbl.get(&(ty, cid, port)) {
        Some(w) => w.upgrade(),
        None => None,
    }
}

fn peer_upgrade(peer: &Option<WeakShared<VsockSocket>>) -> Option<Shared<VsockSocket>> {
    match peer {
        Some(w) => w.upgrade(),
        None => None,
    }
}

fn stream_peer_eof(peer: &Option<WeakShared<VsockSocket>>) -> bool {
    match peer_upgrade(peer) {
        Some(p) => {
            let pg = p.inner.lock_irqsave_inv();
            let eof = pg.borrow().shut_wr || pg.borrow().state == State::Closed;
            pg.unlock();
            eof
        }
        None => true,
    }
}

impl VsockSocket {
    fn alloc_port(ty: u32, cid: u32) -> u32 {
        let tbl = TABLE.lock_irqsave();
        let mut step: usize = 0;
        while step < 65536
            decreases 65536 - step,
        {
            let p = vsock_port_clamp(NEXT_PORT.fetch_add(1));
            if !tbl.contains_key(&(ty, cid, p)) {
                return p;
            }
            step += 1;
        }
        NEXT_PORT.fetch_add(1)
    }

    fn bind_addr(&self, mut addr: VsockAddr) -> Result<(), i32> {
        let cid = vsock_bind_cid(addr.cid)?;
        let port = if addr.port == VMADDR_PORT_ANY { Self::alloc_port(self.ty, cid) } else { addr.port };
        addr.cid = cid;
        addr.port = port;
        {
            let mut tbl = TABLE.lock_irqsave();
            table_prune_dead(&mut tbl);
            if tbl.contains_key(&(self.ty, cid, port)) {
                return Err(EADDRINUSE);
            }
            tbl.insert((self.ty, cid, port), self.me.clone());
        }
        let mut g = self.inner.lock_irqsave_inv();
        if g.borrow().local.is_some() {
            g.unlock();
            return Err(EINVAL);
        }
        {
            let gref = g.borrow_mut();
            gref.local = Some(addr);
            if gref.state == State::Unbound {
                gref.state = State::Bound;
            }
        }
        g.unlock();
        Ok(())
    }

    fn ensure_bound(&self) -> Result<VsockAddr, i32> {
        let cur_local = {
            let g = self.inner.lock_irqsave_inv();
            let loc = g.borrow().local;
            g.unlock();
            loc
        };
        if let Some(a) = cur_local {
            return Ok(a);
        }
        self.bind_addr(VsockAddr { cid: VMADDR_CID_LOCAL, port: VMADDR_PORT_ANY })?;
        let loc2 = {
            let g = self.inner.lock_irqsave_inv();
            let loc = g.borrow().local;
            g.unlock();
            loc
        };
        match loc2 {
            Some(a) => Ok(a),
            None => Err(EINVAL),
        }
    }
}

impl Socket for VsockSocket {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { AF_VSOCK }
    fn sock_type(&self) -> u32 { self.ty }
    fn protocol(&self) -> u32 { self.proto }

    fn bind(&self, addr: &[u8]) -> Result<(), i32> {
        let a = VsockAddr::parse(addr)?;
        self.bind_addr(a)
    }

    fn listen(&self, backlog: i32) -> Result<(), i32> {
        if self.ty == SOCK_DGRAM {
            return Err(EOPNOTSUPP_);
        }
        let mut g = self.inner.lock_irqsave_inv();
        if g.borrow().local.is_none() {
            g.unlock();
            return Err(EINVAL);
        }
        match g.borrow().state {
            State::Bound | State::Listening => {}
            _ => {
                g.unlock();
                return Err(EINVAL);
            }
        }
        {
            let gref = g.borrow_mut();
            gref.state = State::Listening;
            gref.backlog = vsock_backlog_clamp(backlog);
        }
        g.unlock();
        Ok(())
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn accept(&self, nonblock: bool) -> Result<(super::SocketHandle, Vec<u8>), i32> {
        if self.ty == SOCK_DGRAM {
            return Err(EOPNOTSUPP_);
        }
        let init_state = {
            let g = self.inner.lock_irqsave_inv();
            let st = g.borrow().state;
            g.unlock();
            st
        };
        if init_state != State::Listening {
            return Err(EINVAL);
        }
        loop {
            let child = {
                let mut g = self.inner.lock_irqsave_inv();
                let c = g.borrow_mut().accept_q.pop_front();
                g.unlock();
                c
            };
            if let Some(child) = child {
                let peer = match child.peername() {
                    Ok(p) => p,
                    Err(_) => VsockAddr { cid: VMADDR_CID_LOCAL, port: 0 }.encode(),
                };
                return Ok((super::SocketHandle::Vsock(child), peer));
            }
            self.common.wait(nonblock, false, || {
                let g = self.inner.lock_irqsave_inv();
                let ready = g.borrow().accept_q.len() != 0;
                g.unlock();
                ready
            })?;
        }
    }

    fn connect(&self, addr: &[u8], _nonblock: bool) -> Result<(), i32> {
        let target = VsockAddr::parse(addr)?;
        let target_cid = vsock_connect_cid(target.cid)?;
        if self.ty == SOCK_DGRAM {
            self.ensure_bound()?;
            let mut g = self.inner.lock_irqsave_inv();
            {
                let gref = g.borrow_mut();
                gref.remote = Some(VsockAddr { cid: target_cid, port: target.port });
                gref.state = State::Connected;
            }
            g.unlock();
            return Ok(());
        }
        let cur_state = {
            let g = self.inner.lock_irqsave_inv();
            let st = g.borrow().state;
            g.unlock();
            st
        };
        if cur_state == State::Connected {
            return Err(EISCONN);
        }
        if cur_state == State::Listening {
            return Err(EINVAL);
        }
        let local = self.ensure_bound()?;
        let listener = match table_lookup(self.ty, target_cid, target.port) {
            Some(l) => l,
            None => return Err(ECONNREFUSED),
        };
        let (slot, me) = Shared::new_slot();
        let server_side = slot.finish(VsockSocket {
            common: Common::with_ns(self.common.ns.clone()),
            ty: self.ty,
            proto: self.proto,
            inner: SpinLock::new_inv(&VSOCK_STATE_CLASS, Inner {
                state: State::Connected,
                local: Some(VsockAddr { cid: target_cid, port: target.port }),
                remote: Some(local),
                peer: Some(self.me.clone()),
                accept_q: VecDeque::new(),
                backlog: 0,
                rx_stream: ByteQueue::new(),
                rx_dgram: VecDeque::new(),
                shut_rd: false,
                shut_wr: false,
            }),
            me,
        });
        {
            let mut lg = listener.inner.lock_irqsave_inv();
            let lref = lg.borrow_mut();
            if lref.state != State::Listening || lref.accept_q.len() >= lref.backlog {
                lg.unlock();
                return Err(ECONNREFUSED);
            }
            lref.accept_q.push_back(server_side.clone());
            lg.unlock();
        }
        listener.common.wake();
        {
            let mut g = self.inner.lock_irqsave_inv();
            {
                let gref = g.borrow_mut();
                gref.remote = Some(VsockAddr { cid: target_cid, port: target.port });
                gref.peer = Some(Shared::downgrade(&server_side));
                gref.state = State::Connected;
            }
            g.unlock();
        }
        self.common.wake();
        Ok(())
    }

    fn send(&self, data: &[u8], to: Option<&[u8]>, _flags: u32, _nonblock: bool, _rights: Vec<Shared<File>>) -> Result<usize, i32> {
        if self.ty == SOCK_DGRAM {
            let dst = if let Some(raw) = to {
                VsockAddr::parse(raw)?
            } else {
                let g = self.inner.lock_irqsave_inv();
                let rem = g.borrow().remote;
                g.unlock();
                match rem {
                    Some(r) => r,
                    None => return Err(ENOTCONN),
                }
            };
            if dst.cid != VMADDR_CID_LOCAL {
                return Err(ENODEV);
            }
            let src = self.ensure_bound()?;
            let peer = match table_lookup(SOCK_DGRAM, dst.cid, dst.port) {
                Some(p) => p,
                None => return Err(ECONNREFUSED),
            };
            {
                let mut pg = peer.inner.lock_irqsave_inv();
                let cur_cnt = pg.borrow().rx_dgram.len();
                let mut cur_bytes: usize = 0;
                if cur_cnt < 256usize {
                    let q = &pg.borrow().rx_dgram;
                    let mut qi: usize = 0;
                    while qi < q.len()
                        invariant 0 <= qi <= q@.len(),
                        decreases q@.len() - qi,
                    {
                        cur_bytes = cur_bytes.saturating_add(q[qi].1.len());
                        qi += 1;
                    }
                }
                if cur_cnt >= 256usize || cur_bytes.saturating_add(data.len()) > 2 * 1024 * 1024 {
                    pg.unlock();
                    return Err(super::EAGAIN);
                }
                let Some(pkt) = vfs::vops::try_vec_from_slice(data) else {
                    pg.unlock();
                    return Err(vfs::errno::ENOMEM);
                };
                pg.borrow_mut().rx_dgram.push_back((src, pkt));
                pg.unlock();
            }
            peer.common.wake();
            return Ok(data.len());
        }
        let peer = {
            let g = self.inner.lock_irqsave_inv();
            let gref = g.borrow();
            if gref.shut_wr {
                g.unlock();
                return Err(EPIPE);
            }
            if gref.state != State::Connected {
                g.unlock();
                return Err(ENOTCONN);
            }
            let p_opt = peer_upgrade(&gref.peer);
            g.unlock();
            match p_opt {
                Some(p) => p,
                None => return Err(ECONNRESET),
            }
        };
        {
            let mut pg = peer.inner.lock_irqsave_inv();
            let pref = pg.borrow_mut();
            if pref.shut_rd || pref.state == State::Closed {
                pg.unlock();
                return Err(EPIPE);
            }
            if self.ty == SOCK_SEQPACKET {
                let src = VsockAddr { cid: VMADDR_CID_LOCAL, port: 0 };
                let mut cur_bytes: usize = 0;
                if pref.rx_dgram.len() < 256usize {
                    let mut qi: usize = 0;
                    while qi < pref.rx_dgram.len()
                        invariant 0 <= qi <= pref.rx_dgram@.len(),
                        decreases pref.rx_dgram@.len() - qi,
                    {
                        cur_bytes = cur_bytes.saturating_add(pref.rx_dgram[qi].1.len());
                        qi += 1;
                    }
                }
                if pref.rx_dgram.len() >= 256usize || cur_bytes.saturating_add(data.len()) > 2 * 1024 * 1024 {
                    pg.unlock();
                    return Err(super::EAGAIN);
                }
                let Some(pkt) = vfs::vops::try_vec_from_slice(data) else {
                    pg.unlock();
                    return Err(vfs::errno::ENOMEM);
                };
                pref.rx_dgram.push_back((src, pkt));
            } else {
                if data.len() > 2 * 1024 * 1024 || pref.rx_stream.len().saturating_add(data.len()) > 2 * 1024 * 1024 {
                    pg.unlock();
                    return Err(super::EAGAIN);
                }
                pref.rx_stream.push(data);
            }
            pg.unlock();
        }
        peer.common.wake();
        Ok(data.len())
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn recv(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>), i32> {
        let peek = flags & super::MSG_PEEK != 0;
        if self.ty != SOCK_STREAM {
            loop {
                {
                    let mut g = self.inner.lock_irqsave_inv();
                    let pkt_opt = if peek {
                        match vfs::vops::vecdeque_front(&g.borrow().rx_dgram) {
                            Some((src, pkt)) => Some((*src, vfs::vops::vec_from_slice(pkt))),
                            None => None,
                        }
                    } else {
                        g.borrow_mut().rx_dgram.pop_front()
                    };
                    if let Some((src, pkt)) = pkt_opt {
                        g.unlock();
                        let n = if buf.len() < pkt.len() { buf.len() } else { pkt.len() };
                        vfs::vops::slice_copy(&mut buf[..n], &pkt[..n]);
                        return Ok((n, pkt.len(), Some(src.encode()), Vec::new()));
                    }
                    let eof_seq = self.ty == SOCK_SEQPACKET && (g.borrow().shut_rd || peer_upgrade(&g.borrow().peer).is_none());
                    g.unlock();
                    if eof_seq {
                        return Ok((0, 0, None, Vec::new()));
                    }
                }
                self.common.wait(nonblock, false, || {
                    let g = self.inner.lock_irqsave_inv();
                    let gref = g.borrow();
                    let r = (gref.rx_dgram.len() != 0) || (self.ty == SOCK_SEQPACKET && (gref.shut_rd || peer_upgrade(&gref.peer).is_none()));
                    g.unlock();
                    r
                })?;
            }
        }
        loop {
            let eof = {
                let mut g = self.inner.lock_irqsave_inv();
                if !g.borrow().rx_stream.is_empty() {
                    let slen = g.borrow().rx_stream.len();
                    let n = if buf.len() < slen { buf.len() } else { slen };
                    g.borrow().rx_stream.copy_out(0, &mut buf[..n]);
                    if !peek {
                        g.borrow_mut().rx_stream.consume(n);
                    }
                    let rem = match g.borrow().remote {
                        Some(r) => Some(r.encode()),
                        None => None,
                    };
                    g.unlock();
                    return Ok((n, n, rem, Vec::new()));
                }
                if g.borrow().state != State::Connected {
                    g.unlock();
                    return Err(ENOTCONN);
                }
                let r = g.borrow().shut_rd || stream_peer_eof(&g.borrow().peer);
                g.unlock();
                r
            };
            if eof {
                return Ok((0, 0, None, Vec::new()));
            }
            self.common.wait(nonblock, false, || {
                let g = self.inner.lock_irqsave_inv();
                let gref = g.borrow();
                let r = !gref.rx_stream.is_empty() || gref.shut_rd || stream_peer_eof(&gref.peer);
                g.unlock();
                r
            })?;
        }
    }

    fn shutdown(&self, how: u32) -> Result<(), i32> {
        let peer = {
            let mut g = self.inner.lock_irqsave_inv();
            let gref = g.borrow_mut();
            if gref.state != State::Connected {
                g.unlock();
                return Err(ENOTCONN);
            }
            if how == 0 || how == 2 {
                gref.shut_rd = true;
            }
            if how == 1 || how == 2 {
                gref.shut_wr = true;
            }
            let p = peer_upgrade(&gref.peer);
            g.unlock();
            p
        };
        self.common.wake();
        if let Some(p) = peer {
            p.common.wake();
        }
        Ok(())
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let g = self.inner.lock_irqsave_inv();
        let loc = g.borrow().local;
        g.unlock();
        let a = match loc {
            Some(x) => x,
            None => VsockAddr { cid: VMADDR_CID_ANY, port: VMADDR_PORT_ANY },
        };
        Ok(a.encode())
    }

    fn peername(&self) -> Result<Vec<u8>, i32> {
        let g = self.inner.lock_irqsave_inv();
        let gref = g.borrow();
        if gref.state != State::Connected {
            g.unlock();
            return Err(ENOTCONN);
        }
        let rem = gref.remote;
        g.unlock();
        match rem {
            Some(r) => Ok(r.encode()),
            None => Err(ENOTCONN),
        }
    }

    fn poll(&self) -> u16 {
        let g = self.inner.lock_irqsave_inv();
        let gref = g.borrow();
        let res = match gref.state {
            State::Listening => if gref.accept_q.len() == 0 { 0 } else { POLLIN },
            State::Connected => {
                let mut m = if gref.shut_wr { 0 } else { POLLOUT };
                let has_rx = if self.ty == SOCK_STREAM { !gref.rx_stream.is_empty() } else { !vfs::vops::vecdeque_is_empty(&gref.rx_dgram) };
                if has_rx || gref.shut_rd {
                    m |= POLLIN;
                }
                if stream_peer_eof(&gref.peer) {
                    m |= POLLIN | POLLHUP;
                }
                m
            }
            State::Closed => POLLHUP | POLLERR,
            _ => if self.ty == SOCK_DGRAM {
                POLLOUT | if !vfs::vops::vecdeque_is_empty(&gref.rx_dgram) { POLLIN } else { 0 }
            } else {
                0
            },
        };
        g.unlock();
        res
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        if cmd == IOCTL_VM_SOCKETS_GET_LOCAL_CID {
            return match crate::uaccess::write_val(arg, &VMADDR_CID_LOCAL) {
                Ok(()) => Ok(0),
                Err(_) => Err(EFAULT),
            };
        }
        Err(EOPNOTSUPP_)
    }

    fn release(&self) {
        let (local, peer) = {
            let mut g = self.inner.lock_irqsave_inv();
            let gref = g.borrow_mut();
            gref.state = State::Closed;
            let l = gref.local.take();
            let p = peer_upgrade(&gref.peer.take());
            g.unlock();
            (l, p)
        };
        if let Some(a) = local {
            TABLE.lock_irqsave().remove(&(self.ty, a.cid, a.port));
        }
        if let Some(p) = peer {
            p.common.wake();
        }
    }
}

pub fn create(ty: u32, proto: u32) -> Result<super::SocketHandle, i32> {
    match ty {
        SOCK_STREAM | SOCK_DGRAM | SOCK_SEQPACKET => {}
        _ => return Err(ESOCKTNOSUPPORT),
    }
    if proto != 0 {
        return Err(EPROTONOSUPPORT);
    }
    let (slot, me) = Shared::new_slot();
    let s = slot.finish(VsockSocket {
        common: Common::new(),
        ty,
        proto,
        inner: SpinLock::new_inv(&VSOCK_STATE_CLASS, Inner {
            state: State::Unbound,
            local: None,
            remote: None,
            peer: None,
            accept_q: VecDeque::new(),
            backlog: 0,
            rx_stream: ByteQueue::new(),
            rx_dgram: VecDeque::new(),
            shut_rd: false,
            shut_wr: false,
        }),
        me,
    });
    Ok(super::SocketHandle::Vsock(s))
}

} // verus!
