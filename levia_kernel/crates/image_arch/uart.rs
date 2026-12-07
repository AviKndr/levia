// SPDX-License-Identifier: Apache-2.0
//! PL011, the UART QEMU virt puts at 0x09000000 and the harness reads as
//! ttyAMA0. Transmit by polling the FIFO flag; receive by interrupt, echoed,
//! so the harness's serial log shows the image answering input.
use crate::sysreg::{mmio_read, mmio_write};
use sync::hooks::OnceSlot;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const DR: u64 = 0x00;
pub const FR: u64 = 0x18;
pub const LCR_H: u64 = 0x2c;
pub const CR: u64 = 0x30;
pub const IFLS: u64 = 0x34;
pub const IMSC: u64 = 0x38;
pub const ICR: u64 = 0x44;

pub const FR_TXFE: u32 = 0x80;
pub const FR_TXFF: u32 = 0x20;
pub const FR_RXFE: u32 = 0x10;
pub const PL011_TX_FIFO_DEPTH: usize = 16;
pub const CR_UARTEN: u32 = 0x01;
pub const CR_TXE: u32 = 0x100;
pub const CR_RXE: u32 = 0x200;
pub const LCR_H_WLEN8: u32 = 0x60;
pub const LCR_H_FEN: u32 = 0x10;
pub const IMSC_RXIM: u32 = 0x10;
pub const IMSC_RTIM: u32 = 0x40;
pub const ICR_ALL: u32 = 0x7ff;

pub fn pl011_lcr_h_init() -> (v: u32)
    ensures
        (v & LCR_H_WLEN8) == LCR_H_WLEN8,
        (v & LCR_H_FEN) == LCR_H_FEN,
{
    let v = LCR_H_WLEN8 | LCR_H_FEN;
    proof {
        assert((v & 0x60u32) == 0x60u32 && (v & 0x10u32) == 0x10u32) by (bit_vector)
            requires v == (0x60u32 | 0x10u32);
    }
    v
}

pub fn pl011_cr_init() -> (v: u32)
    ensures
        (v & CR_UARTEN) != 0u32,
        (v & CR_TXE) != 0u32,
        (v & CR_RXE) != 0u32,
{
    let v = CR_UARTEN | CR_TXE | CR_RXE;
    proof {
        assert((v & 0x01u32) != 0u32 && (v & 0x100u32) != 0u32 && (v & 0x200u32) != 0u32) by (bit_vector)
            requires v == (0x01u32 | 0x100u32 | 0x200u32);
    }
    v
}

pub fn pl011_tx_ready(fr: u32) -> (ready: bool)
    ensures
        ready <==> ((fr & FR_TXFF) == 0u32),
{
    (fr & FR_TXFF) == 0
}

pub fn pl011_tx_empty(fr: u32) -> (empty: bool)
    ensures
        empty <==> ((fr & FR_TXFE) != 0u32),
{
    (fr & FR_TXFE) != 0
}

pub fn pl011_rx_ready(fr: u32) -> (ready: bool)
    ensures
        ready <==> ((fr & FR_RXFE) == 0u32),
{
    (fr & FR_RXFE) == 0
}

pub fn pl011_rx_byte(dr: u32) -> (c: u8)
    ensures
        c as u32 == (dr & 0xffu32),
{
    let c = (dr & 0xff) as u8;
    proof {
        assert(((dr & 0xffu32) as u8) as u32 == (dr & 0xffu32)) by (bit_vector);
    }
    c
}

pub fn pl011_reg_offset_ok(off: u64) -> (ok: bool)
    ensures
        ok ==> (off <= 0x44u64 && off % 4u64 == 0u64),
{
    off == DR || off == FR || off == LCR_H || off == CR || off == IFLS || off == IMSC || off == ICR
}

pub trait UartRxHook: Sync {
    fn on_rx(&self, c: u8);
}

exec static RX_HOOK: OnceSlot<Option<&'static dyn UartRxHook>> = OnceSlot::new(None);

pub fn set_rx_hook<H: UartRxHook + 'static>(h: &'static H) {
    RX_HOOK.set(Some(h));
}

pub fn init(base: u64) {
    mmio_write(base.wrapping_add(CR), 0);
    mmio_write(base.wrapping_add(LCR_H), pl011_lcr_h_init());
    mmio_write(base.wrapping_add(IFLS), 0);
    mmio_write(base.wrapping_add(IMSC), 0);
    mmio_write(base.wrapping_add(ICR), ICR_ALL);
    mmio_write(base.wrapping_add(CR), pl011_cr_init());
}

#[verifier::exec_allows_no_decreases_clause]
pub fn putc(base: u64, c: u8) {
    while !pl011_tx_ready(mmio_read(base.wrapping_add(FR))) {}
    mmio_write(base.wrapping_add(DR), c as u32);
}

#[verifier::exec_allows_no_decreases_clause]
fn wait_tx_budget(base: u64) -> (n: usize)
    ensures
        1usize <= n && n <= PL011_TX_FIFO_DEPTH,
{
    loop {
        let fr = mmio_read(base.wrapping_add(FR));
        if pl011_tx_empty(fr) {
            return PL011_TX_FIFO_DEPTH;
        }
        if pl011_tx_ready(fr) {
            return 1;
        }
    }
}

pub fn put_bytes_crlf(base: u64, b: &[u8]) {
    let n = b.len();
    let mut i: usize = 0;
    let mut budget: usize = 0;
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let ch = b[i];
        if ch == b'\n' {
            if budget == 0 {
                budget = wait_tx_budget(base);
            }
            mmio_write(base.wrapping_add(DR), b'\r' as u32);
            budget -= 1;
        }
        if budget == 0 {
            budget = wait_tx_budget(base);
        }
        mmio_write(base.wrapping_add(DR), ch as u32);
        budget -= 1;
        i += 1;
    }
}

pub fn enable_rx_irq(base: u64) {
    mmio_write(base.wrapping_add(IMSC), IMSC_RXIM | IMSC_RTIM);
}

/// The receive interrupt: drain the FIFO, echo, clear.
#[verifier::exec_allows_no_decreases_clause]
pub fn handle_irq(base: u64) {
    while pl011_rx_ready(mmio_read(base.wrapping_add(FR))) {
        let c = pl011_rx_byte(mmio_read(base.wrapping_add(DR)));
        // Input goes to the tty's line discipline once there is one (M6);
        // before that, the M1 behaviour: echo.
        match RX_HOOK.get() {
            Some(h) => h.on_rx(c),
            None => {
                putc(base, c);
                if c == b'\r' {
                    putc(base, b'\n');
                }
            }
        }
    }
    mmio_write(base.wrapping_add(ICR), IMSC_RXIM | IMSC_RTIM);
}

} // verus!
