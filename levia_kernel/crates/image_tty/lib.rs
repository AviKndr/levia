#![cfg_attr(not(test), no_std)]
//! Device routing, Termios/Termios2 conversions, TTY ring/line discipline, and ANSI parser crate.
extern crate alloc;

pub mod devices;
pub mod drm;
pub mod input;
pub mod tty;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
