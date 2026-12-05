#![cfg_attr(not(test), no_std)]
//! Process VMAs, Frame helpers, scheduler state/nice math, and cgroup accounting crate.
extern crate alloc;

pub mod cgroup;
pub mod mm_ext;
pub mod numa;
pub mod psi;
pub mod sched;
pub mod usermm;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
