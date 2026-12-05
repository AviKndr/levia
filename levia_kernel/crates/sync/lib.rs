// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Lane B, milestone M4: the synchronisation layer every other subsystem
//! stands on -- spinlocks, the lock-order checker, and RCU's grace periods.
//!
//! No arch code lives here. What the arch must provide -- masking interrupts,
//! counting preemption off and on, finding the current task's held-lock
//! stack -- arrives as hooks registered once at boot (`hooks::set`). The host
//! tests leave the defaults, which do nothing, and exercise every algorithm
//! on real threads; the image registers the arm64 ones.
//!
//!   spin     ticket spinlocks and `SpinLock<T>`, plain and irqsave
//!   lockdep  the scoped lock-order checker PLAN.md decision D4 chose
//!   rcu      grace-period tracking over per-CPU quiescent states
#![cfg_attr(not(test), no_std)]
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
#[macro_use]
pub mod vshim;

pub mod hooks;
pub mod lockdep;
pub mod mutex;
pub mod rcu;
pub mod rwsem;
pub mod semaphore;
pub mod shared;
pub mod spin;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
