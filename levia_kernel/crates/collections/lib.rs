// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified `no_std` + `alloc` collections leaf crate (`VerifiedArena`, `VerifiedMap`).
//!
//! Zero unsafe code, zero `#[verifier::external_body]`, zero `outside_fn`, verified
//! under Verus `--no-cheating`.
#![cfg_attr(not(test), no_std)]

extern crate alloc;

pub mod arena;
pub mod map;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
