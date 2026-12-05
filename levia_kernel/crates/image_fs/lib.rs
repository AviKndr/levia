#![cfg_attr(not(test), no_std)]
//! Filesystem locks, overlayfs, ELF64 validation, and module metadata/vermagic crate.
extern crate alloc;

pub mod elf;
pub mod erofs;
pub mod kexec_core;
pub mod locks;
pub mod module;
pub mod overlayfs;
pub mod verity;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
