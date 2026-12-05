#![cfg_attr(not(test), no_std)]
//! Security policy, DAC/capabilities, seccomp, Landlock, eBPF verifier/encoder, and keyring cores.
extern crate alloc;

pub mod bpf;
pub mod crypto;
pub mod keys;
pub mod landlock;
pub mod perm;
pub mod seccomp;
pub mod selinux;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
