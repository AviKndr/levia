#![cfg_attr(not(test), no_std)]
//! Process, thread, signal, ptrace, namespace, SysV IPC, POSIX mqueue, and futex verified cores.
extern crate alloc;

pub mod futex;
pub mod ipc;
pub mod mqueue;
pub mod nsproxy;
pub mod process;
pub mod ptrace;
pub mod signal;

#[cfg(test)]
mod tests;
