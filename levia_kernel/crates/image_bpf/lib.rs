#![cfg_attr(not(test), no_std)]
//! Pure verified eBPF verifier path analyzer, BTF/map validators, bytecode interpreter, and AArch64 JIT core.
extern crate alloc;

pub mod bpf;
pub mod cells;

#[cfg(test)]
mod tests;
