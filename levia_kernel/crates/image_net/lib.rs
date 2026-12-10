#![cfg_attr(not(test), no_std)]
//! Verified Sans-IO networking protocol cores (iface, inet, ip, ipv6, sock, netlink, packet, raw, tcp, udp, unix, vsock).
extern crate alloc;

pub mod iface;
pub mod inet;
pub mod ip;
pub mod ipconfig;
pub mod ipv6;
pub mod netlink;
pub mod packet;
pub mod raw;
pub mod sock;
pub mod tcp;
pub mod udp;
pub mod unix;
pub mod vsock;
pub mod xfrm;
pub mod xtables;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
