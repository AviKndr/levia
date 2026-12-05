#![cfg_attr(not(test), no_std)]
//! Pure verified I/O, storage, block, anonfd, tracing, io_uring, FUSE, fanotify, DRM, AIO, and UFFD cores.
extern crate alloc;

pub mod aio;
pub mod anon;
pub mod binder;
pub mod blk;
pub mod devmodel;
pub mod drm;
pub mod fanotify;
pub mod fuse;
pub mod io_uring;
pub mod storage;
pub mod trace;
pub mod uffd;
pub mod virtio_snd;
pub mod zram;

#[cfg(test)]
mod tests;
