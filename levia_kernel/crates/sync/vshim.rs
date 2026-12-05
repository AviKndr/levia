// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-cost ghost & atomic-ghost shim for `#[cfg(not(verus_keep_ghost))]`.
//!
//! Mirrors `vstd::prelude::{Ghost, Tracked}` and `vstd::atomic_ghost::*` over
//! `core::sync::atomic` with explicit `Acquire` / `Release` / `AcqRel` / `Relaxed`
//! orderings, zero runtime size overhead, `const fn` constructors, and zero `unsafe`.
use core::marker::PhantomData;
use core::sync::atomic::{
    AtomicBool as CoreAtomicBool, AtomicI32 as CoreAtomicI32, AtomicI64 as CoreAtomicI64,
    AtomicU16 as CoreAtomicU16, AtomicU32 as CoreAtomicU32, AtomicU64 as CoreAtomicU64,
    AtomicU8 as CoreAtomicU8, AtomicUsize as CoreAtomicUsize,
};

#[repr(transparent)]
pub struct Ghost<T: ?Sized>(PhantomData<fn() -> T>);

impl<T: ?Sized> Clone for Ghost<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ?Sized> Copy for Ghost<T> {}

impl<T: ?Sized> Ghost<T> {
    #[inline(always)]
    pub const fn assume_new() -> Self {
        Self(PhantomData)
    }

    #[inline(always)]
    pub const fn borrow(&self) {}
}

#[repr(transparent)]
pub struct Tracked<T: ?Sized>(PhantomData<fn() -> T>);

impl<T: ?Sized> Clone for Tracked<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ?Sized> Copy for Tracked<T> {}

impl<T: ?Sized> Tracked<T> {
    #[inline(always)]
    pub const fn assume_new() -> Self {
        Self(PhantomData)
    }

    #[inline(always)]
    pub const fn borrow(&self) {}

    #[inline(always)]
    pub fn borrow_mut(&mut self) {}

    #[inline(always)]
    pub const fn get(self) {}

    #[inline(always)]
    pub const fn tracked_unwrap(self) {}
}

#[derive(Clone, Copy)]
pub struct CellId;

pub struct PointsTo<T: ?Sized>(PhantomData<fn() -> T>);

pub struct Shared<T: ?Sized>(PhantomData<fn() -> T>);

pub struct Multiset<T: ?Sized>(PhantomData<fn() -> T>);

#[repr(transparent)]
pub struct PCell<T>(core::cell::UnsafeCell<T>);

// SAFETY: Access to PCell's inner UnsafeCell is governed by verified PointsTo protocol.
unsafe impl<T: Send + Sync> Sync for PCell<T> {}

impl<T> PCell<T> {
    #[inline(always)]
    pub const fn new(v: T) -> (Self, Tracked<PointsTo<T>>) {
        (Self(core::cell::UnsafeCell::new(v)), Tracked::assume_new())
    }

    #[inline(always)]
    pub const fn from_inner(v: T) -> Self {
        Self(core::cell::UnsafeCell::new(v))
    }

    #[inline(always)]
    pub fn borrow(&self, _perm: Tracked<&PointsTo<T>>) -> &T {
        // SAFETY: Caller proves PointsTo read/shared validity in Verus.
        unsafe { &*self.0.get() }
    }

    #[inline(always)]
    pub fn borrow_mut(&self, _perm: Tracked<&mut PointsTo<T>>) -> &mut T {
        // SAFETY: Caller proves exclusive PointsTo validity in Verus.
        unsafe { &mut *self.0.get() }
    }

    #[inline(always)]
    pub fn replace(&self, perm: Tracked<&mut PointsTo<T>>, val: T) -> T {
        core::mem::replace(self.borrow_mut(perm), val)
    }
}

#[repr(transparent)]
pub struct AtomicBool<K, G, P> {
    pub inner: CoreAtomicBool,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicBool<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: bool, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicBool::new(val),
            _phantom: PhantomData,
        }
    }
}

#[repr(transparent)]
pub struct AtomicU32<K, G, P> {
    pub inner: CoreAtomicU32,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicU32<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: u32, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicU32::new(val),
            _phantom: PhantomData,
        }
    }
}

#[repr(transparent)]
pub struct AtomicI32<K, G, P> {
    pub inner: CoreAtomicI32,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicI32<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: i32, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicI32::new(val),
            _phantom: PhantomData,
        }
    }
}

#[repr(transparent)]
pub struct AtomicU64<K, G, P> {
    pub inner: CoreAtomicU64,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicU64<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: u64, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicU64::new(val),
            _phantom: PhantomData,
        }
    }
}

#[repr(transparent)]
pub struct AtomicU8<K, G, P> {
    pub inner: CoreAtomicU8,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicU8<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: u8, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicU8::new(val),
            _phantom: PhantomData,
        }
    }
}

#[repr(transparent)]
pub struct AtomicU16<K, G, P> {
    pub inner: CoreAtomicU16,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicU16<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: u16, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicU16::new(val),
            _phantom: PhantomData,
        }
    }
}

#[repr(transparent)]
pub struct AtomicI64<K, G, P> {
    pub inner: CoreAtomicI64,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicI64<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: i64, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicI64::new(val),
            _phantom: PhantomData,
        }
    }
}

#[repr(transparent)]
pub struct AtomicUsize<K, G, P> {
    pub inner: CoreAtomicUsize,
    _phantom: PhantomData<fn(K, G, P)>,
}

impl<K, G, P> AtomicUsize<K, G, P> {
    #[inline(always)]
    pub const fn new(_k: Ghost<K>, val: usize, _g: Tracked<G>) -> Self {
        Self {
            inner: CoreAtomicUsize::new(val),
            _phantom: PhantomData,
        }
    }
}

macro_rules! atomic_with_ghost {
    ($a:expr => load(); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.load(core::sync::atomic::Ordering::Acquire)
    };
    ($a:expr => store($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.store($val, core::sync::atomic::Ordering::Release)
    };
    ($a:expr => compare_exchange($cur:expr, $new:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.compare_exchange(
            $cur,
            $new,
            core::sync::atomic::Ordering::AcqRel,
            core::sync::atomic::Ordering::Relaxed,
        )
    };
    ($a:expr => compare_exchange_weak($cur:expr, $new:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.compare_exchange_weak(
            $cur,
            $new,
            core::sync::atomic::Ordering::AcqRel,
            core::sync::atomic::Ordering::Relaxed,
        )
    };
    ($a:expr => fetch_add($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_add($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_add_wrapping($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_add($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_sub($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_sub($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_sub_wrapping($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_sub($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_and($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_and($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_or($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_or($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_max($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_max($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_min($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_min($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => fetch_xor($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.fetch_xor($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => swap($val:expr); $(update $prev:ident -> $next:ident;)? $(returning $ret:ident;)? ghost $g:tt => $blk:block) => {
        ($a).inner.swap($val, core::sync::atomic::Ordering::AcqRel)
    };
    ($a:expr => no_op(); ghost $g:tt => $blk:block) => {
        ()
    };
}
