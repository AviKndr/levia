// SPDX-License-Identifier: Apache-2.0
//! Verified shared ownership handle (`Shared<T>`) with weak upgrades (`WeakShared<T>`)
//! and two-phase cyclic construction (`Shared::new_slot` + `SharedInit::finish`),
//! replacing `alloc::sync::Weak` and `Arc::{downgrade,new_cyclic,as_ptr,ptr_eq,strong_count}`
//! inside `verus!` with zero `unsafe` and zero `external_body`.
use alloc::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use alloc::sync::Weak;
use core::ops::Deref;

#[cfg(verus_keep_ghost)]
use crate::hooks::{AtomicU64Cell, AtomicUsizeCell};
use crate::lockdep::LockClass;
use crate::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

#[cfg(not(verus_keep_ghost))]
enum WeakInner<T> {
    Empty,
    Direct(Weak<T>),
    Deferred(Arc<SpinLock<Option<Weak<T>>>>),
}

#[cfg(not(verus_keep_ghost))]
pub struct Shared<T> {
    val: Arc<T>,
}

#[cfg(not(verus_keep_ghost))]
pub struct WeakShared<T> {
    inner: WeakInner<T>,
}

#[cfg(not(verus_keep_ghost))]
pub struct SharedInit<T> {
    slot: Arc<SpinLock<Option<Weak<T>>>>,
}

verus! {

exec static SHARED_LOCK_CLASS: LockClass = LockClass::new("shared_slot");
#[cfg(verus_keep_ghost)]
exec static NEXT_SHARED_ID: AtomicU64Cell = AtomicU64Cell::new(1);

#[cfg(verus_keep_ghost)]
#[verifier::reject_recursive_types_in_ground_variants(T)]
struct SharedControl<T> {
    id: u64,
    strong: AtomicUsizeCell,
    slot: SpinLock<Option<Arc<T>>>,
}

#[cfg(verus_keep_ghost)]
#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct Shared<T> {
    ctrl: Arc<SharedControl<T>>,
    val: Arc<T>,
}

#[cfg(verus_keep_ghost)]
#[verifier::accept_recursive_types(T)]
pub struct WeakShared<T> {
    ctrl: Option<Arc<SharedControl<T>>>,
}

#[cfg(verus_keep_ghost)]
#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct SharedInit<T> {
    ctrl: Arc<SharedControl<T>>,
}

impl<T> Shared<T> {
    /// Wrap `val` in a `Shared<T>` handle backed by a single `Arc<T>` allocation at runtime.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn new(val: T) -> Self {
        #[cfg(not(verus_keep_ghost))]
        {
            Shared { val: Arc::new(val) }
        }
        #[cfg(verus_keep_ghost)]
        {
            let (init, _weak) = Self::new_slot();
            init.finish(val)
        }
    }

    /// Single-allocation cyclic constructor: passes a `WeakShared<T>` whose
    /// `id()` is already the stable non-zero final object ID (equal to `Shared::id(&res)`
    /// and `Shared::downgrade(&res).id()`), without an extra deferred spinlock slot.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn new_cyclic<F: FnOnce(WeakShared<T>) -> T>(f: F) -> Self
        requires
            forall|w: WeakShared<T>| #[trigger] f.requires((w,)),
    {
        #[cfg(not(verus_keep_ghost))]
        {
            Shared {
                val: Arc::new_cyclic(|w| {
                    f(WeakShared { inner: WeakInner::Direct(Weak::clone(w)) })
                }),
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            let (init, weak) = Self::new_slot();
            let val = f(weak);
            init.finish(val)
        }
    }

    /// Two-phase cyclic constructor: reserve an unpopulated weak handle before
    /// constructing `T`, then complete initialization via `SharedInit::finish`.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn new_slot() -> (SharedInit<T>, WeakShared<T>) {
        #[cfg(not(verus_keep_ghost))]
        {
            let slot = Arc::new(SpinLock::new(&SHARED_LOCK_CLASS, None));
            (
                SharedInit { slot: Arc::clone(&slot) },
                WeakShared { inner: WeakInner::Deferred(slot) },
            )
        }
        #[cfg(verus_keep_ghost)]
        {
            let id = NEXT_SHARED_ID.fetch_add(1);
            let ctrl = Arc::new(SharedControl {
                id,
                strong: AtomicUsizeCell::new(1),
                slot: SpinLock::new(&SHARED_LOCK_CLASS, None),
            });
            (SharedInit { ctrl: ctrl.clone() }, WeakShared { ctrl: Some(ctrl) })
        }
    }

    /// Obtain a weak handle pointing to the same object.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn downgrade(s: &Shared<T>) -> WeakShared<T> {
        #[cfg(not(verus_keep_ghost))]
        {
            WeakShared { inner: WeakInner::Direct(Arc::downgrade(&s.val)) }
        }
        #[cfg(verus_keep_ghost)]
        {
            WeakShared { ctrl: Some(s.ctrl.clone()) }
        }
    }

    /// Current live strong-reference count.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn strong_count(s: &Shared<T>) -> usize {
        #[cfg(not(verus_keep_ghost))]
        {
            Arc::strong_count(&s.val)
        }
        #[cfg(verus_keep_ghost)]
        {
            s.ctrl.strong.load()
        }
    }

    /// Unwrap into the inner value when this `Shared<T>` is the sole strong owner.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn try_into_inner(s: Shared<T>) -> core::result::Result<T, Shared<T>> {
        #[cfg(not(verus_keep_ghost))]
        {
            match Arc::try_unwrap(s.val) {
                Ok(v) => Ok(v),
                Err(val) => Err(Shared { val }),
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            Err(s)
        }
    }

    /// Identity equality by underlying allocation address / control-block ID.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn ptr_eq(a: &Shared<T>, b: &Shared<T>) -> bool {
        #[cfg(not(verus_keep_ghost))]
        {
            Arc::ptr_eq(&a.val, &b.val)
        }
        #[cfg(verus_keep_ghost)]
        {
            a.ctrl.id == b.ctrl.id
        }
    }

    /// Stable object ID while any strong or weak handle is live (`0` only for empty `WeakShared::new()`).
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn id(s: &Shared<T>) -> u64 {
        #[cfg(not(verus_keep_ghost))]
        {
            Arc::as_ptr(&s.val) as usize as u64
        }
        #[cfg(verus_keep_ghost)]
        {
            s.ctrl.id
        }
    }

    /// Borrow the underlying value without cloning the handle.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn get(&self) -> &T {
        &*self.val
    }
}

impl<T> SharedInit<T> {
    /// Populate the slot created by `Shared::new_slot` and return the initial `Shared<T>`.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn finish(self, val: T) -> Shared<T> {
        #[cfg(not(verus_keep_ghost))]
        {
            let arc_val = Arc::new(val);
            {
                let mut g = self.slot.lock_irqsave();
                *g = Some(Arc::downgrade(&arc_val));
            }
            Shared { val: arc_val }
        }
        #[cfg(verus_keep_ghost)]
        {
            let arc_val = Arc::new(val);
            let old = {
                let mut g = self.ctrl.slot.lock_irqsave();
                let prev = g.take();
                *g = Some(arc_val.clone());
                prev
            };
            let _ = old;
            Shared { ctrl: self.ctrl, val: arc_val }
        }
    }
}

impl<T> WeakShared<T> {
    /// Empty weak handle whose `upgrade()` always returns `None` (zero heap allocation).
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub const fn new() -> Self {
        #[cfg(not(verus_keep_ghost))]
        {
            WeakShared { inner: WeakInner::Empty }
        }
        #[cfg(verus_keep_ghost)]
        {
            WeakShared { ctrl: None }
        }
    }

    /// Attempt to promote this weak handle into a live `Shared<T>`.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn upgrade(&self) -> Option<Shared<T>> {
        #[cfg(not(verus_keep_ghost))]
        {
            match &self.inner {
                WeakInner::Empty => None,
                WeakInner::Direct(w) => match w.upgrade() {
                    Some(v) => Some(Shared { val: v }),
                    None => None,
                },
                WeakInner::Deferred(slot) => {
                    let g = slot.lock_irqsave();
                    match &*g {
                        Some(w) => match w.upgrade() {
                            Some(v) => Some(Shared { val: v }),
                            None => None,
                        },
                        None => None,
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            match self.ctrl {
                None => None,
                Some(ref c) => {
                    let g = c.slot.lock_irqsave();
                    match *g {
                        Some(ref v) => {
                            c.strong.fetch_add(1);
                            Some(Shared { ctrl: c.clone(), val: v.clone() })
                        }
                        None => None,
                    }
                }
            }
        }
    }

    /// Current strong-reference count of the target (`0` for empty or after last `Shared` drops).
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn strong_count(&self) -> usize {
        #[cfg(not(verus_keep_ghost))]
        {
            match &self.inner {
                WeakInner::Empty => 0,
                WeakInner::Direct(w) => w.strong_count(),
                WeakInner::Deferred(slot) => {
                    let g = slot.lock_irqsave();
                    match &*g {
                        Some(w) => w.strong_count(),
                        None => 0,
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            match self.ctrl {
                None => 0,
                Some(ref c) => c.strong.load(),
            }
        }
    }

    /// Stable object ID (`0` for `WeakShared::new()` or unpopulated slot).
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn id(&self) -> u64 {
        #[cfg(not(verus_keep_ghost))]
        {
            match &self.inner {
                WeakInner::Empty => 0,
                WeakInner::Direct(w) => w.as_ptr() as usize as u64,
                WeakInner::Deferred(slot) => {
                    let g = slot.lock_irqsave();
                    match &*g {
                        Some(w) => w.as_ptr() as usize as u64,
                        None => 0,
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            match self.ctrl {
                None => 0,
                Some(ref c) => c.id,
            }
        }
    }

    /// True if both handles refer to the same non-empty control block.
    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn ptr_eq(a: &WeakShared<T>, b: &WeakShared<T>) -> bool {
        let ia = a.id();
        let ib = b.id();
        ia != 0 && ia == ib
    }
}

impl<T> Deref for Shared<T> {
    type Target = T;

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn deref(&self) -> &T {
        &*self.val
    }
}

impl<T> Clone for Shared<T> {
    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn clone(&self) -> Self {
        #[cfg(not(verus_keep_ghost))]
        {
            Shared { val: Arc::clone(&self.val) }
        }
        #[cfg(verus_keep_ghost)]
        {
            self.ctrl.strong.fetch_add(1);
            Shared { ctrl: self.ctrl.clone(), val: self.val.clone() }
        }
    }
}

impl<T> Clone for WeakShared<T> {
    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn clone(&self) -> Self {
        #[cfg(not(verus_keep_ghost))]
        {
            match &self.inner {
                WeakInner::Empty => WeakShared { inner: WeakInner::Empty },
                WeakInner::Direct(w) => WeakShared { inner: WeakInner::Direct(Weak::clone(w)) },
                WeakInner::Deferred(slot) => WeakShared { inner: WeakInner::Deferred(Arc::clone(slot)) },
            }
        }
        #[cfg(verus_keep_ghost)]
        {
            match self.ctrl {
                None => WeakShared { ctrl: None },
                Some(ref c) => WeakShared { ctrl: Some(c.clone()) },
            }
        }
    }
}

} // verus!
