// SPDX-License-Identifier: Apache-2.0
//! Host tests. Each thread is a "context" with its own held-lock stack, and
//! lockdep's reports are collected per thread, so tests run in parallel
//! without reading each other's reports. Every test uses its own lock
//! classes, so the global dependency graph does not couple them either.
use crate::hooks::{self, HookOp, SyncHooks, WaitPredRef};
use crate::lockdep::{self, Held, HeldLocks, LockClass, Report};
use crate::rcu::RcuState;
use crate::spin::SpinLock;
use std::cell::RefCell;
use std::sync::Arc;

thread_local! {
    static HELD: RefCell<Box<HeldLocks>> = RefCell::new(Box::new(HeldLocks::new()));
    static REPORTS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

struct TestHooks;

impl SyncHooks for TestHooks {
    fn call_op(&self, op: HookOp) -> usize {
        match op {
            HookOp::HeldPush { class, kind, instance } => HELD.with(|h| {
                if h.borrow_mut().push(Held { class, kind, instance }) { 1 } else { 0 }
            }),
            HookOp::HeldPushIfEmpty { class, kind, instance } => HELD.with(|h| {
                let mut cur = h.borrow_mut();
                if cur.n == 0 {
                    if lockdep::is_valid_class(class) {
                        let _ = cur.push(Held { class, kind, instance });
                    }
                    0
                } else {
                    cur.n
                }
            }),
            HookOp::HeldPopMatching { class, instance } => HELD.with(|h| {
                if h.borrow_mut().pop_matching(class, instance) { 1 } else { 0 }
            }),
            HookOp::HeldSpinlocks => HELD.with(|h| h.borrow().spinlocks()),
            HookOp::HeldCount => HELD.with(|h| h.borrow().n),
            HookOp::SpinIrqEnter { class, instance } => HELD.with(|h| {
                if class == 0 {
                    return 0;
                }
                let mut cur = h.borrow_mut();
                if cur.n == 0 {
                    if lockdep::is_valid_class(class) {
                        let _ = cur.push(Held { class, kind: lockdep::Kind::Spin, instance });
                    }
                    0
                } else {
                    1 << 16
                }
            }),
            HookOp::SpinEnter { class, instance } => HELD.with(|h| {
                if class == 0 {
                    return 0;
                }
                let mut cur = h.borrow_mut();
                if cur.n == 0 {
                    if lockdep::is_valid_class(class) {
                        let _ = cur.push(Held { class, kind: lockdep::Kind::Spin, instance });
                    }
                    0
                } else {
                    1
                }
            }),
            HookOp::SpinIrqExit { class, instance, .. }
            | HookOp::SpinExit { class, instance }
            | HookOp::MutexExit { class, instance } => {
                if class == 0 {
                    return 2;
                }
                HELD.with(|h| {
                    if h.borrow_mut().pop_matching(class, instance) { 1 } else { 0 }
                })
            }
            HookOp::MutexEnter { class, instance } => HELD.with(|h| {
                let mut cur = h.borrow_mut();
                let spins = cur.spinlocks();
                let mut ret = if spins > 0 { 2 | (spins << 8) } else { 0 };
                if class != 0 {
                    if cur.n == 0 {
                        if lockdep::is_valid_class(class) {
                            let _ = cur.push(Held { class, kind: lockdep::Kind::Mutex, instance });
                        }
                    } else {
                        ret |= 1;
                    }
                }
                ret
            }),
            _ => 0,
        }
    }

    fn held_snapshot(&self, out: &mut HeldLocks) -> bool {
        HELD.with(|h| {
            let cur = h.borrow();
            out.n = cur.n;
            out.held = cur.held;
        });
        true
    }

    fn held_classes_fast(&self, out: &mut [u32; 8]) -> usize {
        HELD.with(|h| {
            let cur = h.borrow();
            if cur.n <= 8 {
                for i in 0..cur.n {
                    out[i] = cur.held[i].class;
                }
                cur.n
            } else {
                usize::MAX
            }
        })
    }

    fn report(&self, r: &Report) {
        REPORTS.with(|v| v.borrow_mut().push(format!("{r:?}")));
    }

    fn wait(&self, _addr: usize, pred: WaitPredRef<'_>) {
        while !pred.ready() {
            std::thread::yield_now();
        }
    }
}

static TEST_HOOKS: TestHooks = TestHooks;

fn setup() {
    hooks::set(&TEST_HOOKS);
    REPORTS.with(|v| v.borrow_mut().clear());
}

fn reports() -> Vec<String> {
    REPORTS.with(|v| v.borrow().clone())
}

#[test]
fn spinlock_excludes_across_threads() {
    setup();
    static C: LockClass = LockClass::new("test_counter");
    let l = Arc::new(SpinLock::new(&C, 0u64));
    let threads: Vec<_> = (0..8).map(|_| {
        let l = l.clone();
        std::thread::spawn(move || { hooks::set(&TEST_HOOKS); for _ in 0..100_000 { *l.lock() += 1; } })
    }).collect();
    for t in threads { t.join().unwrap(); }
    assert_eq!(*l.lock(), 800_000);
    assert!(!l.is_locked());
}

#[test]
fn try_lock_fails_while_held() {
    setup();
    static C: LockClass = LockClass::new("test_try");
    let l = SpinLock::new(&C, ());
    let g = l.lock();
    assert!(l.try_lock_irqsave().is_none());
    drop(g);
    assert!(l.try_lock_irqsave().is_some());
}

#[test]
fn consistent_order_is_silent() {
    setup();
    static A: LockClass = LockClass::new("test_order_a");
    static B: LockClass = LockClass::new("test_order_b");
    let (a, b) = (SpinLock::new(&A, ()), SpinLock::new(&B, ()));
    for _ in 0..3 {
        let _ga = a.lock();
        let _gb = b.lock();
    }
    assert!(reports().is_empty(), "{:?}", reports());
}

/// The exit criterion's case: A then B on one path, B then A on another.
/// Reported the first time the second order is SEEN -- no deadlock needed,
/// and here there is none, since one thread runs both paths in turn.
#[test]
fn inverted_pair_is_reported() {
    setup();
    static A: LockClass = LockClass::new("test_inv_a");
    static B: LockClass = LockClass::new("test_inv_b");
    let (a, b) = (SpinLock::new(&A, ()), SpinLock::new(&B, ()));
    { let _ga = a.lock(); let _gb = b.lock(); }
    assert!(reports().is_empty());
    { let _gb = b.lock(); let _ga = a.lock(); }
    let r = reports();
    assert_eq!(r.len(), 1, "{r:?}");
    assert!(r[0].contains("CircularDependency") && r[0].contains("test_inv_b") && r[0].contains("test_inv_a"), "{r:?}");
}

/// Across threads too: the graph is global, the held stacks per context.
#[test]
fn inverted_pair_across_threads_is_reported() {
    setup();
    static A: LockClass = LockClass::new("test_xinv_a");
    static B: LockClass = LockClass::new("test_xinv_b");
    let a = Arc::new(SpinLock::new(&A, ()));
    let b = Arc::new(SpinLock::new(&B, ()));
    let (a2, b2) = (a.clone(), b.clone());
    std::thread::spawn(move || { hooks::set(&TEST_HOOKS); let _g = a2.lock(); let _h = b2.lock(); }).join().unwrap();
    { let _gb = b.lock(); let _ga = a.lock(); }
    assert!(reports().iter().any(|r| r.contains("CircularDependency")), "{:?}", reports());
}

/// A -> B, B -> C, then A taken under C: a three-lock cycle no pair shows.
#[test]
fn transitive_cycle_is_reported() {
    setup();
    static A: LockClass = LockClass::new("test_tri_a");
    static B: LockClass = LockClass::new("test_tri_b");
    static C: LockClass = LockClass::new("test_tri_c");
    let (a, b, c) = (SpinLock::new(&A, ()), SpinLock::new(&B, ()), SpinLock::new(&C, ()));
    { let _1 = a.lock(); let _2 = b.lock(); }
    { let _1 = b.lock(); let _2 = c.lock(); }
    assert!(reports().is_empty());
    { let _1 = c.lock(); let _2 = a.lock(); }
    assert!(reports().iter().any(|r| r.contains("CircularDependency")), "{:?}", reports());
}

#[test]
fn recursion_on_a_class_is_reported() {
    setup();
    static A: LockClass = LockClass::new("test_rec");
    let (x, y) = (SpinLock::new(&A, ()), SpinLock::new(&A, ()));
    { let _1 = x.lock(); let _2 = y.lock(); }
    assert!(reports().iter().any(|r| r.contains("RecursiveLocking")), "{:?}", reports());
}

#[test]
fn sleeping_under_a_spinlock_is_reported() {
    setup();
    static A: LockClass = LockClass::new("test_sleep");
    let x = SpinLock::new(&A, ());
    lockdep::might_sleep("msleep");
    assert!(reports().is_empty());
    { let _g = x.lock(); lockdep::might_sleep("msleep"); }
    assert!(reports().iter().any(|r| r.contains("SleepingInAtomic") && r.contains("spinlocks_held: 1")), "{:?}", reports());
}

#[test]
fn rcu_cookie_needs_a_full_grace_period() {
    let r = RcuState::new();
    for c in 0..4 { r.cpu_online(c); }
    let ck = r.get_state();
    assert!(!r.poll_state(ck));
    assert!(r.maybe_start_gp());
    for c in 0..3 { assert!(!r.note_qs(c)); }
    assert!(!r.poll_state(ck));
    assert!(r.note_qs(3));
    assert!(r.poll_state(ck));
    // a cookie taken DURING a grace period needs the next one as well
    let ck1 = r.get_state();
    assert!(r.maybe_start_gp());
    let ck2 = r.get_state();
    for c in 0..4 { r.note_qs(c); }
    assert!(r.poll_state(ck1));
    assert!(!r.poll_state(ck2), "a grace period that began before the cookie does not count");
    assert!(r.maybe_start_gp());
    for c in 0..4 { r.note_qs(c); }
    assert!(r.poll_state(ck2));
}

#[test]
fn rcu_offline_cpu_does_not_hold_up_a_grace_period() {
    let r = RcuState::new();
    for c in 0..2 { r.cpu_online(c); }
    let ck = r.get_state();
    r.maybe_start_gp();
    r.note_qs(0);
    assert!(!r.poll_state(ck));
    assert!(r.cpu_offline(1));
    assert!(r.poll_state(ck));
}

#[test]
fn rcu_grace_periods_across_threads() {
    let r = Arc::new(RcuState::new());
    for c in 0..4 { r.cpu_online(c); }
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let cpus: Vec<_> = (0..4).map(|c| {
        let (r, stop) = (r.clone(), stop.clone());
        std::thread::spawn(move || while !stop.load(std::sync::atomic::Ordering::Relaxed) { r.note_qs(c); std::hint::spin_loop(); })
    }).collect();
    for _ in 0..2000 {
        let ck = r.get_state();
        while !r.poll_state(ck) { r.maybe_start_gp(); std::hint::spin_loop(); }
    }
    stop.store(true, std::sync::atomic::Ordering::Relaxed);
    for t in cpus { t.join().unwrap(); }
    assert!(r.gp_seq() >= 4000);
}

#[test]
fn mutex_excludes_across_threads() {
    setup();
    static C: LockClass = LockClass::new("test_mutex");
    let m = Arc::new(crate::mutex::Mutex::new(&C, 0u64));
    let ts: Vec<_> = (0..8).map(|_| { let m = m.clone(); std::thread::spawn(move || { hooks::set(&TEST_HOOKS); for _ in 0..20_000 { *m.lock() += 1; } }) }).collect();
    for t in ts { t.join().unwrap(); }
    assert_eq!(*m.lock(), 160_000);
}

#[test]
fn rwsem_readers_nest_and_writer_excludes() {
    setup();
    static C: LockClass = LockClass::new("test_rwsem");
    let rw = Arc::new(crate::rwsem::RwSem::new(&C, 0u64));
    let r1 = rw.try_read().expect("r1");
    let r2 = rw.try_read().expect("r2");
    assert!(rw.try_write().is_none());
    drop(r1);
    drop(r2);
    assert!(reports().is_empty(), "{:?}", reports());

    let mut w = rw.try_write().expect("w");
    *w += 42;
    assert!(rw.try_read().is_none());
    drop(w);
    assert_eq!(*rw.try_read().unwrap(), 42);

    // Multi-thread write exclusion check
    let rw2 = rw.clone();
    let ts: Vec<_> = (0..4).map(|_| {
        let rw = rw2.clone();
        std::thread::spawn(move || { hooks::set(&TEST_HOOKS); for _ in 0..10_000 { *rw.write() += 1; } })
    }).collect();
    for t in ts { t.join().unwrap(); }
    assert_eq!(*rw.read(), 40_042);
}

#[test]
fn semaphore_counts_and_blocks() {
    let sem = Arc::new(crate::semaphore::Semaphore::new(2));
    assert_eq!(sem.down_trylock(), 0);
    assert_eq!(sem.down_trylock(), 0);
    assert_ne!(sem.down_trylock(), 0);
    sem.up();
    assert_eq!(sem.down_trylock(), 0);
    sem.up();
    sem.up();
    assert_eq!(sem.count(), 2);
}

#[test]
fn lockdep_pure_graph_and_held_stack_bounds() {
    let mut g = Box::new(lockdep::DepGraph::new());
    let mut sc = Box::new(lockdep::DfsScratch::new());
    // Boundary class ID = MAX_CLASSES (512) must work without OOB panic.
    let last = lockdep::MAX_CLASSES as u32;
    assert!(!g.can_reach(0, 1, &mut sc));
    assert!(!g.can_reach(1, last + 1, &mut sc));
    g.add_edge(1, 64);
    g.add_edge(64, last);
    assert!(g.has_edge(1, last) == false);
    assert!(g.has_edge(64, last));
    assert!(g.can_reach(1, last, &mut sc));
    assert!(g.creates_cycle(last, 1, &mut sc));
    assert!(!g.creates_cycle(1, last, &mut sc));

    // HeldLocks capacity and LIFO / out-of-order pop matching.
    let mut held = HeldLocks::new();
    for i in 1..=(lockdep::MAX_HELD + 4) {
        let ok = held.push(lockdep::Held { class: i as u32, kind: lockdep::Kind::Spin, instance: i });
        assert_eq!(ok, i <= lockdep::MAX_HELD);
    }
    assert_eq!(held.n, lockdep::MAX_HELD);
    assert_eq!(held.spinlocks(), lockdep::MAX_HELD);
    assert!(held.pop_matching(1, 1));
    assert!(!held.pop_matching(1, 1));
    assert_eq!(held.n, lockdep::MAX_HELD - 1);
    assert_eq!(lockdep::try_alloc_class_id(last), Some((last, last + 1)));
    assert_eq!(lockdep::try_alloc_class_id(last + 1), None);
}

#[test]
fn lock_state_helpers_and_rcu_bounds() {
    // Semaphore boundaries
    assert!(crate::semaphore::SemState::new(0).try_down().is_none());
    assert!(crate::semaphore::SemState::new(u32::MAX).try_up().is_none());

    // RwSem exclusion & max-reader overflow boundary
    let s0 = crate::rwsem::RwSemState::new();
    let s1 = s0.try_read().unwrap();
    assert!(s1.try_write().is_none());
    assert!(crate::rwsem::RwSemState::from_raw(i32::MAX).try_read().is_none());
    let w = s0.try_write().unwrap();
    assert!(w.try_read().is_none());
    assert!(w.try_write().is_none());

    // TicketWord wraparound safety
    let tw = crate::spin::TicketWord::from_parts(0xffff, 0xffff);
    assert!(!tw.is_locked());
    let (tw2, my_t) = tw.issue_ticket();
    assert_eq!(my_t, 0xffff);
    assert_eq!(tw2.owner(), 0xffff);
    assert_eq!(tw2.next_ticket(), 0);
    assert!(tw2.is_locked());
    let tw3 = tw2.with_owner(tw2.owner().wrapping_add(1));
    assert_eq!(tw3.owner(), 0);
    assert_eq!(tw3.next_ticket(), 0);
    assert!(!tw3.is_locked());

    // RCU CPU bounds & wraparound-safe snap
    let r = RcuState::new();
    r.cpu_online(64);
    assert_eq!(r.online_mask(), 0);
    assert!(!r.note_qs(999));
    assert!(!r.cpu_offline(64));
    let ck_near_max = crate::rcu::seq_snap(u64::MAX - 1);
    assert!(!crate::rcu::seq_in_progress(ck_near_max));
    assert!(crate::rcu::seq_ge(ck_near_max, u64::MAX - 1));
    assert!(!crate::rcu::seq_ge(u64::MAX - 1, ck_near_max));
}

#[test]
fn zero_cost_ghost_shim_sizes_and_sem_from_zero() {
    assert_eq!(core::mem::size_of::<crate::spin::RawSpinLock>(), 4);
    assert_eq!(core::mem::size_of::<crate::mutex::RawMutex>(), 1);
    assert_eq!(core::mem::size_of::<crate::rwsem::RawRwSem>(), 4);
    assert_eq!(core::mem::size_of::<crate::semaphore::Semaphore>(), 4);
    assert_eq!(core::mem::size_of::<crate::vshim::Ghost<u64>>(), 0);
    assert_eq!(core::mem::size_of::<crate::vshim::Tracked<u64>>(), 0);

    let sem = crate::semaphore::Semaphore::new(0);
    assert_ne!(sem.down_trylock(), 0);
    sem.up();
    assert_eq!(sem.count(), 1);
    sem.down();
    assert_eq!(sem.count(), 0);
}

struct EvenInv;
impl crate::mutex::LockInv<u64> for EvenInv {}

#[test]
fn inv_mutex_guard_unlock_and_drop_release() {
    static INV_CLASS: LockClass = LockClass::new("sync_inv_mutex");
    let m: crate::mutex::Mutex<u64, EvenInv> = crate::mutex::Mutex::new_inv(&INV_CLASS, 4);
    assert!(!m.is_locked());
    {
        let mut g = m.lock_inv();
        assert!(m.is_locked());
        assert_eq!(*g.borrow(), 4);
        *g.borrow_mut() += 2;
        g.unlock();
    }
    assert!(!m.is_locked());
    {
        let g = m.lock_inv();
        assert!(m.is_locked());
        assert_eq!(*g.borrow(), 6);
    }
    assert!(!m.is_locked());
}

#[test]
fn atomic_cells_support_all_scalar_ops() {
    let ab = hooks::AtomicBoolCell::new(false);
    assert_eq!(ab.compare_exchange(false, true), Ok(false));
    assert!(ab.fetch_or(true));
    assert!(ab.fetch_and(false));
    assert!(!ab.load());

    let a8 = hooks::AtomicU8Cell::new(10);
    assert_eq!(a8.fetch_add(5), 10);
    assert_eq!(a8.fetch_sub(3), 15);
    assert_eq!(a8.fetch_or(0x40), 12);
    assert_eq!(a8.fetch_and(0x0f), 76);
    assert_eq!(a8.swap(2), 12);
    assert_eq!(a8.compare_exchange(2, 9), Ok(2));
    assert_eq!(a8.load(), 9);

    let a16 = hooks::AtomicU16Cell::new(100);
    assert_eq!(a16.fetch_add(20), 100);
    assert_eq!(a16.fetch_sub(5), 120);
    assert_eq!(a16.swap(7), 115);
    assert_eq!(a16.load(), 7);

    let au32 = hooks::AtomicU32Cell::new(4);
    assert_eq!(au32.fetch_max(9), 4);
    assert_eq!(au32.fetch_sub(2), 9);
    assert_eq!(au32.swap(1), 7);
    assert_eq!(au32.load(), 1);

    let ai32 = hooks::AtomicI32Cell::new(-10);
    assert_eq!(ai32.fetch_add(3), -10);
    assert_eq!(ai32.fetch_sub(5), -7);
    assert_eq!(ai32.compare_exchange(-12, 42), Ok(-12));
    assert_eq!(ai32.load(), 42);

    let au64 = hooks::AtomicU64Cell::new(10);
    assert_eq!(au64.fetch_max(25), 10);
    assert_eq!(au64.fetch_sub(7), 25);
    assert_eq!(au64.load(), 18);

    let ai64 = hooks::AtomicI64Cell::new(-100);
    assert_eq!(ai64.fetch_add(25), -100);
    assert_eq!(ai64.fetch_sub(10), -75);
    assert_eq!(ai64.swap(0), -85);
    assert_eq!(ai64.load(), 0);

    let aus = hooks::AtomicUsizeCell::new(8);
    assert_eq!(aus.fetch_max(12), 8);
    assert_eq!(aus.fetch_sub(2), 12);
    assert_eq!(aus.load(), 10);
}

#[test]
fn shared_and_weak_shared_lifecycle_and_cycle_drop() {
    use crate::shared::{Shared, WeakShared};
    use core::sync::atomic::{AtomicUsize, Ordering};

    setup();

    let dropped = Arc::new(AtomicUsize::new(0));
    struct Node {
        val: u32,
        me: WeakShared<Node>,
        dropped: Arc<AtomicUsize>,
    }
    impl Drop for Node {
        fn drop(&mut self) {
            self.dropped.fetch_add(1, Ordering::AcqRel);
        }
    }

    // Empty weak sentinel never upgrades.
    let dead: WeakShared<Node> = WeakShared::new();
    assert!(dead.upgrade().is_none());
    assert_eq!(dead.id(), 0);
    assert_eq!(dead.strong_count(), 0);

    // Non-cyclic Shared::new + Clone + Deref + ptr_eq + downgrade/upgrade.
    let s1 = Shared::new(123u32);
    assert_eq!(*s1, 123);
    assert_eq!(Shared::strong_count(&s1), 1);
    let s2 = s1.clone();
    assert!(Shared::ptr_eq(&s1, &s2));
    assert_eq!(Shared::id(&s1), Shared::id(&s2));
    assert_eq!(Shared::strong_count(&s1), 2);
    let w = Shared::downgrade(&s1);
    assert!(WeakShared::ptr_eq(&w, &Shared::downgrade(&s2)));
    let s3 = w.upgrade().expect("upgrade live");
    assert_eq!(*s3, 123);
    assert_eq!(Shared::strong_count(&s1), 3);
    drop(s1);
    drop(s2);
    assert_eq!(w.strong_count(), 1);
    drop(s3);
    assert_eq!(w.strong_count(), 0);
    assert!(w.upgrade().is_none());

    // Two-phase cyclic construction frees Node as soon as strong drops to 0.
    let (init, me_weak) = Shared::<Node>::new_slot();
    assert!(me_weak.upgrade().is_none());
    let cyc = init.finish(Node { val: 77, me: me_weak.clone(), dropped: dropped.clone() });
    assert_eq!(cyc.val, 77);
    assert_eq!(Shared::strong_count(&cyc), 1);
    let self_up = cyc.me.upgrade().expect("self weak upgrade");
    assert!(Shared::ptr_eq(&cyc, &self_up));
    assert_eq!(Shared::strong_count(&cyc), 2);
    drop(self_up);
    assert_eq!(dropped.load(Ordering::Acquire), 0);
    drop(cyc);
    assert_eq!(dropped.load(Ordering::Acquire), 1);
    assert!(me_weak.upgrade().is_none());

    // Single-allocation cyclic construction: me.id() is non-zero and equals Shared::id()
    // BEFORE construction completes (critical for TCP/UDP/raw/packet/netlink socket tables).
    struct IdNode {
        id: u64,
        me: WeakShared<IdNode>,
        dropped: Arc<AtomicUsize>,
    }
    impl Drop for IdNode {
        fn drop(&mut self) {
            self.dropped.fetch_add(1, Ordering::AcqRel);
        }
    }
    let id_dropped = Arc::new(AtomicUsize::new(0));
    let n1 = Shared::new_cyclic(|me| {
        let id = me.id();
        assert_ne!(id, 0, "new_cyclic weak id must be non-zero before finish");
        IdNode { id, me, dropped: id_dropped.clone() }
    });
    let n2 = Shared::new_cyclic(|me| {
        let id = me.id();
        assert_ne!(id, 0);
        IdNode { id, me, dropped: id_dropped.clone() }
    });
    assert_eq!(n1.id, Shared::id(&n1));
    assert_eq!(n1.id, n1.me.id());
    assert_eq!(n1.id, Shared::downgrade(&n1).id());
    assert_ne!(n1.id, n2.id);
    assert!(Shared::ptr_eq(&n1, &n1.me.upgrade().expect("n1 upgrade")));
    drop(n1);
    drop(n2);
    assert_eq!(id_dropped.load(Ordering::Acquire), 2);
    assert!(reports().is_empty(), "lockdep reports: {:?}", reports());
}

#[test]
fn m3_rcu_irq_safe_state_machine_and_cpu_offline() {
    setup();
    let r = RcuState::new();
    r.cpu_online(0);
    r.cpu_online(1);
    let c = r.get_state();
    assert!(!r.poll_state(c));
    assert!(r.maybe_start_gp());
    assert!(!r.note_qs(0));
    assert!(r.cpu_offline(1));
    assert!(r.poll_state(c));
    assert!(reports().is_empty(), "lockdep reports: {:?}", reports());
}
