// SPDX-License-Identifier: Apache-2.0
//! futex(2): WAIT, WAKE, WAIT_BITSET, WAKE_BITSET, REQUEUE, CMP_REQUEUE,
//! private and shared alike keyed by `(address space, address)` or `(file, offset)`.
extern crate alloc;
use crate::sched::{self, Task};
use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_proc::futex::*;

verus! {



struct Waiter {
    key: (usize, u64, u64),
    cur_bucket: Shared<AtomicUsizeCell>,
    bitset: u32,
    task: Arc<Task>,
    woken: Shared<AtomicBoolCell>,
    idx: i32,
    woken_idx: Option<Shared<AtomicI32Cell>>,
    pi_waiter: bool,
    pi_tid: u32,
    pi_boost: i32,
    pi_owned: Option<Shared<AtomicBoolCell>>,
}

struct PiState {
    owner_tid: u32,
    owner_task: Option<Arc<Task>>,
    waiters: Vec<(u32, i32)>,
}

exec static FUTEX_REQUEUE_CLASS: LockClass = LockClass::new("futex_requeue");
exec static NEXT_FUTEX_CORR: AtomicU64Cell = AtomicU64Cell::new(1);

fn wake_task_causal(task: &Arc<Task>) {
    if crate::trace::fast_ev_active(51) {
        let corr = NEXT_FUTEX_CORR.fetch_add(1);
        task.trace_corr_id.store_relaxed(corr);
        crate::trace::on_ipc_causal(true, "futex", corr, task.id as u32, 0);
    }
    crate::obs::record_wakeup_reason(crate::obs::WAKE_FUTEX, 0);
    sched::wake_up(task);
}
exec static FUTEX_PI_CLASS: LockClass = LockClass::new("futex_pi");
exec static FUTEX_CLASS: LockClass = LockClass::new("futex_hash");
exec static FUTEX_TRANSIT_CLASS: LockClass = LockClass::new("futex_transit");

exec static REQUEUE_LOCK: SpinLock<()> = SpinLock::new(&FUTEX_REQUEUE_CLASS, ());
exec static PI_STATES: SpinLock<BTreeMap<(usize, u64, u64), PiState>> =
    SpinLock::new(&FUTEX_PI_CLASS, BTreeMap::new());
#[repr(align(128))]
struct FutexBucket {
    waiters: AtomicU32Cell,
    list: SpinLock<Vec<Waiter>>,
}

const fn new_futex_bucket(c: &'static LockClass) -> FutexBucket {
    FutexBucket {
        waiters: AtomicU32Cell::new(0),
        list: SpinLock::new(c, Vec::new()),
    }
}

exec static BUCKETS: [FutexBucket; FUTEX_HASH_BUCKETS] = [
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
    new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS), new_futex_bucket(&FUTEX_CLASS),
];
exec static TRANSIT: SpinLock<Vec<Waiter>> = SpinLock::new(&FUTEX_TRANSIT_CLASS, Vec::new());

/// Second part of the key of a mapping made of pages: no inode has this number.
const PAGE_KEY_TAG: u64 = u64::MAX;

/// The key of a shared (not `FUTEX_PRIVATE_FLAG`) futex at `uaddr` in `v`: `(file,
/// offset)` in a shared file mapping, `(page, offset in it)` in a shared
/// mapping made of pages (ashmem, dma-buf), and `(address space, address)` in
/// a private one. Processes that map the memory at different places meet on
/// it. Pages used to get the address-space key, so no wake crossed processes
/// on ashmem: Android's message queues hung and audio never played.
fn shared_vma_key(mm_id: usize, v: &crate::usermm::Vma, uaddr: u64) -> (k: (usize, u64, u64))
    ensures
        !v.shared ==> k == (mm_id, 0u64, uaddr),
        (v.file is None && v.special is None) ==> k == (mm_id, 0u64, uaddr),
{
    if v.shared {
        if let Some((f, off)) = &v.file {
            return (f.fs.sb_id(), f.ino, off.saturating_add(uaddr.saturating_sub(v.start)));
        }
        if let Some((_, pages, pgoff)) = &v.special {
            let idx = pgoff.saturating_add((uaddr.saturating_sub(v.start) / 4096) as usize);
            if idx < pages.len() {
                return (Shared::id(&pages[idx]) as usize, PAGE_KEY_TAG, uaddr & 4095);
            }
        }
    }
    (mm_id, 0, uaddr)
}

/// `get_futex_key()`: a private futex is `(address space, address)`; a shared
/// one in a shared file mapping is `(file, offset)`, so processes that map it
/// at different places -- or the same place -- meet on it.
#[cfg_attr(not(verus_keep_ghost), inline)]
fn key(uaddr: u64, private: bool) -> (usize, u64, u64) {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    if private {
        let mid = sched::current_mm_id_fast();
        if mid != 0 {
            return (mid as usize, 0, uaddr);
        }
    }
    let Some(mm) = crate::process::current_mm() else { return (0, 0, uaddr) };
    if !private {
        let g = mm.lock();
        if let Some(v) = g.find(uaddr) {
            return shared_vma_key(Shared::id(&mm) as usize, v, uaddr);
        }
    }
    (Shared::id(&mm) as usize, 0, uaddr)
}

/// Combined address validation + key resolution so shared (`!private`) futexes
/// lock `current_mm()` + `mm.lock()` at most once instead of twice.
fn check_and_key(uaddr: u64, private: bool) -> Result<(usize, u64, u64), i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    if !is_uaddr_aligned(uaddr) {
        return Err(EINVAL);
    }
    if private {
        if !crate::uaccess::access_ok(uaddr, 4) {
            return Err(EFAULT);
        }
        let mid = sched::current_mm_id_fast();
        if mid != 0 {
            return Ok((mid as usize, 0, uaddr));
        }
        let Some(mm) = crate::process::current_mm() else { return Ok((0, 0, uaddr)) };
        return Ok((Shared::id(&mm) as usize, 0, uaddr));
    }
    let _: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
    let Some(mm) = crate::process::current_mm() else { return Ok((0, 0, uaddr)) };
    let (k, file_check) = {
        let g = mm.lock();
        match g.find(uaddr) {
            Some(v) => {
                let fchk = match &v.file {
                    Some((f, off)) => Some((f.clone(), off.saturating_add(uaddr.saturating_sub(v.start)))),
                    None => None,
                };
                let fk = shared_vma_key(Shared::id(&mm) as usize, v, uaddr);
                (fk, fchk)
            }
            None => return Err(EFAULT),
        }
    };
    if let Some((f, foff)) = file_check {
        let sz = match f.fs.getattr(f.ino) {
            Ok(a) => a.size,
            Err(_) => 0,
        };
        if foff.saturating_add(4) > sz {
            return Err(EFAULT);
        }
    }
    Ok(k)
}

fn check_uaddr_ex(uaddr: u64, private: bool) -> Result<(), i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    if !is_uaddr_aligned(uaddr) {
        return Err(EINVAL);
    }
    // Reading 4 bytes via uaccess automatically validates access_ok, triggers
    // demand-paging if not yet mapped, and returns EFAULT on unmapped/PROT_NONE pages.
    let _: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
    if !private {
        if let Some(mm) = crate::process::current_mm() {
            let file_check = {
                let g = mm.lock();
                match g.find(uaddr) {
                    Some(v) => match &v.file {
                        Some((f, off)) => Some((f.clone(), off.saturating_add(uaddr.saturating_sub(v.start)))),
                        None => None,
                    },
                    None => return Err(EFAULT),
                }
            };
            if let Some((f, foff)) = file_check {
                let sz = match f.fs.getattr(f.ino) {
                    Ok(a) => a.size,
                    Err(_) => 0,
                };
                if foff.saturating_add(4) > sz {
                    return Err(EFAULT);
                }
            }
        }
    }
    Ok(())
}

fn check_uaddr(uaddr: u64) -> Result<(), i32> {
    check_uaddr_ex(uaddr, false)
}

fn remove_matching_woken(vec: &mut Vec<Waiter>, woken: &Shared<AtomicBoolCell>) -> usize {
    let mut removed: usize = 0;
    let mut i: usize = 0;
    while i < vec.len()
        decreases vec.len() - i,
    {
        if Shared::ptr_eq(&vec[i].woken, woken) {
            let _ = vec.remove(i);
            removed = removed.saturating_add(1);
        } else {
            i += 1;
        }
    }
    removed
}

#[verifier::exec_allows_no_decreases_clause]
fn remove_waiter_across_buckets(
    cur_bucket: &Shared<AtomicUsizeCell>,
    woken: &Shared<AtomicBoolCell>,
) -> bool {
    let mut removed = false;
    loop
    {
        let b = cur_bucket.load();
        if b == usize::MAX {
            {
                let mut tr_g = TRANSIT.lock_irqsave();
                if remove_matching_woken(tr_g.borrow_mut(), woken) > 0 {
                    removed = true;
                    break;
                }
            }
            if cur_bucket.load() == usize::MAX {
                break;
            }
            continue;
        }
        if b >= FUTEX_HASH_BUCKETS {
            break;
        }
        let mut w_g = BUCKETS[b].list.lock();
        if cur_bucket.load() != b {
            continue;
        }
        let n_rem = remove_matching_woken(w_g.borrow_mut(), woken);
        if n_rem > 0 {
            let _ = BUCKETS[b].waiters.fetch_sub(n_rem as u32);
            removed = true;
        }
        break;
    }
    removed
}

fn wait_interrupt_err(deadline: Option<u64>) -> i32 {
    if crate::signal::pending_for_current() {
        return crate::signal::ERESTARTSYS;
    }
    match deadline {
        Some(d) => {
            if crate::time::now_ns() >= d {
                ETIMEDOUT
            } else {
                crate::signal::ERESTARTSYS
            }
        }
        None => crate::signal::ERESTARTSYS,
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn sleep_until_woken_or_stop(woken: &Shared<AtomicBoolCell>, deadline: Option<u64>, now_hint: u64) {
    let mut cached_now = now_hint;
    loop
    {
        if woken.load() {
            if sched::current().trace_corr_id.load_relaxed() != 0 {
                let corr = sched::current().trace_corr_id.swap(0);
                if corr != 0 {
                    crate::trace::on_ipc_causal(false, "futex", corr, 0, 0);
                }
            }
            break;
        }
        if sched::locks_held() == 0 {
            crate::signal::maybe_stop_current();
            if crate::cgroup::should_freeze_current() {
                crate::cgroup::park_if_frozen();
            }
        }
        if crate::signal::pending_for_current() {
            break;
        }
        if let Some(d) = deadline {
            let now = if cached_now != 0 {
                let cn = cached_now;
                cached_now = 0;
                cn
            } else {
                crate::time::now_ns()
            };
            if now >= d {
                break;
            }
            let me = sched::current_arc();
            let f = crate::sysreg::irq_save();
            me.state.store(sched::SLEEPING);
            crate::sysreg::fence_seq_cst();
            if woken.load() || crate::signal::pending_for_current() {
                me.state.store(sched::RUNNING);
                crate::sysreg::irq_restore(f);
                continue;
            }
            if sched::locks_held() == 0 && crate::cgroup::should_freeze_current() {
                me.state.store(sched::RUNNING);
                crate::sysreg::irq_restore(f);
                vfs::vops::drop_val(me);
                crate::cgroup::park_if_frozen();
                continue;
            }
            let (tcpu, tseq) = crate::time::start_timer_id(d - now, crate::time::Action::Wake(me));
            crate::sysreg::irq_restore(f);
            sched::schedule();
            let _ = crate::time::cancel_timer(tcpu, tseq);
        } else {
            let me = sched::current_arc();
            let f = crate::sysreg::irq_save();
            me.state.store(sched::SLEEPING);
            crate::sysreg::fence_seq_cst();
            if woken.load() || crate::signal::pending_for_current() {
                me.state.store(sched::RUNNING);
                crate::sysreg::irq_restore(f);
                continue;
            }
            if sched::locks_held() == 0 && crate::cgroup::should_freeze_current() {
                me.state.store(sched::RUNNING);
                crate::sysreg::irq_restore(f);
                vfs::vops::drop_val(me);
                crate::cgroup::park_if_frozen();
                continue;
            }
            crate::sysreg::irq_restore(f);
            vfs::vops::drop_val(me);
            sched::schedule();
        }
    }
}

fn wake_one_waiter(wt: &Waiter) {
    if let Some(ref wi) = wt.woken_idx {
        let _ = wi.compare_exchange(-1, wt.idx);
    }
    wt.woken.store(true);
    wake_task_causal(&wt.task);
}

fn wake_waiter_list(out: Vec<Waiter>) {
    let mut i: usize = 0;
    while i < out.len()
        decreases out.len() - i,
    {
        wake_one_waiter(&out[i]);
        i += 1;
    }
}

fn append_waiters_fifo(dst: &mut Vec<Waiter>, mut src: Vec<Waiter>) {
    let mut rev: Vec<Waiter> = Vec::new();
    while src.len() > 0
        decreases src.len(),
    {
        if let Some(w) = src.pop() {
            rev.push(w);
        }
    }
    while rev.len() > 0
        decreases rev.len(),
    {
        if let Some(w) = rev.pop() {
            dst.push(w);
        }
    }
}

fn collect_boosts(waiters: &Vec<(u32, i32)>) -> Vec<i32> {
    let mut boosts = Vec::new();
    let mut i: usize = 0;
    while i < waiters.len()
        decreases waiters.len() - i,
    {
        boosts.push(waiters[i].1);
        i += 1;
    }
    boosts
}

fn has_pi_waiter(w: &Vec<Waiter>, k: (usize, u64, u64)) -> bool {
    let mut i: usize = 0;
    while i < w.len()
        decreases w.len() - i,
    {
        if w[i].key == k && w[i].pi_waiter {
            return true;
        }
        i += 1;
    }
    false
}

fn count_pi_waiters(w: &Vec<Waiter>, k: (usize, u64, u64)) -> (cnt: usize)
    ensures
        cnt <= w@.len(),
{
    let mut cnt: usize = 0;
    let mut i: usize = 0;
    while i < w.len()
        invariant
            0 <= i <= w@.len(),
            cnt <= i,
        decreases w.len() - i,
    {
        if w[i].key == k && w[i].pi_waiter {
            cnt += 1;
        }
        i += 1;
    }
    cnt
}

fn count_key_waiters(w: &Vec<Waiter>, k: (usize, u64, u64)) -> (cnt: usize)
    ensures
        cnt <= w@.len(),
{
    let mut cnt: usize = 0;
    let mut i: usize = 0;
    while i < w.len()
        invariant
            0 <= i <= w@.len(),
            cnt <= i,
        decreases w.len() - i,
    {
        if w[i].key == k {
            cnt += 1;
        }
        i += 1;
    }
    cnt
}

fn find_key_pos(w: &Vec<Waiter>, k: (usize, u64, u64)) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < w@.len(),
{
    let mut i: usize = 0;
    while i < w.len()
        invariant
            0 <= i <= w@.len(),
        decreases w@.len() - i,
    {
        if w[i].key == k {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_pi_pos(w: &Vec<Waiter>, k: (usize, u64, u64)) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < w@.len(),
{
    let mut i: usize = 0;
    while i < w.len()
        invariant
            0 <= i <= w@.len(),
        decreases w@.len() - i,
    {
        if w[i].key == k && w[i].pi_waiter {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_waiter_tid_boost(waiters: &Vec<(u32, i32)>, tid: u32, boost_match: Option<i32>) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < waiters@.len(),
{
    let mut i: usize = 0;
    while i < waiters.len()
        invariant
            0 <= i <= waiters@.len(),
        decreases waiters@.len() - i,
    {
        let ok = match boost_match {
            Some(b) => waiters[i].0 == tid && waiters[i].1 == b,
            None => waiters[i].0 == tid,
        };
        if ok {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn resolve_pi_owner_task(owner: u32) -> Option<Arc<Task>> {
    if owner == 0 {
        return None;
    }
    let hp = match crate::nsproxy::host_pid_for_current(owner) {
        Some(h) => h,
        None => return None,
    };
    let tids = crate::process::TIDS.lock_irqsave();
    match tids.get(&hp) {
        Some(th) => th.task_get(),
        None => None,
    }
}

fn current_futex_tid() -> (tid: u32)
    ensures
        tid > 0u32 && tid <= sched::FUTEX_TID_MASK,
{
    let raw = match crate::process::current_thread() {
        Some(t) => crate::nsproxy::vpid_for_current(t.tid),
        None => sched::current().id as u32,
    };
    let masked = raw & sched::FUTEX_TID_MASK;
    proof {
        assert((raw & 0x3fff_ffffu32) <= 0x3fff_ffffu32) by (bit_vector);
    }
    if masked == 0 { 1 } else { masked }
}

fn cleanup_waitv_registered(
    registered: &Vec<(Shared<AtomicUsizeCell>, u64)>,
    woken: &Shared<AtomicBoolCell>,
) {
    let mut i: usize = 0;
    while i < registered.len()
        decreases registered.len() - i,
    {
        let _ = remove_waiter_across_buckets(&registered[i].0, woken);
        i += 1;
    }
}

/// FUTEX_WAIT / FUTEX_WAIT_BITSET: sleep if *uaddr == val, until woken, timed out or signalled.
#[verifier::exec_allows_no_decreases_clause]
pub fn wait(uaddr: u64, val: u32, timeout_ns: Option<u64>, private: bool, bitset: u32) -> Result<(), i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    validate_wait_args(uaddr, bitset)?;
    let k = if private {
        if !is_uaddr_aligned(uaddr) {
            return Err(EINVAL);
        }
        let pre: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
        if pre != val {
            return Err(EAGAIN);
        }
        key(uaddr, true)
    } else {
        let fk = check_and_key(uaddr, false)?;
        let pre: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
        if pre != val {
            return Err(EAGAIN);
        }
        fk
    };
    let b = hash_bucket(k.0, k.1, k.2);
    let me_task = sched::current_arc();
    let woken = if Shared::strong_count(&me_task.futex_woken) == 1 {
        me_task.futex_woken.store_relaxed(false);
        me_task.futex_woken.clone()
    } else {
        Shared::new(AtomicBoolCell::new(false))
    };
    let cur_bucket = if Shared::strong_count(&me_task.futex_bucket) == 1 {
        me_task.futex_bucket.store_relaxed(b);
        me_task.futex_bucket.clone()
    } else {
        Shared::new(AtomicUsizeCell::new(b))
    };
    let mut waiter_opt = Some(Waiter {
        key: k,
        cur_bucket: cur_bucket.clone(),
        bitset,
        task: me_task,
        woken: woken.clone(),
        idx: 0,
        woken_idx: None,
        pi_waiter: false,
        pi_tid: 0,
        pi_boost: 0,
        pi_owned: None,
    });
    loop
        invariant
            b < FUTEX_HASH_BUCKETS,
    {
        let mut w = BUCKETS[b].list.lock();
        let _ = BUCKETS[b].waiters.fetch_add(1);
        crate::sysreg::fence_seq_cst();
        let cur: u32 = match crate::uaccess::read_val(uaddr) {
            Ok(v) => v,
            Err(_) => {
                let _ = BUCKETS[b].waiters.fetch_sub(1);
                vfs::vops::drop_val(w);
                let _: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
                continue;
            }
        };
        if cur != val {
            let _ = BUCKETS[b].waiters.fetch_sub(1);
            return Err(EAGAIN);
        }
        if let Some(wt) = waiter_opt.take() {
            w.push(wt);
        }
        break;
    }
    let (deadline, now_hint) = match timeout_ns {
        Some(t) => {
            let now0 = crate::time::now_ns();
            (Some(now0.saturating_add(t)), now0)
        }
        None => (None, 0u64),
    };
    sleep_until_woken_or_stop(&woken, deadline, now_hint);
    if woken.load() {
        return Ok(());
    }
    if !remove_waiter_across_buckets(&cur_bucket, &woken) {
        return Ok(());
    }
    Err(wait_interrupt_err(deadline))
}

/// FUTEX_WAKE / FUTEX_WAKE_BITSET: wake up to `n` waiters on uaddr matching `bitset`.
pub fn wake(uaddr: u64, n: u32, private: bool, bitset: u32) -> Result<u32, i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    validate_wake_args(uaddr, n, bitset)?;
    let k = check_and_key(uaddr, private)?;
    proof {
        assert(((n as i32) >= 0i32) ==> (n <= 0x7fff_ffffu32)) by (bit_vector);
    }
    let b = hash_bucket(k.0, k.1, k.2);
    crate::sysreg::fence_seq_cst();
    if BUCKETS[b].waiters.load() == 0 {
        return Ok(0);
    }
    if n == 1u32 {
        let mut single: Option<Waiter> = None;
        {
            let mut w_g = BUCKETS[b].list.lock();
            let w = w_g.borrow_mut();
            if w.is_empty() {
                return Ok(0);
            }
            let mut i: usize = 0;
            while i < w.len()
                invariant
                    0 <= i <= w@.len(),
                decreases w@.len() - i,
            {
                if w[i].key == k && bitset_matches(w[i].bitset, bitset) {
                    single = Some(w.remove(i));
                    break;
                }
                i += 1;
            }
            if single.is_some() {
                let _ = BUCKETS[b].waiters.fetch_sub(1);
            }
        }
        if let Some(wt) = single {
            wake_one_waiter(&wt);
            return Ok(1);
        }
        return Ok(0);
    }
    let mut out = Vec::new();
    {
        let mut w_g = BUCKETS[b].list.lock();
        let w = w_g.borrow_mut();
        if w.is_empty() {
            return Ok(0);
        }
        let mut i: usize = 0;
        while i < w.len() && (out.len() as u32) < n
            invariant
                0 <= i <= w@.len(),
                n <= (i32::MAX as u32),
                out@.len() <= (n as int),
            decreases w@.len() - i,
        {
            if w[i].key == k && bitset_matches(w[i].bitset, bitset) {
                out.push(w.remove(i));
            } else {
                i += 1;
            }
        }
        if !out.is_empty() {
            let _ = BUCKETS[b].waiters.fetch_sub(out.len() as u32);
        }
    }
    let c = out.len() as u32;
    if c > 0 {
        wake_waiter_list(out);
    }
    Ok(c)
}

/// Wake without failing if caller pointer isn't verified (used by exit_thread clear_child_tid).
pub fn wake_unverified(uaddr: u64, n: u32, private: bool) -> u32 {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    if !is_uaddr_aligned(uaddr) || !valid_wake_nr(n) {
        return 0;
    }
    let k = key(uaddr, private);
    let b = hash_bucket(k.0, k.1, k.2);
    crate::sysreg::fence_seq_cst();
    if BUCKETS[b].waiters.load() == 0 {
        return 0;
    }
    let mut out = Vec::new();
    {
        let mut w_g = BUCKETS[b].list.lock();
        let w = w_g.borrow_mut();
        let mut i: usize = 0;
        while i < w.len() && (out.len() as u32) < n
            invariant
                0 <= i <= w@.len(),
                n <= (i32::MAX as u32),
                out@.len() <= (n as int),
            decreases w@.len() - i,
        {
            if w[i].key == k {
                out.push(w.remove(i));
            } else {
                i += 1;
            }
        }
        if !out.is_empty() {
            let _ = BUCKETS[b].waiters.fetch_sub(out.len() as u32);
        }
    }
    let c = out.len() as u32;
    wake_waiter_list(out);
    c
}

/// FUTEX_REQUEUE / FUTEX_CMP_REQUEUE: wake up to `nr_wake` waiters on `uaddr`,
/// then move up to `nr_requeue` remaining waiters from `uaddr` to `uaddr2`.
#[verifier::exec_allows_no_decreases_clause]
pub fn requeue(
    uaddr: u64,
    uaddr2: u64,
    nr_wake: u32,
    nr_requeue: u32,
    cmpval: Option<u32>,
    private: bool,
) -> Result<u32, i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    let uaddr2 = crate::uaccess::untagged_user_va(uaddr2);
    validate_requeue_args(uaddr, uaddr2, nr_wake, nr_requeue)?;
    let k1 = check_and_key(uaddr, private)?;
    let k2 = check_and_key(uaddr2, private)?;
    proof {
        assert(((nr_wake as i32) >= 0i32) ==> (nr_wake <= 0x7fff_ffffu32)) by (bit_vector);
        assert(((nr_requeue as i32) >= 0i32) ==> (nr_requeue <= 0x7fff_ffffu32)) by (bit_vector);
    }
    let b1 = hash_bucket(k1.0, k1.1, k1.2);
    let b2 = hash_bucket(k2.0, k2.1, k2.2);
    let out_res: Vec<Waiter>;
    let requeued_res: u32;
    loop
        invariant
            b1 < FUTEX_HASH_BUCKETS,
            b2 < FUTEX_HASH_BUCKETS,
            nr_wake <= (i32::MAX as u32),
            nr_requeue <= (i32::MAX as u32),
    {
        let mut out = Vec::new();
        let mut requeued = 0u32;
        let _req = REQUEUE_LOCK.lock_irqsave();
        let mut w_g = BUCKETS[b1].list.lock_irqsave();
        if let Some(expected) = cmpval {
            let cur: u32 = match crate::uaccess::read_val(uaddr) {
                Ok(v) => v,
                Err(_) => {
                    vfs::vops::drop_val(w_g);
                    vfs::vops::drop_val(_req);
                    let _: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
                    continue;
                }
            };
            if cur != expected {
                return Err(EAGAIN);
            }
        }
        {
            let w = w_g.borrow_mut();
            let mut i: usize = 0;
            while i < w.len() && (out.len() as u32) < nr_wake
                invariant
                    0 <= i <= w@.len(),
                    nr_wake <= (i32::MAX as u32),
                    out@.len() <= (nr_wake as int),
                decreases w@.len() - i,
            {
                if w[i].key == k1 {
                    out.push(w.remove(i));
                } else {
                    i += 1;
                }
            }
        }
        if !out.is_empty() {
            let _ = BUCKETS[b1].waiters.fetch_sub(out.len() as u32);
        }
        if nr_requeue > 0 {
            let mut moved = Vec::new();
            {
                let w = w_g.borrow_mut();
                let mut j: usize = 0;
                while j < w.len() && requeued < nr_requeue
                    invariant
                        0 <= j <= w@.len(),
                        requeued <= nr_requeue,
                        nr_requeue <= (i32::MAX as u32),
                    decreases w@.len() - j,
                {
                    if w[j].key == k1 {
                        let mut wt = w.remove(j);
                        wt.key = k2;
                        if b1 != b2 {
                            wt.cur_bucket.store(usize::MAX);
                        }
                        moved.push(wt);
                        requeued += 1;
                    } else {
                        j += 1;
                    }
                }
            }
            if b1 == b2 {
                append_waiters_fifo(w_g.borrow_mut(), moved);
            } else {
                let moved_len = moved.len() as u32;
                if moved_len > 0 {
                    let _ = BUCKETS[b1].waiters.fetch_sub(moved_len);
                }
                {
                    let mut tr_g = TRANSIT.lock_irqsave();
                    append_waiters_fifo(tr_g.borrow_mut(), moved);
                }
                vfs::vops::drop_val(w_g);
                let mut w2_g = BUCKETS[b2].list.lock_irqsave();
                let w2 = w2_g.borrow_mut();
                let mut tr_g = TRANSIT.lock_irqsave();
                let tr = tr_g.borrow_mut();
                let mut added: u32 = 0;
                let mut ti: usize = 0;
                while ti < tr.len()
                    invariant
                        0 <= ti <= tr@.len(),
                    decreases tr@.len() - ti,
                {
                    if tr[ti].key == k2 {
                        let wt = tr.remove(ti);
                        wt.cur_bucket.store(b2);
                        w2.push(wt);
                        added = added.wrapping_add(1);
                    } else {
                        ti += 1;
                    }
                }
                if added > 0 {
                    let _ = BUCKETS[b2].waiters.fetch_add(added);
                }
            }
        }
        out_res = out;
        requeued_res = requeued;
        break;
    }
    let out_len = out_res.len() as u32;
    let woken = if out_len < nr_wake { out_len } else { nr_wake };
    wake_waiter_list(out_res);
    let rq = if requeued_res < nr_requeue { requeued_res } else { nr_requeue };
    Ok(requeue_total_count(woken, rq, nr_wake, nr_requeue))
}

fn pop_waiters_for_key(w: &mut Vec<Waiter>, k: (usize, u64, u64), limit: u32) -> (out: Vec<Waiter>)
    requires
        limit <= (i32::MAX as u32),
    ensures
        out@.len() <= (limit as int),
{
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < w.len() && (out.len() as u32) < limit
        invariant
            0 <= i <= w@.len(),
            limit <= (i32::MAX as u32),
            out@.len() <= (limit as int),
        decreases w@.len() - i,
    {
        if w[i].key == k {
            out.push(w.remove(i));
        } else {
            i += 1;
        }
    }
    out
}

fn handle_wake_op_atomic_err(uaddr2: u64, e: i32, fault_retries: &mut u32) -> Result<(), i32> {
    let uaddr2 = crate::uaccess::untagged_user_va(uaddr2);
    if e == EFAULT && *fault_retries < 16 {
        *fault_retries += 1;
        crate::usermm::handle_fault(uaddr2, true, false).map_err(|_| EFAULT)?;
        Ok(())
    } else if e == EAGAIN && *fault_retries < 16 {
        *fault_retries += 1;
        sched::yield_current();
        Ok(())
    } else {
        Err(e)
    }
}

/// FUTEX_WAKE_OP: atomically update `*uaddr2`, wake up to `nr_wake` waiters on `uaddr`,
/// and if `cmp(oldval, cmparg)` holds, wake up to `nr_wake2` waiters on `uaddr2`.
#[verifier::exec_allows_no_decreases_clause]
pub fn wake_op(
    uaddr: u64,
    uaddr2: u64,
    nr_wake: u32,
    nr_wake2: u32,
    encoded_op: u32,
    private: bool,
) -> Result<u32, i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    let uaddr2 = crate::uaccess::untagged_user_va(uaddr2);
    validate_wake_op_args(uaddr, uaddr2, nr_wake, nr_wake2)?;
    let spec = decode_wake_op(encoded_op)?;
    check_uaddr_ex(uaddr, private)?;
    check_uaddr_ex(uaddr2, private)?;
    proof {
        assert(((nr_wake as i32) >= 0i32) ==> (nr_wake <= 0x7fff_ffffu32)) by (bit_vector);
        assert(((nr_wake2 as i32) >= 0i32) ==> (nr_wake2 <= 0x7fff_ffffu32)) by (bit_vector);
    }
    let k1 = key(uaddr, private);
    let k2 = key(uaddr2, private);
    let b1 = hash_bucket(k1.0, k1.1, k1.2);
    let b2 = hash_bucket(k2.0, k2.1, k2.2);

    let out1_res: Vec<Waiter>;
    let out2_res: Vec<Waiter>;
    let mut fault_retries: u32 = 0;

    loop
        invariant
            b1 < FUTEX_HASH_BUCKETS,
            b2 < FUTEX_HASH_BUCKETS,
            spec.op <= FUTEX_OP_XOR,
            spec.cmp <= FUTEX_OP_CMP_GE,
            nr_wake <= (i32::MAX as u32),
            nr_wake2 <= (i32::MAX as u32),
        ensures
            out1_res@.len() <= (nr_wake as int),
            out2_res@.len() <= (nr_wake2 as int),
    {
        let _req = REQUEUE_LOCK.lock_irqsave();
        if b1 == b2 {
            let mut w_g = BUCKETS[b1].list.lock_irqsave();
            let oldval = match crate::uaccess::futex_atomic_op(uaddr2, spec.op, spec.oparg) {
                Ok(v) => v,
                Err(e) => {
                    vfs::vops::drop_val(w_g);
                    vfs::vops::drop_val(_req);
                    handle_wake_op_atomic_err(uaddr2, e, &mut fault_retries)?;
                    continue;
                }
            };
            let do_wake2 = eval_wake_op_cmp(spec.cmp, oldval, spec.cmparg);
            let w = w_g.borrow_mut();
            if has_pi_waiter(w, k1) || (do_wake2 && has_pi_waiter(w, k2)) {
                return Err(EINVAL);
            }
            let out1 = pop_waiters_for_key(w, k1, nr_wake);
            let out2 = if do_wake2 {
                pop_waiters_for_key(w, k2, nr_wake2)
            } else {
                Vec::new()
            };
            let c1 = out1.len() as u32;
            let c2 = out2.len() as u32;
            let rem_cnt = requeue_total_count(c1, c2, nr_wake, nr_wake2);
            if rem_cnt > 0 {
                let _ = BUCKETS[b1].waiters.fetch_sub(rem_cnt);
            }
            out1_res = out1;
            out2_res = out2;
            break;
        } else {
            let mut w2_g = BUCKETS[b2].list.lock_irqsave();
            let oldval = match crate::uaccess::futex_atomic_op(uaddr2, spec.op, spec.oparg) {
                Ok(v) => v,
                Err(e) => {
                    vfs::vops::drop_val(w2_g);
                    vfs::vops::drop_val(_req);
                    handle_wake_op_atomic_err(uaddr2, e, &mut fault_retries)?;
                    continue;
                }
            };
            let do_wake2 = eval_wake_op_cmp(spec.cmp, oldval, spec.cmparg);
            let out2 = if do_wake2 {
                let w2 = w2_g.borrow_mut();
                if has_pi_waiter(w2, k2) {
                    return Err(EINVAL);
                }
                let popped = pop_waiters_for_key(w2, k2, nr_wake2);
                if !popped.is_empty() {
                    let _ = BUCKETS[b2].waiters.fetch_sub(popped.len() as u32);
                }
                popped
            } else {
                Vec::new()
            };
            vfs::vops::drop_val(w2_g);

            let mut w1_g = BUCKETS[b1].list.lock_irqsave();
            let w1 = w1_g.borrow_mut();
            if has_pi_waiter(w1, k1) {
                vfs::vops::drop_val(w1_g);
                vfs::vops::drop_val(_req);
                if !out2.is_empty() {
                    wake_waiter_list(out2);
                }
                return Err(EINVAL);
            }
            let out1 = pop_waiters_for_key(w1, k1, nr_wake);
            if !out1.is_empty() {
                let _ = BUCKETS[b1].waiters.fetch_sub(out1.len() as u32);
            }
            out1_res = out1;
            out2_res = out2;
            break;
        }
    }

    let c1 = out1_res.len() as u32;
    let c2 = out2_res.len() as u32;
    if c1 > 0 {
        wake_waiter_list(out1_res);
    }
    if c2 > 0 {
        wake_waiter_list(out2_res);
    }
    Ok(requeue_total_count(c1, c2, nr_wake, nr_wake2))
}

#[repr(C)]
#[derive(Clone, Copy)]
struct FutexWaitv {
    val: u64,
    uaddr: u64,
    flags: u32,
    reserved: u32,
}

impl crate::uaccess::UserBytes for FutexWaitv {
    fn read_from_user(addr: u64) -> (res: core::result::Result<Self, ()>) {
        let mut b = [0u8; 24];
        crate::uaccess::copy_from_user(&mut b, addr)?;
        Ok(FutexWaitv {
            val: crate::uaccess::ub_get_u64(&b, 0),
            uaddr: crate::uaccess::ub_get_u64(&b, 8),
            flags: crate::uaccess::ub_get_u32(&b, 16),
            reserved: crate::uaccess::ub_get_u32(&b, 20),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: core::result::Result<(), ()>) {
        let mut b = [0u8; 24];
        crate::uaccess::ub_put_u64(&mut b, 0, self.val);
        crate::uaccess::ub_put_u64(&mut b, 8, self.uaddr);
        crate::uaccess::ub_put_u32(&mut b, 16, self.flags);
        crate::uaccess::ub_put_u32(&mut b, 20, self.reserved);
        crate::uaccess::copy_to_user(addr, &b)
    }
}

/// futex_waitv(2): wait on an array of futexes, returning the index woken.
#[verifier::exec_allows_no_decreases_clause]
pub fn waitv(waiters_ptr: u64, nr_futexes: u32, flags: u32, timeout_ptr: u64, clockid: u32) -> Result<i64, i32> {
    if flags != 0 || waiters_ptr == 0 || nr_futexes == 0 || nr_futexes > FUTEX_WAITV_MAX {
        return Err(EINVAL);
    }
    if clockid != 0 && clockid != 1 {
        return Err(EINVAL);
    }
    let deadline = if timeout_ptr != 0 {
        let ts: [i64; 2] = crate::uaccess::read_val(timeout_ptr).map_err(|_| EFAULT)?;
        if ts[0] < 0 || ts[1] < 0 || ts[1] >= 1_000_000_000 {
            return Err(EINVAL);
        }
        let abs_ns = (ts[0] as u64).saturating_mul(1_000_000_000).saturating_add(ts[1] as u64);
        let clk_now = if clockid == 0 { crate::time::realtime_ns() } else { crate::time::now_ns() };
        Some(crate::time::now_ns().saturating_add(abs_ns.saturating_sub(clk_now)))
    } else {
        None
    };

    let n_entries = nr_futexes as usize;
    let mut entries: Vec<(u64, u32, (usize, u64, u64), usize)> = Vec::with_capacity(n_entries);
    let mut i: usize = 0;
    while i < n_entries
        invariant
            0 <= i <= n_entries,
            n_entries <= FUTEX_WAITV_MAX,
            entries@.len() == i,
            forall|m: int| 0 <= m < entries@.len() ==> (#[trigger] entries@[m]).3 < FUTEX_HASH_BUCKETS,
        decreases n_entries - i,
    {
        let addr = waitv_entry_addr(waiters_ptr, i).ok_or(EFAULT)?;
        let e: FutexWaitv = crate::uaccess::read_val(addr).map_err(|_| EFAULT)?;
        let private = validate_waitv_entry(e.flags, e.reserved, e.val)?;
        let euaddr = crate::uaccess::untagged_user_va(e.uaddr);
        check_uaddr(euaddr)?;
        let k = key(euaddr, private);
        let b = hash_bucket(k.0, k.1, k.2);
        entries.push((euaddr, e.val as u32, k, b));
        i += 1;
    }

    let woken = Shared::new(AtomicBoolCell::new(false));
    let woken_idx = Shared::new(AtomicI32Cell::new(-1));
    let mut registered: Vec<(Shared<AtomicUsizeCell>, u64)> = Vec::new();
    let mut reg_i: usize = 0;
    while reg_i < entries.len()
        invariant
            0 <= reg_i <= entries@.len(),
            entries@.len() <= FUTEX_WAITV_MAX,
            forall|m: int| 0 <= m < entries@.len() ==> (#[trigger] entries@[m]).3 < FUTEX_HASH_BUCKETS,
    {
        let (uaddr, val, k, b) = entries[reg_i];
        let cur_b = Shared::new(AtomicUsizeCell::new(b));
        let mut w = BUCKETS[b].list.lock();
        let _ = BUCKETS[b].waiters.fetch_add(1);
        crate::sysreg::fence_seq_cst();
        let cur = match crate::uaccess::read_val::<u32>(uaddr) {
            Ok(v) => v,
            Err(_) => {
                let _ = BUCKETS[b].waiters.fetch_sub(1);
                vfs::vops::drop_val(w);
                if crate::uaccess::read_val::<u32>(uaddr).is_err() {
                    cleanup_waitv_registered(&registered, &woken);
                    return Err(EFAULT);
                }
                if woken.load() {
                    break;
                }
                continue;
            }
        };
        if cur != val {
            let _ = BUCKETS[b].waiters.fetch_sub(1);
            vfs::vops::drop_val(w);
            cleanup_waitv_registered(&registered, &woken);
            return Err(EAGAIN);
        }
        w.push(Waiter {
            key: k,
            cur_bucket: cur_b.clone(),
            bitset: FUTEX_WAIT_BITSET_ALL,
            task: sched::current_arc(),
            woken: woken.clone(),
            idx: reg_i as i32,
            woken_idx: Some(woken_idx.clone()),
            pi_waiter: false,
            pi_tid: 0,
            pi_boost: 0,
            pi_owned: None,
        });
        registered.push((cur_b, uaddr));
        reg_i += 1;
    }

    sleep_until_woken_or_stop(&woken, deadline, 0);

    cleanup_waitv_registered(&registered, &woken);
    let idx = woken_idx.load();
    if idx >= 0 {
        return Ok(idx as i64);
    }
    Err(wait_interrupt_err(deadline))
}

/// FUTEX_LOCK_PI / FUTEX_LOCK_PI2 / FUTEX_TRYLOCK_PI: acquire PI futex with owner boost.
#[verifier::exec_allows_no_decreases_clause]
pub fn lock_pi(uaddr: u64, timeout_ns: Option<u64>, private: bool, trylock: bool) -> Result<(), i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    validate_wait_args(uaddr, FUTEX_WAIT_BITSET_ALL)?;
    check_uaddr(uaddr)?;
    if crate::usermm::handle_fault(uaddr, true, false).is_err() {
        return Err(EFAULT);
    }
    let k = key(uaddr, private);
    let b = hash_bucket(k.0, k.1, k.2);
    let my_tid = current_futex_tid();
    let cur_tk = sched::current();
    let pol = cur_tk.policy.load();
    let pi = cur_tk.pi_prio.load();
    let my_boost = sched::pi_calc_boost(
        sched::effective_sched_class(pol, pi),
        sched::effective_rt_prio(pol, cur_tk.rt_prio.load(), pi),
    );
    let deadline = match timeout_ns {
        Some(t) => Some(crate::time::now_ns().saturating_add(t)),
        None => None,
    };

    loop
        invariant
            b < FUTEX_HASH_BUCKETS,
            my_tid > 0u32,
            my_tid <= sched::FUTEX_TID_MASK,
    {
        // Resolve current user-word owner task outside PI_STATES/BUCKETS to keep lock graph DAG-clean.
        let hint_word: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
        let hint_owner = sched::pi_word_owner_tid(hint_word);
        let hint_task = if hint_owner != 0 && hint_owner != my_tid {
            resolve_pi_owner_task(hint_owner)
        } else {
            None
        };

        let woken = Shared::new(AtomicBoolCell::new(false));
        let pi_owned = Shared::new(AtomicBoolCell::new(false));
        let cur_bucket = Shared::new(AtomicUsizeCell::new(b));
        let mut owner_to_boost: Option<(Arc<Task>, i32)> = None;

        {
            let mut pis = PI_STATES.lock_irqsave();
            let mut w_g = BUCKETS[b].list.lock();
            let w = w_g.borrow_mut();
            let cur_word: u32 = match crate::uaccess::read_val(uaddr) {
                Ok(v) => v,
                Err(_) => {
                    vfs::vops::drop_val(w_g);
                    vfs::vops::drop_val(pis);
                    if crate::usermm::handle_fault(uaddr, true, false).is_err() {
                        return Err(EFAULT);
                    }
                    continue;
                }
            };
            let owner = sched::pi_word_owner_tid(cur_word);
            let existing_waiters = has_pi_waiter(w, k);
            if !pis.contains_key(&k) && pis.len() >= 16384usize {
                return Err(ENOMEM);
            }
            match sched::pi_lock_word_acquire(cur_word, my_tid, existing_waiters) {
                Ok(new_word) => {
                    match crate::uaccess::futex_cmpxchg_u32(uaddr, cur_word, new_word) {
                        Ok(Ok(_)) => {}
                        Ok(Err(_)) | Err(EAGAIN) => {
                            vfs::vops::drop_val(w_g);
                            vfs::vops::drop_val(pis);
                            continue;
                        }
                        Err(_) => {
                            vfs::vops::drop_val(w_g);
                            vfs::vops::drop_val(pis);
                            if crate::usermm::handle_fault(uaddr, true, false).is_err() {
                                return Err(EFAULT);
                            }
                            continue;
                        }
                    }
                    let (prev_owner_task, rem_waiters) = match pis.get(&k) {
                        Some(s) => (s.owner_task.clone(), s.waiters.clone()),
                        None => (None, Vec::new()),
                    };
                    let boosts = collect_boosts(&rem_waiters);
                    let top = sched::pi_top_boost(&boosts);
                    pis.insert(k, PiState {
                        owner_tid: my_tid,
                        owner_task: Some(sched::current_arc()),
                        waiters: rem_waiters,
                    });
                    vfs::vops::drop_val(w_g);
                    vfs::vops::drop_val(pis);
                    if let Some(ot) = prev_owner_task {
                        if ot.id != sched::current().id {
                            ot.set_pi_prio(0);
                        }
                    }
                    if top > my_boost {
                        sched::current().set_pi_prio(top);
                    }
                    return Ok(());
                }
                Err(e) if e == EDEADLK => return Err(EDEADLK),
                Err(_) => {
                    if trylock {
                        return Err(EAGAIN);
                    }
                    if !sched::pi_word_has_waiters(cur_word) {
                        let marked = cur_word | sched::FUTEX_WAITERS;
                        match crate::uaccess::futex_cmpxchg_u32(uaddr, cur_word, marked) {
                            Ok(Ok(_)) => {}
                            Ok(Err(_)) | Err(EAGAIN) => {
                                vfs::vops::drop_val(w_g);
                                vfs::vops::drop_val(pis);
                                continue;
                            }
                            Err(_) => {
                                vfs::vops::drop_val(w_g);
                                vfs::vops::drop_val(pis);
                                if crate::usermm::handle_fault(uaddr, true, false).is_err() {
                                    return Err(EFAULT);
                                }
                                continue;
                            }
                        }
                    }
                    if !pis.contains_key(&k) {
                        pis.insert(k, PiState {
                            owner_tid: owner,
                            owner_task: hint_task.clone(),
                            waiters: Vec::new(),
                        });
                    }
                    if let Some(ps) = pis.get_mut(&k) {
                        if ps.owner_tid != owner {
                            ps.owner_tid = owner;
                            ps.owner_task = hint_task.clone();
                        } else if ps.owner_task.is_none() {
                            ps.owner_task = hint_task.clone();
                        }
                        ps.waiters.push((my_tid, my_boost));
                        let boosts = collect_boosts(&ps.waiters);
                        let top = sched::pi_top_boost(&boosts);
                        if top > 0 {
                            if let Some(ref ot) = ps.owner_task {
                                owner_to_boost = Some((ot.clone(), top));
                            }
                        }
                    }
                    let _ = BUCKETS[b].waiters.fetch_add(1);
                    w.push(Waiter {
                        key: k,
                        cur_bucket: cur_bucket.clone(),
                        bitset: FUTEX_WAIT_BITSET_ALL,
                        task: sched::current_arc(),
                        woken: woken.clone(),
                        idx: 0,
                        woken_idx: None,
                        pi_waiter: true,
                        pi_tid: my_tid,
                        pi_boost: my_boost,
                        pi_owned: Some(pi_owned.clone()),
                    });
                }
            }
        }

        if let Some((ot, top)) = owner_to_boost {
            ot.set_pi_prio(top);
        }

        sleep_until_woken_or_stop(&woken, deadline, 0);

        if pi_owned.load() {
            return Ok(());
        }
        let removed = remove_waiter_across_buckets(&cur_bucket, &woken);
        let mut restore_owner: Option<(Arc<Task>, i32)> = None;
        {
            let mut pis = PI_STATES.lock_irqsave();
            if let Some(ps) = pis.get_mut(&k) {
                if let Some(pos) = find_waiter_tid_boost(&ps.waiters, my_tid, Some(my_boost)) {
                    let _ = ps.waiters.remove(pos);
                }
                let boosts = collect_boosts(&ps.waiters);
                let top = sched::pi_top_boost(&boosts);
                if let Some(ref ot) = ps.owner_task {
                    restore_owner = Some((ot.clone(), top));
                }
            }
        }
        if let Some((ot, top)) = restore_owner {
            ot.set_pi_prio(top);
        }
        if !removed {
            if pi_owned.load() {
                return Ok(());
            }
            // Woken due to owner death or unlock without direct handoff; recheck lock word.
            if let Ok(cur) = crate::uaccess::read_val::<u32>(uaddr) {
                if sched::pi_word_owner_tid(cur) == my_tid && !sched::pi_word_owner_died(cur) {
                    return Ok(());
                }
            }
            continue;
        }
        return Err(wait_interrupt_err(deadline));
    }
}

/// FUTEX_UNLOCK_PI: release PI futex, wake highest-urgency waiter, and restore priority.
#[verifier::exec_allows_no_decreases_clause]
pub fn unlock_pi(uaddr: u64, private: bool) -> Result<(), i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    validate_wait_args(uaddr, FUTEX_WAIT_BITSET_ALL)?;
    check_uaddr(uaddr)?;
    if crate::usermm::handle_fault(uaddr, true, false).is_err() {
        return Err(EFAULT);
    }
    let k = key(uaddr, private);
    let b = hash_bucket(k.0, k.1, k.2);
    let my_tid = current_futex_tid();

    let mut next_waiter: Option<Waiter> = None;
    let mut new_owner_boost = 0i32;
    let my_rem_boost: i32;
    loop
        invariant
            b < FUTEX_HASH_BUCKETS,
            my_tid > 0u32,
            my_tid <= sched::FUTEX_TID_MASK,
    {
        let mut pis = PI_STATES.lock_irqsave();
        {
            let mut w_g = BUCKETS[b].list.lock();
            let w = w_g.borrow_mut();
            let cur_word: u32 = match crate::uaccess::read_val(uaddr) {
                Ok(v) => v,
                Err(_) => {
                    vfs::vops::drop_val(w_g);
                    vfs::vops::drop_val(pis);
                    if crate::usermm::handle_fault(uaddr, true, false).is_err() {
                        return Err(EFAULT);
                    }
                    continue;
                }
            };
            if sched::pi_word_owner_tid(cur_word) != my_tid {
                return Err(EPERM);
            }
            let mut best_pos: Option<usize> = None;
            let mut best_u = (sched::SCHED_CLASS_IDLE + 1, 0i32, u64::MAX, u64::MAX);
            let mut i: usize = 0;
            while i < w.len()
                invariant
                    0 <= i <= w@.len(),
                    best_pos.is_some() ==> best_pos.unwrap() < w@.len(),
                decreases w@.len() - i,
            {
                if w[i].key == k && w[i].pi_waiter {
                    let pol = w[i].task.policy.load();
                    let pi = w[i].task.pi_prio.load();
                    let cls = sched::effective_sched_class(pol, pi);
                    let rt = sched::effective_rt_prio(pol, w[i].task.rt_prio.load(), pi);
                    let dl = u64::MAX;
                    let vr = w[i].task.vruntime.load();
                    if best_pos.is_none() || sched::task_beats(cls, rt, dl, vr, best_u.0, best_u.1, best_u.2, best_u.3) {
                        best_pos = Some(i);
                        best_u = (cls, rt, dl, vr);
                    }
                }
                i += 1;
            }
            let next_tid = match best_pos {
                Some(idx) => {
                    let raw_tid = w[idx].pi_tid;
                    let masked = raw_tid & sched::FUTEX_TID_MASK;
                    proof {
                        assert((raw_tid & 0x3fff_ffffu32) <= 0x3fff_ffffu32) by (bit_vector);
                    }
                    masked
                }
                None => 0,
            };
            let more_waiters = if best_pos.is_some() { count_pi_waiters(w, k) > 1 } else { false };
            let new_word = sched::pi_lock_word_unlock(cur_word, my_tid, next_tid, more_waiters)?;
            match crate::uaccess::futex_cmpxchg_u32(uaddr, cur_word, new_word) {
                Ok(Ok(_)) => {}
                Ok(Err(_)) | Err(EAGAIN) => {
                    vfs::vops::drop_val(w_g);
                    vfs::vops::drop_val(pis);
                    continue;
                }
                Err(_) => {
                    vfs::vops::drop_val(w_g);
                    vfs::vops::drop_val(pis);
                    if crate::usermm::handle_fault(uaddr, true, false).is_err() {
                        return Err(EFAULT);
                    }
                    continue;
                }
            }
            if let Some(idx) = best_pos {
                let nw = w.remove(idx);
                if let Some(ref owned) = nw.pi_owned {
                    owned.store(true);
                }
                next_waiter = Some(nw);
                let _ = BUCKETS[b].waiters.fetch_sub(1);
            }
        }
        if let Some(ref nw) = next_waiter {
            if let Some(ps) = pis.get_mut(&k) {
                if let Some(pos) = find_waiter_tid_boost(&ps.waiters, nw.pi_tid, None) {
                    let _ = ps.waiters.remove(pos);
                }
                if ps.waiters.is_empty() {
                    let _ = pis.remove(&k);
                    new_owner_boost = 0;
                } else {
                    ps.owner_tid = nw.pi_tid;
                    ps.owner_task = Some(nw.task.clone());
                    let boosts = collect_boosts(&ps.waiters);
                    new_owner_boost = sched::pi_top_boost(&boosts);
                }
            } else {
                new_owner_boost = 0;
            }
        } else {
            let _ = pis.remove(&k);
        }
        let mut owned_boosts: Vec<i32> = Vec::new();
        let mut it = pis.iter();
        while let Some((_, ps)) = it.next()
        {
            if ps.owner_tid == my_tid {
                let mut wi: usize = 0;
                while wi < ps.waiters.len()
                    decreases ps.waiters.len() - wi,
                {
                    owned_boosts.push(ps.waiters[wi].1);
                    wi += 1;
                }
            }
        }
        my_rem_boost = sched::pi_top_boost(&owned_boosts);
        break;
    }

    sched::current().set_pi_prio(my_rem_boost);
    if let Some(nw) = next_waiter {
        nw.task.set_pi_prio(new_owner_boost);
        if let Some(ref owned) = nw.pi_owned {
            owned.store(true);
        }
        nw.woken.store(true);
        sched::wake_up(&nw.task);
    }
    Ok(())
}

/// FUTEX_WAIT_REQUEUE_PI: wait on `uaddr` expecting requeue onto PI futex `uaddr2`.
#[verifier::exec_allows_no_decreases_clause]
pub fn wait_requeue_pi(
    uaddr: u64,
    val: u32,
    timeout_ns: Option<u64>,
    uaddr2: u64,
    private: bool,
) -> Result<(), i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    let uaddr2 = crate::uaccess::untagged_user_va(uaddr2);
    validate_wait_args(uaddr, FUTEX_WAIT_BITSET_ALL)?;
    validate_wait_args(uaddr2, FUTEX_WAIT_BITSET_ALL)?;
    if uaddr == uaddr2 {
        return Err(EINVAL);
    }
    check_uaddr(uaddr)?;
    check_uaddr(uaddr2)?;
    if crate::usermm::handle_fault(uaddr2, true, false).is_err() {
        return Err(EFAULT);
    }
    let k1 = key(uaddr, private);
    let b1 = hash_bucket(k1.0, k1.1, k1.2);
    let my_tid = current_futex_tid();
    let cur_tk = sched::current();
    let pol = cur_tk.policy.load();
    let pi = cur_tk.pi_prio.load();
    let my_boost = sched::pi_calc_boost(
        sched::effective_sched_class(pol, pi),
        sched::effective_rt_prio(pol, cur_tk.rt_prio.load(), pi),
    );
    let woken = Shared::new(AtomicBoolCell::new(false));
    let pi_owned = Shared::new(AtomicBoolCell::new(false));
    let cur_bucket = Shared::new(AtomicUsizeCell::new(b1));
    loop
        invariant
            b1 < FUTEX_HASH_BUCKETS,
            my_tid > 0u32,
            my_tid <= sched::FUTEX_TID_MASK,
    {
        let mut w = BUCKETS[b1].list.lock_irqsave();
        let _ = BUCKETS[b1].waiters.fetch_add(1);
        crate::sysreg::fence_seq_cst();
        let cur: u32 = match crate::uaccess::read_val(uaddr) {
            Ok(v) => v,
            Err(_) => {
                let _ = BUCKETS[b1].waiters.fetch_sub(1);
                vfs::vops::drop_val(w);
                let _: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
                continue;
            }
        };
        if cur != val {
            let _ = BUCKETS[b1].waiters.fetch_sub(1);
            return Err(EAGAIN);
        }
        w.push(Waiter {
            key: k1,
            cur_bucket: cur_bucket.clone(),
            bitset: FUTEX_WAIT_BITSET_ALL,
            task: sched::current_arc(),
            woken: woken.clone(),
            idx: 0,
            woken_idx: None,
            pi_waiter: true,
            pi_tid: my_tid,
            pi_boost: my_boost,
            pi_owned: Some(pi_owned.clone()),
        });
        break;
    }
    let (deadline, now_hint) = match timeout_ns {
        Some(t) => {
            let now0 = crate::time::now_ns();
            (Some(now0.saturating_add(t)), now0)
        }
        None => (None, 0u64),
    };
    sleep_until_woken_or_stop(&woken, deadline, now_hint);

    if pi_owned.load() {
        return Ok(());
    }
    let removed = remove_waiter_across_buckets(&cur_bucket, &woken);
    let k2 = key(uaddr2, private);
    let b2 = hash_bucket(k2.0, k2.1, k2.2);
    if !removed {
        // Requeued onto uaddr2 or woken without ownership yet: acquire PI lock on uaddr2.
        let rem = match deadline {
            Some(d) => Some(d.saturating_sub(crate::time::now_ns())),
            None => None,
        };
        if cur_bucket.load() == b2 {
            return lock_pi(uaddr2, rem, private, false);
        }
        return Ok(());
    }
    if cur_bucket.load() == b2 {
        let mut restore: Option<(Arc<Task>, i32)> = None;
        let mut pis = PI_STATES.lock_irqsave();
        if let Some(ps) = pis.get_mut(&k2) {
            if let Some(pos) = find_waiter_tid_boost(&ps.waiters, my_tid, None) {
                let _ = ps.waiters.remove(pos);
            }
            let boosts = collect_boosts(&ps.waiters);
            let top = sched::pi_top_boost(&boosts);
            if let Some(ref ot) = ps.owner_task {
                restore = Some((ot.clone(), top));
            }
        }
        vfs::vops::drop_val(pis);
        if let Some((ot, top)) = restore {
            ot.set_pi_prio(top);
        }
    }
    Err(wait_interrupt_err(deadline))
}

/// FUTEX_CMP_REQUEUE_PI: wake up to `nr_wake` (at most 1) waiter via `uaddr2` PI handoff,
/// and requeue up to `nr_requeue` remaining waiters onto PI futex `uaddr2`.
#[verifier::exec_allows_no_decreases_clause]
pub fn cmp_requeue_pi(
    uaddr: u64,
    uaddr2: u64,
    nr_wake: u32,
    nr_requeue: u32,
    cmpval: u32,
    private: bool,
) -> Result<u32, i32> {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    let uaddr2 = crate::uaccess::untagged_user_va(uaddr2);
    validate_requeue_args(uaddr, uaddr2, nr_wake, nr_requeue)?;
    if uaddr == uaddr2 || nr_wake > 1 {
        return Err(EINVAL);
    }
    check_uaddr(uaddr)?;
    check_uaddr(uaddr2)?;
    if crate::usermm::handle_fault(uaddr2, true, false).is_err() {
        return Err(EFAULT);
    }
    let k1 = key(uaddr, private);
    let k2 = key(uaddr2, private);
    let b1 = hash_bucket(k1.0, k1.1, k1.2);
    let b2 = hash_bucket(k2.0, k2.1, k2.2);

    let hint_word: u32 = crate::uaccess::read_val(uaddr2).map_err(|_| EFAULT)?;
    let hint_owner = sched::pi_word_owner_tid(hint_word);
    let hint_task = resolve_pi_owner_task(hint_owner);

    let direct_wake_res: Option<Waiter>;
    let requeued_res: u32;
    let boost_owner_res: Option<(Arc<Task>, i32)>;
    proof {
        assert(((nr_requeue as i32) >= 0i32) ==> (nr_requeue <= 0x7fff_ffffu32)) by (bit_vector);
    }
    loop
        invariant
            b1 < FUTEX_HASH_BUCKETS,
            b2 < FUTEX_HASH_BUCKETS,
            nr_requeue <= (i32::MAX as u32),
    {
        let mut direct_wake: Option<Waiter> = None;
        let mut requeued = 0u32;
        let mut boost_owner: Option<(Arc<Task>, i32)> = None;
        let _req = REQUEUE_LOCK.lock_irqsave();
        let mut pis = PI_STATES.lock_irqsave();
        let mut w1_g = BUCKETS[b1].list.lock_irqsave();
        let cur: u32 = match crate::uaccess::read_val(uaddr) {
            Ok(v) => v,
            Err(_) => {
                vfs::vops::drop_val(w1_g);
                vfs::vops::drop_val(pis);
                vfs::vops::drop_val(_req);
                let _: u32 = crate::uaccess::read_val(uaddr).map_err(|_| EFAULT)?;
                continue;
            }
        };
        if cur != cmpval {
            return Err(EAGAIN);
        }
        let u2_word: u32 = match crate::uaccess::read_val(uaddr2) {
            Ok(v) => v,
            Err(_) => {
                vfs::vops::drop_val(w1_g);
                vfs::vops::drop_val(pis);
                vfs::vops::drop_val(_req);
                if crate::usermm::handle_fault(uaddr2, true, false).is_err() {
                    return Err(EFAULT);
                }
                continue;
            }
        };
        let u2_owner = sched::pi_word_owner_tid(u2_word);
        if nr_wake > 0 && u2_owner == 0 {
            let pos_opt = find_key_pos(w1_g.borrow(), k1);
            if let Some(pos) = pos_opt {
                let raw_tid = w1_g.borrow()[pos].pi_tid;
                let masked = raw_tid & sched::FUTEX_TID_MASK;
                proof {
                    assert((raw_tid & 0x3fff_ffffu32) <= 0x3fff_ffffu32) by (bit_vector);
                }
                let tid = if masked == 0 { 1 } else { masked };
                let has_more = nr_requeue > 0 && count_key_waiters(w1_g.borrow(), k1) > 1;
                if let Ok(nw) = sched::pi_lock_word_acquire(u2_word, tid, has_more) {
                    match crate::uaccess::futex_cmpxchg_u32(uaddr2, u2_word, nw) {
                        Ok(Ok(_)) => {}
                        Ok(Err(_)) | Err(EAGAIN) => {
                            vfs::vops::drop_val(w1_g);
                            vfs::vops::drop_val(pis);
                            vfs::vops::drop_val(_req);
                            continue;
                        }
                        Err(_) => {
                            vfs::vops::drop_val(w1_g);
                            vfs::vops::drop_val(pis);
                            vfs::vops::drop_val(_req);
                            if crate::usermm::handle_fault(uaddr2, true, false).is_err() {
                                return Err(EFAULT);
                            }
                            continue;
                        }
                    }
                    let wt = w1_g.borrow_mut().remove(pos);
                    let _ = BUCKETS[b1].waiters.fetch_sub(1);
                    pis.insert(k2, PiState {
                        owner_tid: tid,
                        owner_task: Some(wt.task.clone()),
                        waiters: Vec::new(),
                    });
                    if let Some(ref own) = wt.pi_owned {
                        own.store(true);
                    }
                    direct_wake = Some(wt);
                }
            }
        }
        if nr_requeue > 0 {
            let mut moved = Vec::new();
            {
                let w1 = w1_g.borrow_mut();
                let mut j: usize = 0;
                while j < w1.len() && requeued < nr_requeue
                    invariant
                        0 <= j <= w1@.len(),
                        requeued <= nr_requeue,
                        nr_requeue <= (i32::MAX as u32),
                    decreases w1@.len() - j,
                {
                    if w1[j].key == k1 {
                        let mut wt = w1.remove(j);
                        wt.key = k2;
                        wt.pi_waiter = true;
                        if b1 != b2 {
                            wt.cur_bucket.store(usize::MAX);
                        }
                        if wt.pi_tid != 0 {
                            let mut marked_ok = false;
                            let mut cas_tries: usize = 0;
                            let mut last_u2_own = u2_owner;
                            while cas_tries < 4
                                decreases 4usize - cas_tries,
                            {
                                let cur_u2: u32 = crate::uaccess::read_val(uaddr2).unwrap_or(u2_word);
                                let cur_u2_own = sched::pi_word_owner_tid(cur_u2);
                                last_u2_own = cur_u2_own;
                                if cur_u2_own == 0 {
                                    break;
                                }
                                if sched::pi_word_has_waiters(cur_u2) {
                                    marked_ok = true;
                                    break;
                                }
                                match crate::uaccess::futex_cmpxchg_u32(
                                    uaddr2,
                                    cur_u2,
                                    cur_u2 | sched::FUTEX_WAITERS,
                                ) {
                                    Ok(Ok(_)) => {
                                        marked_ok = true;
                                        break;
                                    }
                                    Ok(Err(_)) | Err(EAGAIN) => {
                                        cas_tries += 1;
                                    }
                                    Err(_) => break,
                                }
                            }
                            if marked_ok && last_u2_own != 0 {
                                if !pis.contains_key(&k2) {
                                    pis.insert(k2, PiState {
                                        owner_tid: last_u2_own,
                                        owner_task: hint_task.clone(),
                                        waiters: Vec::new(),
                                    });
                                }
                                if let Some(ps) = pis.get_mut(&k2) {
                                    ps.waiters.push((wt.pi_tid, wt.pi_boost));
                                    let boosts = collect_boosts(&ps.waiters);
                                    let top = sched::pi_top_boost(&boosts);
                                    if top > 0 {
                                        if let Some(ref ot) = ps.owner_task {
                                            boost_owner = Some((ot.clone(), top));
                                        }
                                    }
                                }
                            }
                        }
                        moved.push(wt);
                        requeued += 1;
                    } else {
                        j += 1;
                    }
                }
            }
            if b1 == b2 {
                append_waiters_fifo(w1_g.borrow_mut(), moved);
            } else {
                let moved_len = moved.len() as u32;
                if moved_len > 0 {
                    let _ = BUCKETS[b1].waiters.fetch_sub(moved_len);
                }
                {
                    let mut tr_g = TRANSIT.lock_irqsave();
                    append_waiters_fifo(tr_g.borrow_mut(), moved);
                }
                vfs::vops::drop_val(w1_g);
                let mut w2_g = BUCKETS[b2].list.lock_irqsave();
                let w2 = w2_g.borrow_mut();
                let mut tr_g = TRANSIT.lock_irqsave();
                let tr = tr_g.borrow_mut();
                let mut added: u32 = 0;
                let mut ti: usize = 0;
                while ti < tr.len()
                    invariant
                        0 <= ti <= tr@.len(),
                    decreases tr@.len() - ti,
                {
                    if tr[ti].key == k2 {
                        let wt = tr.remove(ti);
                        wt.cur_bucket.store(b2);
                        w2.push(wt);
                        added = added.wrapping_add(1);
                    } else {
                        ti += 1;
                    }
                }
                if added > 0 {
                    let _ = BUCKETS[b2].waiters.fetch_add(added);
                }
            }
        }
        direct_wake_res = direct_wake;
        requeued_res = requeued;
        boost_owner_res = boost_owner;
        break;
    }

    if let Some((ot, top)) = boost_owner_res {
        ot.set_pi_prio(top);
    }
    let woken = if let Some(wt) = direct_wake_res {
        wt.woken.store(true);
        wake_task_causal(&wt.task);
        if nr_wake > 0 { 1u32 } else { 0u32 }
    } else {
        0u32
    };
    let rq = if requeued_res < nr_requeue { requeued_res } else { nr_requeue };
    Ok(requeue_total_count(woken, rq, nr_wake, nr_requeue))
}

/// Set calling thread's robust futex list head (`set_robust_list(2)`).
pub fn set_robust_list(head: u64, len: usize) -> Result<(), i32> {
    if len != 24 {
        return Err(EINVAL);
    }
    let t = crate::process::current_thread().ok_or(ESRCH)?;
    t.robust_list_head.store(head);
    t.robust_list_len.store(len as u64);
    Ok(())
}

/// Read target thread's robust futex list `(head, len)` (`get_robust_list(2)`).
pub fn get_robust_list(t: &crate::process::Thread) -> (u64, u64) {
    (
        t.robust_list_head.load(),
        t.robust_list_len.load(),
    )
}

fn exit_robust_entry(entry_raw: u64, futex_offset: i64, vpid: u32, tid: u32) {
    let (entry, pi) = sched::robust_decode_ptr(entry_raw);
    let Some(uaddr) = sched::robust_futex_addr(entry, futex_offset) else { return };
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    let _ = crate::usermm::handle_fault(uaddr, true, false);
    let mut tries: usize = 0;
    while tries < 8
        decreases 8usize - tries,
    {
        let Ok(cur) = crate::uaccess::read_val::<u32>(uaddr) else { return };
        let death = match sched::robust_death_word(cur, vpid) {
            Some(d) => Some(d),
            None => if vpid != tid { sched::robust_death_word(cur, tid) } else { None },
        };
        let Some(died_word) = death else { return };
        match crate::uaccess::futex_cmpxchg_u32(uaddr, cur, died_word) {
            Ok(Ok(_)) => break,
            Ok(Err(_)) | Err(EAGAIN) => {
                tries += 1;
            }
            Err(_) => return,
        }
    }
    if tries >= 8 {
        return;
    }
    if pi {
        let priv_flags = [false, true];
        let mut fi: usize = 0;
        while fi < 2
            decreases 2usize - fi,
        {
            let k = key(uaddr, priv_flags[fi]);
            let b = hash_bucket(k.0, k.1, k.2);
            let mut wake_target: Option<Waiter> = None;
            {
                let mut pis = PI_STATES.lock_irqsave();
                let mut w_g = BUCKETS[b].list.lock();
                let w = w_g.borrow_mut();
                if let Some(pos) = find_pi_pos(w, k) {
                    wake_target = Some(w.remove(pos));
                    let _ = BUCKETS[b].waiters.fetch_sub(1);
                }
                let _ = pis.remove(&k);
            }
            if let Some(wt) = wake_target {
                wt.woken.store(true);
                sched::wake_up(&wt.task);
            }
            fi += 1;
        }
    }
    let _ = wake_unverified(uaddr, 1, false);
    let _ = wake_unverified(uaddr, 1, true);
}

/// `exit_robust_list()`: walk exiting thread's robust futex list, mark any owned
/// futex words with `FUTEX_OWNER_DIED`, wake waiters, and clear PI state owned by `tid`.
pub fn exit_robust_list(tid: u32, head_addr: u64, head_len: u64) {
    let vpid = crate::nsproxy::vpid_for_current(tid);
    if head_addr != 0 && head_len == 24 {
        if let Ok(head) = crate::uaccess::read_val::<[u64; 3]>(head_addr) {
            let futex_offset = head[1] as i64;
            let pending_raw = head[2];
            let mut next_raw = head[0];
            let mut steps: usize = 0;

            while steps < sched::ROBUST_LIST_LIMIT
                decreases sched::ROBUST_LIST_LIMIT - steps,
            {
                let (ptr, _) = sched::robust_decode_ptr(next_raw);
                if ptr == 0 || ptr == head_addr {
                    break;
                }
                let Ok(next_ptr) = crate::uaccess::read_val::<u64>(ptr) else {
                    break;
                };
                if (next_raw & !1u64) != (pending_raw & !1u64) {
                    exit_robust_entry(next_raw, futex_offset, vpid, tid);
                }
                if next_ptr == next_raw {
                    break;
                }
                next_raw = next_ptr;
                steps += 1;
            }
            if pending_raw != 0 {
                let (pend, _) = sched::robust_decode_ptr(pending_raw);
                if pend != 0 && pend != head_addr {
                    exit_robust_entry(pending_raw, futex_offset, vpid, tid);
                }
            }
        }
    }

    // Clear any remaining PI ownership records held by this exiting thread.
    let mut orphaned_keys: Vec<(usize, u64, u64)> = Vec::new();
    {
        let mut pis = PI_STATES.lock_irqsave();
        let mut keys: Vec<(usize, u64, u64)> = Vec::new();
        {
            let pkeys = vfs::vops::btree_keys(&*pis);
            let mut pki: usize = 0;
            while pki < pkeys.len()
                invariant
                    0 <= pki <= pkeys@.len(),
                decreases pkeys@.len() - pki,
            {
                let k = pkeys[pki];
                pki += 1;
                if let Some(ps) = pis.get(&k) {
                    if ps.owner_tid == vpid || ps.owner_tid == tid {
                        keys.push(k);
                    }
                }
            }
        }
        let mut ki: usize = 0;
        while ki < keys.len()
            decreases keys.len() - ki,
        {
            let k = keys[ki];
            let _ = pis.remove(&k);
            orphaned_keys.push(k);
            ki += 1;
        }
    }
    let mut oki: usize = 0;
    while oki < orphaned_keys.len()
        decreases orphaned_keys.len() - oki,
    {
        let k = orphaned_keys[oki];
        let b = hash_bucket(k.0, k.1, k.2);
        let mut to_wake = Vec::new();
        {
            let mut w_g = BUCKETS[b].list.lock();
            let w = w_g.borrow_mut();
            let mut i: usize = 0;
            while i < w.len()
                invariant
                    0 <= i <= w@.len(),
                decreases w@.len() - i,
            {
                if w[i].key == k {
                    to_wake.push(w.remove(i));
                } else {
                    i += 1;
                }
            }
            if !to_wake.is_empty() {
                let _ = BUCKETS[b].waiters.fetch_sub(to_wake.len() as u32);
            }
        }
        let mut wi: usize = 0;
        while wi < to_wake.len()
            decreases to_wake.len() - wi,
        {
            to_wake[wi].woken.store(true);
            wake_task_causal(&to_wake[wi].task);
            wi += 1;
        }
        oki += 1;
    }
    sched::current().set_pi_prio(0);
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<FutexWaitv>() == 24);
