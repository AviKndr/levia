// SPDX-License-Identifier: Apache-2.0
//! Verified anonymous fd (eventfd, timerfd, signalfd, pidfd, memfd) math, LE encoders, and AnonFile trait.
extern crate alloc;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

type R = Result<i64, i32>;

verus! {


pub const POLLIN: u16 = 1;
pub const POLLPRI: u16 = 2;
pub const POLLOUT: u16 = 4;
pub const POLLERR: u16 = 8;
pub const POLLHUP: u16 = 16;
pub const POLLRDHUP: u16 = 0x2000;

// ---- eventfd ----------------------------------------------------------------------------

pub const EFD_SEMAPHORE: u32 = 1;
pub const EFD_NONBLOCK: u32 = 0o4000;
pub const EFD_CLOEXEC: u32 = 0o2000000;
pub const EFD_ALL_FLAGS: u32 = EFD_SEMAPHORE | EFD_NONBLOCK | EFD_CLOEXEC;
pub const EFD_MAX_COUNT: u64 = u64::MAX - 1;

pub fn validate_eventfd_flags(flags: u32) -> (r: core::result::Result<(), i32>)
    ensures
        r.is_ok() <==> ((flags & !EFD_ALL_FLAGS) == 0),
        r.is_err() ==> r == Err::<(), i32>(EINVAL),
{
    if flags & !EFD_ALL_FLAGS != 0 {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub fn eventfd_signal_step(count: u64, v: u64) -> (next: u64)
    requires
        count <= EFD_MAX_COUNT,
    ensures
        next <= EFD_MAX_COUNT,
        next >= count,
        (v > 0 && count < EFD_MAX_COUNT) ==> next > count,
        (count as int + v as int <= EFD_MAX_COUNT as int) ==> next == count + v,
        (count as int + v as int > EFD_MAX_COUNT as int) ==> next == EFD_MAX_COUNT,
{
    let avail = EFD_MAX_COUNT - count;
    if v > avail {
        EFD_MAX_COUNT
    } else {
        count + v
    }
}

pub fn eventfd_read_step(count: u64, semaphore: bool) -> (r: core::result::Result<(u64, u64), i32>)
    requires
        count <= EFD_MAX_COUNT,
    ensures
        count == 0 ==> r == Err::<(u64, u64), i32>(EAGAIN),
        (match r {
            Ok((val, next)) => {
                next <= EFD_MAX_COUNT
                && (val as int + next as int) == count as int
                && (semaphore ==> (val == 1u64 && next == count - 1u64))
                && (!semaphore ==> (val == count && next == 0u64))
            }
            Err(_) => count == 0,
        }),
{
    if count == 0 {
        return Err(EAGAIN);
    }
    if semaphore {
        Ok((1, count - 1))
    } else {
        Ok((count, 0))
    }
}

pub fn eventfd_write_can_add(count: u64, v: u64) -> (ok: bool)
    requires
        count <= EFD_MAX_COUNT,
        v < u64::MAX,
    ensures
        ok <==> (count as int + v as int <= EFD_MAX_COUNT as int),
{
    EFD_MAX_COUNT - count >= v
}

pub fn eventfd_write_step(count: u64, v: u64) -> (r: core::result::Result<u64, i32>)
    requires
        count <= EFD_MAX_COUNT,
    ensures
        v == u64::MAX ==> r == Err::<u64, i32>(EINVAL),
        (v < u64::MAX && count as int + v as int > EFD_MAX_COUNT as int) ==> r == Err::<u64, i32>(EAGAIN),
        (match r {
            Ok(next) => next <= EFD_MAX_COUNT && (next as int == count as int + v as int),
            Err(_) => true,
        }),
{
    if v == u64::MAX {
        return Err(EINVAL);
    }
    if EFD_MAX_COUNT - count < v {
        return Err(EAGAIN);
    }
    Ok(count + v)
}

pub fn eventfd_poll_mask(count: u64) -> (m: u16)
    requires
        count <= EFD_MAX_COUNT,
    ensures
        (count > 0) <==> ((m & POLLIN) != 0),
        (count < EFD_MAX_COUNT) <==> ((m & POLLOUT) != 0),
        count == 0 ==> ((m & POLLIN) == 0 && (m & POLLOUT) != 0),
        count == EFD_MAX_COUNT ==> ((m & POLLOUT) == 0 && (m & POLLIN) != 0),
{
    let r_part: u16 = if count > 0 { POLLIN } else { 0 };
    let w_part: u16 = if count < EFD_MAX_COUNT { POLLOUT } else { 0 };
    let m = r_part | w_part;
    proof {
        assert(
            (((1u16 | 0u16) & 1u16) != 0u16)
            && (((1u16 | 4u16) & 1u16) != 0u16)
            && (((0u16 | 4u16) & 1u16) == 0u16)
            && (((0u16 | 0u16) & 1u16) == 0u16)
            && (((0u16 | 4u16) & 4u16) != 0u16)
            && (((1u16 | 4u16) & 4u16) != 0u16)
            && (((1u16 | 0u16) & 4u16) == 0u16)
            && (((0u16 | 0u16) & 4u16) == 0u16)
        ) by (bit_vector);
    }
    m
}

// ---- timerfd ----------------------------------------------------------------------------

pub const NSEC_PER_SEC: u64 = 1_000_000_000;
pub const TFD_MIN_ARM_SLACK_NS: u64 = 50_000;

pub fn sat_add_u64(a: u64, b: u64) -> (r: u64)
    ensures
        (a as int + b as int <= u64::MAX as int) ==> r as int == a as int + b as int,
        (a as int + b as int > u64::MAX as int) ==> r == u64::MAX,
        r >= a && r >= b,
{
    if b > u64::MAX - a { u64::MAX } else { a + b }
}

pub fn sat_mul_u64(a: u64, b: u64) -> (r: u64)
    ensures
        ((a as int) * (b as int) <= u64::MAX as int) ==> r as int == (a as int) * (b as int),
        ((a as int) * (b as int) > u64::MAX as int) ==> r == u64::MAX,
{
    if a == 0 || b == 0 {
        0
    } else if a > u64::MAX / b {
        proof {
            assert(a > u64::MAX / b && b > 0 ==> (a as int) * (b as int) > u64::MAX as int) by (nonlinear_arith);
        }
        u64::MAX
    } else {
        proof {
            assert(a <= u64::MAX / b && b > 0 ==> (a as int) * (b as int) <= u64::MAX as int) by (nonlinear_arith);
        }
        a * b
    }
}

pub fn validate_timerfd_timespec(sec: i64, nsec: i64) -> (r: core::result::Result<u64, i32>)
    ensures
        (sec < 0 || nsec < 0 || nsec >= NSEC_PER_SEC as i64) ==> r == Err::<u64, i32>(EINVAL),
        (sec >= 0 && 0 <= nsec && nsec < NSEC_PER_SEC as i64) ==> r.is_ok(),
        (match r {
            Ok(ns) => {
                let exact = (sec as int) * (NSEC_PER_SEC as int) + (nsec as int);
                if exact <= u64::MAX as int { (ns as int) == exact } else { ns == u64::MAX }
            }
            Err(e) => e == EINVAL,
        }),
{
    if sec < 0 || nsec < 0 || nsec >= NSEC_PER_SEC as i64 {
        return Err(EINVAL);
    }
    let s = sec as u64;
    let n = nsec as u64;
    let p = sat_mul_u64(s, NSEC_PER_SEC);
    Ok(sat_add_u64(p, n))
}

pub fn timerfd_add_rel_sat(now: u64, rel_ns: u64) -> (at: u64)
    ensures
        at >= now,
        (now as int + rel_ns as int <= u64::MAX as int) ==> at == now + rel_ns,
        (now as int + rel_ns as int > u64::MAX as int) ==> at == u64::MAX,
{
    sat_add_u64(now, rel_ns)
}

pub fn timerfd_left_ns(expiry: u64, now: u64) -> (left: u64)
    ensures
        expiry == 0 ==> left == 0,
        expiry != 0 ==> left >= 1,
        (expiry > now && now > 0) || (expiry > now && expiry > 0) ==> left == expiry - now,
        (expiry != 0 && expiry <= now) ==> left == 1,
{
    if expiry == 0 {
        0
    } else if expiry > now {
        expiry - now
    } else {
        1
    }
}

#[verifier::truncate]
pub fn ns_to_sec_nsec(ns: u64) -> (p: (i64, i64))
    ensures
        0 <= p.0,
        0 <= p.1 && p.1 < NSEC_PER_SEC as i64,
        (p.0 as int) * (NSEC_PER_SEC as int) + (p.1 as int) == ns as int,
{
    let s = ns / NSEC_PER_SEC;
    let r = ns % NSEC_PER_SEC;
    proof {
        assert(ns <= u64::MAX ==> s <= u64::MAX / 1_000_000_000u64);
        assert(u64::MAX / 1_000_000_000u64 <= i64::MAX as u64);
        assert(r < 1_000_000_000u64);
        assert(ns as int == (s as int) * 1_000_000_000 + (r as int)) by (nonlinear_arith)
            requires s == ns / 1_000_000_000u64 && r == ns % 1_000_000_000u64;
    }
    (s as i64, r as i64)
}

proof fn lemma_timerfd_overrun_deadline(expiry: u64, interval: u64, now: u64)
    requires
        interval > 0,
        now >= expiry,
        (expiry as int) + ((((now as int - expiry as int) / (interval as int)) + 1) * (interval as int)) <= u64::MAX as int,
    ensures
        ({
            let missed = (now as int - expiry as int) / (interval as int);
            let new_expiry = (expiry as int) + ((missed + 1) * (interval as int));
            new_expiry > (now as int) && new_expiry - (now as int) <= (interval as int)
        }),
{
    let d: int = (now as int) - (expiry as int);
    let iv: int = interval as int;
    let missed: int = d / iv;
    let rem: int = d % iv;
    assert(d == missed * iv + rem && 0 <= rem && rem < iv)
        by (nonlinear_arith)
        requires iv > 0 && d == (now as int) - (expiry as int) && missed == d / iv && rem == d % iv;
    assert((missed + 1) * iv == missed * iv + iv)
        by (nonlinear_arith);
}

pub fn timerfd_fire_step(
    expiry: u64,
    interval: u64,
    expirations: u64,
    now: u64,
) -> (r: (u64, u64, u64))
    requires
        expiry > 0,
    ensures
        interval == 0 ==> r.0 == 0 && r.2 == 0 && r.1 == (if expirations < u64::MAX { (expirations + 1) as u64 } else { u64::MAX }),
        (interval > 0 && now < expiry) ==> (
            r.1 == (if expirations < u64::MAX { (expirations + 1) as u64 } else { u64::MAX })
            && ((expiry as int + interval as int <= u64::MAX as int) ==> r.0 == expiry + interval && r.0 > now)
        ),
        (interval > 0 && now >= expiry) ==> ({
            let missed: int = (now as int - expiry as int) / (interval as int);
            ((expirations as int + missed + 1 <= u64::MAX as int) ==> r.1 as int == expirations as int + missed + 1)
            && ((expiry as int + ((missed + 1) * interval as int) <= u64::MAX as int) ==> (
                r.0 > now && (r.0 as int - now as int) <= interval as int
            ))
        }),
{
    if interval == 0 {
        return (0, sat_add_u64(expirations, 1), 0);
    }
    let next_exp: u64;
    let next_expiry: u64;
    if now >= expiry {
        let missed = (now - expiry) / interval;
        let step_exp = sat_add_u64(missed, 1);
        next_exp = sat_add_u64(expirations, step_exp);
        let advance = sat_mul_u64(step_exp, interval);
        next_expiry = sat_add_u64(expiry, advance);
        proof {
            if (expiry as int) + (((missed as int) + 1) * (interval as int)) <= u64::MAX as int {
                lemma_timerfd_overrun_deadline(expiry, interval, now);
            }
        }
    } else {
        next_exp = sat_add_u64(expirations, 1);
        next_expiry = sat_add_u64(expiry, interval);
    }
    let min_arm = sat_add_u64(now, TFD_MIN_ARM_SLACK_NS);
    let arm_at = if next_expiry >= min_arm { next_expiry } else { min_arm };
    (next_expiry, next_exp, arm_at)
}

// ---- epoll ------------------------------------------------------------------------------

pub const EPOLLIN: u32 = 1;
pub const EPOLLET: u32 = 1u32 << 31;
pub const EPOLLONESHOT: u32 = 1u32 << 30;
pub const EPOLLEXCLUSIVE: u32 = 1u32 << 28;
pub const EPOLLWAKEUP: u32 = 1u32 << 29;
pub const EPOLL_CTL_ADD: u32 = 1;
pub const EPOLL_CTL_DEL: u32 = 2;
pub const EPOLL_CTL_MOD: u32 = 3;
/// EPOLLEXCLUSIVE_OK_BITS: EPOLLIN | EPOLLOUT | EPOLLERR | EPOLLHUP | EPOLLWAKEUP |
/// EPOLLET | EPOLLEXCLUSIVE (no EPOLLPRI or EPOLLRDHUP).
pub const EPOLL_EXCLUSIVE_OK: u32 =
    EPOLLEXCLUSIVE | EPOLLIN | (POLLOUT as u32) | 0x8 | 0x10 | EPOLLET | EPOLLWAKEUP;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EpollWatchState {
    pub events: u32,
    pub last: u16,
    pub last_gen: u64,
    pub disabled: bool,
}

#[verifier::truncate]
pub fn epoll_watch_want(events: u32) -> (want: u16)
    ensures
        want == ((events & 0xffffu32) as u16) | POLLERR | POLLHUP,
        (want & POLLERR) != 0,
        (want & POLLHUP) != 0,
{
    let low = (events & 0xffffu32) as u16;
    let want = low | POLLERR | POLLHUP;
    proof {
        assert(
            ((((low | 8u16) | 16u16) & 8u16) != 0u16)
            && ((((low | 8u16) | 16u16) & 16u16) != 0u16)
        ) by (bit_vector);
    }
    want
}

pub fn epoll_ctl_validate_exclusive(op: u32, events: u32) -> (r: core::result::Result<(), i32>)
    ensures
        (op != EPOLL_CTL_DEL && ((events & EPOLLEXCLUSIVE) != 0) && (
            op == EPOLL_CTL_MOD
            || ((events & EPOLLONESHOT) != 0)
            || ((events & !EPOLL_EXCLUSIVE_OK) != 0)
        )) <==> r.is_err(),
        r.is_err() ==> r == Err::<(), i32>(EINVAL),
{
    if op != EPOLL_CTL_DEL && (events & EPOLLEXCLUSIVE != 0) {
        if op == EPOLL_CTL_MOD || (events & EPOLLONESHOT != 0) || (events & !EPOLL_EXCLUSIVE_OK != 0) {
            return Err(EINVAL);
        }
    }
    Ok(())
}

pub fn epoll_ctl_validate_op_slot(op: u32, exists: bool) -> (r: core::result::Result<(), i32>)
    ensures
        (op == EPOLL_CTL_ADD && exists) ==> r == Err::<(), i32>(EEXIST),
        (op == EPOLL_CTL_ADD && !exists) ==> r.is_ok(),
        ((op == EPOLL_CTL_MOD || op == EPOLL_CTL_DEL) && !exists) ==> r == Err::<(), i32>(ENOENT),
        ((op == EPOLL_CTL_MOD || op == EPOLL_CTL_DEL) && exists) ==> r.is_ok(),
        (op != EPOLL_CTL_ADD && op != EPOLL_CTL_MOD && op != EPOLL_CTL_DEL) ==> r == Err::<(), i32>(EINVAL),
{
    if op == EPOLL_CTL_ADD {
        if exists { Err(EEXIST) } else { Ok(()) }
    } else if op == EPOLL_CTL_MOD || op == EPOLL_CTL_DEL {
        if !exists { Err(ENOENT) } else { Ok(()) }
    } else {
        Err(EINVAL)
    }
}

pub fn epoll_ctl_apply(events: u32) -> (w: EpollWatchState)
    ensures
        w.events == (events | 0x18u32),
        w.last == 0,
        w.last_gen == 0,
        !w.disabled,
{
    EpollWatchState {
        events: events | 0x18u32,
        last: 0,
        last_gen: 0,
        disabled: false,
    }
}

pub open spec fn spec_epoll_edge_mask() -> u16 {
    POLLIN | POLLOUT | POLLPRI | POLLERR | POLLHUP | POLLRDHUP
}

pub fn epoll_eval_watch(
    w: EpollWatchState,
    raw_now: u16,
    cur_gen: u64,
    consume: bool,
    is_proc_ev: bool,
) -> (res: (Option<u32>, EpollWatchState))
    ensures
        res == spec_epoll_eval_step_check(w, raw_now, cur_gen, consume, is_proc_ev),
        w.disabled ==> (res.0.is_none() && res.1 == w),
        (!w.disabled && ((raw_now & (((w.events & 0xffffu32) as u16) | POLLERR | POLLHUP)) == 0u16))
            ==> (res.0.is_none() && res.1.last == 0u16 && res.1.disabled == w.disabled),
        (consume && !w.disabled && ((w.events & EPOLLONESHOT) != 0) && res.0.is_some())
            ==> res.1.disabled,
        (!consume) ==> (res.1.disabled == w.disabled && res.1.last_gen == w.last_gen),
        (res.0.is_some()) ==> res.0.unwrap() != 0u32,
{
    if w.disabled {
        return (None, w);
    }
    let want = epoll_watch_want(w.events);
    let now = raw_now & want;
    let cleared_last = w.last & now;
    if now == 0 {
        proof {
            assert((w.last & 0u16) == 0u16) by (bit_vector);
        }
        return (None, EpollWatchState { events: w.events, last: cleared_last, last_gen: w.last_gen, disabled: w.disabled });
    }
    if (w.events & EPOLLET) != 0 {
        let edge_bits: u16 = POLLIN | POLLOUT | POLLPRI | POLLERR | POLLHUP | POLLRDHUP;
        let gen_edge = cur_gen != 0 && cur_gen != w.last_gen && ((now & edge_bits) != 0);
        if (now & !w.last) == 0 && !gen_edge {
            return (None, EpollWatchState { events: w.events, last: cleared_last, last_gen: w.last_gen, disabled: w.disabled });
        }
    }
    if consume {
        let new_last = if is_proc_ev { now & !(POLLERR | POLLPRI) } else { now };
        let disable = (w.events & EPOLLONESHOT) != 0;
        let next = EpollWatchState {
            events: w.events,
            last: new_last,
            last_gen: cur_gen,
            disabled: disable,
        };
        (Some(now as u32), next)
    } else {
        let next = EpollWatchState {
            events: w.events,
            last: cleared_last,
            last_gen: w.last_gen,
            disabled: w.disabled,
        };
        (Some(now as u32), next)
    }
}

pub proof fn lemma_epoll_oneshot_disables_and_blocks(
    w: EpollWatchState,
    raw_now: u16,
    cur_gen: u64,
    is_proc_ev: bool,
    raw2: u16,
    gen2: u64,
    consume2: bool,
    proc2: bool,
)
    requires
        !w.disabled,
        (w.events & EPOLLONESHOT) != 0,
    ensures
        ({
            let (ev1, next1) = spec_epoll_eval_step_check(w, raw_now, cur_gen, true, is_proc_ev);
            ev1.is_some() ==> (next1.disabled && next1 == spec_epoll_eval_step_check(next1, raw2, gen2, consume2, proc2).1)
        }),
{
}

pub open spec fn spec_epoll_eval_step_check(
    w: EpollWatchState,
    raw_now: u16,
    cur_gen: u64,
    consume: bool,
    is_proc_ev: bool,
) -> (Option<u32>, EpollWatchState) {
    if w.disabled {
        (None, w)
    } else {
        let want = ((w.events & 0xffffu32) as u16) | POLLERR | POLLHUP;
        let now = raw_now & want;
        let cleared_last = w.last & now;
        if now == 0u16 {
            (None, EpollWatchState { events: w.events, last: cleared_last, last_gen: w.last_gen, disabled: w.disabled })
        } else if (w.events & EPOLLET) != 0 && (now & !w.last) == 0u16 && !(cur_gen != 0 && cur_gen != w.last_gen && ((now & spec_epoll_edge_mask()) != 0u16)) {
            (None, EpollWatchState { events: w.events, last: cleared_last, last_gen: w.last_gen, disabled: w.disabled })
        } else if consume {
            (
                Some(now as u32),
                EpollWatchState {
                    events: w.events,
                    last: if is_proc_ev { now & !(POLLERR | POLLPRI) } else { now },
                    last_gen: cur_gen,
                    disabled: (w.events & EPOLLONESHOT) != 0,
                },
            )
        } else {
            (
                Some(now as u32),
                EpollWatchState {
                    events: w.events,
                    last: cleared_last,
                    last_gen: w.last_gen,
                    disabled: w.disabled,
                },
            )
        }
    }
}

pub proof fn lemma_epoll_et_idempotent_while_steady(
    w: EpollWatchState,
    raw_now: u16,
    cur_gen: u64,
)
    requires
        !w.disabled,
        (w.events & EPOLLET) != 0,
        (w.events & EPOLLONESHOT) == 0,
    ensures
        ({
            let (ev1, next1) = spec_epoll_eval_step_check(w, raw_now, cur_gen, true, false);
            let (ev2, _) = spec_epoll_eval_step_check(next1, raw_now, cur_gen, true, false);
            ev1.is_some() ==> ev2.is_none()
        }),
{
    let want = ((w.events & 0xffffu32) as u16) | POLLERR | POLLHUP;
    let now = raw_now & want;
    assert((now & !now) == 0u16) by (bit_vector);
}

pub proof fn lemma_epoll_et_rearms_after_drop(
    w: EpollWatchState,
    raw_now: u16,
    cur_gen: u64,
)
    requires
        !w.disabled,
        (w.events & EPOLLET) != 0,
        (w.events & EPOLLONESHOT) == 0,
        (raw_now & (((w.events & 0xffffu32) as u16) | POLLERR | POLLHUP)) != 0u16,
    ensures
        ({
            let (_, after_drop) = spec_epoll_eval_step_check(w, 0u16, cur_gen, false, false);
            let (ev_rearm, _) = spec_epoll_eval_step_check(after_drop, raw_now, cur_gen, true, false);
            after_drop.last == 0u16 && ev_rearm.is_some()
        }),
{
    let want = ((w.events & 0xffffu32) as u16) | POLLERR | POLLHUP;
    let now = raw_now & want;
    assert((0u16 & want) == 0u16) by (bit_vector);
    assert((w.last & 0u16) == 0u16) by (bit_vector);
    assert((now & !0u16) == now) by (bit_vector);
}

// ---- signalfd ---------------------------------------------------------------------------

pub const SIGNALFD_SIGINFO_SIZE: usize = 128;
pub const SIGNALFD_UNBLOCKABLE_MASK: u64 = (1u64 << 8) | (1u64 << 18);

pub fn sanitize_signalfd_mask(m: u64) -> (r: u64)
    ensures
        r == (m & !SIGNALFD_UNBLOCKABLE_MASK),
        (r & (1u64 << 8)) == 0,
        (r & (1u64 << 18)) == 0,
{
    let r = m & !SIGNALFD_UNBLOCKABLE_MASK;
    proof {
        assert(
            (((m & !((1u64 << 8) | (1u64 << 18))) & (1u64 << 8)) == 0u64)
            && (((m & !((1u64 << 8) | (1u64 << 18))) & (1u64 << 18)) == 0u64)
        ) by (bit_vector);
    }
    r
}

#[verifier::truncate]
fn write_u32_le_bytes(b: &mut [u8], off: usize, v: u32)
    requires
        off <= old(b)@.len(),
        old(b)@.len() - off >= 4,
    ensures
        final(b)@.len() == old(b)@.len(),
        final(b)@[off as int] == (v & 0xffu32) as u8,
        final(b)@[off + 1] == ((v >> 8) & 0xffu32) as u8,
        final(b)@[off + 2] == ((v >> 16) & 0xffu32) as u8,
        final(b)@[off + 3] == ((v >> 24) & 0xffu32) as u8,
        forall|i: int| 0 <= i < off as int ==> final(b)@[i] == old(b)@[i],
        forall|i: int| (off as int + 4) <= i < final(b)@.len() ==> final(b)@[i] == old(b)@[i],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
}

fn copy_slice_range(dst: &mut [u8], dst_off: usize, src: &[u8], src_off: usize, len: usize)
    requires
        dst_off <= old(dst)@.len(),
        old(dst)@.len() - dst_off >= len,
        src_off <= src@.len(),
        src@.len() - src_off >= len,
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|j: int| dst_off as int <= j < dst_off as int + len as int ==>
            final(dst)@[j] == src@[src_off as int + (j - dst_off as int)],
        forall|i: int| 0 <= i < dst_off as int ==> final(dst)@[i] == old(dst)@[i],
        forall|i: int| (dst_off as int + len as int) <= i < final(dst)@.len() ==> final(dst)@[i] == old(dst)@[i],
{
    let dst_len = dst.len();
    let src_len = src.len();
    let _ = (dst_len, src_len);
    let mut k: usize = 0;
    while k < len
        invariant
            0 <= k <= len,
            dst@.len() == old(dst)@.len(),
            dst@.len() == dst_len as int,
            src@.len() == src_len as int,
            dst_off + len <= dst_len as int,
            src_off + len <= src_len as int,
            forall|j: int| dst_off as int <= j < dst_off as int + k as int ==>
                dst@[j] == src@[src_off as int + (j - dst_off as int)],
            forall|i: int| 0 <= i < dst_off as int ==> dst@[i] == old(dst)@[i],
            forall|i: int| (dst_off as int + len as int) <= i < dst@.len() ==> dst@[i] == old(dst)@[i],
        decreases len - k,
    {
        dst[dst_off + k] = src[src_off + k];
        k += 1;
    }
}

pub fn pack_signalfd_siginfo(sig: u32, info: &[u8], out: &mut [u8], out_off: usize)
    requires
        info@.len() >= 32,
        out_off <= old(out)@.len(),
        old(out)@.len() - out_off >= SIGNALFD_SIGINFO_SIZE,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|i: int| 0 <= i < out_off as int ==> final(out)@[i] == old(out)@[i],
        forall|i: int| (out_off as int + SIGNALFD_SIGINFO_SIZE as int) <= i < final(out)@.len() ==> final(out)@[i] == old(out)@[i],
        forall|j: int| out_off as int + 4 <= j < out_off as int + 8 ==> final(out)@[j] == info@[j - out_off as int],
        forall|j: int| out_off as int + 8 <= j < out_off as int + 12 ==> final(out)@[j] == info@[j - out_off as int],
        forall|j: int| out_off as int + 12 <= j < out_off as int + 20 ==> final(out)@[j] == info@[j - out_off as int + 4],
        forall|j: int| out_off as int + 40 <= j < out_off as int + 44 ==> final(out)@[j] == info@[j - out_off as int - 16],
        forall|j: int| out_off as int + 44 <= j < out_off as int + 48 ==> final(out)@[j] == info@[j - out_off as int - 20],
        forall|j: int| out_off as int + 48 <= j < out_off as int + 56 ==> final(out)@[j] == info@[j - out_off as int - 24],
        forall|j: int| out_off as int + 72 <= j < out_off as int + 80 ==> final(out)@[j] == info@[j - out_off as int - 56],
{
    let out_len = out.len();
    let _ = out_len;
    proof {
        assert(out_off + SIGNALFD_SIGINFO_SIZE <= out_len as int);
    }
    let mut k: usize = 0;
    while k < SIGNALFD_SIGINFO_SIZE
        invariant
            0 <= k <= SIGNALFD_SIGINFO_SIZE,
            out@.len() == old(out)@.len(),
            out@.len() == out_len as int,
            out_off + SIGNALFD_SIGINFO_SIZE <= out_len as int,
            forall|i: int| 0 <= i < out_off as int ==> out@[i] == old(out)@[i],
            forall|i: int| (out_off as int + SIGNALFD_SIGINFO_SIZE as int) <= i < out@.len() ==> out@[i] == old(out)@[i],
        decreases SIGNALFD_SIGINFO_SIZE - k,
    {
        out[out_off + k] = 0;
        k += 1;
    }
    write_u32_le_bytes(out, out_off, sig);
    copy_slice_range(out, out_off + 4, info, 4, 4);    // ssi_errno
    copy_slice_range(out, out_off + 8, info, 8, 4);    // ssi_code
    copy_slice_range(out, out_off + 12, info, 16, 4);  // ssi_pid
    copy_slice_range(out, out_off + 16, info, 20, 4);  // ssi_uid
    copy_slice_range(out, out_off + 40, info, 24, 4);  // ssi_status
    copy_slice_range(out, out_off + 44, info, 24, 4);  // ssi_int
    copy_slice_range(out, out_off + 48, info, 24, 8);  // ssi_ptr
    copy_slice_range(out, out_off + 72, info, 16, 8);  // ssi_addr
}

// ---- inotify ---------------------------------------------------------------------------

pub const IN_ALL_EVENTS_MASK: u32 = 0x0fff;
pub const IN_IGNORED: u32 = 0x8000;
pub const IN_Q_OVERFLOW: u32 = 0x4000;
pub const IN_ISDIR: u32 = 0x4000_0000;
pub const IN_ONESHOT: u32 = 0x8000_0000;
pub const IN_EXCL_UNLINK: u32 = 0x0400_0000;
pub const IN_DELETE_SELF: u32 = 0x0400;
pub const IN_MOVE_SELF: u32 = 0x0800;
pub const IN_NONBLOCK: u32 = 0o4000;
pub const IN_CLOEXEC: u32 = 0o2000000;
pub const IN_ONLYDIR: u32 = 0x0100_0000;
pub const IN_DONT_FOLLOW: u32 = 0x0200_0000;
pub const IN_MASK_CREATE: u32 = 0x1000_0000;
pub const IN_MASK_ADD: u32 = 0x2000_0000;
pub const INOTIFY_EVENT_HDR_LEN: usize = 16;
pub const INOTIFY_MAX_NAME_LEN: usize = 4096;
pub const INOTIFY_MAX_USER_WATCHES: usize = 65536;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum InotifyPushDecision {
    Coalesce,
    EnqueueNormal,
    EnqueueOverflow,
    DropAlreadyOverflowed,
}

pub fn validate_inotify_init_flags(flags: u32) -> (r: core::result::Result<(), i32>)
    ensures
        r.is_ok() <==> ((flags & !(IN_NONBLOCK | IN_CLOEXEC)) == 0),
        r.is_err() ==> r == Err::<(), i32>(EINVAL),
{
    if flags & !(IN_NONBLOCK | IN_CLOEXEC) != 0 { Err(EINVAL) } else { Ok(()) }
}

pub fn validate_inotify_watch_mask(mask: u32) -> (r: core::result::Result<(), i32>)
    ensures
        r.is_ok() <==> (
            ((mask & IN_ALL_EVENTS_MASK) != 0)
            && ((mask & (IN_MASK_ADD | IN_MASK_CREATE)) != (IN_MASK_ADD | IN_MASK_CREATE))
        ),
        r.is_err() ==> r == Err::<(), i32>(EINVAL),
{
    if mask & IN_ALL_EVENTS_MASK == 0 {
        return Err(EINVAL);
    }
    if mask & (IN_MASK_ADD | IN_MASK_CREATE) == (IN_MASK_ADD | IN_MASK_CREATE) {
        return Err(EINVAL);
    }
    Ok(())
}

pub fn inotify_check_watch_cap(
    num_watches: usize,
    next_wd: i32,
    max_watches: usize,
) -> (r: core::result::Result<(), i32>)
    ensures
        r.is_ok() <==> (num_watches < max_watches && 1 <= next_wd && next_wd < i32::MAX),
        r.is_err() ==> r == Err::<(), i32>(ENOSPC),
{
    if num_watches >= max_watches || next_wd < 1 || next_wd >= i32::MAX {
        Err(ENOSPC)
    } else {
        Ok(())
    }
}

pub fn inotify_decide_push(
    queue_len: usize,
    max_queued: usize,
    coalesced: bool,
    back_is_overflow: bool,
) -> (d: InotifyPushDecision)
    ensures
        coalesced ==> d == InotifyPushDecision::Coalesce,
        (!coalesced && queue_len < max_queued) ==> d == InotifyPushDecision::EnqueueNormal,
        (!coalesced && queue_len >= max_queued && !back_is_overflow) ==> d == InotifyPushDecision::EnqueueOverflow,
        (!coalesced && queue_len >= max_queued && back_is_overflow) ==> d == InotifyPushDecision::DropAlreadyOverflowed,
{
    if coalesced {
        InotifyPushDecision::Coalesce
    } else if queue_len >= max_queued {
        if !back_is_overflow {
            InotifyPushDecision::EnqueueOverflow
        } else {
            InotifyPushDecision::DropAlreadyOverflowed
        }
    } else {
        InotifyPushDecision::EnqueueNormal
    }
}

pub open spec fn spec_inotify_padded_name_len(name_len: nat) -> nat {
    if name_len == 0 { 0nat } else { (((name_len + 1 + 3) / 4) * 4) as nat }
}

pub fn inotify_padded_name_len(name_len: usize) -> (nlen: usize)
    requires
        name_len <= INOTIFY_MAX_NAME_LEN,
    ensures
        nlen as nat == spec_inotify_padded_name_len(name_len as nat),
        nlen <= 4100,
        (nlen as int) % 4 == 0,
        name_len == 0 ==> nlen == 0,
        name_len > 0 ==> nlen >= name_len + 1,
{
    if name_len == 0 {
        return 0;
    }
    let raw = name_len + 4;
    let nlen = raw & !3usize;
    proof {
        assert(
            (name_len >= 1usize && name_len <= 4096usize && raw == add(name_len, 4usize)) ==> (
                ((raw & !3usize) >= add(name_len, 1usize))
                && ((raw & !3usize) <= 4100usize)
                && (((raw & !3usize) & 3usize) == 0usize)
                && ((raw & !3usize) == mul(raw / 4usize, 4usize))
            )
        ) by (bit_vector);
        assert(((nlen & 3usize) == 0usize) ==> (nlen % 4usize == 0usize)) by (bit_vector);
    }
    nlen
}

#[verifier::truncate]
pub fn pack_inotify_event_bytes(
    buf: &mut [u8],
    off: usize,
    wd: i32,
    mask: u32,
    cookie: u32,
    name: &[u8],
) -> (total: usize)
    requires
        name@.len() <= INOTIFY_MAX_NAME_LEN,
        off <= old(buf)@.len(),
        old(buf)@.len() - off >= INOTIFY_EVENT_HDR_LEN + (spec_inotify_padded_name_len(name@.len()) as int),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        total == INOTIFY_EVENT_HDR_LEN + (spec_inotify_padded_name_len(name@.len()) as int),
        (total as int) % 4 == 0,
        off + total <= final(buf)@.len(),
        forall|i: int| 0 <= i < off as int ==> final(buf)@[i] == old(buf)@[i],
        forall|i: int| (off + total) as int <= i < final(buf)@.len() ==> final(buf)@[i] == old(buf)@[i],
{
    let blen = buf.len();
    let _ = blen;
    let nlen = inotify_padded_name_len(name.len());
    proof {
        assert(off + 16 + nlen <= blen as int);
    }
    write_u32_le_bytes(buf, off, wd as u32);
    write_u32_le_bytes(buf, off + 4, mask);
    write_u32_le_bytes(buf, off + 8, cookie);
    write_u32_le_bytes(buf, off + 12, nlen as u32);
    if nlen > 0 {
        let mut k: usize = 0;
        while k < nlen
            invariant
                0 <= k <= nlen,
                nlen >= name.len() + 1,
                buf@.len() == old(buf)@.len(),
                buf@.len() == blen as int,
                off + 16 + nlen <= blen as int,
                forall|i: int| 0 <= i < off as int ==> buf@[i] == old(buf)@[i],
                forall|i: int| (off + 16 + nlen) as int <= i < buf@.len() ==> buf@[i] == old(buf)@[i],
            decreases nlen - k,
        {
            buf[off + 16 + k] = 0;
            k += 1;
        }
        let mut j: usize = 0;
        while j < name.len()
            invariant
                0 <= j <= name.len(),
                nlen >= name.len() + 1,
                buf@.len() == old(buf)@.len(),
                buf@.len() == blen as int,
                off + 16 + nlen <= blen as int,
                forall|i: int| 0 <= i < off as int ==> buf@[i] == old(buf)@[i],
                forall|i: int| (off + 16 + nlen) as int <= i < buf@.len() ==> buf@[i] == old(buf)@[i],
            decreases name.len() - j,
        {
            buf[off + 16 + j] = name[j];
            j += 1;
        }
    }
    INOTIFY_EVENT_HDR_LEN + nlen
}

// ---- memfd seal bitmask monotonicity ----------------------------------------------------

#[allow(dead_code)]
pub const F_SEAL_SEAL: u32 = 0x0001;
#[allow(dead_code)]
pub const F_SEAL_SHRINK: u32 = 0x0002;
#[allow(dead_code)]
pub const F_SEAL_GROW: u32 = 0x0004;
#[allow(dead_code)]
pub const F_SEAL_WRITE: u32 = 0x0008;
#[allow(dead_code)]
pub const F_SEAL_FUTURE_WRITE: u32 = 0x0010;
#[allow(dead_code)]
pub const F_SEAL_EXEC: u32 = 0x0020;
#[allow(dead_code)]
pub const F_SEAL_ALL_VALID: u32 = 0x003fu32;

proof fn lemma_memfd_const_bits()
    ensures
        F_SEAL_ALL_VALID == (F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE | F_SEAL_FUTURE_WRITE | F_SEAL_EXEC),
{
    assert((0x0001u32 | 0x0002u32 | 0x0004u32 | 0x0008u32 | 0x0010u32 | 0x0020u32) == 0x003fu32) by (bit_vector);
}

pub open spec fn spec_memfd_seals_subset(a: u32, b: u32) -> bool {
    (a & b) == a
}

pub open spec fn spec_memfd_seals_valid(seals: u32) -> bool {
    (seals & !F_SEAL_ALL_VALID) == 0
}

pub proof fn lemma_memfd_seals_monotonic(cur: u32, add: u32)
    requires
        spec_memfd_seals_valid(cur),
        (cur & F_SEAL_SEAL) == 0,
        spec_memfd_seals_valid(add),
    ensures
        ({
            let next = cur | add;
            spec_memfd_seals_valid(next)
            && spec_memfd_seals_subset(cur, next)
            && spec_memfd_seals_subset(add, next)
            && cur <= next
        }),
{
    assert(
        (((cur & !0x3fu32) == 0u32 && (add & !0x3fu32) == 0u32) ==> (
            (((cur | add) & !0x3fu32) == 0u32)
            && ((cur & (cur | add)) == cur)
            && ((add & (cur | add)) == add)
            && (cur <= (cur | add))
        ))
    ) by (bit_vector);
}

pub proof fn lemma_memfd_seals_subset_transitive(a: u32, b: u32, c: u32)
    requires
        spec_memfd_seals_subset(a, b),
        spec_memfd_seals_subset(b, c),
    ensures
        spec_memfd_seals_subset(a, c),
{
    assert(
        (((a & b) == a) && ((b & c) == b)) ==> ((a & c) == a)
    ) by (bit_vector);
}

pub proof fn lemma_memfd_seal_seal_immutable(seals: u32, add: u32)
    requires
        (seals & F_SEAL_SEAL) != 0,
    ensures
        ((seals | 0u32) & F_SEAL_SEAL) != 0,
        ((add & !F_SEAL_ALL_VALID) == 0 || (add & !F_SEAL_ALL_VALID) != 0) ==> ((seals & F_SEAL_SEAL) != 0),
{
    assert(((seals & 1u32) != 0u32) ==> (((seals | 0u32) & 1u32) != 0u32)) by (bit_vector);
}

pub fn vec_contains_usize(v: &[usize], x: usize) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v.len(),
        decreases v.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

pub fn find_edge_children_idx(edges: &[(usize, Vec<usize>)], id: usize) -> (res: Option<usize>)
    ensures
        match res {
            Some(idx) => idx < edges.len(),
            None => true,
        },
{
    let mut i: usize = 0;
    while i < edges.len()
        invariant 0 <= i <= edges.len(),
        decreases edges.len() - i,
    {
        if edges[i].0 == id {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn epoll_reaches(edges: &[(usize, Vec<usize>)], start: usize, goal: usize) -> bool {
    let mut edge_sum: usize = 0;
    let mut k: usize = 0;
    while k < edges.len()
        invariant 0 <= k <= edges.len(),
        decreases edges.len() - k,
    {
        edge_sum = edge_sum.saturating_add(edges[k].1.len());
        k += 1;
    }
    let limit = edge_sum.saturating_add(2);
    let mut stack: Vec<usize> = Vec::new();
    let mut visited: Vec<usize> = Vec::new();
    stack.push(start);
    let mut steps: usize = 0;
    while stack.len() > 0 && steps < limit
        invariant steps <= limit,
        decreases limit - steps,
    {
        let cur = stack.pop().unwrap();
        if cur == goal {
            return true;
        }
        if !vec_contains_usize(&visited, cur) {
            visited.push(cur);
            if let Some(idx) = find_edge_children_idx(edges, cur) {
                let ch = &edges[idx].1;
                let mut ci: usize = 0;
                while ci < ch.len()
                    invariant 0 <= ci <= ch.len(),
                    decreases ch.len() - ci,
                {
                    stack.push(ch[ci]);
                    ci += 1;
                }
            }
        }
        steps += 1;
    }
    false
}

pub fn epoll_child_depth(edges: &[(usize, Vec<usize>)], node: usize, depth: usize) -> usize
    decreases if depth >= 8usize { 0int } else { 8int - (depth as int) },
{
    if depth >= 8 {
        return depth;
    }
    let Some(idx) = find_edge_children_idx(edges, node) else { return 0; };
    let ch = &edges[idx].1;
    let mut best: usize = 0;
    let mut i: usize = 0;
    while i < ch.len()
        invariant 0 <= i <= ch.len(), depth < 8usize,
        decreases ch.len() - i,
    {
        let d = 1usize.saturating_add(epoll_child_depth(edges, ch[i], depth + 1));
        if d > best {
            best = d;
        }
        i += 1;
    }
    best
}

pub fn epoll_parent_depth(edges: &[(usize, Vec<usize>)], node: usize, depth: usize) -> usize
    decreases if depth >= 8usize { 0int } else { 8int - (depth as int) },
{
    if depth >= 8 {
        return depth;
    }
    let mut best: usize = 0;
    let mut i: usize = 0;
    while i < edges.len()
        invariant 0 <= i <= edges.len(), depth < 8usize,
        decreases edges.len() - i,
    {
        if vec_contains_usize(&edges[i].1, node) {
            let d = 1usize.saturating_add(epoll_parent_depth(edges, edges[i].0, depth + 1));
            if d > best {
                best = d;
            }
        }
        i += 1;
    }
    best
}

pub fn inotify_bloom_bits(k: (usize, u64)) -> (res: ((usize, u64), (usize, u64)))
    ensures
        res.0.0 < 64usize,
        res.1.0 < 64usize,
{
    let h1 = (k.0 as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ k.1.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let h2 = (k.0 as u64).wrapping_mul(0x94d0_49bb_1331_11eb) ^ k.1.wrapping_mul(0x517c_c1b7_2722_0a95) ^ (h1 >> 27);
    let r1 = (h1 ^ (h1 >> 32)) as usize;
    let b1 = r1 & 4095;
    let idx1 = b1 >> 6;
    let sh1 = b1 & 63;
    let r2 = (h2 ^ (h2 >> 31)) as usize;
    let b2 = r2 & 4095;
    let idx2 = b2 >> 6;
    let sh2 = b2 & 63;
    proof {
        assert((b1 & 63usize) < 64usize) by (bit_vector);
        assert((((r1 & 4095usize) >> 6usize) < 64usize)) by (bit_vector);
        assert((b2 & 63usize) < 64usize) by (bit_vector);
        assert((((r2 & 4095usize) >> 6usize) < 64usize)) by (bit_vector);
    }
    ((idx1, 1u64 << (sh1 as u64)), (idx2, 1u64 << (sh2 as u64)))
}

pub const fn epoll_validate_maxevents(max: i32) -> (r: core::result::Result<usize, i32>)
    ensures
        r.is_ok() <==> (max > 0 && max <= (1i32 << 20i32)),
{
    if max <= 0 || max > (1i32 << 20i32) {
        Err(EINVAL)
    } else {
        Ok(max as usize)
    }
}

pub const fn poll_deadline_after(now: u64, timeout_ns: u64) -> u64 {
    now.saturating_add(timeout_ns)
}

pub const fn timeout_ms_to_ns(timeout_ms: i32) -> Option<u64> {
    if timeout_ms < 0 {
        None
    } else {
        Some((timeout_ms as u64) * 1_000_000u64)
    }
}

pub const fn sanitize_poll_sigmask(m: u64) -> u64 {
    m & !((1u64 << 8u64) | (1u64 << 18u64))
}

// ---- perf_event_open verified core -----------------------------------------------------

pub const PERF_TYPE_HARDWARE: u32 = 0;
pub const PERF_TYPE_SOFTWARE: u32 = 1;
pub const PERF_TYPE_TRACEPOINT: u32 = 2;
pub const PERF_TYPE_HW_CACHE: u32 = 3;
pub const PERF_TYPE_RAW: u32 = 4;

pub const PERF_COUNT_HW_CPU_CYCLES: u64 = 0;
pub const PERF_COUNT_HW_INSTRUCTIONS: u64 = 1;
#[allow(dead_code)]
pub const PERF_COUNT_HW_CACHE_REFERENCES: u64 = 2;
#[allow(dead_code)]
pub const PERF_COUNT_HW_CACHE_MISSES: u64 = 3;
#[allow(dead_code)]
pub const PERF_COUNT_HW_BRANCH_INSTRUCTIONS: u64 = 4;
#[allow(dead_code)]
pub const PERF_COUNT_HW_BRANCH_MISSES: u64 = 5;
#[allow(dead_code)]
pub const PERF_COUNT_HW_BUS_CYCLES: u64 = 6;
#[allow(dead_code)]
pub const PERF_COUNT_HW_REF_CPU_CYCLES: u64 = 9;

pub const PERF_COUNT_SW_CPU_CLOCK: u64 = 0;
pub const PERF_COUNT_SW_TASK_CLOCK: u64 = 1;
pub const PERF_COUNT_SW_PAGE_FAULTS: u64 = 2;
pub const PERF_COUNT_SW_CONTEXT_SWITCHES: u64 = 3;
#[allow(dead_code)]
pub const PERF_COUNT_SW_CPU_MIGRATIONS: u64 = 4;
#[allow(dead_code)]
pub const PERF_COUNT_SW_PAGE_FAULTS_MIN: u64 = 5;
#[allow(dead_code)]
pub const PERF_COUNT_SW_PAGE_FAULTS_MAJ: u64 = 6;
#[allow(dead_code)]
pub const PERF_COUNT_SW_ALIGNMENT_FAULTS: u64 = 7;
#[allow(dead_code)]
pub const PERF_COUNT_SW_EMULATION_FAULTS: u64 = 8;
#[allow(dead_code)]
pub const PERF_COUNT_SW_DUMMY: u64 = 9;
pub const PERF_COUNT_SW_BPF_OUTPUT: u64 = 10;

pub const PERF_FORMAT_TOTAL_TIME_ENABLED: u64 = 1 << 0;
pub const PERF_FORMAT_TOTAL_TIME_RUNNING: u64 = 1 << 1;
pub const PERF_FORMAT_ID: u64 = 1 << 2;
pub const PERF_FORMAT_GROUP: u64 = 1 << 3;
pub const PERF_FORMAT_LOST: u64 = 1 << 4;
pub const PERF_FORMAT_ALL_VALID: u64 = 0x1f;

pub const PERF_SAMPLE_IP: u64 = 1 << 0;
pub const PERF_SAMPLE_TID: u64 = 1 << 1;
pub const PERF_SAMPLE_TIME: u64 = 1 << 2;
pub const PERF_SAMPLE_ADDR: u64 = 1 << 3;
pub const PERF_SAMPLE_CALLCHAIN: u64 = 1 << 5;
pub const PERF_SAMPLE_ID: u64 = 1 << 6;
pub const PERF_SAMPLE_CPU: u64 = 1 << 7;
pub const PERF_SAMPLE_PERIOD: u64 = 1 << 8;
pub const PERF_SAMPLE_RAW: u64 = 1 << 10;

pub const PERF_RECORD_SAMPLE: u32 = 9;

pub fn perf_validate_hw_cache(config: u64) -> (ok: bool) {
    let cid = config & 0xff;
    let op = (config >> 8) & 0xff;
    let res = (config >> 16) & 0xff;
    let rest = config >> 24;
    rest == 0 && cid <= 6 && op <= 2 && res <= 1
}

pub fn perf_validate_attr_fields(
    ty: u32,
    size: u32,
    config: u64,
    read_format: u64,
    pid: i32,
    cpu: i32,
    flags: u64,
) -> (res: core::result::Result<(), i32>) {
    if (pid == -1 && cpu == -1) || (flags & !0xf) != 0 {
        return Err(EINVAL);
    }
    if size != 0 && (size < 64 || size > 4096) {
        return Err(EINVAL);
    }
    if (read_format & !PERF_FORMAT_ALL_VALID) != 0 {
        return Err(EINVAL);
    }
    match ty {
        PERF_TYPE_HARDWARE => {
            if config == 7 || config == 8 || config > 9 { Err(ENOENT) } else { Ok(()) }
        }
        PERF_TYPE_SOFTWARE => {
            if config > 10 { Err(ENOENT) } else { Ok(()) }
        }
        PERF_TYPE_TRACEPOINT => Ok(()),
        PERF_TYPE_HW_CACHE => {
            if perf_validate_hw_cache(config) { Ok(()) } else { Err(ENOENT) }
        }
        PERF_TYPE_RAW => {
            if config <= 0xffff_ffff { Ok(()) } else { Err(EINVAL) }
        }
        _ => Err(ENOENT),
    }
}

pub fn perf_check_access(
    paranoid: i32,
    ty: u32,
    cpu: i32,
    exclude_kernel: bool,
    has_cap: bool,
) -> (res: core::result::Result<(), i32>)
    ensures
        has_cap ==> res.is_ok(),
{
    if has_cap {
        return Ok(());
    }
    if paranoid >= 3 {
        return Err(EACCES);
    }
    if ty == PERF_TYPE_TRACEPOINT && paranoid >= 0 {
        return Err(EACCES);
    }
    if paranoid >= 2 && !exclude_kernel {
        return Err(EACCES);
    }
    if paranoid >= 1 && cpu >= 0 && ty == PERF_TYPE_HARDWARE {
        return Err(EACCES);
    }
    Ok(())
}

pub fn perf_pmuver_supported(id_aa64dfr0: u64) -> (ok: bool) {
    let pmuver = (id_aa64dfr0 >> 8) & 0xf;
    pmuver >= 1 && pmuver != 0xf
}

pub fn perf_read_words_needed(read_format: u64, nr_members: usize) -> (words: usize)
    requires nr_members >= 1 && nr_members <= 64,
    ensures 1 <= words && words <= 132,
{
    let mut extra: usize = 0;
    if (read_format & PERF_FORMAT_TOTAL_TIME_ENABLED) != 0 { extra += 1; }
    if (read_format & PERF_FORMAT_TOTAL_TIME_RUNNING) != 0 { extra += 1; }
    if (read_format & PERF_FORMAT_GROUP) != 0 {
        let per_m: usize = if (read_format & PERF_FORMAT_ID) != 0 { 2 } else { 1 };
        let mut w = 1 + extra + nr_members * per_m;
        if (read_format & PERF_FORMAT_LOST) != 0 { w += 1; }
        w
    } else {
        let mut w = 1 + extra;
        if (read_format & PERF_FORMAT_ID) != 0 { w += 1; }
        if (read_format & PERF_FORMAT_LOST) != 0 { w += 1; }
        w
    }
}

pub fn perf_write_u64_le(dst: &mut [u8], off: usize, v: u64)
    requires off + 8 <= old(dst).len(),
    ensures final(dst).len() == old(dst).len(),
{
    dst[off] = (v & 0xff) as u8;
    dst[off + 1] = ((v >> 8) & 0xff) as u8;
    dst[off + 2] = ((v >> 16) & 0xff) as u8;
    dst[off + 3] = ((v >> 24) & 0xff) as u8;
    dst[off + 4] = ((v >> 32) & 0xff) as u8;
    dst[off + 5] = ((v >> 40) & 0xff) as u8;
    dst[off + 6] = ((v >> 48) & 0xff) as u8;
    dst[off + 7] = ((v >> 56) & 0xff) as u8;
}

pub fn perf_write_u32_le(dst: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(dst).len(),
    ensures final(dst).len() == old(dst).len(),
{
    dst[off] = (v & 0xff) as u8;
    dst[off + 1] = ((v >> 8) & 0xff) as u8;
    dst[off + 2] = ((v >> 16) & 0xff) as u8;
    dst[off + 3] = ((v >> 24) & 0xff) as u8;
}

pub fn perf_pack_mmap_hdr(page: &mut [u8], time_enabled: u64, time_running: u64, data_size: u64)
    requires old(page).len() == 4096,
    ensures final(page).len() == 4096,
{
    perf_write_u32_le(page, 8, 1);    // lock
    perf_write_u32_le(page, 12, 1);   // index
    perf_write_u64_le(page, 24, time_enabled);
    perf_write_u64_le(page, 32, time_running);
    perf_write_u64_le(page, 40, 0x1e); // cap_bit0_is_deprecated + user_rdpmc/time/time_zero
    perf_write_u64_le(page, 1024, 0);  // data_head
    perf_write_u64_le(page, 1032, 0);  // data_tail
    perf_write_u64_le(page, 1040, 4096); // data_offset
    perf_write_u64_le(page, 1048, data_size); // data_size
}

pub fn perf_ring_free(head: u64, tail: u64, data_size: usize) -> (free: usize)
    requires data_size >= 4096,
    ensures free <= data_size,
{
    let used = head.wrapping_sub(tail);
    if used >= (data_size as u64) {
        0usize
    } else {
        data_size - (used as usize)
    }
}

pub fn perf_mmap_len_valid(off: u64, len: u64) -> (ok: bool) {
    if off != 0 || len < 8192 || len > (16u64 * 1024u64 * 1024u64) {
        return false;
    }
    let data = len - 4096;
    (data & (data - 1)) == 0
}

pub fn anon_put_u16_le(b: &mut [u8], off: usize, v: u16)
    requires off + 2 <= old(b).len(),
    ensures final(b)@.len() == old(b)@.len(),
{
    let le = vfs::vops::u16_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
}

pub fn anon_put_u32_le(b: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(b).len(),
    ensures final(b)@.len() == old(b)@.len(),
{
    let le = vfs::vops::u32_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
    b[off + 2] = le[2];
    b[off + 3] = le[3];
}

pub fn anon_put_u64_le(b: &mut [u8], off: usize, v: u64)
    requires off + 8 <= old(b).len(),
    ensures final(b)@.len() == old(b)@.len(),
{
    let le = vfs::vops::u64_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
    b[off + 2] = le[2];
    b[off + 3] = le[3];
    b[off + 4] = le[4];
    b[off + 5] = le[5];
    b[off + 6] = le[6];
    b[off + 7] = le[7];
}

pub trait AnonFile: Send + Sync {
    fn name(&self) -> &'static str;
    fn anon_id(&self) -> u64 { 0 }
    fn read(&self, _buf: &mut [u8], _nonblock: bool) -> R { Err(EINVAL) }
    fn write(&self, _buf: &[u8], _nonblock: bool) -> R { Err(EINVAL) }
    fn poll(&self) -> u16;
    fn ioctl(&self, _cmd: u32, _arg: u64) -> R { Err(ENOTTY) }
    fn seek_size(&self) -> Option<u64> { None }
}

} // verus!
