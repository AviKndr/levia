// SPDX-License-Identifier: Apache-2.0
//! Verified tracefs/ring-buffer lockless slot cursor and ftrace/kprobe pure formatters.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const BIT_FUNC: u32 = 1 << 0;
pub const BIT_SYSCALL_OPENAT: u32 = 1 << 1;
pub const BIT_SCHED_SWITCH: u32 = 1 << 2;
pub const BIT_KPROBE: u32 = 1 << 3;
pub const BIT_EVENT_ANY: u32 = 1 << 4;

pub const TRACER_NOP: u32 = 0;
pub const TRACER_FUNCTION: u32 = 1;
pub const TRACER_GRAPH: u32 = 2;

pub const RING_CAP: usize = 1024;
pub const ENTRY_CAP: usize = 160;
pub const MAX_STACK_FRAMES: usize = 32;
pub const MAX_PROBES: usize = 256;
pub const KPROBE_BASE: u64 = 0x1000;
pub const UPROBE_BASE: u64 = 0x2000;
pub const PROBE_INO_END: u64 = 0x3000;
pub const PROBE_STRIDE: u64 = 16;

#[derive(Clone, Copy)]
pub struct RingSlot {
    pub len: u16,
    pub buf: [u8; ENTRY_CAP],
}

impl RingSlot {
    pub open spec fn wf(&self) -> bool {
        (self.len as usize) <= ENTRY_CAP
    }

    pub const fn empty() -> (res: Self)
        ensures res.wf(),
    {
        RingSlot { len: 0, buf: [0; ENTRY_CAP] }
    }
}

pub fn clamp_entry_len(len: usize) -> (res: usize)
    ensures
        res <= len,
        res <= ENTRY_CAP,
        res <= u16::MAX as usize,
{
    if len < ENTRY_CAP { len } else { ENTRY_CAP }
}

pub fn clamp_slot_len(slot_len: u16, avail: usize) -> (res: usize)
    ensures
        res <= slot_len as usize,
        res <= ENTRY_CAP,
        res <= avail,
{
    let sl = if (slot_len as usize) <= ENTRY_CAP { slot_len as usize } else { ENTRY_CAP };
    if sl <= avail { sl } else { avail }
}

#[derive(Clone, Copy)]
pub struct RingCursor {
    pub head: u64,
    pub pipe_read: u64,
}

impl RingCursor {
    pub open spec fn wf(&self) -> bool {
        self.pipe_read <= self.head
    }

    pub const fn new() -> (res: Self)
        ensures
            res.wf(),
            res.head == 0,
            res.pipe_read == 0,
    {
        RingCursor { head: 0, pipe_read: 0 }
    }

    pub fn push_step(&mut self) -> (slot_idx: usize)
        requires
            old(self).wf(),
            old(self).head < u64::MAX,
        ensures
            slot_idx < RING_CAP,
            slot_idx == (old(self).head as usize) % RING_CAP,
            final(self).head == old(self).head + 1,
            final(self).pipe_read == old(self).pipe_read,
            final(self).wf(),
    {
        let idx = (self.head % (RING_CAP as u64)) as usize;
        self.head = self.head + 1;
        idx
    }

    pub fn clear(&mut self)
        ensures
            final(self).head == 0,
            final(self).pipe_read == 0,
            final(self).wf(),
    {
        self.head = 0;
        self.pipe_read = 0;
    }

    pub fn oldest_seq(&self) -> (res: u64)
        ensures
            res <= self.head,
            self.head - res <= RING_CAP as u64,
            self.head <= RING_CAP as u64 ==> res == 0,
            self.head > RING_CAP as u64 ==> res == self.head - RING_CAP as u64,
    {
        if self.head >= RING_CAP as u64 {
            self.head - RING_CAP as u64
        } else {
            0
        }
    }

    pub fn snapshot_count(&self) -> (cnt: u64)
        ensures
            cnt <= RING_CAP as u64,
            cnt <= self.head,
            cnt == self.head - (if self.head >= RING_CAP as u64 { self.head - RING_CAP as u64 } else { 0 }),
    {
        let start = self.oldest_seq();
        self.head - start
    }

    pub fn seq_slot_idx(seq: u64) -> (idx: usize)
        ensures idx < RING_CAP,
    {
        (seq % (RING_CAP as u64)) as usize
    }

    pub fn clamp_pipe_cursor(&mut self)
        ensures
            final(self).head == old(self).head,
            final(self).wf(),
            final(self).head - final(self).pipe_read <= RING_CAP as u64,
    {
        let oldest = self.oldest_seq();
        if self.pipe_read < oldest {
            self.pipe_read = oldest;
        }
        if self.pipe_read > self.head {
            self.pipe_read = self.head;
        }
    }

    pub fn advance_pipe(&mut self) -> (slot_idx: Option<usize>)
        requires old(self).wf(),
        ensures
            match slot_idx {
                Some(idx) => {
                    &&& idx < RING_CAP
                    &&& old(self).pipe_read < old(self).head
                    &&& final(self).pipe_read == old(self).pipe_read + 1
                    &&& final(self).head == old(self).head
                    &&& final(self).wf()
                }
                None => {
                    &&& old(self).pipe_read == old(self).head
                    &&& final(self).pipe_read == old(self).pipe_read
                    &&& final(self).head == old(self).head
                    &&& final(self).wf()
                }
            },
    {
        if self.pipe_read >= self.head {
            None
        } else {
            let idx = (self.pipe_read % (RING_CAP as u64)) as usize;
            self.pipe_read = self.pipe_read + 1;
            Some(idx)
        }
    }
}

pub proof fn lemma_ring_window_injective(start: u64, head: u64, s1: u64, s2: u64)
    requires
        start <= s1 < head,
        start <= s2 < head,
        head - start <= RING_CAP as u64,
        s1 != s2,
    ensures
        (s1 % (RING_CAP as u64)) != (s2 % (RING_CAP as u64)),
{
    assert((s1 % 1024u64) != (s2 % 1024u64)) by (nonlinear_arith)
        requires
            start <= s1 < head,
            start <= s2 < head,
            head - start <= 1024u64,
            s1 != s2;
}

pub open spec fn spec_glob_match(pat: Seq<u8>, text: Seq<u8>) -> bool
    decreases pat.len() + text.len(),
{
    if pat.len() == 0 {
        text.len() == 0
    } else if pat[0] == b'*' {
        spec_glob_match(pat.skip(1), text)
            || (text.len() > 0 && spec_glob_match(pat, text.skip(1)))
    } else if text.len() > 0 && (pat[0] == b'?' || pat[0] == text[0]) {
        spec_glob_match(pat.skip(1), text.skip(1))
    } else {
        false
    }
}

proof fn lemma_star_absorbs_skip(pat: Seq<u8>, text: Seq<u8>, k: nat)
    requires
        pat.len() > 0,
        pat[0] == b'*',
        k <= text.len(),
        spec_glob_match(pat, text.skip(k as int)),
    ensures
        spec_glob_match(pat, text),
    decreases k,
{
    reveal_with_fuel(spec_glob_match, 2);
    if k == 0 {
        assert(text.skip(0) =~= text);
    } else {
        assert(text.skip(1).skip((k - 1) as int) =~= text.skip(k as int));
        lemma_star_absorbs_skip(pat, text.skip(1), (k - 1) as nat);
    }
}

proof fn lemma_no_star_prefix_match(
    pat: Seq<u8>,
    text: Seq<u8>,
    a: nat,
    b: nat,
    s: nat,
    t: nat,
)
    requires
        a <= b <= pat.len(),
        s <= t <= text.len(),
        t - s == b - a,
        forall|k: int| a <= k < b ==> (pat[k] != b'*' && (pat[k] == b'?' || pat[k] == text[s as int + (k - a as int)])),
    ensures
        spec_glob_match(pat.skip(a as int), text.skip(s as int))
            <==> spec_glob_match(pat.skip(b as int), text.skip(t as int)),
    decreases b - a,
{
    reveal_with_fuel(spec_glob_match, 2);
    if a == b {
        assert(s == t);
    } else {
        assert(pat.skip(a as int).skip(1) =~= pat.skip(a as int + 1));
        assert(text.skip(s as int).skip(1) =~= text.skip(s as int + 1));
        lemma_no_star_prefix_match(pat, text, a + 1, b, s + 1, t);
    }
}

proof fn lemma_no_star_min_len(pat: Seq<u8>, text: Seq<u8>, a: nat, b: nat, s: nat)
    requires
        a <= b <= pat.len(),
        s <= text.len(),
        forall|k: int| a <= k < b ==> pat[k] != b'*',
        spec_glob_match(pat.skip(a as int), text.skip(s as int)),
    ensures
        s + (b - a) <= text.len(),
        spec_glob_match(pat.skip(b as int), text.skip((s + (b - a)) as int)),
    decreases b - a,
{
    reveal_with_fuel(spec_glob_match, 2);
    if a < b {
        assert(pat.skip(a as int).skip(1) =~= pat.skip(a as int + 1));
        assert(text.skip(s as int).skip(1) =~= text.skip(s as int + 1));
        lemma_no_star_min_len(pat, text, a + 1, b, s + 1);
    }
}

proof fn lemma_extract_star_witness(pat: Seq<u8>, text: Seq<u8>, sp: nat, b: nat, t_star: nat)
    requires
        sp < b < pat.len(),
        pat[sp as int] == b'*',
        pat[b as int] == b'*',
        t_star <= text.len(),
        forall|k: int| sp < k < b ==> pat[k] != b'*',
        spec_glob_match(pat.skip(sp as int), text.skip(t_star as int)),
    ensures
        t_star + (b - (sp + 1)) <= text.len(),
        spec_glob_match(pat.skip(b as int), text.skip((t_star + (b - (sp + 1))) as int)),
    decreases text.len() - t_star,
{
    reveal_with_fuel(spec_glob_match, 2);
    assert(pat.skip(sp as int).len() > 0 && pat.skip(sp as int)[0] == b'*');
    assert(pat.skip(sp as int).skip(1) =~= pat.skip(sp as int + 1));
    if spec_glob_match(pat.skip(sp as int + 1), text.skip(t_star as int)) {
        lemma_no_star_min_len(pat, text, sp + 1, b, t_star);
    } else {
        assert(text.skip(t_star as int).len() > 0);
        assert(t_star < text.len());
        assert(text.skip(t_star as int).skip(1) =~= text.skip(t_star as int + 1));
        lemma_extract_star_witness(pat, text, sp, b, t_star + 1);
        let pos = (t_star + 1 + (b - (sp + 1))) as nat;
        let base_pos = (t_star + (b - (sp + 1))) as nat;
        assert(text.skip(base_pos as int).skip(1) =~= text.skip(pos as int));
        assert(pat.skip(b as int).len() > 0 && pat.skip(b as int)[0] == b'*');
        lemma_star_absorbs_skip(pat.skip(b as int), text.skip(base_pos as int), 1);
    }
}

proof fn lemma_star_at_end_no_more_chars(
    pat: Seq<u8>,
    text: Seq<u8>,
    sp: nat,
    pi: nat,
    t_star: nat,
)
    requires
        sp < pi <= pat.len(),
        pat[sp as int] == b'*',
        t_star <= text.len(),
        text.len() - t_star == pi - (sp + 1),
        forall|k: int| sp < k < pi ==> (pat[k] != b'*' && (pat[k] == b'?' || pat[k] == text[t_star as int + (k - (sp as int + 1))])),
    ensures
        spec_glob_match(pat.skip(sp as int), text.skip(t_star as int))
            <==> spec_glob_match(pat.skip(pi as int), text.skip(text.len() as int)),
{
    reveal_with_fuel(spec_glob_match, 2);
    assert(pat.skip(sp as int).len() > 0 && pat.skip(sp as int)[0] == b'*');
    assert(pat.skip(sp as int).skip(1) =~= pat.skip(sp as int + 1));
    lemma_no_star_prefix_match(pat, text, sp + 1, pi, t_star, text.len());
    if t_star < text.len() {
        assert(text.skip(t_star as int).len() > 0);
        assert(text.skip(t_star as int).skip(1) =~= text.skip(t_star as int + 1));
        if spec_glob_match(pat.skip(sp as int), text.skip(t_star as int + 1)) {
            assert(forall|k: int| sp < k < pi ==> pat[k] != b'*');
            lemma_star_strict_min_len(pat, text, sp, pi, t_star + 1);
            assert(false);
        }
    }
}

proof fn lemma_star_strict_min_len(pat: Seq<u8>, text: Seq<u8>, sp: nat, pi: nat, s: nat)
    requires
        sp < pi <= pat.len(),
        pat[sp as int] == b'*',
        s <= text.len(),
        forall|k: int| sp < k < pi ==> pat[k] != b'*',
        spec_glob_match(pat.skip(sp as int), text.skip(s as int)),
    ensures
        s + (pi - (sp + 1)) <= text.len(),
    decreases text.len() - s,
{
    reveal_with_fuel(spec_glob_match, 2);
    assert(pat.skip(sp as int).len() > 0 && pat.skip(sp as int)[0] == b'*');
    assert(pat.skip(sp as int).skip(1) =~= pat.skip(sp as int + 1));
    if spec_glob_match(pat.skip(sp as int + 1), text.skip(s as int)) {
        lemma_no_star_min_len(pat, text, sp + 1, pi, s);
    } else {
        assert(text.skip(s as int).len() > 0);
        assert(s < text.len());
        assert(text.skip(s as int).skip(1) =~= text.skip(s as int + 1));
        lemma_star_strict_min_len(pat, text, sp, pi, s + 1);
    }
}

proof fn lemma_trailing_stars(pat: Seq<u8>, start: nat, end: nat)
    requires
        start <= end <= pat.len(),
        forall|k: int| start <= k < end ==> pat[k] == b'*',
    ensures
        spec_glob_match(pat.skip(start as int), Seq::empty())
            <==> spec_glob_match(pat.skip(end as int), Seq::empty()),
    decreases end - start,
{
    reveal_with_fuel(spec_glob_match, 2);
    if start < end {
        assert(pat.skip(start as int).skip(1) =~= pat.skip(start as int + 1));
        lemma_trailing_stars(pat, start + 1, end);
    }
}

pub open spec fn spec_glob_inv(
    p: Seq<u8>,
    t: Seq<u8>,
    pi: usize,
    ti: usize,
    star: Option<usize>,
    t_star: usize,
) -> bool {
    &&& pi <= p.len()
    &&& ti <= t.len()
    &&& t_star <= ti
    &&& match star {
        None => {
            &&& pi == ti
            &&& forall|k: int| 0 <= k < pi ==> (p[k] != b'*' && (p[k] == b'?' || p[k] == t[k]))
            &&& (spec_glob_match(p, t) <==> spec_glob_match(p.skip(pi as int), t.skip(ti as int)))
        }
        Some(sp) => {
            &&& sp < pi
            &&& p[sp as int] == b'*'
            &&& ti - t_star == pi - (sp + 1)
            &&& forall|k: int| sp < k < pi ==> (p[k] != b'*' && (p[k] == b'?' || p[k] == t[t_star as int + (k - (sp as int + 1))]))
            &&& (spec_glob_match(p, t) <==> spec_glob_match(p.skip(sp as int), t.skip(t_star as int)))
        }
    }
}

pub fn glob_match_bytes(p: &[u8], t: &[u8]) -> (ok: bool)
    ensures ok == spec_glob_match(p@, t@),
{
    let mut pi: usize = 0;
    let mut ti: usize = 0;
    let mut star: Option<usize> = None;
    let mut t_star: usize = 0;
    proof {
        assert(p@.skip(0) =~= p@);
        assert(t@.skip(0) =~= t@);
    }
    while ti < t.len()
        invariant
            spec_glob_inv(p@, t@, pi, ti, star, t_star),
        decreases t.len() - t_star, t.len() - ti, p.len() - pi,
    {
        if pi < p.len() && p[pi] != b'*' && (p[pi] == b'?' || p[pi] == t[ti]) {
            proof {
                match star {
                    None => {
                        assert(p@.skip(pi as int).skip(1) =~= p@.skip(pi as int + 1));
                        assert(t@.skip(ti as int).skip(1) =~= t@.skip(ti as int + 1));
                    }
                    Some(_sp) => {}
                }
            }
            pi = pi + 1;
            ti = ti + 1;
        } else if pi < p.len() && p[pi] == b'*' {
            proof {
                match star {
                    None => {}
                    Some(sp) => {
                        lemma_no_star_prefix_match(p@, t@, (sp + 1) as nat, pi as nat, t_star as nat, ti as nat);
                        assert(p@.skip(sp as int).len() > 0 && p@.skip(sp as int)[0] == b'*');
                        assert(p@.skip(sp as int).skip(1) =~= p@.skip(sp as int + 1));
                        reveal_with_fuel(spec_glob_match, 2);
                        if spec_glob_match(p@.skip(sp as int), t@.skip(t_star as int)) {
                            lemma_extract_star_witness(p@, t@, sp as nat, pi as nat, t_star as nat);
                        }
                        if spec_glob_match(p@.skip(pi as int), t@.skip(ti as int)) {
                            assert(spec_glob_match(p@.skip(sp as int + 1), t@.skip(t_star as int)));
                        }
                    }
                }
            }
            star = Some(pi);
            pi = pi + 1;
            t_star = ti;
        } else if let Some(sp) = star {
            proof {
                lemma_no_star_prefix_match(p@, t@, (sp + 1) as nat, pi as nat, t_star as nat, ti as nat);
                assert(!spec_glob_match(p@.skip(pi as int), t@.skip(ti as int))) by {
                    if pi < p.len() {
                        assert(p@.skip(pi as int)[0] == p@[pi as int]);
                        assert(t@.skip(ti as int)[0] == t@[ti as int]);
                    }
                };
                assert(t_star < t.len());
                assert(p@.skip(sp as int).len() > 0 && p@.skip(sp as int)[0] == b'*');
                assert(p@.skip(sp as int).skip(1) =~= p@.skip(sp as int + 1));
                assert(t@.skip(t_star as int).len() > 0);
                assert(t@.skip(t_star as int).skip(1) =~= t@.skip(t_star as int + 1));
                reveal_with_fuel(spec_glob_match, 2);
            }
            pi = sp + 1;
            t_star = t_star + 1;
            ti = t_star;
        } else {
            proof {
                assert(!spec_glob_match(p@.skip(pi as int), t@.skip(ti as int))) by {
                    if pi < p.len() {
                        assert(p@.skip(pi as int)[0] == p@[pi as int]);
                        assert(t@.skip(ti as int)[0] == t@[ti as int]);
                    }
                };
            }
            return false;
        }
    }

    proof {
        match star {
            None => {
                assert(t@.skip(ti as int) =~= Seq::empty());
            }
            Some(sp) => {
                lemma_star_at_end_no_more_chars(p@, t@, sp as nat, pi as nat, t_star as nat);
                assert(t@.skip(t.len() as int) =~= Seq::empty());
            }
        }
    }

    let _pi0: usize = pi;
    while pi < p.len() && p[pi] == b'*'
        invariant
            _pi0 <= pi <= p.len(),
            forall|k: int| _pi0 <= k < pi ==> p@[k] == b'*',
            spec_glob_match(p@, t@) <==> spec_glob_match(p@.skip(_pi0 as int), Seq::empty()),
        decreases p.len() - pi,
    {
        pi = pi + 1;
    }

    proof {
        reveal_with_fuel(spec_glob_match, 2);
        lemma_trailing_stars(p@, _pi0 as nat, pi as nat);
        if pi < p.len() {
            assert(p@.skip(pi as int)[0] == p@[pi as int] && p@[pi as int] != b'*');
            assert(!spec_glob_match(p@.skip(pi as int), Seq::empty()));
        } else {
            assert(p@.skip(pi as int) =~= Seq::empty());
            assert(spec_glob_match(p@.skip(pi as int), Seq::empty()));
        }
    }
    pi == p.len()
}

pub proof fn lemma_vfs_star_spec(text: Seq<u8>)
    ensures
        spec_glob_match(seq![b'v', b'f', b's', b'_', b'*'], text)
            <==> (text.len() >= 4 && text[0] == b'v' && text[1] == b'f' && text[2] == b's' && text[3] == b'_'),
{
    reveal_with_fuel(spec_glob_match, 6);
    let pat = seq![b'v', b'f', b's', b'_', b'*'];
    assert(pat.skip(1) =~= seq![b'f', b's', b'_', b'*']);
    assert(pat.skip(1).skip(1) =~= seq![b's', b'_', b'*']);
    assert(pat.skip(1).skip(1).skip(1) =~= seq![b'_', b'*']);
    assert(pat.skip(1).skip(1).skip(1).skip(1) =~= seq![b'*']);
    if text.len() >= 4 && text[0] == b'v' && text[1] == b'f' && text[2] == b's' && text[3] == b'_' {
        let rem = text.skip(1).skip(1).skip(1).skip(1);
        lemma_star_always_matches_all(rem);
    }
}

proof fn lemma_star_always_matches_all(text: Seq<u8>)
    ensures spec_glob_match(seq![b'*'], text),
    decreases text.len(),
{
    reveal_with_fuel(spec_glob_match, 3);
    let star = seq![b'*'];
    assert(star.skip(1) =~= Seq::empty());
    if text.len() > 0 {
        lemma_star_always_matches_all(text.skip(1));
    }
}

pub fn check_traceable_count(n: usize) -> (ok: bool)
    ensures ok <==> n <= 64,
{
    n <= 64
}

#[derive(Clone, Copy)]
pub struct StackFrameRec {
    pub depth: u64,
    pub size: u64,
    pub lr: u64,
}

pub struct StackState {
    pub max_size: u64,
    pub count: usize,
    pub frames: [StackFrameRec; MAX_STACK_FRAMES],
}

impl StackState {
    pub open spec fn wf(&self) -> bool {
        self.count <= MAX_STACK_FRAMES
    }

    pub const fn new() -> (res: Self)
        ensures
            res.wf(),
            res.max_size == 0,
            res.count == 0,
    {
        StackState {
            max_size: 0,
            count: 0,
            frames: [StackFrameRec { depth: 0, size: 0, lr: 0 }; MAX_STACK_FRAMES],
        }
    }

    pub fn record_if_deeper(&mut self, depth: u64, n: usize, frames: [StackFrameRec; MAX_STACK_FRAMES]) -> (updated: bool)
        requires
            old(self).wf(),
            n <= MAX_STACK_FRAMES,
        ensures
            final(self).wf(),
            final(self).max_size >= old(self).max_size,
            (depth > old(self).max_size) ==> (updated && final(self).max_size == depth && final(self).count == n),
            (depth <= old(self).max_size) ==> (!updated && final(self).max_size == old(self).max_size && final(self).count == old(self).count),
    {
        if depth > self.max_size {
            self.max_size = depth;
            self.count = n;
            self.frames = frames;
            true
        } else {
            false
        }
    }

    pub fn reset(&mut self)
        ensures
            final(self).wf(),
            final(self).max_size == 0,
            final(self).count == 0,
    {
        self.max_size = 0;
        self.count = 0;
    }
}

pub fn stack_depth_from_sp(sp: u64, stack_base: u64, stack_size: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(d) => d > 0 && d <= stack_size && stack_base <= u64::MAX - stack_size && sp >= stack_base + 16 && sp < stack_base + stack_size && d == stack_base + stack_size - sp,
            None => true,
        },
{
    if stack_size < 16 || stack_base > u64::MAX - stack_size {
        return None;
    }
    let stack_top = stack_base + stack_size;
    if sp < stack_base + 16 || sp >= stack_top {
        None
    } else {
        Some(stack_top - sp)
    }
}

pub fn fp_frame_in_bounds(cur_fp: u64, sp: u64, stack_top: u64) -> (ok: bool)
    ensures
        ok ==> (stack_top >= 16 && cur_fp >= sp && cur_fp + 16 <= stack_top && (cur_fp & 7u64) == 0u64),
{
    stack_top >= 16 && cur_fp >= sp && cur_fp <= stack_top - 16 && (cur_fp & 7u64) == 0u64
}

pub fn fp_step_valid(next_fp: u64, cur_fp: u64, stack_top: u64) -> (ok: bool)
    ensures
        ok ==> (next_fp > cur_fp && stack_top >= 16 && next_fp + 16 <= stack_top),
{
    next_fp != 0 && next_fp > cur_fp && stack_top >= 16 && next_fp <= stack_top - 16
}

pub fn can_add_probe(cur_len: usize) -> (ok: bool)
    ensures ok <==> cur_len < MAX_PROBES,
{
    cur_len < MAX_PROBES
}

pub fn encode_probe_ino(is_kprobe: bool, idx: usize, sub: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(ino) => {
                let base: u64 = if is_kprobe { KPROBE_BASE } else { UPROBE_BASE };
                &&& idx < MAX_PROBES
                &&& sub <= 3
                &&& ino == base + (idx as u64) * PROBE_STRIDE + sub
                &&& (is_kprobe ==> (KPROBE_BASE <= ino && ino < UPROBE_BASE))
                &&& (!is_kprobe ==> (UPROBE_BASE <= ino && ino < PROBE_INO_END))
            }
            None => idx >= MAX_PROBES || sub > 3,
        },
{
    if idx >= MAX_PROBES || sub > 3 {
        None
    } else {
        let base = if is_kprobe { KPROBE_BASE } else { UPROBE_BASE };
        Some(base + (idx as u64) * PROBE_STRIDE + sub)
    }
}

pub fn decode_probe_ino(ino: u64) -> (res: Option<(bool, usize, u64)>)
    ensures
        match res {
            Some((is_kp, idx, sub)) => {
                &&& idx < MAX_PROBES
                &&& sub < PROBE_STRIDE
                &&& (is_kp ==> (KPROBE_BASE <= ino && ino < UPROBE_BASE && ino == KPROBE_BASE + (idx as u64) * PROBE_STRIDE + sub))
                &&& (!is_kp ==> (UPROBE_BASE <= ino && ino < PROBE_INO_END && ino == UPROBE_BASE + (idx as u64) * PROBE_STRIDE + sub))
            }
            None => ino < KPROBE_BASE || ino >= PROBE_INO_END,
        },
{
    if ino >= KPROBE_BASE && ino < UPROBE_BASE {
        let rel = ino - KPROBE_BASE;
        Some((true, (rel / PROBE_STRIDE) as usize, rel % PROBE_STRIDE))
    } else if ino >= UPROBE_BASE && ino < PROBE_INO_END {
        let rel = ino - UPROBE_BASE;
        Some((false, (rel / PROBE_STRIDE) as usize, rel % PROBE_STRIDE))
    } else {
        None
    }
}

pub proof fn lemma_probe_ino_roundtrip(is_kprobe: bool, idx: usize, sub: u64)
    requires
        idx < MAX_PROBES,
        sub <= 3,
    ensures
        ({
            let base: u64 = if is_kprobe { KPROBE_BASE } else { UPROBE_BASE };
            let ino: u64 = (base + (idx as u64) * PROBE_STRIDE + sub) as u64;
            let rel: u64 = (ino - base) as u64;
            (rel / PROBE_STRIDE) as usize == idx && (rel % PROBE_STRIDE) == sub
        }),
{
}

pub fn probe_event_id(is_kprobe: bool, idx: usize) -> (res: Option<u64>)
    ensures
        match res {
            Some(id) => {
                &&& idx < MAX_PROBES
                &&& (is_kprobe ==> (1000 <= id && id < 1256))
                &&& (!is_kprobe ==> (1500 <= id && id < 1756))
                &&& id != 100 && id != 200
            }
            None => idx >= MAX_PROBES,
        },
{
    if idx >= MAX_PROBES {
        None
    } else if is_kprobe {
        Some(1000 + (idx as u64))
    } else {
        Some(1500 + (idx as u64))
    }
}

pub fn clamp_buffer_size_kb(kb: u32) -> (res: u32)
    ensures
        res >= 4,
        kb >= 4 ==> res == kb,
        kb < 4 ==> res == 4,
{
    if kb >= 4 { kb } else { 4 }
}

pub const TRACEFS_MAX_INSTANCES: usize = 8;
pub const INO_DEBUG_ROOT: u64 = 0x4000_0000_0001;
pub const INO_FLAG_PACKED: u64 = 1u64 << 40;

pub const KIND_ROOT: u8 = 1;
pub const KIND_FILE: u8 = 2;
pub const KIND_EVENTS: u8 = 3;
pub const KIND_EV_GLOBAL_EN: u8 = 4;
pub const KIND_EV_HEADER: u8 = 5;
pub const KIND_EV_CAT: u8 = 6;
pub const KIND_EV_CAT_EN: u8 = 7;
pub const KIND_EV_DIR: u8 = 8;
pub const KIND_EV_FILE: u8 = 9;
pub const KIND_EV_KPROBES: u8 = 10;
pub const KIND_EV_UPROBES: u8 = 11;
pub const KIND_INSTANCES: u8 = 12;
pub const KIND_OPTIONS: u8 = 13;
pub const KIND_OPT_FILE: u8 = 14;
pub const KIND_PER_CPU: u8 = 15;
pub const KIND_CPU_DIR: u8 = 16;
pub const KIND_CPU_FILE: u8 = 17;
pub const KIND_TRACE_STAT: u8 = 18;
pub const KIND_STAT_FILE: u8 = 19;
pub const KIND_PROBE_EXTRA: u8 = 20;
pub const KIND_DEBUG_WAKEUP: u8 = 21;
pub const KIND_DEBUG_CLK_DIR: u8 = 22;
pub const KIND_DEBUG_CLK_SUMMARY: u8 = 23;
pub const KIND_DEBUG_WX_CHECK: u8 = 24;

pub fn pack_tfs_ino(inst: u8, kind: u8, a: u16, b: u8) -> (ino: u64)
    ensures
        (ino & INO_FLAG_PACKED) != 0,
        ino != INO_DEBUG_ROOT,
        ino >= INO_FLAG_PACKED,
{
    let ino = (1u64 << 40) | ((inst as u64) << 32) | ((kind as u64) << 24) | ((a as u64) << 8) | (b as u64);
    proof {
        assert((ino & (1u64 << 40)) != 0) by (bit_vector)
            requires ino == (1u64 << 40) | ((inst as u64) << 32) | ((kind as u64) << 24) | ((a as u64) << 8) | (b as u64);
        assert(ino != 0x4000_0000_0001u64) by (bit_vector)
            requires ino == (1u64 << 40) | ((inst as u64) << 32) | ((kind as u64) << 24) | ((a as u64) << 8) | (b as u64);
        assert(ino >= (1u64 << 40)) by (bit_vector)
            requires ino == (1u64 << 40) | ((inst as u64) << 32) | ((kind as u64) << 24) | ((a as u64) << 8) | (b as u64);
    }
    ino
}

pub fn unpack_tfs_ino(ino: u64) -> (res: Option<(u8, u8, u16, u8)>)
    ensures
        res.is_some() <==> (ino != INO_DEBUG_ROOT && (ino & INO_FLAG_PACKED) != 0 && (ino >> 41) == 0),
{
    if ino == INO_DEBUG_ROOT || (ino & INO_FLAG_PACKED) == 0 || (ino >> 41) != 0 {
        None
    } else {
        let inst = ((ino >> 32) & 0xff) as u8;
        let kind = ((ino >> 24) & 0xff) as u8;
        let a = ((ino >> 8) & 0xffff) as u16;
        let b = (ino & 0xff) as u8;
        Some((inst, kind, a, b))
    }
}

pub fn kptr_visible(restrict_val: u32, has_syslog: bool) -> (vis: bool)
    ensures
        restrict_val == 0 ==> vis,
        restrict_val == 1 ==> (vis == has_syslog),
        restrict_val >= 2 ==> !vis,
{
    restrict_val == 0 || (restrict_val == 1 && has_syslog)
}

pub fn clamp_max_graph_depth(v: u32) -> (res: u32)
    ensures res <= 64,
{
    if v > 64 { 64 } else { v }
}

pub fn calc_active_ring_slots(kb: u32) -> (slots: usize)
    ensures 16 <= slots && slots <= RING_CAP,
{
    let raw: u64 = ((kb as u64) * 1024u64) / (ENTRY_CAP as u64);
    if raw < 16 {
        16usize
    } else if raw > (RING_CAP as u64) {
        RING_CAP
    } else {
        raw as usize
    }
}

pub fn parse_u64_hex_bytes(b: &[u8]) -> (res: Option<u64>) {
    if b.len() == 0 {
        return None;
    }
    let mut i: usize = 0;
    if b.len() >= 2 && b[0] == b'0' && (b[1] == b'x' || b[1] == b'X') {
        i = 2;
    }
    if i >= b.len() || b.len() - i > 16 {
        return None;
    }
    let mut acc: u64 = 0;
    while i < b.len()
        invariant
            i <= b.len(),
        decreases b.len() - i,
    {
        let c = b[i];
        let d: u64 = if c >= b'0' && c <= b'9' {
            (c - b'0') as u64
        } else if c >= b'a' && c <= b'f' {
            (c - b'a' + 10) as u64
        } else if c >= b'A' && c <= b'F' {
            (c - b'A' + 10) as u64
        } else {
            return None;
        };
        acc = (acc << 4) | d;
        i += 1;
    }
    Some(acc)
}

pub fn decode_trace_clock_bytes(b: &[u8]) -> (res: Option<u32>) {
    let n = b.len();
    if n == 5 && b[0] == b'l' && b[1] == b'o' && b[2] == b'c' && b[3] == b'a' && b[4] == b'l' {
        Some(0)
    } else if n == 6 && b[0] == b'g' && b[1] == b'l' && b[2] == b'o' && b[3] == b'b' && b[4] == b'a' && b[5] == b'l' {
        Some(1)
    } else if n == 7 && b[0] == b'c' && b[1] == b'o' && b[2] == b'u' && b[3] == b'n' && b[4] == b't' && b[5] == b'e' && b[6] == b'r' {
        Some(2)
    } else if n == 6 && b[0] == b'u' && b[1] == b'p' && b[2] == b't' && b[3] == b'i' && b[4] == b'm' && b[5] == b'e' {
        Some(3)
    } else if n == 4 && b[0] == b'm' && b[1] == b'o' && b[2] == b'n' && b[3] == b'o' {
        Some(4)
    } else if n == 8 && b[0] == b'm' && b[1] == b'o' && b[2] == b'n' && b[3] == b'o' && b[4] == b'_' && b[5] == b'r' && b[6] == b'a' && b[7] == b'w' {
        Some(5)
    } else {
        None
    }
}

pub fn select_trace_ts_ns(clock_mode: u32, mono_ns: u64, uptime_ns: u64, cnt: u64) -> (ns: u64) {
    match clock_mode {
        2 => cnt,
        3 => uptime_ns,
        _ => mono_ns,
    }
}

pub fn eval_pred_i64(lhs: i64, op: u8, rhs: i64) -> (ok: bool) {
    match op {
        0 => lhs == rhs,
        1 => lhs != rhs,
        2 => lhs < rhs,
        3 => lhs <= rhs,
        4 => lhs > rhs,
        5 => lhs >= rhs,
        _ => false,
    }
}

pub fn lb_push_bytes(buf: &mut [u8], pos: usize, src: &[u8]) -> (next: usize)
    requires pos <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        next <= old(buf).len(),
{
    let avail = buf.len() - pos;
    let take = if src.len() < avail { src.len() } else { avail };
    let mut i: usize = 0;
    while i < take
        invariant
            0 <= i <= take,
            buf.len() == old(buf).len(),
            pos + take <= buf.len(),
            take <= src.len(),
        decreases take - i,
    {
        buf[pos + i] = src[i];
        i += 1;
    }
    pos + take
}

pub fn lb_push_pad(buf: &mut [u8], pos: usize, ch: u8, cnt: usize) -> (next: usize)
    requires pos <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        next <= old(buf).len(),
{
    let avail = buf.len() - pos;
    let take = if cnt < avail { cnt } else { avail };
    let mut i: usize = 0;
    while i < take
        invariant
            0 <= i <= take,
            buf.len() == old(buf).len(),
            pos + take <= buf.len(),
        decreases take - i,
    {
        buf[pos + i] = ch;
        i += 1;
    }
    pos + take
}

pub fn lb_push_dec_pad(buf: &mut [u8], mut pos: usize, mut v: u64, min_width: usize, pad_ch: u8) -> (next: usize)
    requires pos <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        next <= old(buf).len(),
{
    let mut tmp: [u8; 20] = [b'0'; 20];
    let mut n: usize = 0;
    if v == 0 {
        n = 1;
    } else {
        while v > 0 && n < 20
            invariant n <= 20,
            decreases v,
        {
            tmp[n] = b'0' + ((v % 10) as u8);
            v = v / 10;
            n += 1;
        }
    }
    if n < min_width {
        pos = lb_push_pad(buf, pos, pad_ch, min_width - n);
    }
    let mut i: usize = n;
    while i > 0 && pos < buf.len()
        invariant
            0 <= i <= n && n <= 20,
            buf.len() == old(buf).len(),
            pos <= buf.len(),
        decreases i,
    {
        i -= 1;
        buf[pos] = tmp[i];
        pos += 1;
    }
    pos
}

pub fn lb_push_ftrace_hdr(buf: &mut [u8], comm: &[u8], pid: u32, cpu: usize, ns: u64) -> (next: usize)
    requires old(buf).len() == ENTRY_CAP,
    ensures
        final(buf).len() == ENTRY_CAP,
        next <= ENTRY_CAP,
{
    let clen = if comm.len() > 16 { 16 } else { comm.len() };
    let mut p = lb_push_pad(buf, 0, b' ', 16 - clen);
    let mut i: usize = 0;
    while i < clen && p < ENTRY_CAP
        invariant
            0 <= i <= clen && clen <= comm.len(),
            buf.len() == ENTRY_CAP,
            p <= ENTRY_CAP,
        decreases clen - i,
    {
        buf[p] = comm[i];
        p += 1;
        i += 1;
    }
    p = lb_push_bytes(buf, p, b"-");
    let pid_start = p;
    p = lb_push_dec_pad(buf, p, pid as u64, 1, b' ');
    if p >= pid_start && p - pid_start < 7 {
        p = lb_push_pad(buf, p, b' ', 7 - (p - pid_start));
    }
    p = lb_push_bytes(buf, p, b" [");
    p = lb_push_dec_pad(buf, p, cpu as u64, 3, b'0');
    p = lb_push_bytes(buf, p, b"] ..... ");
    let sec = ns / 1_000_000_000;
    let usec = (ns / 1000) % 1_000_000;
    p = lb_push_dec_pad(buf, p, sec, 5, b' ');
    p = lb_push_bytes(buf, p, b".");
    p = lb_push_dec_pad(buf, p, usec, 6, b'0');
    lb_push_bytes(buf, p, b": ")
}

// Fixed-size allocation-free ring buffer (safe to touch inside sched::schedule()).
pub struct TraceRing {
    pub slots: [RingSlot; RING_CAP],
    pub seqs: [u64; RING_CAP],
    pub cur: RingCursor,
    pub overrun: u64,
    pub dropped: u64,
}

pub const fn trace_ring_init() -> TraceRing {
    TraceRing {
        slots: [RingSlot::empty(); RING_CAP],
        seqs: [0; RING_CAP],
        cur: RingCursor::new(),
        overrun: 0,
        dropped: 0,
    }
}

} // verus!
