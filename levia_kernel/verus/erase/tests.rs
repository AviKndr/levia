// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Host equivalence/compilation tests for the single-source `verus_erase::verus!`
//! and `verus_erase::tokenized_state_machine!` macros.
use core::marker::PhantomData;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use verus_erase::{tokenized_state_machine, verus};

#[derive(Clone, Copy)]
pub struct Ghost<T: ?Sized>(PhantomData<fn() -> T>);
impl<T: ?Sized> Ghost<T> {
    pub const fn assume_new() -> Self { Self(PhantomData) }
}

pub struct Tracked<T: ?Sized>(PhantomData<fn() -> T>);
impl<T: ?Sized> Tracked<T> {
    pub const fn assume_new() -> Self { Self(PhantomData) }
}

pub struct DummyCell<K, G, P>(pub u64, PhantomData<fn(K, G, P)>);
impl<K, G, P> DummyCell<K, G, P> {
    pub const fn new(_k: Ghost<K>, v: u64, _g: Tracked<G>) -> Self {
        Self(v, PhantomData)
    }
}

verus! {

global size_of Pair == 16;

tokenized_state_machine! {
    demo_proto {
        fields {
            #[sharding(variable)]
            pub val: u64,
            #[sharding(option)]
            pub holder: Option<(u64, bool)>,
            #[sharding(map)]
            pub slots: Map<u64, Option<bool>>,
        }
        init! {
            initialize() {
                init val = 0u64;
                init holder = Option::None;
                init slots = Map::empty();
            }
        }
        #[invariant]
        pub fn inv(&self) -> bool {
            true
        }
    }
}

struct_with_invariants! {
    #[allow(dead_code)]
    pub struct DemoMachine {
        pub count: u64,
        cell: DummyCell<_, demo_proto::val, _>,
        inst: Tracked<demo_proto::Instance>,
        slot_tok: Tracked<demo_proto::slots>,
        marker: Ghost<demo_proto::val>,
    }

    pub closed spec fn wf(&self) -> bool {
        invariant on count with (inst) is (v: u64, g: demo_proto::val) {
            g.instance_id() == inst@.id() && g.value() == v
        }
    }

    predicate {
        self.count < 100
    }
}

impl DemoMachine {
    pub const fn new(v: u64) -> (s: Self)
        ensures s.wf(),
    {
        let tracked (Tracked(inst), Tracked(v_tok), Tracked(slot_tok)) =
            demo_proto::Instance::initialize();
        let ghost _g = 42int;
        let tracked mut _opt: Option<demo_proto::holder> = None;
        DemoMachine {
            count: v,
            cell: DummyCell::new(Ghost(Tracked(inst)), v, Tracked(v_tok)),
            inst: Tracked(inst),
            slot_tok: Tracked(slot_tok),
            marker: Ghost(v_tok),
        }
    }

    pub fn consume_tok(&self, Tracked(h): Tracked<demo_proto::holder>, Ghost(g): Ghost<u64>) -> u64 {
        let g2: Ghost<u64> = Ghost(g + 1);
        let Ghost(_x) = g2;
        let res: Result<Tracked<demo_proto::holder>, u64> = Ok(Tracked(h));
        match res {
            Ok(Tracked(_inner)) => self.count,
            Err(e) => e,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Pair {
    pub a: u64,
    pub b: u64,
}

pub open spec fn spec_sum(x: int, y: int) -> int {
    x + y
}

pub closed spec fn spec_bounded(x: u64) -> bool {
    x <= 1000
}

pub proof fn lemma_add_comm(x: int, y: int)
    ensures
        x + y == y + x,
{}

pub exec fn add_bounded(a: u64, b: u64) -> (res: Option<u64>)
    requires
        spec_bounded(a),
    ensures
        match res {
            Some(v) => v == a + b && spec_sum(a as int, b as int) == v as int,
            None => a + b > u64::MAX,
        },
{
    proof {
        lemma_add_comm(a as int, b as int);
        assert(a + b == b + a);
    }
    a.checked_add(b)
}

#[verifier::external_body]
pub fn ext_identity(p: Pair) -> (res: Pair)
    ensures
        res.a == p.a && res.b == p.b,
{
    p
}

pub fn sum_to_n(n: u64) -> (total: u64)
    requires
        n <= 100,
    ensures
        total <= 5050,
{
    let mut i: u64 = 0;
    let mut acc: u64 = 0;
    while i < n
        invariant
            i <= n,
            acc <= i * 100,
        decreases n - i,
    {
        i += 1;
        acc += i;
    }
    proof {
        assert(forall|k: int| 0 <= k < 1 ==> k == 0);
        assert(exists|k: int| 0 <= k && k <= (n as int));
    }
    acc
}

pub fn xor_mask(v: u64) -> (res: u64)
    ensures
        (res & !0xffu64) == 0u64,
{
    let r = v & 0xffu64;
    proof {
        assert((r & !0xffu64) == 0u64) by (bit_vector)
            requires r == (v & 0xffu64);
    }
    r
}

exec static EXEC_FLAG: AtomicBool ensures true {
    AtomicBool::new(false)
}

pub exec static PUB_VAL: u64 ensures PUB_VAL == 42u64 {
    42u64
}

pub(crate) exec static CRATE_PAIR: Pair ensures CRATE_PAIR.a == 3u64 {
    Pair { a: 3, b: 4 }
}

pub struct DropCounter<'a> {
    pub flag: &'a AtomicBool,
}

impl<'a> Drop for DropCounter<'a> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        self.flag.store(true, Ordering::Release);
    }
}

#[cfg_attr(not(verus_keep_ghost), no_mangle)]
pub extern "C" fn erased_c_abi_identity(x: u64) -> (r: u64)
    ensures r == x,
{
    x
}

pub exec static ATOMIC_EQ: AtomicU64 = AtomicU64::new(0);
pub exec static ARR_EQ: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];

struct_with_invariants! {
    pub struct TypeInvMachine {
        count: u64,
        cell: DummyCell<_, demo_proto::val, _>,
        #[allow(dead_code)]
        inst: Tracked<demo_proto::Instance>,
    }

    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        predicate { self.count < 100 }
        invariant on cell with (inst) is (v: u64, g: demo_proto::val) {
            g.instance_id() == inst@.id() && g.value() == v
        }
    }
}

impl TypeInvMachine {
    pub const fn new(v: u64) -> Self {
        let tracked (Tracked(inst), Tracked(v_tok), _) =
            demo_proto::Instance::initialize();
        TypeInvMachine {
            count: v,
            cell: DummyCell::new(Ghost(Tracked(inst)), v, Tracked(v_tok)),
            inst: Tracked(inst),
        }
    }
}

} // verus!

#[test]
fn erased_verus_items_execute_accurately() {
    assert_eq!(core::mem::size_of::<Pair>(), 16);
    assert_eq!(add_bounded(10, 32), Some(42));
    assert_eq!(add_bounded(1, u64::MAX), None);
    let p = Pair { a: 7, b: 9 };
    assert_eq!(ext_identity(p), p);
    assert_eq!(sum_to_n(10), 55);
    assert_eq!(xor_mask(0x1234_56ab), 0xab);
}

tokenized_state_machine! {
    outside_proto {
        fields {
            #[sharding(variable)]
            flag: bool,
        }
    }
}

tokenized_state_machine! {
    generic_proto<T> {
        fields {
            #[sharding(variable)]
            pub val: T,
        }
    }
}

tokenized_state_machine! {
    multi_generic_proto<T, U> {
        fields {
            #[sharding(variable)]
            pub pair: (T, U),
        }
    }
}

static STATIC_DEMO: DemoMachine = DemoMachine::new(7);
static TYPE_INV_DEMO: TypeInvMachine = TypeInvMachine::new(9);

#[test]
fn erased_state_machine_and_invariants_compile_and_run() {
    assert_eq!(core::mem::size_of::<demo_proto::Instance>(), 0);
    assert_eq!(core::mem::size_of::<demo_proto::val>(), 0);
    assert_eq!(core::mem::size_of::<demo_proto::holder>(), 0);
    assert_eq!(core::mem::size_of::<demo_proto::slots>(), 0);
    assert_eq!(core::mem::size_of::<outside_proto::Instance>(), 0);
    assert_eq!(core::mem::size_of::<outside_proto::flag>(), 0);
    assert_eq!(core::mem::size_of::<DemoMachine>(), 16);
    assert_eq!(core::mem::size_of::<TypeInvMachine>(), 16);
    assert_eq!(STATIC_DEMO.count, 7);
    assert_eq!(STATIC_DEMO.cell.0, 7);
    assert_eq!(TYPE_INV_DEMO.count, 9);
    assert_eq!(TYPE_INV_DEMO.cell.0, 9);
    assert_eq!(
        STATIC_DEMO.consume_tok(Tracked::assume_new(), Ghost::assume_new()),
        7
    );
    assert!(!EXEC_FLAG.load(Ordering::Acquire));
    {
        let _dc = DropCounter { flag: &EXEC_FLAG };
    }
    assert!(EXEC_FLAG.load(Ordering::Acquire));
    assert_eq!(PUB_VAL, 42);
    assert_eq!(CRATE_PAIR.a, 3);
    assert_eq!(CRATE_PAIR.b, 4);
    assert_eq!(erased_c_abi_identity(99), 99);
    assert_eq!(ATOMIC_EQ.fetch_add(5, Ordering::Relaxed), 0);
    assert_eq!(ATOMIC_EQ.load(Ordering::Relaxed), 5);
    assert_eq!(ARR_EQ[0].load(Ordering::Relaxed), 0);
    ARR_EQ[1].store(17, Ordering::Release);
    assert_eq!(ARR_EQ[1].load(Ordering::Acquire), 17);
    assert_eq!(core::mem::size_of::<generic_proto::Instance<u64>>(), 0);
    assert_eq!(core::mem::size_of::<generic_proto::val<u64>>(), 0);
    assert_eq!(core::mem::size_of::<generic_proto::Instance>(), 0);
    assert_eq!(core::mem::size_of::<multi_generic_proto::Instance<u64, str>>(), 0);
    assert_eq!(core::mem::size_of::<multi_generic_proto::pair<u64, str>>(), 0);
    fn assert_send_sync<X: Send + Sync>() {}
    assert_send_sync::<generic_proto::val<*const u8>>();
    assert_send_sync::<multi_generic_proto::pair<*mut u8, str>>();
}
