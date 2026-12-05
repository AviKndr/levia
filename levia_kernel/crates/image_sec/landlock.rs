// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Landlock ABI access bitmasks, layer stacking, and path/port matching (`security/landlock/`).
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const SECURITYFS_MAGIC: u64 = 0x7363_6673;

pub const LANDLOCK_ABI_VERSION: i64 = 12;
pub const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1 << 0;
pub const LANDLOCK_CREATE_RULESET_ERRATA: u32 = 1 << 1;

pub const LANDLOCK_RESTRICT_SELF_LOG_SAME_EXEC_OFF: u32 = 1 << 0;
pub const LANDLOCK_RESTRICT_SELF_LOG_NEW_EXEC_ON: u32 = 1 << 1;
pub const LANDLOCK_RESTRICT_SELF_LOG_SUBDOMAINS_OFF: u32 = 1 << 2;
pub const LANDLOCK_RESTRICT_SELF_TSYNC: u32 = 1 << 3;
pub const MASK_RESTRICT_SELF_FLAGS: u32 = 0xf;

pub const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;
pub const LANDLOCK_RULE_NET_PORT: u32 = 2;
pub const LANDLOCK_RULE_NAMESPACE: u32 = 3;
pub const LANDLOCK_RULE_CAPABILITY: u32 = 4;

pub const MAX_LANDLOCK_LAYERS: usize = 16;

pub const MASK_ACCESS_FS: u64 = 0x1_ffff;
pub const MASK_ACCESS_NET: u64 = 0xf;
pub const LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET: u64 = 1 << 0;
pub const LANDLOCK_SCOPE_SIGNAL: u64 = 1 << 1;
pub const MASK_SCOPE: u64 = LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL;
pub const LANDLOCK_PERMISSION_NAMESPACE_USE: u64 = 1 << 0;
pub const LANDLOCK_PERMISSION_CAPABILITY_USE: u64 = 1 << 1;
pub const MASK_PERMISSIONS: u64 =
    LANDLOCK_PERMISSION_NAMESPACE_USE | LANDLOCK_PERMISSION_CAPABILITY_USE;
pub const LANDLOCK_ALL_NS_TYPES: u64 =
    0x0000_0080 | 0x0002_0000 | 0x0200_0000 | 0x0400_0000
        | 0x0800_0000 | 0x1000_0000 | 0x2000_0000 | 0x4000_0000;
pub const LANDLOCK_ALL_CAPABILITIES: u64 = 0x0000_01ff_ffff_ffffu64;

pub const LANDLOCK_ACCESS_FS_EXECUTE: u64 = 1 << 0;
pub const LANDLOCK_ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
pub const LANDLOCK_ACCESS_FS_READ_FILE: u64 = 1 << 2;
pub const LANDLOCK_ACCESS_FS_READ_DIR: u64 = 1 << 3;
pub const LANDLOCK_ACCESS_FS_REMOVE_DIR: u64 = 1 << 4;
pub const LANDLOCK_ACCESS_FS_REMOVE_FILE: u64 = 1 << 5;
pub const LANDLOCK_ACCESS_FS_MAKE_CHAR: u64 = 1 << 6;
pub const LANDLOCK_ACCESS_FS_MAKE_DIR: u64 = 1 << 7;
pub const LANDLOCK_ACCESS_FS_MAKE_REG: u64 = 1 << 8;
pub const LANDLOCK_ACCESS_FS_MAKE_SOCK: u64 = 1 << 9;
pub const LANDLOCK_ACCESS_FS_MAKE_FIFO: u64 = 1 << 10;
pub const LANDLOCK_ACCESS_FS_MAKE_BLOCK: u64 = 1 << 11;
pub const LANDLOCK_ACCESS_FS_MAKE_SYM: u64 = 1 << 12;
pub const LANDLOCK_ACCESS_FS_REFER: u64 = 1 << 13;
pub const LANDLOCK_ACCESS_FS_TRUNCATE: u64 = 1 << 14;
pub const LANDLOCK_ACCESS_FS_IOCTL_DEV: u64 = 1 << 15;
pub const LANDLOCK_ACCESS_FS_RESOLVE_UNIX: u64 = 1 << 16;
pub const LANDLOCK_ACCESS_NET_BIND_TCP: u64 = 1 << 0;
pub const LANDLOCK_ACCESS_NET_CONNECT_TCP: u64 = 1 << 1;
pub const LANDLOCK_ACCESS_NET_BIND_UDP: u64 = 1 << 2;
pub const LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP: u64 = 1 << 3;

pub open spec fn spec_valid_fs_mask(m: u64) -> bool {
    (m & !MASK_ACCESS_FS) == 0u64
}

pub open spec fn spec_valid_net_mask(m: u64) -> bool {
    (m & !MASK_ACCESS_NET) == 0u64
}

pub open spec fn spec_valid_scope_mask(m: u64) -> bool {
    (m & !MASK_SCOPE) == 0u64
}

pub open spec fn spec_valid_permissions_mask(m: u64) -> bool {
    (m & !MASK_PERMISSIONS) == 0u64
}

pub open spec fn spec_layer_allowed(handled: u64, rule_allowed: u64) -> u64 {
    (!handled) | (rule_allowed & handled)
}

pub open spec fn spec_layer_permits(handled: u64, rule_allowed: u64, access: u64) -> bool {
    (access & handled & !rule_allowed) == 0u64
}

pub open spec fn spec_stack_allowed(layers: Seq<(u64, u64)>) -> u64
    decreases layers.len(),
{
    if layers.len() == 0 {
        0xffff_ffff_ffff_ffffu64
    } else {
        spec_stack_allowed(layers.drop_last()) & spec_layer_allowed(layers.last().0, layers.last().1)
    }
}

pub open spec fn spec_stack_permits(layers: Seq<(u64, u64)>, access: u64) -> bool {
    forall|i: int| 0 <= i < layers.len() ==> spec_layer_permits(#[trigger] layers[i].0, layers[i].1, access)
}

pub open spec fn spec_net_rules_allowed(rules: Seq<(u16, u64)>, port: u16) -> u64
    decreases rules.len(),
{
    if rules.len() == 0 {
        0u64
    } else {
        let prev = spec_net_rules_allowed(rules.drop_last(), port);
        if rules.last().0 == port {
            prev | rules.last().1
        } else {
            prev
        }
    }
}

pub open spec fn spec_trimmed_len(b: Seq<u8>) -> nat
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else if b.last() == b'/' {
        spec_trimmed_len(b.drop_last())
    } else {
        b.len()
    }
}

pub open spec fn spec_bytes_eq(a: Seq<u8>, b: Seq<u8>, len: nat) -> bool {
    forall|i: int| 0 <= i < len ==> #[trigger] a[i] == b[i]
}

pub open spec fn spec_path_matches_bytes(rule: Seq<u8>, target: Seq<u8>) -> bool {
    if rule.len() == 1 && rule[0] == b'/' {
        target.len() > 0 && target[0] == b'/'
    } else {
        let rl = spec_trimmed_len(rule);
        let tl = spec_trimmed_len(target);
        tl >= rl && spec_bytes_eq(target, rule, rl) && (tl == rl || target[rl as int] == b'/')
    }
}

pub proof fn lemma_fs_and_net_constants_valid()
    ensures
        spec_valid_fs_mask(
            LANDLOCK_ACCESS_FS_EXECUTE
                | LANDLOCK_ACCESS_FS_WRITE_FILE
                | LANDLOCK_ACCESS_FS_READ_FILE
                | LANDLOCK_ACCESS_FS_READ_DIR
                | LANDLOCK_ACCESS_FS_REMOVE_DIR
                | LANDLOCK_ACCESS_FS_REMOVE_FILE
                | LANDLOCK_ACCESS_FS_MAKE_CHAR
                | LANDLOCK_ACCESS_FS_MAKE_DIR
                | LANDLOCK_ACCESS_FS_MAKE_REG
                | LANDLOCK_ACCESS_FS_MAKE_SOCK
                | LANDLOCK_ACCESS_FS_MAKE_FIFO
                | LANDLOCK_ACCESS_FS_MAKE_BLOCK
                | LANDLOCK_ACCESS_FS_MAKE_SYM
                | LANDLOCK_ACCESS_FS_REFER
                | LANDLOCK_ACCESS_FS_TRUNCATE
                | LANDLOCK_ACCESS_FS_IOCTL_DEV
                | LANDLOCK_ACCESS_FS_RESOLVE_UNIX
        ),
        spec_valid_net_mask(
            LANDLOCK_ACCESS_NET_BIND_TCP
                | LANDLOCK_ACCESS_NET_CONNECT_TCP
                | LANDLOCK_ACCESS_NET_BIND_UDP
                | LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP
        ),
        spec_valid_scope_mask(LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL),
{
    let fs_all = LANDLOCK_ACCESS_FS_EXECUTE
        | LANDLOCK_ACCESS_FS_WRITE_FILE
        | LANDLOCK_ACCESS_FS_READ_FILE
        | LANDLOCK_ACCESS_FS_READ_DIR
        | LANDLOCK_ACCESS_FS_REMOVE_DIR
        | LANDLOCK_ACCESS_FS_REMOVE_FILE
        | LANDLOCK_ACCESS_FS_MAKE_CHAR
        | LANDLOCK_ACCESS_FS_MAKE_DIR
        | LANDLOCK_ACCESS_FS_MAKE_REG
        | LANDLOCK_ACCESS_FS_MAKE_SOCK
        | LANDLOCK_ACCESS_FS_MAKE_FIFO
        | LANDLOCK_ACCESS_FS_MAKE_BLOCK
        | LANDLOCK_ACCESS_FS_MAKE_SYM
        | LANDLOCK_ACCESS_FS_REFER
        | LANDLOCK_ACCESS_FS_TRUNCATE
        | LANDLOCK_ACCESS_FS_IOCTL_DEV
        | LANDLOCK_ACCESS_FS_RESOLVE_UNIX;
    assert((fs_all & !0x1_ffffu64) == 0u64) by (bit_vector)
        requires fs_all == (
            (1u64 << 0u64) | (1u64 << 1u64) | (1u64 << 2u64) | (1u64 << 3u64) | (1u64 << 4u64)
            | (1u64 << 5u64) | (1u64 << 6u64) | (1u64 << 7u64) | (1u64 << 8u64) | (1u64 << 9u64)
            | (1u64 << 10u64) | (1u64 << 11u64) | (1u64 << 12u64) | (1u64 << 13u64) | (1u64 << 14u64)
            | (1u64 << 15u64) | (1u64 << 16u64)
        );
    assert((((1u64 << 0u64) | (1u64 << 1u64) | (1u64 << 2u64) | (1u64 << 3u64)) & !0xfu64) == 0u64) by (bit_vector);
    assert((((1u64 << 0u64) | (1u64 << 1u64)) & !((1u64 << 0u64) | (1u64 << 1u64))) == 0u64) by (bit_vector);
}

pub proof fn lemma_layer_permits_iff_effective(handled: u64, rule_allowed: u64, access: u64)
    ensures
        spec_layer_permits(handled, rule_allowed, access)
            <==> ((access & !spec_layer_allowed(handled, rule_allowed)) == 0u64),
{
    let eff = spec_layer_allowed(handled, rule_allowed);
    assert(((access & handled & !rule_allowed) == 0u64)
        <==> ((access & !((!handled) | (rule_allowed & handled))) == 0u64)) by (bit_vector);
}

pub proof fn lemma_stack_permits_iff_allowed_mask(layers: Seq<(u64, u64)>, access: u64)
    ensures
        spec_stack_permits(layers, access)
            <==> ((access & !spec_stack_allowed(layers)) == 0u64),
    decreases layers.len(),
{
    if layers.len() == 0 {
        assert((access & !0xffff_ffff_ffff_ffffu64) == 0u64) by (bit_vector);
    } else {
        let prefix = layers.drop_last();
        let last = layers.last();
        lemma_stack_permits_iff_allowed_mask(prefix, access);
        lemma_layer_permits_iff_effective(last.0, last.1, access);
        let pmask = spec_stack_allowed(prefix);
        let lmask = spec_layer_allowed(last.0, last.1);
        assert(((access & !(pmask & lmask)) == 0u64)
            <==> (((access & !pmask) == 0u64) && ((access & !lmask) == 0u64))) by (bit_vector);
        if spec_stack_permits(layers, access) {
            assert forall|i: int| 0 <= i < prefix.len()
                implies spec_layer_permits(#[trigger] prefix[i].0, prefix[i].1, access) by
            {
                assert(layers[i].0 == prefix[i].0 && layers[i].1 == prefix[i].1);
            };
            let k = layers.len() - 1;
            assert(layers[k].0 == last.0 && layers[k].1 == last.1);
        }
        if spec_stack_permits(prefix, access) && spec_layer_permits(last.0, last.1, access) {
            assert forall|i: int| 0 <= i < layers.len()
                implies spec_layer_permits(#[trigger] layers[i].0, layers[i].1, access) by
            {
                if i < prefix.len() {
                    assert(prefix[i].0 == layers[i].0 && prefix[i].1 == layers[i].1);
                } else {
                    assert(layers[i].0 == last.0 && layers[i].1 == last.1);
                }
            };
        }
    }
}

/// Monotonic restriction theorem: adding an extra Landlock layer to an existing
/// domain stack can only clear bits from the effective allowed bitmask.
pub proof fn lemma_monotonic_restriction(layers: Seq<(u64, u64)>, extra: (u64, u64))
    ensures
        (spec_stack_allowed(layers.push(extra)) & spec_stack_allowed(layers))
            == spec_stack_allowed(layers.push(extra)),
        (spec_stack_allowed(layers.push(extra)) & !spec_stack_allowed(layers)) == 0u64,
        spec_stack_allowed(layers.push(extra)) <= spec_stack_allowed(layers),
        forall|access: u64|
            #[trigger] spec_stack_permits(layers.push(extra), access)
                ==> spec_stack_permits(layers, access),
{
    let ext = layers.push(extra);
    assert(ext.drop_last() =~= layers);
    let a1 = spec_stack_allowed(layers);
    let el = spec_layer_allowed(extra.0, extra.1);
    let a12 = a1 & el;
    assert(spec_stack_allowed(ext) == a12);
    assert((a12 & a1) == a12) by (bit_vector)
        requires a12 == (a1 & el);
    assert((a12 & !a1) == 0u64) by (bit_vector)
        requires a12 == (a1 & el);
    assert(a12 <= a1) by (bit_vector)
        requires a12 == (a1 & el);
    assert forall|access: u64|
        #[trigger] spec_stack_permits(ext, access) implies spec_stack_permits(layers, access) by
    {
        lemma_stack_permits_iff_allowed_mask(ext, access);
        lemma_stack_permits_iff_allowed_mask(layers, access);
        assert(((access & !(a1 & el)) == 0u64) ==> ((access & !a1) == 0u64)) by (bit_vector);
    };
}

/// Multi-layer monotonic restriction: appending an entire sub-stack `extra`
/// can only clear bits from `spec_stack_allowed(l1)`.
pub proof fn lemma_monotonic_restriction_stack(l1: Seq<(u64, u64)>, l2: Seq<(u64, u64)>)
    ensures
        (spec_stack_allowed(l1 + l2) & !spec_stack_allowed(l1)) == 0u64,
        spec_stack_allowed(l1 + l2) <= spec_stack_allowed(l1),
    decreases l2.len(),
{
    if l2.len() == 0 {
        assert(l1 + l2 =~= l1);
        let a = spec_stack_allowed(l1);
        assert((a & !a) == 0u64) by (bit_vector);
    } else {
        let prefix = l2.drop_last();
        let last = l2.last();
        lemma_monotonic_restriction_stack(l1, prefix);
        lemma_monotonic_restriction(l1 + prefix, last);
        assert((l1 + prefix).push(last) =~= (l1 + l2));
        let a1 = spec_stack_allowed(l1);
        let ap = spec_stack_allowed(l1 + prefix);
        let af = spec_stack_allowed(l1 + l2);
        assert(((ap & !a1) == 0u64) && ((af & !ap) == 0u64) ==> ((af & !a1) == 0u64)) by (bit_vector);
    }
}

pub open spec fn spec_is_norm_abs(p: Seq<u8>) -> bool {
    p.len() >= 1 && p[0] == b'/' && (p.len() > 1 ==> p[p.len() - 1] != b'/')
}

pub open spec fn spec_path_rules_allowed(rules: Seq<(Vec<u8>, u64)>, target: Seq<u8>) -> u64
    decreases rules.len(),
{
    if rules.len() == 0 {
        0u64
    } else {
        let prev = spec_path_rules_allowed(rules.drop_last(), target);
        if spec_path_matches_bytes(rules.last().0@, target) {
            prev | rules.last().1
        } else {
            prev
        }
    }
}

#[derive(Clone)]
pub struct LandlockLayer {
    pub domain_id: u64,
    pub handled_fs: u64,
    pub handled_net: u64,
    pub scoped: u64,
    pub quiet_fs: u64,
    pub quiet_net: u64,
    pub quiet_scoped: u64,
    pub handled_permissions: u64,
    pub allowed_ns_types: u64,
    pub quiet_ns_types: u64,
    pub allowed_caps: u64,
    pub quiet_caps: u64,
    pub path_rules: Vec<(Vec<u8>, u64)>,
    pub net_rules: Vec<(u16, u64)>,
}

pub open spec fn spec_layers_path_masks(layers: Seq<LandlockLayer>, target: Seq<u8>) -> Seq<(u64, u64)>
    decreases layers.len(),
{
    if layers.len() == 0 {
        Seq::empty()
    } else {
        spec_layers_path_masks(layers.drop_last(), target).push((
            layers.last().handled_fs,
            spec_path_rules_allowed(layers.last().path_rules@, target),
        ))
    }
}

pub open spec fn spec_layers_path_allowed(layers: Seq<LandlockLayer>, target: Seq<u8>) -> u64 {
    spec_stack_allowed(spec_layers_path_masks(layers, target))
}

pub open spec fn spec_layers_permits_path(layers: Seq<LandlockLayer>, target: Seq<u8>, access: u64) -> bool {
    spec_stack_permits(spec_layers_path_masks(layers, target), access)
}

pub open spec fn spec_layers_net_masks(layers: Seq<LandlockLayer>, port: u16) -> Seq<(u64, u64)>
    decreases layers.len(),
{
    if layers.len() == 0 {
        Seq::empty()
    } else {
        spec_layers_net_masks(layers.drop_last(), port).push((
            layers.last().handled_net,
            spec_net_rules_allowed(layers.last().net_rules@, port),
        ))
    }
}

pub open spec fn spec_layers_net_allowed(layers: Seq<LandlockLayer>, port: u16) -> u64 {
    spec_stack_allowed(spec_layers_net_masks(layers, port))
}

pub open spec fn spec_layers_permits_net(layers: Seq<LandlockLayer>, port: u16, access: u64) -> bool {
    spec_stack_permits(spec_layers_net_masks(layers, port), access)
}

pub open spec fn spec_layers_permits_mount(layers: Seq<LandlockLayer>) -> bool {
    forall|i: int| 0 <= i < layers.len() ==> (#[trigger] layers[i]).handled_fs == 0u64
}

pub open spec fn spec_layers_domain_ids(layers: Seq<LandlockLayer>) -> Seq<u64>
    decreases layers.len(),
{
    if layers.len() == 0 {
        Seq::empty()
    } else {
        spec_layers_domain_ids(layers.drop_last()).push(layers.last().domain_id)
    }
}

pub open spec fn spec_is_domain_prefix(parent: Seq<u64>, child: Seq<u64>) -> bool {
    parent.len() <= child.len()
        && forall|i: int| 0 <= i < parent.len() ==> #[trigger] parent[i] == child[i]
}

#[verifier::opaque]
pub open spec fn spec_scope_layer_permits(scoped: u64, scope_bit: u64, target_domains: Seq<u64>, domain_id: u64) -> bool {
    (scoped & scope_bit) == 0u64
        || exists|i: int| 0 <= i < target_domains.len() && target_domains[i] == domain_id
}

pub open spec fn spec_layers_permits_scope(layers: Seq<LandlockLayer>, scope_bit: u64, target_domains: Seq<u64>) -> bool {
    forall|i: int| 0 <= i < layers.len() ==>
        spec_scope_layer_permits((#[trigger] layers[i]).scoped, scope_bit, target_domains, layers[i].domain_id)
}

pub open spec fn spec_ns_layer_permits(handled_permissions: u64, allowed_ns_types: u64, ns_flags: u64) -> bool {
    (handled_permissions & LANDLOCK_PERMISSION_NAMESPACE_USE) == 0u64
        || (ns_flags & !allowed_ns_types) == 0u64
}

pub open spec fn spec_layers_permits_ns(layers: Seq<LandlockLayer>, ns_flags: u64) -> bool {
    forall|i: int| 0 <= i < layers.len() ==>
        spec_ns_layer_permits((#[trigger] layers[i]).handled_permissions, layers[i].allowed_ns_types, ns_flags)
}

pub open spec fn spec_cap_layer_permits(handled_permissions: u64, allowed_caps: u64, cap_bit: u64) -> bool {
    (handled_permissions & LANDLOCK_PERMISSION_CAPABILITY_USE) == 0u64
        || (cap_bit & !allowed_caps) == 0u64
}

pub open spec fn spec_layers_permits_cap(layers: Seq<LandlockLayer>, cap_bit: u64) -> bool {
    forall|i: int| 0 <= i < layers.len() ==>
        spec_cap_layer_permits((#[trigger] layers[i]).handled_permissions, layers[i].allowed_caps, cap_bit)
}

pub open spec fn spec_is_safe_device_ioctl(cmd: u32) -> bool {
    cmd == 0x5450u32
        || cmd == 0x5451u32
        || cmd == 0x5421u32
        || cmd == 0x5452u32
        || cmd == 0xC004_5877u32
        || cmd == 0xC004_5878u32
        || cmd == 0x8008_1272u32
        || cmd == 0xC020_660Bu32
}

pub proof fn lemma_norm_trimmed_len(p: Seq<u8>)
    requires
        spec_is_norm_abs(p),
    ensures
        p.len() == 1 ==> spec_trimmed_len(p) == 0,
        p.len() > 1 ==> spec_trimmed_len(p) == p.len(),
{
    if p.len() == 1 {
        assert(p[0] == b'/');
        assert(p.last() == b'/');
        assert(p.drop_last().len() == 0);
        assert(spec_trimmed_len(p.drop_last()) == 0);
    } else {
        assert(p.last() != b'/');
    }
}

pub proof fn lemma_path_matches_transitive(rule: Seq<u8>, parent: Seq<u8>, child: Seq<u8>)
    requires
        spec_is_norm_abs(rule),
        spec_is_norm_abs(parent),
        spec_is_norm_abs(child),
        spec_path_matches_bytes(rule, parent),
        spec_path_matches_bytes(parent, child),
    ensures
        spec_path_matches_bytes(rule, child),
{
    if rule.len() == 1 {
        assert(rule[0] == b'/');
        assert(child.len() > 0 && child[0] == b'/');
    } else {
        lemma_norm_trimmed_len(rule);
        lemma_norm_trimmed_len(parent);
        lemma_norm_trimmed_len(child);
        assert(rule.len() > 1 && spec_trimmed_len(rule) == rule.len());
        assert(spec_trimmed_len(parent) >= spec_trimmed_len(rule));
        assert(parent.len() >= rule.len() && parent.len() > 1 && spec_trimmed_len(parent) == parent.len());
        assert(spec_trimmed_len(child) >= spec_trimmed_len(parent));
        assert(child.len() >= parent.len() && child.len() > 1 && spec_trimmed_len(child) == child.len());
        assert forall|i: int| 0 <= i < rule.len() implies #[trigger] child[i] == rule[i] by {
            assert(parent[i] == rule[i]);
            assert(child[i] == parent[i]);
        };
        if child.len() > rule.len() {
            if parent.len() == rule.len() {
                assert(child[rule.len() as int] == child[parent.len() as int]);
            } else {
                assert(parent[rule.len() as int] == b'/');
                assert(child[rule.len() as int] == parent[rule.len() as int]);
            }
        }
    }
}

pub proof fn lemma_layers_masks_push(layers: Seq<LandlockLayer>, extra: LandlockLayer, target: Seq<u8>, port: u16)
    ensures
        spec_layers_path_masks(layers.push(extra), target)
            =~= spec_layers_path_masks(layers, target).push((extra.handled_fs, spec_path_rules_allowed(extra.path_rules@, target))),
        spec_layers_net_masks(layers.push(extra), port)
            =~= spec_layers_net_masks(layers, port).push((extra.handled_net, spec_net_rules_allowed(extra.net_rules@, port))),
        spec_layers_domain_ids(layers.push(extra))
            =~= spec_layers_domain_ids(layers).push(extra.domain_id),
{
    let lp = layers.push(extra);
    assert(lp.drop_last() =~= layers);
    assert(lp.last() == extra);
}

pub proof fn lemma_landlock_push_monotonic(
    layers: Seq<LandlockLayer>,
    extra: LandlockLayer,
    t: Seq<u8>,
    a: u64,
    p: u16,
    sb: u64,
    td: Seq<u64>,
)
    ensures
        (spec_layers_path_allowed(layers.push(extra), t) & !spec_layers_path_allowed(layers, t)) == 0u64,
        spec_layers_path_allowed(layers.push(extra), t) <= spec_layers_path_allowed(layers, t),
        spec_layers_permits_path(layers.push(extra), t, a) ==> spec_layers_permits_path(layers, t, a),
        (spec_layers_net_allowed(layers.push(extra), p) & !spec_layers_net_allowed(layers, p)) == 0u64,
        spec_layers_net_allowed(layers.push(extra), p) <= spec_layers_net_allowed(layers, p),
        spec_layers_permits_net(layers.push(extra), p, a) ==> spec_layers_permits_net(layers, p, a),
        spec_layers_permits_mount(layers.push(extra)) ==> spec_layers_permits_mount(layers),
        spec_layers_permits_scope(layers.push(extra), sb, td) ==> spec_layers_permits_scope(layers, sb, td),
        spec_is_domain_prefix(spec_layers_domain_ids(layers.push(extra)), td)
            ==> spec_is_domain_prefix(spec_layers_domain_ids(layers), td),
{
    let lp = layers.push(extra);
    lemma_layers_masks_push(layers, extra, t, p);
    let pm = spec_layers_path_masks(layers, t);
    let pem = (extra.handled_fs, spec_path_rules_allowed(extra.path_rules@, t));
    lemma_monotonic_restriction(pm, pem);

    let nm = spec_layers_net_masks(layers, p);
    let nem = (extra.handled_net, spec_net_rules_allowed(extra.net_rules@, p));
    lemma_monotonic_restriction(nm, nem);

    if spec_layers_permits_mount(lp) {
        assert forall|i: int| 0 <= i < layers.len() implies (#[trigger] layers[i]).handled_fs == 0u64 by {
            assert(lp[i] == layers[i]);
        };
    }
    if spec_layers_permits_scope(lp, sb, td) {
        assert forall|i: int| 0 <= i < layers.len() implies
            spec_scope_layer_permits((#[trigger] layers[i]).scoped, sb, td, layers[i].domain_id)
        by {
            assert(lp[i] == layers[i]);
        };
    }
    if spec_is_domain_prefix(spec_layers_domain_ids(lp), td) {
        let old_ids = spec_layers_domain_ids(layers);
        let new_ids = spec_layers_domain_ids(lp);
        assert(new_ids == old_ids.push(extra.domain_id));
        assert(old_ids.len() <= new_ids.len());
        assert forall|i: int| 0 <= i < old_ids.len() implies #[trigger] old_ids[i] == td[i] by {
            assert(new_ids[i] == old_ids[i]);
        };
    }
}

pub proof fn lemma_no_hierarchy_escape(
    layers: Seq<LandlockLayer>,
    extra: LandlockLayer,
    parent: Seq<u8>,
    child: Seq<u8>,
    access: u64,
)
    requires
        spec_is_norm_abs(parent),
        spec_is_norm_abs(child),
        spec_path_matches_bytes(parent, child),
        !spec_layers_permits_path(layers, child, access),
    ensures
        !spec_layers_permits_path(layers.push(extra), child, access),
{
    lemma_landlock_push_monotonic(layers, extra, child, access, 0u16, 0u64, Seq::empty());
}

/// Linux 7.4 Landlock ABI v12 monotonicity theorem: stacking an additional Landlock
/// domain layer can NEVER widen allowed namespace types or allowed capabilities.
pub proof fn lemma_landlock_v12_push_monotonic(
    layers: Seq<LandlockLayer>,
    extra: LandlockLayer,
    ns_flags: u64,
    cap_bit: u64,
)
    ensures
        spec_layers_permits_ns(layers.push(extra), ns_flags)
            ==> spec_layers_permits_ns(layers, ns_flags),
        spec_layers_permits_cap(layers.push(extra), cap_bit)
            ==> spec_layers_permits_cap(layers, cap_bit),
{
    let lp = layers.push(extra);
    if spec_layers_permits_ns(lp, ns_flags) {
        assert forall|i: int| 0 <= i < layers.len() implies
            spec_ns_layer_permits((#[trigger] layers[i]).handled_permissions, layers[i].allowed_ns_types, ns_flags)
        by {
            assert(lp[i] == layers[i]);
        };
    }
    if spec_layers_permits_cap(lp, cap_bit) {
        assert forall|i: int| 0 <= i < layers.len() implies
            spec_cap_layer_permits((#[trigger] layers[i]).handled_permissions, layers[i].allowed_caps, cap_bit)
        by {
            assert(lp[i] == layers[i]);
        };
    }
}

pub fn validate_ruleset_masks_v12(
    handled_fs: u64,
    handled_net: u64,
    scoped: u64,
    quiet_fs: u64,
    quiet_net: u64,
    quiet_scoped: u64,
    handled_permissions: u64,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_fs_mask(handled_fs)
            && spec_valid_net_mask(handled_net)
            && spec_valid_scope_mask(scoped)
            && spec_valid_permissions_mask(handled_permissions)
            && (quiet_fs & !handled_fs) == 0u64
            && (quiet_net & !handled_net) == 0u64
            && (quiet_scoped & !scoped) == 0u64
            && (handled_fs != 0u64 || handled_net != 0u64 || scoped != 0u64 || handled_permissions != 0u64)
        ),
{
    if (handled_fs & !MASK_ACCESS_FS) != 0
        || (handled_net & !MASK_ACCESS_NET) != 0
        || (scoped & !MASK_SCOPE) != 0
        || (handled_permissions & !MASK_PERMISSIONS) != 0
        || (quiet_fs & !handled_fs) != 0
        || (quiet_net & !handled_net) != 0
        || (quiet_scoped & !scoped) != 0
    {
        return Err(EINVAL);
    }
    if handled_fs == 0 && handled_net == 0 && scoped == 0 && handled_permissions == 0 {
        return Err(ENOMSG);
    }
    Ok(())
}

pub fn validate_ruleset_masks(handled_fs: u64, handled_net: u64, scoped: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_fs_mask(handled_fs)
            && spec_valid_net_mask(handled_net)
            && spec_valid_scope_mask(scoped)
            && (handled_fs != 0u64 || handled_net != 0u64 || scoped != 0u64)
        ),
{
    proof {
        assert(
            (0u64 & !handled_fs) == 0u64
            && (0u64 & !handled_net) == 0u64
            && (0u64 & !scoped) == 0u64
            && (0u64 & !MASK_PERMISSIONS) == 0u64
        ) by (bit_vector);
    }
    validate_ruleset_masks_v12(handled_fs, handled_net, scoped, 0, 0, 0, 0)
}

pub fn validate_namespace_rule(
    handled_permissions: u64,
    permissions: u64,
    allowed_ns_types: u64,
    quiet_ns_types: u64,
) -> (res: Result<(u64, u64), i32>)
    ensures
        res.is_ok() <==> (
            permissions == LANDLOCK_PERMISSION_NAMESPACE_USE
            && (handled_permissions & LANDLOCK_PERMISSION_NAMESPACE_USE) != 0u64
            && (allowed_ns_types != 0u64 || quiet_ns_types != 0u64)
        ),
        res.is_ok() ==> (
            res.unwrap().0 == (allowed_ns_types & LANDLOCK_ALL_NS_TYPES)
            && res.unwrap().1 == (quiet_ns_types & LANDLOCK_ALL_NS_TYPES)
        ),
{
    if permissions != LANDLOCK_PERMISSION_NAMESPACE_USE
        || (handled_permissions & LANDLOCK_PERMISSION_NAMESPACE_USE) == 0
    {
        return Err(EINVAL);
    }
    if allowed_ns_types == 0 && quiet_ns_types == 0 {
        return Err(ENOMSG);
    }
    Ok((allowed_ns_types & LANDLOCK_ALL_NS_TYPES, quiet_ns_types & LANDLOCK_ALL_NS_TYPES))
}

pub fn validate_capability_rule(
    handled_permissions: u64,
    permissions: u64,
    allowed_caps: u64,
    quiet_caps: u64,
) -> (res: Result<(u64, u64), i32>)
    ensures
        res.is_ok() <==> (
            permissions == LANDLOCK_PERMISSION_CAPABILITY_USE
            && (handled_permissions & LANDLOCK_PERMISSION_CAPABILITY_USE) != 0u64
            && (allowed_caps != 0u64 || quiet_caps != 0u64)
        ),
        res.is_ok() ==> (
            res.unwrap().0 == (allowed_caps & LANDLOCK_ALL_CAPABILITIES)
            && res.unwrap().1 == (quiet_caps & LANDLOCK_ALL_CAPABILITIES)
        ),
{
    if permissions != LANDLOCK_PERMISSION_CAPABILITY_USE
        || (handled_permissions & LANDLOCK_PERMISSION_CAPABILITY_USE) == 0
    {
        return Err(EINVAL);
    }
    if allowed_caps == 0 && quiet_caps == 0 {
        return Err(ENOMSG);
    }
    Ok((allowed_caps & LANDLOCK_ALL_CAPABILITIES, quiet_caps & LANDLOCK_ALL_CAPABILITIES))
}

pub fn validate_path_beneath_rule(handled_fs: u64, allowed_access: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (allowed_access != 0u64 && (allowed_access & !handled_fs) == 0u64),
        res.is_ok() ==> (allowed_access & handled_fs) == allowed_access,
{
    if allowed_access == 0 {
        return Err(ENOMSG);
    }
    if (allowed_access & !handled_fs) != 0 {
        return Err(EINVAL);
    }
    proof {
        assert((allowed_access & handled_fs) == allowed_access) by (bit_vector)
            requires (allowed_access & !handled_fs) == 0u64;
    }
    Ok(())
}

pub fn validate_net_port_rule(handled_net: u64, allowed_access: u64, port: u64) -> (res: Result<u16, i32>)
    ensures
        res.is_ok() <==> (allowed_access != 0u64 && (allowed_access & !handled_net) == 0u64 && port <= 65535u64),
        res.is_ok() ==> (
            res.unwrap() as u64 == port
            && (allowed_access & handled_net) == allowed_access
        ),
{
    if allowed_access == 0 {
        return Err(ENOMSG);
    }
    if (allowed_access & !handled_net) != 0 || port > 65535 {
        return Err(EINVAL);
    }
    proof {
        assert((allowed_access & handled_net) == allowed_access) by (bit_vector)
            requires (allowed_access & !handled_net) == 0u64;
    }
    Ok(port as u16)
}

pub fn can_push_layer(current_depth: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> current_depth < MAX_LANDLOCK_LAYERS,
        res.is_ok() ==> (res.unwrap() == current_depth + 1 && res.unwrap() <= MAX_LANDLOCK_LAYERS),
        res.is_err() ==> res.unwrap_err() == E2BIG,
{
    if current_depth >= MAX_LANDLOCK_LAYERS {
        Err(E2BIG)
    } else {
        Ok(current_depth + 1)
    }
}

pub fn trimmed_slash_end(b: &[u8]) -> (end: usize)
    ensures
        end <= b@.len(),
        end == spec_trimmed_len(b@),
        end > 0 ==> b@[end - 1] != b'/',
{
    let mut end = b.len();
    proof {
        assert(b@.subrange(0, end as int) =~= b@);
    }
    while end > 0 && b[end - 1] == b'/'
        invariant
            end <= b@.len(),
            spec_trimmed_len(b@.subrange(0, end as int)) == spec_trimmed_len(b@),
        decreases end,
    {
        proof {
            let sub = b@.subrange(0, end as int);
            assert(sub.last() == b'/');
            assert(sub.drop_last() =~= b@.subrange(0, end - 1));
        }
        end -= 1;
    }
    proof {
        let sub = b@.subrange(0, end as int);
        if end == 0 {
            assert(sub.len() == 0);
        } else {
            assert(sub.last() != b'/');
        }
    }
    end
}

pub fn path_matches_bytes(rule: &[u8], target: &[u8]) -> (ok: bool)
    ensures
        ok == spec_path_matches_bytes(rule@, target@),
{
    if rule.len() == 1 && rule[0] == b'/' {
        return target.len() > 0 && target[0] == b'/';
    }
    let rl = trimmed_slash_end(rule);
    let tl = trimmed_slash_end(target);
    if tl < rl {
        return false;
    }
    let mut i: usize = 0;
    while i < rl
        invariant
            0 <= i <= rl <= tl <= target@.len(),
            rl <= rule@.len(),
            rl == spec_trimmed_len(rule@),
            tl == spec_trimmed_len(target@),
            !(rule@.len() == 1 && rule@[0] == b'/'),
            forall|j: int| 0 <= j < i ==> #[trigger] target@[j] == rule@[j],
        decreases rl - i,
    {
        if target[i] != rule[i] {
            proof {
                assert(target@[i as int] != rule@[i as int]);
                if spec_bytes_eq(target@, rule@, spec_trimmed_len(rule@)) {
                    assert(target@[i as int] == rule@[i as int]);
                }
            }
            return false;
        }
        i += 1;
    }
    if tl == rl {
        true
    } else {
        target[rl] == b'/'
    }
}

pub fn eval_net_layer_allowed(rules: &[(u16, u64)], port: u16) -> (allowed: u64)
    ensures
        allowed == spec_net_rules_allowed(rules@, port),
{
    let mut allowed: u64 = 0;
    let mut i: usize = 0;
    while i < rules.len()
        invariant
            0 <= i <= rules@.len(),
            allowed == spec_net_rules_allowed(rules@.subrange(0, i as int), port),
        decreases rules@.len() - i,
    {
        let (rule_port, rule_access) = rules[i];
        proof {
            let next_sub = rules@.subrange(0, (i + 1) as int);
            assert(next_sub.drop_last() =~= rules@.subrange(0, i as int));
            assert(next_sub.last() == rules@[i as int]);
        }
        if rule_port == port {
            allowed = allowed | rule_access;
        }
        i += 1;
    }
    proof {
        assert(rules@.subrange(0, rules@.len() as int) =~= rules@);
    }
    allowed
}

pub fn check_access_layer(handled: u64, rule_allowed: u64, access: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_layer_permits(handled, rule_allowed, access),
        res.is_ok() <==> ((access & !spec_layer_allowed(handled, rule_allowed)) == 0u64),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let req = access & handled;
    if req != 0 && (req & !rule_allowed) != 0 {
        proof {
            lemma_layer_permits_iff_effective(handled, rule_allowed, access);
            assert((access & handled & !rule_allowed) != 0u64) by (bit_vector)
                requires req == (access & handled), (req & !rule_allowed) != 0u64;
        }
        Err(EACCES)
    } else {
        proof {
            lemma_layer_permits_iff_effective(handled, rule_allowed, access);
            assert((access & handled & !rule_allowed) == 0u64) by (bit_vector)
                requires req == (access & handled), (req == 0u64) || ((req & !rule_allowed) == 0u64);
        }
        Ok(())
    }
}

pub fn check_layer_stack(masks: &[(u64, u64)], access: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_stack_permits(masks@, access),
        res.is_ok() <==> ((access & !spec_stack_allowed(masks@)) == 0u64),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let mut i: usize = 0;
    while i < masks.len()
        invariant
            0 <= i <= masks@.len(),
            forall|j: int| 0 <= j < i ==> spec_layer_permits(#[trigger] masks@[j].0, masks@[j].1, access),
        decreases masks@.len() - i,
    {
        let (handled, allowed) = masks[i];
        if check_access_layer(handled, allowed, access).is_err() {
            proof {
                assert(!spec_stack_permits(masks@, access));
                lemma_stack_permits_iff_allowed_mask(masks@, access);
            }
            return Err(EACCES);
        }
        i += 1;
    }
    proof {
        lemma_stack_permits_iff_allowed_mask(masks@, access);
    }
    Ok(())
}

pub fn check_scope_domains(scoped: u64, scope_bit: u64, target_domains: &[u64], domain_id: u64) -> (res: Result<(), i32>)
    ensures
        (scoped & scope_bit) == 0u64 ==> res.is_ok(),
        res.is_ok() <==> (
            (scoped & scope_bit) == 0u64
            || exists|i: int| 0 <= i < target_domains@.len() && target_domains@[i] == domain_id
        ),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if (scoped & scope_bit) == 0 {
        return Ok(());
    }
    let mut i: usize = 0;
    while i < target_domains.len()
        invariant
            0 <= i <= target_domains@.len(),
            forall|j: int| 0 <= j < i ==> target_domains@[j] != domain_id,
        decreases target_domains@.len() - i,
    {
        if target_domains[i] == domain_id {
            return Ok(());
        }
        i += 1;
    }
    Err(EPERM)
}

fn pop_segment(mut out: Vec<u8>) -> (res: Vec<u8>)
    requires
        out@.len() >= 1,
        out@[0] == b'/',
        forall|k: int| 0 <= k < out@.len() - 1 ==> !(#[trigger] out@[k] == b'/' && out@[k + 1] == b'/'),
    ensures
        res@.len() >= 1,
        res@[0] == b'/',
        res@.len() > 1 ==> res@[res@.len() - 1] != b'/',
        forall|k: int| 0 <= k < res@.len() - 1 ==> !(#[trigger] res@[k] == b'/' && res@[k + 1] == b'/'),
{
    while out.len() > 1
        invariant
            out@.len() >= 1,
            out@[0] == b'/',
            forall|k: int| 0 <= k < out@.len() - 1 ==> !(#[trigger] out@[k] == b'/' && out@[k + 1] == b'/'),
        decreases out@.len(),
    {
        let c = out[out.len() - 1];
        if c == b'/' {
            proof {
                if out@.len() > 2 {
                    let k = (out@.len() - 2) as int;
                    assert(out@[k + 1] == b'/');
                    assert(!(out@[k] == b'/' && out@[k + 1] == b'/'));
                    assert(out@[k] != b'/');
                }
            }
            out.pop();
            return out;
        }
        out.pop();
    }
    out
}

pub fn normalize_abs_bytes(b: &[u8]) -> (out: Vec<u8>)
    ensures
        out@.len() >= 1,
        out@[0] == b'/',
        out@.len() > 1 ==> out@[out@.len() - 1] != b'/',
        forall|k: int| 0 <= k < out@.len() - 1 ==> !(#[trigger] out@[k] == b'/' && out@[k + 1] == b'/'),
{
    let mut out: Vec<u8> = Vec::new();
    out.push(b'/');
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == b@.len(),
            out@.len() >= 1,
            out@[0] == b'/',
            out@.len() > 1 ==> out@[out@.len() - 1] != b'/',
            forall|k: int| 0 <= k < out@.len() - 1 ==> !(#[trigger] out@[k] == b'/' && out@[k + 1] == b'/'),
        decreases n - i,
    {
        let _iter_i = i;
        while i < n && b[i] == b'/'
            invariant
                _iter_i <= i <= n,
                n == b@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i >= n {
            break;
        }
        let start = i;
        while i < n && b[i] != b'/'
            invariant
                _iter_i <= start <= i <= n,
                n == b@.len(),
                forall|m: int| start as int <= m < i as int ==> #[trigger] b@[m] != b'/',
            decreases n - i,
        {
            i += 1;
        }
        proof {
            assert(_iter_i <= start && start < i);
        }
        let seg_len = i - start;
        if seg_len == 1 && b[start] == b'.' {
            // Skip "." segment
        } else if seg_len == 2 && b[start] == b'.' && b[start + 1] == b'.' {
            out = pop_segment(out);
        } else {
            if out.len() > 1 {
                out.push(b'/');
            }
            let mut j = start;
            while j < i
                invariant
                    start <= j <= i <= n,
                    start < i,
                    n == b@.len(),
                    forall|m: int| start as int <= m < i as int ==> #[trigger] b@[m] != b'/',
                    out@.len() >= 1,
                    out@[0] == b'/',
                    j == start ==> out@[out@.len() - 1] == b'/',
                    j > start ==> out@.len() > 1 && out@[out@.len() - 1] != b'/',
                    forall|k: int| 0 <= k < out@.len() - 1 ==> !(#[trigger] out@[k] == b'/' && out@[k + 1] == b'/'),
                decreases i - j,
            {
                out.push(b[j]);
                j += 1;
            }
        }
    }
    out
}

/// Landlock `domain_ptrace`: `parent` can trace `child` iff every domain layer
/// in `parent_ids` is also enforced (as a prefix) on `child_ids`.
pub fn is_domain_prefix(parent_ids: &[u64], child_ids: &[u64]) -> (ok: bool)
    ensures
        ok ==> parent_ids@.len() <= child_ids@.len(),
        ok <==> (
            parent_ids@.len() <= child_ids@.len()
            && forall|i: int| 0 <= i < parent_ids@.len() ==> #[trigger] parent_ids@[i] == child_ids@[i]
        ),
{
    if parent_ids.len() > child_ids.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < parent_ids.len()
        invariant
            0 <= i <= parent_ids@.len() <= child_ids@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] parent_ids@[j] == child_ids@[j],
        decreases parent_ids@.len() - i,
    {
        if parent_ids[i] != child_ids[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Device ioctls always allowed by Landlock ABI v5 (`is_masked_device_ioctl`).
pub fn is_safe_device_ioctl(cmd: u32) -> (safe: bool)
    ensures
        safe == spec_is_safe_device_ioctl(cmd),
{
    matches!(
        cmd,
        0x5450       // FIONCLEX
        | 0x5451     // FIOCLEX
        | 0x5421     // FIONBIO
        | 0x5452     // FIOASYNC
        | 0xC004_5877 // FIFREEZE
        | 0xC004_5878 // FITHAW
        | 0x8008_1272 // FIGETBSZ
        | 0xC020_660B // FS_IOC_FIEMAP
    )
}

pub fn eval_path_layer_allowed(rules: &[(Vec<u8>, u64)], target: &[u8]) -> (allowed: u64)
    ensures
        allowed == spec_path_rules_allowed(rules@, target@),
{
    let mut allowed: u64 = 0;
    let mut i: usize = 0;
    while i < rules.len()
        invariant
            0 <= i <= rules@.len(),
            allowed == spec_path_rules_allowed(rules@.subrange(0, i as int), target@),
        decreases rules@.len() - i,
    {
        let rule_access = rules[i].1;
        proof {
            let next_sub = rules@.subrange(0, (i + 1) as int);
            assert(next_sub.drop_last() =~= rules@.subrange(0, i as int));
            assert(next_sub.last() == rules@[i as int]);
        }
        if path_matches_bytes(rules[i].0.as_slice(), target) {
            allowed = allowed | rule_access;
        }
        i += 1;
    }
    proof {
        assert(rules@.subrange(0, rules@.len() as int) =~= rules@);
    }
    allowed
}

pub fn udp_access_mask(is_bind: bool) -> (access: u64)
    ensures
        is_bind ==> access == LANDLOCK_ACCESS_NET_BIND_UDP,
        !is_bind ==> access == LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP,
        spec_valid_net_mask(access),
{
    let access = if is_bind {
        LANDLOCK_ACCESS_NET_BIND_UDP
    } else {
        LANDLOCK_ACCESS_NET_CONNECT_SEND_UDP
    };
    proof {
        assert(((1u64 << 2u64) & !0xfu64) == 0u64 && ((1u64 << 3u64) & !0xfu64) == 0u64) by (bit_vector);
    }
    access
}

pub fn ioctl_required_access(is_device: bool, cmd: u32) -> (req: Option<u64>)
    ensures
        req.is_none() <==> (!is_device || spec_is_safe_device_ioctl(cmd)),
        req.is_some() ==> req.unwrap() == LANDLOCK_ACCESS_FS_IOCTL_DEV,
{
    if !is_device || is_safe_device_ioctl(cmd) {
        None
    } else {
        Some(LANDLOCK_ACCESS_FS_IOCTL_DEV)
    }
}

pub fn rename_access_masks(
    old_mode: u32,
    dst_existing_mode: Option<u32>,
    same_dir: bool,
) -> (masks: (bool, u64, u64, Option<u64>))
    ensures
        masks.0 == !same_dir,
        spec_valid_fs_mask(masks.1),
        spec_valid_fs_mask(masks.2),
        masks.3.is_some() ==> spec_valid_fs_mask(masks.3.unwrap()),
{
    let fmt = old_mode & vfs::S_IFMT;
    let rm_bit = if fmt == vfs::S_IFDIR {
        LANDLOCK_ACCESS_FS_REMOVE_DIR
    } else {
        LANDLOCK_ACCESS_FS_REMOVE_FILE
    };
    let mk_bit = if fmt == vfs::S_IFDIR {
        LANDLOCK_ACCESS_FS_MAKE_DIR
    } else if fmt == vfs::S_IFCHR {
        LANDLOCK_ACCESS_FS_MAKE_CHAR
    } else if fmt == vfs::S_IFBLK {
        LANDLOCK_ACCESS_FS_MAKE_BLOCK
    } else if fmt == vfs::S_IFIFO {
        LANDLOCK_ACCESS_FS_MAKE_FIFO
    } else if fmt == vfs::S_IFSOCK {
        LANDLOCK_ACCESS_FS_MAKE_SOCK
    } else if fmt == vfs::S_IFLNK {
        LANDLOCK_ACCESS_FS_MAKE_SYM
    } else {
        LANDLOCK_ACCESS_FS_MAKE_REG
    };
    let dst_rm = match dst_existing_mode {
        Some(dm) => {
            if (dm & vfs::S_IFMT) == vfs::S_IFDIR {
                Some(LANDLOCK_ACCESS_FS_REMOVE_DIR)
            } else {
                Some(LANDLOCK_ACCESS_FS_REMOVE_FILE)
            }
        }
        None => None,
    };
    proof {
        lemma_fs_and_net_constants_valid();
        assert(
            (((1u64 << 4u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 5u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 6u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 7u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 8u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 9u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 10u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 11u64) & !0x1_ffffu64) == 0u64)
            && (((1u64 << 12u64) & !0x1_ffffu64) == 0u64)
        ) by (bit_vector);
    }
    (!same_dir, rm_bit, mk_bit, dst_rm)
}

pub fn validate_restrict_self(
    ruleset_fd: i32,
    flags: u32,
    no_new_privs: bool,
    has_cap_sys_admin: bool,
) -> (res: Result<bool, i32>)
    ensures
        (flags & !MASK_RESTRICT_SELF_FLAGS) != 0u32 ==> res == Err::<bool, i32>(EINVAL),
        (ruleset_fd == -1i32 && (flags & !MASK_RESTRICT_SELF_FLAGS) == 0u32) ==> (
            ((flags & (LANDLOCK_RESTRICT_SELF_LOG_SUBDOMAINS_OFF | LANDLOCK_RESTRICT_SELF_TSYNC)) == 0u32)
                ==> res == Err::<bool, i32>(EBADF)
        ),
        (ruleset_fd != -1i32 && (flags & !MASK_RESTRICT_SELF_FLAGS) == 0u32 && !no_new_privs && !has_cap_sys_admin)
            ==> res == Err::<bool, i32>(EPERM),
        res.is_ok() ==> (res.unwrap() <==> ruleset_fd == -1i32),
{
    if (flags & !MASK_RESTRICT_SELF_FLAGS) != 0 {
        return Err(EINVAL);
    }
    if ruleset_fd == -1 {
        if (flags & (LANDLOCK_RESTRICT_SELF_LOG_SUBDOMAINS_OFF | LANDLOCK_RESTRICT_SELF_TSYNC)) == 0 {
            return Err(EBADF);
        }
        return Ok(true);
    }
    if !no_new_privs && !has_cap_sys_admin {
        return Err(EPERM);
    }
    Ok(false)
}

/// Live Landlock domain stack enforcing monotonic restriction across layers.
pub struct Landlock {
    pub layers: Vec<LandlockLayer>,
}

impl Landlock {
    pub fn new() -> (s: Self)
        ensures
            s.layers@.len() == 0,
    {
        Landlock { layers: Vec::new() }
    }

    pub fn restrict(&mut self, layer: LandlockLayer) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> old(self).layers@.len() < MAX_LANDLOCK_LAYERS,
            res.is_err() ==> (res.unwrap_err() == E2BIG && final(self).layers@ == old(self).layers@),
            res.is_ok() ==> (
                final(self).layers@ == old(self).layers@.push(layer)
                && (spec_layers_permits_mount(final(self).layers@)
                    ==> spec_layers_permits_mount(old(self).layers@))
            ),
    {
        let _ = can_push_layer(self.layers.len())?;
        proof {
            lemma_landlock_push_monotonic(self.layers@, layer, Seq::empty(), 0u64, 0u16, 0u64, Seq::empty());
        }
        self.layers.push(layer);
        Ok(())
    }

    pub fn check_access_norm(layers: &[LandlockLayer], norm_path: &[u8], access: u64) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> (access == 0u64 || spec_layers_permits_path(layers@, norm_path@, access)),
            res.is_ok() <==> (access == 0u64 || (access & !spec_layers_path_allowed(layers@, norm_path@)) == 0u64),
            res.is_err() ==> res.unwrap_err() == EACCES,
    {
        if access == 0 || layers.len() == 0 {
            proof {
                if layers@.len() == 0 {
                    assert(spec_layers_path_masks(layers@, norm_path@) =~= Seq::empty());
                    assert((access & !0xffff_ffff_ffff_ffffu64) == 0u64) by (bit_vector);
                } else {
                    lemma_stack_permits_iff_allowed_mask(spec_layers_path_masks(layers@, norm_path@), access);
                    let m = spec_layers_path_allowed(layers@, norm_path@);
                    assert((0u64 & !m) == 0u64) by (bit_vector);
                }
            }
            return Ok(());
        }
        let mut stack: Vec<(u64, u64)> = Vec::new();
        let mut i: usize = 0;
        while i < layers.len()
            invariant
                0 <= i <= layers@.len(),
                stack@ =~= spec_layers_path_masks(layers@.subrange(0, i as int), norm_path@),
            decreases layers@.len() - i,
        {
            let allowed = eval_path_layer_allowed(layers[i].path_rules.as_slice(), norm_path);
            proof {
                let next_sub = layers@.subrange(0, (i + 1) as int);
                assert(next_sub.drop_last() =~= layers@.subrange(0, i as int));
                assert(next_sub.last() == layers@[i as int]);
            }
            stack.push((layers[i].handled_fs, allowed));
            i += 1;
        }
        proof {
            assert(layers@.subrange(0, layers@.len() as int) =~= layers@);
            assert(stack@ =~= spec_layers_path_masks(layers@, norm_path@));
        }
        check_layer_stack(stack.as_slice(), access)
    }

    pub fn check_access(&self, path: &[u8], access: u64) -> (res: Result<(), i32>)
        ensures
            (access == 0u64 || self.layers@.len() == 0) ==> res.is_ok(),
            res.is_err() ==> res.unwrap_err() == EACCES,
    {
        if access == 0 || self.layers.len() == 0 {
            return Ok(());
        }
        let norm = normalize_abs_bytes(path);
        Self::check_access_norm(self.layers.as_slice(), norm.as_slice(), access)
    }

    pub fn first_denying_fs_domain(&self, path: &[u8], access: u64) -> (dom: u64) {
        let norm = normalize_abs_bytes(path);
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant 0 <= i <= self.layers@.len(),
            decreases self.layers@.len() - i,
        {
            if (access & self.layers[i].handled_fs) != 0 {
                let allowed = eval_path_layer_allowed(self.layers[i].path_rules.as_slice(), norm.as_slice());
                if check_access_layer(self.layers[i].handled_fs, allowed, access).is_err() {
                    return self.layers[i].domain_id;
                }
            }
            i += 1;
        }
        0
    }

    pub fn check_net(&self, port: u16, access: u64) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> (access == 0u64 || spec_layers_permits_net(self.layers@, port, access)),
            res.is_ok() <==> (access == 0u64 || (access & !spec_layers_net_allowed(self.layers@, port)) == 0u64),
            res.is_err() ==> res.unwrap_err() == EACCES,
    {
        if access == 0 || self.layers.len() == 0 {
            proof {
                if self.layers@.len() == 0 {
                    assert(spec_layers_net_masks(self.layers@, port) =~= Seq::empty());
                    assert((access & !0xffff_ffff_ffff_ffffu64) == 0u64) by (bit_vector);
                } else {
                    lemma_stack_permits_iff_allowed_mask(spec_layers_net_masks(self.layers@, port), access);
                    let nm = spec_layers_net_allowed(self.layers@, port);
                    assert((0u64 & !nm) == 0u64) by (bit_vector);
                }
            }
            return Ok(());
        }
        let mut stack: Vec<(u64, u64)> = Vec::new();
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant
                0 <= i <= self.layers@.len(),
                stack@ =~= spec_layers_net_masks(self.layers@.subrange(0, i as int), port),
            decreases self.layers@.len() - i,
        {
            let allowed = eval_net_layer_allowed(self.layers[i].net_rules.as_slice(), port);
            proof {
                let next_sub = self.layers@.subrange(0, (i + 1) as int);
                assert(next_sub.drop_last() =~= self.layers@.subrange(0, i as int));
                assert(next_sub.last() == self.layers@[i as int]);
            }
            stack.push((self.layers[i].handled_net, allowed));
            i += 1;
        }
        proof {
            assert(self.layers@.subrange(0, self.layers@.len() as int) =~= self.layers@);
            assert(stack@ =~= spec_layers_net_masks(self.layers@, port));
        }
        check_layer_stack(stack.as_slice(), access)
    }

    pub fn first_denying_net_domain(&self, port: u16, access: u64) -> (dom: u64) {
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant 0 <= i <= self.layers@.len(),
            decreases self.layers@.len() - i,
        {
            if (access & self.layers[i].handled_net) != 0 {
                let allowed = eval_net_layer_allowed(self.layers[i].net_rules.as_slice(), port);
                if check_access_layer(self.layers[i].handled_net, allowed, access).is_err() {
                    return self.layers[i].domain_id;
                }
            }
            i += 1;
        }
        0
    }

    pub fn check_scope(&self, scope_bit: u64, target_domains: &[u64]) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> spec_layers_permits_scope(self.layers@, scope_bit, target_domains@),
            res.is_err() ==> res.unwrap_err() == EPERM,
    {
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant
                0 <= i <= self.layers@.len(),
                forall|j: int| 0 <= j < i ==>
                    spec_scope_layer_permits((#[trigger] self.layers@[j]).scoped, scope_bit, target_domains@, self.layers@[j].domain_id),
            decreases self.layers@.len() - i,
        {
            proof { reveal(spec_scope_layer_permits); }
            if check_scope_domains(self.layers[i].scoped, scope_bit, target_domains, self.layers[i].domain_id).is_err() {
                return Err(EPERM);
            }
            i += 1;
        }
        Ok(())
    }

    pub fn first_denying_scope_domain(&self, scope_bit: u64, target_domains: &[u64]) -> (dom: u64) {
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant 0 <= i <= self.layers@.len(),
            decreases self.layers@.len() - i,
        {
            if check_scope_domains(self.layers[i].scoped, scope_bit, target_domains, self.layers[i].domain_id).is_err() {
                return self.layers[i].domain_id;
            }
            i += 1;
        }
        0
    }

    pub fn check_mount(&self) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> spec_layers_permits_mount(self.layers@),
            res.is_err() ==> res.unwrap_err() == EPERM,
    {
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant
                0 <= i <= self.layers@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.layers@[j]).handled_fs == 0u64,
            decreases self.layers@.len() - i,
        {
            if self.layers[i].handled_fs != 0 {
                return Err(EPERM);
            }
            i += 1;
        }
        Ok(())
    }

    pub fn first_denying_mount_layer(&self) -> (info: Option<(u64, u64)>) {
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant 0 <= i <= self.layers@.len(),
            decreases self.layers@.len() - i,
        {
            if self.layers[i].handled_fs != 0 {
                return Some((self.layers[i].domain_id, self.layers[i].handled_fs));
            }
            i += 1;
        }
        None
    }

    pub fn domain_ids(&self) -> (ids: Vec<u64>)
        ensures
            ids@ =~= spec_layers_domain_ids(self.layers@),
    {
        let mut ids: Vec<u64> = Vec::new();
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant
                0 <= i <= self.layers@.len(),
                ids@ =~= spec_layers_domain_ids(self.layers@.subrange(0, i as int)),
            decreases self.layers@.len() - i,
        {
            proof {
                let next_sub = self.layers@.subrange(0, (i + 1) as int);
                assert(next_sub.drop_last() =~= self.layers@.subrange(0, i as int));
                assert(next_sub.last() == self.layers@[i as int]);
            }
            ids.push(self.layers[i].domain_id);
            i += 1;
        }
        proof {
            assert(self.layers@.subrange(0, self.layers@.len() as int) =~= self.layers@);
        }
        ids
    }

    pub fn check_ptrace(&self, target_domains: &[u64]) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> (self.layers@.len() == 0 || spec_is_domain_prefix(spec_layers_domain_ids(self.layers@), target_domains@)),
            res.is_err() ==> res.unwrap_err() == EPERM,
    {
        if self.layers.len() == 0 {
            return Ok(());
        }
        let my_ids = self.domain_ids();
        if is_domain_prefix(my_ids.as_slice(), target_domains) {
            Ok(())
        } else {
            Err(EPERM)
        }
    }

    /// Linux 7.4 Landlock ABI v12: enforce namespace creation/entry rules across all layers.
    pub fn check_namespace(&self, ns_flags: u64) -> (res: Result<(), i32>)
        ensures
            ns_flags == 0u64 ==> res.is_ok(),
            res.is_ok() <==> (ns_flags == 0u64 || spec_layers_permits_ns(self.layers@, ns_flags)),
            res.is_err() ==> res.unwrap_err() == EPERM,
    {
        if ns_flags == 0 {
            return Ok(());
        }
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant
                0 <= i <= self.layers@.len(),
                ns_flags != 0u64,
                forall|j: int| 0 <= j < i ==>
                    spec_ns_layer_permits((#[trigger] self.layers@[j]).handled_permissions, self.layers@[j].allowed_ns_types, ns_flags),
            decreases self.layers@.len() - i,
        {
            let l = &self.layers[i];
            if (l.handled_permissions & LANDLOCK_PERMISSION_NAMESPACE_USE) != 0
                && (ns_flags & !l.allowed_ns_types) != 0
            {
                proof {
                    assert(!spec_ns_layer_permits(self.layers@[i as int].handled_permissions, self.layers@[i as int].allowed_ns_types, ns_flags));
                }
                return Err(EPERM);
            }
            i += 1;
        }
        Ok(())
    }

    pub fn first_denying_ns_layer(&self, ns_flags: u64) -> (info: Option<(u64, bool)>) {
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant 0 <= i <= self.layers@.len(),
            decreases self.layers@.len() - i,
        {
            let l = &self.layers[i];
            if (l.handled_permissions & LANDLOCK_PERMISSION_NAMESPACE_USE) != 0 {
                let denied = ns_flags & !l.allowed_ns_types;
                if denied != 0 {
                    let quiet = (denied & !l.quiet_ns_types) == 0;
                    return Some((l.domain_id, quiet));
                }
            }
            i += 1;
        }
        None
    }

    /// Linux 7.4 Landlock ABI v12: enforce capability rules across all layers.
    pub fn check_capability(&self, cap: u32) -> (res: Result<(), i32>)
        ensures
            cap >= 64u32 ==> res.is_ok(),
            cap < 64u32 ==> (res.is_ok() <==> spec_layers_permits_cap(self.layers@, 1u64 << (cap as u64))),
            res.is_err() ==> res.unwrap_err() == EPERM,
    {
        if cap >= 64 {
            return Ok(());
        }
        let bit = 1u64 << (cap as u64);
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant
                0 <= i <= self.layers@.len(),
                cap < 64u32,
                bit == (1u64 << (cap as u64)),
                forall|j: int| 0 <= j < i ==>
                    spec_cap_layer_permits((#[trigger] self.layers@[j]).handled_permissions, self.layers@[j].allowed_caps, bit),
            decreases self.layers@.len() - i,
        {
            let l = &self.layers[i];
            if (l.handled_permissions & LANDLOCK_PERMISSION_CAPABILITY_USE) != 0
                && (bit & !l.allowed_caps) != 0
            {
                proof {
                    assert(!spec_cap_layer_permits(self.layers@[i as int].handled_permissions, self.layers@[i as int].allowed_caps, bit));
                }
                return Err(EPERM);
            }
            i += 1;
        }
        Ok(())
    }

    pub fn first_denying_cap_layer(&self, cap: u32) -> (info: Option<(u64, bool)>) {
        if cap >= 64 {
            return None;
        }
        let bit = 1u64 << (cap as u64);
        let mut i: usize = 0;
        while i < self.layers.len()
            invariant 0 <= i <= self.layers@.len(),
            decreases self.layers@.len() - i,
        {
            let l = &self.layers[i];
            if (l.handled_permissions & LANDLOCK_PERMISSION_CAPABILITY_USE) != 0
                && (bit & !l.allowed_caps) != 0
            {
                let quiet = (bit & l.quiet_caps) != 0;
                return Some((l.domain_id, quiet));
            }
            i += 1;
        }
        None
    }
}

} // verus!
