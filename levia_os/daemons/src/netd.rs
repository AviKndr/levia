//! eBPF-native Android `netd` policy controller (`fwmark` + `UID_RANGE` FIB rules,
//! `BPF_MAP_TYPE_LPM_TRIE` CIDR tables, and `BPF_PROG_TYPE_CGROUP_SOCK_ADDR` hooks).

use crate::{sys_bpf, BpfInsn, BPF_PROG_LOAD};

pub const RTM_NEWROUTE: u16 = 24;
pub const RTM_NEWRULE: u16 = 32;
pub const NLM_F_REQUEST: u16 = 1;
pub const NLM_F_ACK: u16 = 4;
pub const NLM_F_EXCL: u16 = 0x200;
pub const NLM_F_CREATE: u16 = 0x400;

pub const AF_INET: u8 = 2;
pub const RT_SCOPE_UNIVERSE: u8 = 0;
pub const RTPROT_STATIC: u8 = 4;
pub const RTN_UNICAST: u8 = 1;
pub const FR_ACT_TO_TBL: u8 = 1;

pub const RTA_DST: u16 = 1;
pub const RTA_OIF: u16 = 4;
pub const RTA_GATEWAY: u16 = 5;
pub const RTA_PRIORITY: u16 = 6;
pub const RTA_TABLE: u16 = 15;

pub const FRA_PRIORITY: u16 = 6;
pub const FRA_FWMARK: u16 = 10;
pub const FRA_TABLE: u16 = 15;
pub const FRA_FWMASK: u16 = 16;
pub const FRA_UID_RANGE: u16 = 20;

pub const BPF_PROG_TYPE_CGROUP_SKB: u32 = 8;
pub const BPF_PROG_TYPE_CGROUP_SOCK_ADDR: u32 = 18;
pub const BPF_CGROUP_INET4_CONNECT: u32 = 10;

fn push_nlattr(buf: &mut Vec<u8>, attr_type: u16, data: &[u8]) {
    let nla_len = (4 + data.len()) as u16;
    buf.extend_from_slice(&nla_len.to_le_bytes());
    buf.extend_from_slice(&attr_type.to_le_bytes());
    buf.extend_from_slice(data);
    while (buf.len() & 3) != 0 {
        buf.push(0);
    }
}

fn finalize_nlmsg(ty: u16, flags: u16, seq: u32, payload: &[u8]) -> Vec<u8> {
    let total = (16 + payload.len()) as u32;
    let mut out = Vec::with_capacity(total as usize);
    out.extend_from_slice(&total.to_le_bytes());
    out.extend_from_slice(&ty.to_le_bytes());
    out.extend_from_slice(&flags.to_le_bytes());
    out.extend_from_slice(&seq.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(payload);
    out
}

/// Build an `RTM_NEWRULE` RTNetlink packet matching `(fwmark & fwmask)` -> `table`.
pub fn build_newrule_fwmark(
    seq: u32,
    priority: u32,
    fwmark: u32,
    fwmask: u32,
    table: u32,
) -> Vec<u8> {
    let mut body = vec![0u8; 12];
    body[0] = AF_INET;
    body[4] = if table < 256 { table as u8 } else { 252 };
    body[7] = FR_ACT_TO_TBL;
    push_nlattr(&mut body, FRA_PRIORITY, &priority.to_le_bytes());
    push_nlattr(&mut body, FRA_FWMARK, &fwmark.to_le_bytes());
    push_nlattr(&mut body, FRA_FWMASK, &fwmask.to_le_bytes());
    push_nlattr(&mut body, FRA_TABLE, &table.to_le_bytes());
    finalize_nlmsg(
        RTM_NEWRULE,
        NLM_F_REQUEST | NLM_F_ACK | NLM_F_CREATE | NLM_F_EXCL,
        seq,
        &body,
    )
}

/// Build an `RTM_NEWRULE` RTNetlink packet matching UID range `[uid_start, uid_end]` -> `table`.
pub fn build_newrule_uid_range(
    seq: u32,
    priority: u32,
    uid_start: u32,
    uid_end: u32,
    table: u32,
) -> Vec<u8> {
    let mut body = vec![0u8; 12];
    body[0] = AF_INET;
    body[4] = if table < 256 { table as u8 } else { 252 };
    body[7] = FR_ACT_TO_TBL;
    push_nlattr(&mut body, FRA_PRIORITY, &priority.to_le_bytes());
    let mut ur = [0u8; 8];
    ur[0..4].copy_from_slice(&uid_start.to_le_bytes());
    ur[4..8].copy_from_slice(&uid_end.to_le_bytes());
    push_nlattr(&mut body, FRA_UID_RANGE, &ur);
    push_nlattr(&mut body, FRA_TABLE, &table.to_le_bytes());
    finalize_nlmsg(
        RTM_NEWRULE,
        NLM_F_REQUEST | NLM_F_ACK | NLM_F_CREATE | NLM_F_EXCL,
        seq,
        &body,
    )
}

/// Build an `RTM_NEWROUTE` RTNetlink packet inserting an IPv4 route into an explicit FIB `table`.
pub fn build_newroute_table4(
    seq: u32,
    dst_be: [u8; 4],
    prefix: u8,
    gw_be: Option<[u8; 4]>,
    oif: u32,
    table: u32,
    metric: u32,
) -> Vec<u8> {
    let mut body = vec![0u8; 12];
    body[0] = AF_INET;
    body[1] = prefix;
    body[4] = if table < 256 { table as u8 } else { 252 };
    body[5] = RTPROT_STATIC;
    body[6] = RT_SCOPE_UNIVERSE;
    body[7] = RTN_UNICAST;
    push_nlattr(&mut body, RTA_TABLE, &table.to_le_bytes());
    if prefix > 0 {
        push_nlattr(&mut body, RTA_DST, &dst_be);
    }
    if let Some(gw) = gw_be {
        push_nlattr(&mut body, RTA_GATEWAY, &gw);
    }
    if oif != 0 {
        push_nlattr(&mut body, RTA_OIF, &oif.to_le_bytes());
    }
    if metric != 0 {
        push_nlattr(&mut body, RTA_PRIORITY, &metric.to_le_bytes());
    }
    finalize_nlmsg(
        RTM_NEWROUTE,
        NLM_F_REQUEST | NLM_F_ACK | NLM_F_CREATE,
        seq,
        &body,
    )
}

/// Wire key encoding for `BPF_MAP_TYPE_LPM_TRIE` IPv4 CIDR entries (`struct bpf_lpm_trie_key`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LpmIpv4Key {
    pub prefixlen: u32,
    pub addr: [u8; 4],
}

impl LpmIpv4Key {
    pub fn to_bytes(self) -> [u8; 8] {
        let mut b = [0u8; 8];
        b[0..4].copy_from_slice(&self.prefixlen.to_le_bytes());
        b[4..8].copy_from_slice(&self.addr);
        b
    }
}

/// Build an eBPF `CGROUP_SOCK_ADDR` program that rewrites IPv4 `user_port` if it matches
/// `match_port_nbo` -> `new_port_nbo`, simulating Android DNS proxy / transparent redirect.
pub fn build_cgroup_connect4_redirect_prog(match_port_nbo: u16, new_port_nbo: u16) -> Vec<BpfInsn> {
    vec![
        // r2 = *(u32 *)(r1 + 24)  (ctx->user_port)
        BpfInsn::new(0x61, 2, 1, 24, 0),
        // if r2 != match_port_nbo goto +1
        BpfInsn::new(0x55, 2, 0, 1, match_port_nbo as i32),
        // *(u32 *)(r1 + 24) = new_port_nbo
        BpfInsn::new(0x62, 1, 0, 24, new_port_nbo as i32),
        // r0 = 1; exit
        BpfInsn::new(0xb7, 0, 0, 0, 1),
        BpfInsn::new(0x95, 0, 0, 0, 0),
    ]
}

/// Attempt to load the default eBPF connect4 hook via `sys_bpf` (returns fd on Levia/Linux).
pub fn load_connect4_redirect_prog(match_port_host: u16, new_port_host: u16) -> std::io::Result<i32> {
    let insns = build_cgroup_connect4_redirect_prog(
        match_port_host.to_be(),
        new_port_host.to_be(),
    );
    let license = b"GPL\0";
    let mut attr = [0u8; 144];
    attr[0..4].copy_from_slice(&BPF_PROG_TYPE_CGROUP_SOCK_ADDR.to_le_bytes());
    attr[4..8].copy_from_slice(&(insns.len() as u32).to_le_bytes());
    attr[8..16].copy_from_slice(&(insns.as_ptr() as u64).to_le_bytes());
    attr[16..24].copy_from_slice(&(license.as_ptr() as u64).to_le_bytes());
    attr[68..72].copy_from_slice(&BPF_CGROUP_INET4_CONNECT.to_le_bytes());
    sys_bpf(BPF_PROG_LOAD, &mut attr).map(|fd| fd as i32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_netd_rules_routes_and_lpm() {
        let r = build_newrule_fwmark(1, 10500, 0x100, 0xfff, 100);
        assert!(r.len() >= 28);
        assert_eq!(u32::from_le_bytes(r[0..4].try_into().unwrap()) as usize, r.len());
        assert_eq!(u16::from_le_bytes(r[4..6].try_into().unwrap()), RTM_NEWRULE);

        let ur = build_newrule_uid_range(2, 11000, 10000, 19999, 101);
        assert_eq!(u16::from_le_bytes(ur[4..6].try_into().unwrap()), RTM_NEWRULE);

        let rt = build_newroute_table4(3, [10, 10, 0, 0], 16, None, 3, 100, 10);
        assert_eq!(u16::from_le_bytes(rt[4..6].try_into().unwrap()), RTM_NEWROUTE);

        let lk = LpmIpv4Key { prefixlen: 24, addr: [10, 20, 30, 0] }.to_bytes();
        assert_eq!(&lk[0..4], &24u32.to_le_bytes());
        assert_eq!(&lk[4..8], &[10, 20, 30, 0]);

        let prog = build_cgroup_connect4_redirect_prog(53u16.to_be(), 5353u16.to_be());
        assert_eq!(prog.len(), 5);
    }
}
