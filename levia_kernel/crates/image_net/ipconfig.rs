// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Sans-IO kernel IP autoconfiguration (`net/ipv4/ipconfig.c`):
//! `ip=`/`nfsaddrs=`/`dhcpclass=`/`carrier_timeout=` cmdline parsing, static
//! classful validation, BOOTP/DHCP packet synthesis, strict reply parsing,
//! and `/proc/net/pnp` + `/proc/net/ipconfig/ntp_servers` formatting.
extern crate alloc;

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::iface::eq_bytes;

verus! {

pub const IP_MODE_OFF: u8 = 0;
pub const IP_MODE_NONE: u8 = 1;
pub const IP_MODE_STATIC: u8 = 2;
pub const IP_MODE_BOOTP: u8 = 3;
pub const IP_MODE_DHCP: u8 = 4;
pub const IP_MODE_RARP: u8 = 5;
pub const IP_MODE_BOTH: u8 = 6;
pub const IP_MODE_ANY: u8 = 7;

pub const DHCPDISCOVER: u8 = 1;
pub const DHCPOFFER: u8 = 2;
pub const DHCPREQUEST: u8 = 3;
pub const DHCPDECLINE: u8 = 4;
pub const DHCPACK: u8 = 5;
pub const DHCPNAK: u8 = 6;

pub const DHCP_MAGIC: u32 = 0x6382_5363;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IpConfigCmd {
    pub has_ip: bool,
    pub mode: u8,
    pub myaddr: u32,
    pub servaddr: u32,
    pub gateway: u32,
    pub netmask: u32,
    pub hostname: [u8; 64],
    pub hostname_len: usize,
    pub domain: [u8; 64],
    pub domain_len: usize,
    pub dev_name: [u8; 16],
    pub dev_len: usize,
    pub dns0: u32,
    pub dns1: u32,
    pub ntp0: u32,
    pub client_id_type: u8,
    pub client_id: [u8; 64],
    pub client_id_len: usize,
    pub vendor_class: [u8; 252],
    pub vendor_class_len: usize,
    pub vendor_truncated: bool,
    pub carrier_timeout_sec: u32,
    pub carrier_timeout_valid: bool,
    pub has_unknown_ip_err: bool,
}

impl IpConfigCmd {
    pub fn empty() -> (out: Self)
        ensures
            out.hostname_len == 0,
            out.domain_len == 0,
            out.dev_len == 0,
            out.client_id_len == 0,
            out.vendor_class_len == 0,
    {
        IpConfigCmd {
            has_ip: false,
            mode: IP_MODE_OFF,
            myaddr: 0,
            servaddr: 0,
            gateway: 0,
            netmask: 0,
            hostname: [0u8; 64],
            hostname_len: 0,
            domain: [0u8; 64],
            domain_len: 0,
            dev_name: [0u8; 16],
            dev_len: 0,
            dns0: 0,
            dns1: 0,
            ntp0: 0,
            client_id_type: 0,
            client_id: [0u8; 64],
            client_id_len: 0,
            vendor_class: [0u8; 252],
            vendor_class_len: 0,
            vendor_truncated: false,
            carrier_timeout_sec: 0,
            carrier_timeout_valid: false,
            has_unknown_ip_err: false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DhcpReply {
    pub msg_type: u8,
    pub yiaddr: u32,
    pub siaddr: u32,
    pub giaddr: u32,
    pub subnet_mask: u32,
    pub router: u32,
    pub dns0: u32,
    pub dns1: u32,
    pub ntp0: u32,
    pub mtu: u16,
    pub server_id: u32,
    pub hostname: [u8; 64],
    pub hostname_len: usize,
    pub domain: [u8; 64],
    pub domain_len: usize,
    pub nis_domain: [u8; 64],
    pub nis_len: usize,
    pub root_path: [u8; 128],
    pub root_path_len: usize,
    pub bootfile: [u8; 128],
    pub bootfile_len: usize,
}

impl DhcpReply {
    pub fn empty() -> (out: Self) {
        DhcpReply {
            msg_type: 0,
            yiaddr: 0,
            siaddr: 0,
            giaddr: 0,
            subnet_mask: 0,
            router: 0,
            dns0: 0,
            dns1: 0,
            ntp0: 0,
            mtu: 0,
            server_id: 0,
            hostname: [0u8; 64],
            hostname_len: 0,
            domain: [0u8; 64],
            domain_len: 0,
            nis_domain: [0u8; 64],
            nis_len: 0,
            root_path: [0u8; 128],
            root_path_len: 0,
            bootfile: [0u8; 128],
            bootfile_len: 0,
        }
    }
}

pub fn parse_ipv4_bytes(b: &[u8]) -> Option<u32> {
    if b.is_empty() {
        return None;
    }
    let mut octs = [0u32; 4];
    let mut part: usize = 0;
    let mut cur: u32 = 0;
    let mut digits: usize = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
            digits <= i,
            part < 4,
            cur <= 255,
        decreases b@.len() - i,
    {
        let ch = b[i];
        if ch >= b'0' && ch <= b'9' {
            cur = cur * 10u32 + ((ch - b'0') as u32);
            if cur > 255u32 {
                return None;
            }
            digits += 1;
        } else if ch == b'.' {
            if digits == 0 || part >= 3 {
                return None;
            }
            octs[part] = cur;
            part += 1;
            cur = 0;
            digits = 0;
        } else {
            return None;
        }
        i += 1;
    }
    if digits == 0 || part != 3 {
        return None;
    }
    octs[3] = cur;
    Some((octs[0] << 24u32) | (octs[1] << 16u32) | (octs[2] << 8u32) | octs[3])
}

pub fn parse_u32_bytes(b: &[u8]) -> Option<u32> {
    if b.is_empty() {
        return None;
    }
    let mut v: u64 = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
            v <= u32::MAX as u64,
        decreases b@.len() - i,
    {
        let ch = b[i];
        if ch < b'0' || ch > b'9' {
            return None;
        }
        v = v * 10u64 + ((ch - b'0') as u64);
        if v > (u32::MAX as u64) {
            return None;
        }
        i += 1;
    }
    #[verifier::truncate]
    let out = v as u32;
    Some(out)
}

/// Classful netmask guess matching Linux `ic_defaults()` + `IN_CLASSA/B/C`:
/// returns `None` for invalid/class D (`224..239.*`)/class E (`240..255.*`)/`0.x`/`127.x`.
pub fn guess_classful_netmask(ip: u32) -> (res: Option<u32>)
    ensures
        ip >> 24u32 == 0u32 ==> res.is_none(),
        ip >> 24u32 == 127u32 ==> res.is_none(),
        (ip >> 28u32) >= 0xeu32 ==> res.is_none(),
{
    let hi = ip >> 24u32;
    proof {
        assert((ip >> 28u32) >= 0xeu32 ==> (ip >> 24u32) >= 224u32) by (bit_vector);
    }
    if hi == 0u32 || hi == 127u32 || hi >= 224u32 {
        None
    } else if hi < 128u32 {
        Some(0xff00_0000u32)
    } else if hi < 192u32 {
        Some(0xffff_0000u32)
    } else {
        Some(0xffff_ff00u32)
    }
}

pub fn is_contiguous_netmask(m: u32) -> bool {
    if m == 0u32 {
        return true;
    }
    let inv = !m;
    (inv & (inv.wrapping_add(1u32))) == 0u32
}

pub fn netmask_to_prefix(m: u32) -> (p: u8)
    ensures
        p <= 32,
{
    let mut cnt: u8 = 0;
    let mut k: u32 = 0;
    while k < 32
        invariant
            k <= 32,
            cnt <= k,
        decreases 32u32 - k,
    {
        if (m & (0x8000_0000u32 >> k)) != 0u32 {
            cnt += 1;
        } else {
            break;
        }
        k += 1;
    }
    cnt
}

/// Validates static IP configuration (`ip`, `netmask`, `gateway`).
/// Returns `0` if valid (with effective netmask in `out.0`), or negative errno (`-EINVAL`/`-EADDRNOTAVAIL`).
pub fn validate_static_ipcfg(ip: u32, netmask_in: u32, gw: u32) -> (i32, u32) {
    let Some(guessed) = guess_classful_netmask(ip) else {
        return (-22i32, 0u32);
    };
    let netmask = if netmask_in == 0u32 {
        guessed
    } else {
        if !is_contiguous_netmask(netmask_in) || netmask_in == 0xffff_ffffu32 {
            return (-22i32, 0u32);
        }
        netmask_in
    };
    let host_mask = !netmask;
    if host_mask > 1u32 {
        let host = ip & host_mask;
        if host == 0u32 || host == host_mask {
            return (-22i32, 0u32);
        }
    }
    if gw != 0u32 {
        if (gw & netmask) != (ip & netmask) {
            return (-22i32, 0u32);
        }
        if host_mask > 1u32 {
            let gwh = gw & host_mask;
            if gwh == 0u32 || gwh == host_mask {
                return (-22i32, 0u32);
            }
        }
    }
    (0i32, netmask)
}

fn copy_bounded(dst: &mut [u8], src: &[u8]) -> (n: usize)
    ensures
        n <= old(dst)@.len() && n <= src@.len(),
        final(dst)@.len() == old(dst)@.len(),
{
    let n = if src.len() < dst.len() { src.len() } else { dst.len() };
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n <= dst@.len(),
            n <= src@.len(),
            dst@.len() == old(dst)@.len(),
        decreases n - i,
    {
        dst[i] = src[i];
        i += 1;
    }
    n
}

fn starts_with_bytes(hay: &[u8], prefix: &[u8]) -> (ok: bool)
    ensures
        ok ==> hay@.len() >= prefix@.len(),
{
    if hay.len() < prefix.len() {
        return false;
    }
    eq_bytes(&hay[..prefix.len()], prefix)
}

fn find_byte(s: &[u8], start: usize, ch: u8) -> (pos: Option<usize>)
    requires
        start <= s@.len(),
    ensures
        pos.is_some() ==> start <= pos.unwrap() < s@.len(),
{
    let mut i = start;
    while i < s.len()
        invariant
            start <= i <= s@.len(),
        decreases s@.len() - i,
    {
        if s[i] == ch {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn parse_autoconf_token(tok: &[u8], cmd: &mut IpConfigCmd) {
    if tok.is_empty() {
        return;
    }
    if eq_bytes(tok, b"off") {
        cmd.mode = IP_MODE_OFF;
    } else if eq_bytes(tok, b"none") {
        cmd.mode = IP_MODE_NONE;
    } else if eq_bytes(tok, b"on") || eq_bytes(tok, b"any") {
        cmd.mode = IP_MODE_ANY;
    } else if eq_bytes(tok, b"bootp") {
        cmd.mode = IP_MODE_BOOTP;
    } else if eq_bytes(tok, b"rarp") {
        cmd.mode = IP_MODE_RARP;
    } else if eq_bytes(tok, b"both") {
        cmd.mode = IP_MODE_BOTH;
    } else if eq_bytes(tok, b"dhcp") {
        cmd.mode = IP_MODE_DHCP;
    } else if starts_with_bytes(tok, b"dhcp,") {
        cmd.mode = IP_MODE_DHCP;
        let rest = &tok[5..];
        let (tpart, idpart) = match find_byte(rest, 0, b',') {
            Some(cpos) if cpos < rest.len() && cpos < usize::MAX => (&rest[..cpos], &rest[cpos + 1..]),
            _ => (rest, &rest[rest.len()..]),
        };
        if let Some(ty) = parse_u32_bytes(tpart) {
            if ty <= 255u32 {
                #[verifier::truncate]
                let t8 = ty as u8;
                cmd.client_id_type = t8;
                if !idpart.is_empty() {
                    cmd.client_id_len = copy_bounded(&mut cmd.client_id, idpart);
                }
            }
        }
    } else {
        cmd.has_unknown_ip_err = true;
    }
}

fn apply_ip_param(val: &[u8], cmd: &mut IpConfigCmd) {
    cmd.has_ip = true;
    cmd.has_unknown_ip_err = false;
    if val.is_empty() {
        cmd.mode = IP_MODE_OFF;
        return;
    }
    if let Some(ip) = parse_ipv4_bytes(val) {
        cmd.myaddr = ip;
        cmd.mode = IP_MODE_NONE;
        return;
    }
    // Check if there is at least one ':' (colon-delimited format).
    if find_byte(val, 0, b':').is_none() {
        parse_autoconf_token(val, cmd);
        return;
    }
    // Split on ':' into up to 10 fields:
    // 0:myaddr, 1:servaddr, 2:gateway, 3:netmask, 4:hostname[.domain], 5:dev, 6:autoconf, 7:dns0, 8:dns1, 9:ntp0
    let mut fidx: usize = 0;
    let mut start: usize = 0;
    let n = val.len();
    while fidx < 10 && start <= n
        invariant
            fidx <= 10,
            start <= n == val@.len(),
        decreases 10usize - fidx, n - start + 1,
    {
        let end = match find_byte(val, start, b':') {
            Some(p) => p,
            None => n,
        };
        let f = &val[start..end];
        if !f.is_empty() {
            if fidx == 0 {
                if let Some(a) = parse_ipv4_bytes(f) { cmd.myaddr = a; }
            } else if fidx == 1 {
                if let Some(a) = parse_ipv4_bytes(f) { cmd.servaddr = a; }
            } else if fidx == 2 {
                if let Some(a) = parse_ipv4_bytes(f) { cmd.gateway = a; }
            } else if fidx == 3 {
                if let Some(a) = parse_ipv4_bytes(f) { cmd.netmask = a; }
            } else if fidx == 4 {
                match find_byte(f, 0, b'.') {
                    Some(dp) => {
                        cmd.hostname_len = copy_bounded(&mut cmd.hostname, &f[..dp]);
                        cmd.domain_len = copy_bounded(&mut cmd.domain, &f[dp + 1..]);
                    }
                    None => {
                        cmd.hostname_len = copy_bounded(&mut cmd.hostname, f);
                    }
                }
            } else if fidx == 5 {
                cmd.dev_len = copy_bounded(&mut cmd.dev_name, f);
            } else if fidx == 6 {
                parse_autoconf_token(f, cmd);
            } else if fidx == 7 {
                if let Some(a) = parse_ipv4_bytes(f) { cmd.dns0 = a; }
            } else if fidx == 8 {
                if let Some(a) = parse_ipv4_bytes(f) { cmd.dns1 = a; }
            } else if fidx == 9 {
                if let Some(a) = parse_ipv4_bytes(f) { cmd.ntp0 = a; }
            }
        }
        if end == n {
            break;
        }
        start = end + 1;
        fidx += 1;
    }
    if cmd.mode == IP_MODE_OFF && cmd.myaddr != 0u32 {
        cmd.mode = IP_MODE_STATIC;
    } else if cmd.mode == IP_MODE_NONE && cmd.myaddr == 0u32 {
        // Explicit `::::::none` leaves mode = IP_MODE_NONE.
    }
}

pub fn parse_ipconfig_cmdline(cmdline: &[u8]) -> IpConfigCmd {
    let mut cmd = IpConfigCmd::empty();
    let n = cmdline.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n == cmdline@.len(),
        decreases n - i,
    {
        let old_i = i;
        while i < n && (cmdline[i] == b' ' || cmdline[i] == b'\t' || cmdline[i] == b'\n')
            invariant old_i <= i <= n == cmdline@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i >= n {
            break;
        }
        let s = i;
        while i < n && cmdline[i] != b' ' && cmdline[i] != b'\t' && cmdline[i] != b'\n'
            invariant old_i <= s <= i <= n == cmdline@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i == old_i {
            i += 1;
            continue;
        }
        let tok = &cmdline[s..i];
        if starts_with_bytes(tok, b"ip=") {
            apply_ip_param(&tok[3..], &mut cmd);
        } else if starts_with_bytes(tok, b"nfsaddrs=") {
            apply_ip_param(&tok[9..], &mut cmd);
        } else if starts_with_bytes(tok, b"dhcpclass=") {
            let v = &tok[10..];
            if v.len() > 252 {
                cmd.vendor_truncated = true;
            }
            cmd.vendor_class_len = copy_bounded(&mut cmd.vendor_class, v);
        } else if starts_with_bytes(tok, b"carrier_timeout=") {
            if let Some(secs) = parse_u32_bytes(&tok[16..]) {
                cmd.carrier_timeout_sec = secs;
                cmd.carrier_timeout_valid = true;
            } else {
                cmd.carrier_timeout_valid = false;
            }
        }
    }
    cmd
}

pub fn craft_bootp_dhcp_packet(
    dhcp_msg_type: u8,
    xid: u32,
    mac: &[u8],
    ciaddr: u32,
    req_ip: u32,
    server_id: u32,
    vendor_class: &[u8],
    client_id_type: u8,
    client_id: &[u8],
    secs: u16,
    mtu: u32,
) -> Vec<u8> {
    let mut pkt = Vec::new();
    let mut k: usize = 0;
    while k < 236usize
        invariant pkt@.len() == k && k <= 236usize,
        decreases 236usize - k,
    {
        pkt.push(0u8);
        k += 1;
    }
    pkt[0] = 1u8; // BOOTREQUEST
    pkt[1] = 1u8; // Ethernet
    pkt[2] = 6u8; // hlen
    pkt[3] = 0u8; // hops
    #[verifier::truncate] let x0 = ((xid >> 24u32) & 0xffu32) as u8;
    #[verifier::truncate] let x1 = ((xid >> 16u32) & 0xffu32) as u8;
    #[verifier::truncate] let x2 = ((xid >> 8u32) & 0xffu32) as u8;
    #[verifier::truncate] let x3 = (xid & 0xffu32) as u8;
    pkt[4] = x0; pkt[5] = x1; pkt[6] = x2; pkt[7] = x3;
    #[verifier::truncate] let s0 = (secs >> 8u16) as u8;
    #[verifier::truncate] let s1 = (secs & 0xffu16) as u8;
    pkt[8] = s0; pkt[9] = s1;
    // flags: 0x0000 (unicast capable)
    #[verifier::truncate] let c0 = ((ciaddr >> 24u32) & 0xffu32) as u8;
    #[verifier::truncate] let c1 = ((ciaddr >> 16u32) & 0xffu32) as u8;
    #[verifier::truncate] let c2 = ((ciaddr >> 8u32) & 0xffu32) as u8;
    #[verifier::truncate] let c3 = (ciaddr & 0xffu32) as u8;
    pkt[12] = c0; pkt[13] = c1; pkt[14] = c2; pkt[15] = c3;
    let mlen = if mac.len() < 6 { mac.len() } else { 6usize };
    let mut mi: usize = 0;
    while mi < mlen
        invariant
            mi <= mlen <= 6usize,
            mlen <= mac@.len(),
            pkt@.len() == 236usize,
        decreases mlen - mi,
    {
        pkt[28 + mi] = mac[mi];
        mi += 1;
    }
    // RFC 2131 / BOOTP magic cookie 99.130.83.99
    pkt.push(99u8); pkt.push(130u8); pkt.push(83u8); pkt.push(99u8);
    if dhcp_msg_type != 0u8 {
        pkt.push(53u8); pkt.push(1u8); pkt.push(dhcp_msg_type);
        if dhcp_msg_type == DHCPREQUEST && req_ip != 0u32 {
            pkt.push(50u8); pkt.push(4u8);
            #[verifier::truncate] let r0 = ((req_ip >> 24u32) & 0xffu32) as u8;
            #[verifier::truncate] let r1 = ((req_ip >> 16u32) & 0xffu32) as u8;
            #[verifier::truncate] let r2 = ((req_ip >> 8u32) & 0xffu32) as u8;
            #[verifier::truncate] let r3 = (req_ip & 0xffu32) as u8;
            pkt.push(r0); pkt.push(r1); pkt.push(r2); pkt.push(r3);
        }
        if dhcp_msg_type == DHCPREQUEST && server_id != 0u32 {
            pkt.push(54u8); pkt.push(4u8);
            #[verifier::truncate] let sv0 = ((server_id >> 24u32) & 0xffu32) as u8;
            #[verifier::truncate] let sv1 = ((server_id >> 16u32) & 0xffu32) as u8;
            #[verifier::truncate] let sv2 = ((server_id >> 8u32) & 0xffu32) as u8;
            #[verifier::truncate] let sv3 = (server_id & 0xffu32) as u8;
            pkt.push(sv0); pkt.push(sv1); pkt.push(sv2); pkt.push(sv3);
        }
        if mtu >= 576u32 && mtu <= 65535u32 {
            pkt.push(57u8); pkt.push(2u8);
            #[verifier::truncate] let m0 = ((mtu >> 8u32) & 0xffu32) as u8;
            #[verifier::truncate] let m1 = (mtu & 0xffu32) as u8;
            pkt.push(m0); pkt.push(m1);
        }
        if !vendor_class.is_empty() && vendor_class.len() <= 252 {
            pkt.push(60u8);
            #[verifier::truncate] let vlen = vendor_class.len() as u8;
            pkt.push(vlen);
            let mut vi: usize = 0;
            while vi < vendor_class.len()
                invariant vi <= vendor_class@.len(),
                decreases vendor_class@.len() - vi,
            {
                pkt.push(vendor_class[vi]);
                vi += 1;
            }
        }
        if client_id_type != 0u8 && client_id.len() <= 63 {
            pkt.push(61u8);
            #[verifier::truncate] let clen = (1 + client_id.len()) as u8;
            pkt.push(clen);
            pkt.push(client_id_type);
            let mut ci: usize = 0;
            while ci < client_id.len()
                invariant ci <= client_id@.len(),
                decreases client_id@.len() - ci,
            {
                pkt.push(client_id[ci]);
                ci += 1;
            }
        }
    }
    // Parameter request list (option 55) matching Linux ic_dhcp_init_options
    pkt.push(55u8);
    pkt.push(10u8);
    pkt.push(1u8); pkt.push(3u8); pkt.push(6u8); pkt.push(12u8); pkt.push(15u8);
    pkt.push(17u8); pkt.push(26u8); pkt.push(28u8); pkt.push(40u8); pkt.push(42u8);
    pkt.push(255u8);
    let mut rem_pad: usize = if pkt.len() < 300usize { 300usize - pkt.len() } else { 0usize };
    while rem_pad > 0usize
        invariant rem_pad <= 300usize,
        decreases rem_pad,
    {
        pkt.push(0u8);
        rem_pad -= 1;
    }
    pkt
}

fn be32_at(b: &[u8], off: usize) -> u32
    requires off + 4 <= b@.len(),
{
    ((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32)
}

fn be16_at(b: &[u8], off: usize) -> u16
    requires off + 2 <= b@.len(),
{
    ((b[off] as u16) << 8u16) | (b[off + 1] as u16)
}

fn copy_cstr_field(dst: &mut [u8], src: &[u8]) -> (n: usize)
    ensures
        n <= old(dst)@.len() && n <= src@.len(),
        final(dst)@.len() == old(dst)@.len(),
{
    let mut len: usize = 0;
    while len < src.len() && len < dst.len() && src[len] != 0u8
        invariant
            len <= dst@.len(),
            len <= src@.len(),
        decreases src@.len() - len,
    {
        len += 1;
    }
    copy_bounded(dst, &src[..len])
}

pub fn parse_bootp_dhcp_reply(pkt: &[u8], expected_xid: u32, mac: &[u8]) -> Option<DhcpReply> {
    if pkt.len() < 240usize || mac.len() < 6usize {
        return None;
    }
    if pkt[0] != 2u8 || pkt[1] != 1u8 || pkt[2] != 6u8 {
        return None;
    }
    let xid = be32_at(pkt, 4);
    if xid != expected_xid {
        return None;
    }
    let mut mi: usize = 0;
    while mi < 6usize
        invariant mi <= 6usize, pkt@.len() >= 240usize, mac@.len() >= 6usize,
        decreases 6usize - mi,
    {
        if pkt[28 + mi] != mac[mi] {
            return None;
        }
        mi += 1;
    }
    let cookie = be32_at(pkt, 236);
    if cookie != DHCP_MAGIC {
        return None;
    }
    let mut rep = DhcpReply::empty();
    rep.yiaddr = be32_at(pkt, 16);
    rep.siaddr = be32_at(pkt, 20);
    rep.giaddr = be32_at(pkt, 24);
    rep.bootfile_len = copy_cstr_field(&mut rep.bootfile, &pkt[108..236]);
    let mut o: usize = 240;
    let n = pkt.len();
    while o < n
        invariant o <= n == pkt@.len(),
        decreases n - o,
    {
        let code = pkt[o];
        if code == 0u8 {
            o += 1;
            continue;
        }
        if code == 255u8 {
            break;
        }
        if n - o < 2usize {
            break;
        }
        let olen = pkt[o + 1] as usize;
        if olen > n - (o + 2usize) {
            break;
        }
        let d = &pkt[o + 2usize..o + 2usize + olen];
        if code == 53u8 && d.len() >= 1usize {
            rep.msg_type = d[0];
        } else if code == 1u8 && d.len() >= 4usize {
            rep.subnet_mask = be32_at(d, 0);
        } else if code == 3u8 && d.len() >= 4usize {
            rep.router = be32_at(d, 0);
        } else if code == 6u8 && d.len() >= 4usize {
            rep.dns0 = be32_at(d, 0);
            if d.len() >= 8usize {
                rep.dns1 = be32_at(d, 4);
            }
        } else if code == 12u8 && !d.is_empty() {
            rep.hostname_len = copy_cstr_field(&mut rep.hostname, d);
        } else if code == 15u8 && !d.is_empty() {
            rep.domain_len = copy_cstr_field(&mut rep.domain, d);
        } else if code == 17u8 && !d.is_empty() {
            rep.root_path_len = copy_cstr_field(&mut rep.root_path, d);
        } else if code == 26u8 && d.len() >= 2usize {
            rep.mtu = be16_at(d, 0);
        } else if code == 40u8 && !d.is_empty() {
            rep.nis_len = copy_cstr_field(&mut rep.nis_domain, d);
        } else if code == 42u8 && d.len() >= 4usize {
            rep.ntp0 = be32_at(d, 0);
        } else if code == 54u8 && d.len() >= 4usize {
            rep.server_id = be32_at(d, 0);
        } else if code == 67u8 && !d.is_empty() {
            rep.bootfile_len = copy_cstr_field(&mut rep.bootfile, d);
        }
        o = o + 2usize + olen;
    }
    Some(rep)
}

fn push_ascii(out: &mut Vec<u8>, s: &[u8]) {
    let mut i: usize = 0;
    while i < s.len()
        invariant i <= s@.len(),
        decreases s@.len() - i,
    {
        out.push(s[i]);
        i += 1;
    }
}

fn push_u8_dec(out: &mut Vec<u8>, v: u8) {
    if v >= 100u8 {
        out.push(b'0' + v / 100u8);
        out.push(b'0' + (v / 10u8) % 10u8);
        out.push(b'0' + v % 10u8);
    } else if v >= 10u8 {
        out.push(b'0' + v / 10u8);
        out.push(b'0' + v % 10u8);
    } else {
        out.push(b'0' + v);
    }
}

pub fn push_ipv4_dec(out: &mut Vec<u8>, ip: u32) {
    #[verifier::truncate] let a = ((ip >> 24u32) & 0xffu32) as u8;
    #[verifier::truncate] let b = ((ip >> 16u32) & 0xffu32) as u8;
    #[verifier::truncate] let c = ((ip >> 8u32) & 0xffu32) as u8;
    #[verifier::truncate] let d = (ip & 0xffu32) as u8;
    push_u8_dec(out, a);
    out.push(b'.');
    push_u8_dec(out, b);
    out.push(b'.');
    push_u8_dec(out, c);
    out.push(b'.');
    push_u8_dec(out, d);
}

pub fn format_proc_net_pnp(
    proto: &[u8],
    domain: &[u8],
    dns0: u32,
    dns1: u32,
    bootserver: u32,
) -> Vec<u8> {
    let mut out = Vec::new();
    push_ascii(&mut out, b"#PROTO: ");
    push_ascii(&mut out, if proto.is_empty() { b"none" } else { proto });
    out.push(b'\n');
    if !domain.is_empty() {
        push_ascii(&mut out, b"domain ");
        push_ascii(&mut out, domain);
        out.push(b'\n');
    }
    if dns0 != 0u32 {
        push_ascii(&mut out, b"nameserver ");
        push_ipv4_dec(&mut out, dns0);
        out.push(b'\n');
    }
    if dns1 != 0u32 {
        push_ascii(&mut out, b"nameserver ");
        push_ipv4_dec(&mut out, dns1);
        out.push(b'\n');
    }
    if bootserver != 0u32 {
        push_ascii(&mut out, b"bootserver ");
        push_ipv4_dec(&mut out, bootserver);
        out.push(b'\n');
    }
    out
}

pub fn format_proc_net_ntp_servers(ntp0: u32) -> Vec<u8> {
    let mut out = Vec::new();
    if ntp0 != 0u32 {
        push_ipv4_dec(&mut out, ntp0);
        out.push(b'\n');
    }
    out
}

} // verus!
