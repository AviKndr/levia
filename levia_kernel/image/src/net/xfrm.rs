// SPDX-License-Identifier: Apache-2.0
//! Kernel IPsec / XFRM integration (`NETLINK_XFRM`, `/proc/net/xfrm_stat`,
//! IPv4/IPv6 input & output hooks, and KUnit test suite).

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;
use image_net::xfrm::{
    handle_xfrm_netlink, xfrm_ah_sign, xfrm_ah_verify, xfrm_comp_unwrap, xfrm_comp_wrap,
    xfrm_esp_decrypt, xfrm_esp_encrypt, ReplayWindow, SadTable, SpdTable, XfrmAlgoSpec, XfrmEngine,
    XfrmPolicy, XfrmSelector, XfrmState, XfrmStats, XfrmTmpl, AF_INET, AF_INET6, IPPROTO_AH,
    IPPROTO_COMP, IPPROTO_ESP, IPPROTO_UDP, NLM_F_DUMP, XFRM_MODE_TRANSPORT, XFRM_MODE_TUNNEL,
    XFRM_MSG_FLUSHSA, XFRM_MSG_FLUSHPOLICY, XFRM_MSG_GETPOLICY, XFRM_MSG_GETSA, XFRM_POLICY_ALLOW,
    XFRM_POLICY_IN, XFRM_POLICY_OUT,
};
use sync::hooks::AtomicBoolCell;
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};
use vfs::vops::bytes_eq;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

exec static XFRM_LOCK_CLASS: LockClass = LockClass::new("xfrm_engine");

pub exec static XFRM_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

struct XfrmEngineInv;

impl LockInv<Option<XfrmEngine>> for XfrmEngineInv {
    open spec fn inv(v: &Option<XfrmEngine>) -> bool {
        match v {
            Some(e) => e.wf(),
            None => true,
        }
    }
}

exec static XFRM_ENGINE: SpinLock<Option<XfrmEngine>, XfrmEngineInv> =
    SpinLock::new_inv(&XFRM_LOCK_CLASS, None);

fn ensure_engine_init(opt: &mut Option<XfrmEngine>)
    requires
        match *old(opt) {
            Some(e) => e.wf(),
            None => true,
        },
    ensures
        final(opt).is_some(),
        final(opt).unwrap().wf(),
{
    if opt.is_none() {
        *opt = Some(XfrmEngine::new());
    }
}

pub fn handle_netlink_xfrm_msg(
    nlmsg_type: u16,
    nlmsg_flags: u16,
    seq: u32,
    portid: u32,
    payload: &[u8],
) -> (Vec<Vec<u8>>, i32) {
    let mut iv_salt = [0u8; 16];
    crate::random::fill(&mut iv_salt);
    let mut g = XFRM_ENGINE.lock_irqsave_inv();
    let res = {
        let opt = g.borrow_mut();
        ensure_engine_init(opt);
        match opt {
            Some(ref mut eng) => {
                let out = handle_xfrm_netlink(eng, nlmsg_type, nlmsg_flags, seq, portid, payload, iv_salt);
                XFRM_ACTIVE.store(!eng.is_empty());
                out
            }
            None => (Vec::new(), -22),
        }
    };
    g.unlock();
    res
}

pub fn xfrm4_output(
    src: [u8; 4],
    dst: [u8; 4],
    proto: u8,
    payload: &[u8],
) -> Result<Option<(u8, [u8; 4], [u8; 4], Vec<u8>)>, i32> {
    if !XFRM_ACTIVE.load() {
        return Ok(None);
    }
    let mut g = XFRM_ENGINE.lock_irqsave_inv();
    let res = {
        let opt = g.borrow_mut();
        match opt {
            Some(ref mut eng) => eng.xfrm4_output_pkt(src, dst, proto, payload),
            None => Ok(None),
        }
    };
    g.unlock();
    res
}

pub fn xfrm4_input(
    src: [u8; 4],
    dst: [u8; 4],
    proto: u8,
    payload: &[u8],
) -> Result<Option<(u8, [u8; 4], [u8; 4], Vec<u8>)>, i32> {
    if !XFRM_ACTIVE.load() {
        return Ok(None);
    }
    let mut g = XFRM_ENGINE.lock_irqsave_inv();
    let res = {
        let opt = g.borrow_mut();
        match opt {
            Some(ref mut eng) => eng.xfrm4_input_pkt(src, dst, proto, payload),
            None => Ok(None),
        }
    };
    g.unlock();
    res
}

pub fn xfrm4_forward(
    src: [u8; 4],
    dst: [u8; 4],
    proto: u8,
    payload: &[u8],
) -> Result<Option<(u8, [u8; 4], [u8; 4], Vec<u8>)>, i32> {
    if !XFRM_ACTIVE.load() {
        return Ok(None);
    }
    let mut g = XFRM_ENGINE.lock_irqsave_inv();
    let res = {
        let opt = g.borrow_mut();
        match opt {
            Some(ref mut eng) => eng.xfrm4_forward_pkt(src, dst, proto, payload),
            None => Ok(None),
        }
    };
    g.unlock();
    res
}

pub fn xfrm6_output(
    src: [u8; 16],
    dst: [u8; 16],
    proto: u8,
    payload: &[u8],
) -> Result<Option<(u8, [u8; 16], [u8; 16], Vec<u8>)>, i32> {
    if !XFRM_ACTIVE.load() {
        return Ok(None);
    }
    let mut g = XFRM_ENGINE.lock_irqsave_inv();
    let res = {
        let opt = g.borrow_mut();
        match opt {
            Some(ref mut eng) => eng.xfrm6_output_pkt(src, dst, proto, payload),
            None => Ok(None),
        }
    };
    g.unlock();
    res
}

pub fn xfrm6_input(
    src: [u8; 16],
    dst: [u8; 16],
    proto: u8,
    payload: &[u8],
) -> Result<Option<(u8, [u8; 16], [u8; 16], Vec<u8>)>, i32> {
    if !XFRM_ACTIVE.load() {
        return Ok(None);
    }
    let mut g = XFRM_ENGINE.lock_irqsave_inv();
    let res = {
        let opt = g.borrow_mut();
        match opt {
            Some(ref mut eng) => eng.xfrm6_input_pkt(src, dst, proto, payload),
            None => Ok(None),
        }
    };
    g.unlock();
    res
}

pub fn xfrm6_forward(
    src: [u8; 16],
    dst: [u8; 16],
    proto: u8,
    payload: &[u8],
) -> Result<Option<(u8, [u8; 16], [u8; 16], Vec<u8>)>, i32> {
    if !XFRM_ACTIVE.load() {
        return Ok(None);
    }
    let mut g = XFRM_ENGINE.lock_irqsave_inv();
    let res = {
        let opt = g.borrow_mut();
        match opt {
            Some(ref mut eng) => eng.xfrm6_forward_pkt(src, dst, proto, payload),
            None => Ok(None),
        }
    };
    g.unlock();
    res
}

pub fn format_proc_net_xfrm_stat() -> String {
    if !XFRM_ACTIVE.load() {
        let g = XFRM_ENGINE.lock_irqsave_inv();
        let s = match g.borrow() {
            Some(eng) => eng.stats.format_proc_stat(),
            None => XfrmStats::zero().format_proc_stat(),
        };
        g.unlock();
        return s;
    }
    let g = XFRM_ENGINE.lock_irqsave_inv();
    let s = match g.borrow() {
        Some(eng) => eng.stats.format_proc_stat(),
        None => XfrmStats::zero().format_proc_stat(),
    };
    g.unlock();
    s
}

pub fn kunit_run_xfrm() -> (u32, u32) {
    let mut pass: u32 = 0;
    let mut fail: u32 = 0;

    // 1. ReplayWindow anti-replay verification
    let mut rw = ReplayWindow::new(64);
    if !rw.check_and_update(0) && rw.check_and_update(1) && rw.check_and_update(65) && !rw.check_and_update(1)
        && !rw.check_and_update(65) && rw.can_accept(66)
    {
        pass += 1;
    } else {
        fail += 1;
    }

    // 2. Direct ESP AES-128-CBC + HMAC-SHA256 roundtrip & replay rejection
    let key16 = [0x11u8; 16];
    let hkey32 = [0x22u8; 32];
    let src4 = [10u8, 0, 0, 1];
    let dst4 = [10u8, 0, 0, 2];
    let src16 = [src4[0], src4[1], src4[2], src4[3], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let dst16 = [dst4[0], dst4[1], dst4[2], dst4[3], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

    let mut sa_out = XfrmState::new(AF_INET, src16, dst16, 0x1234_5678, IPPROTO_ESP, XFRM_MODE_TRANSPORT, 1);
    sa_out.crypt = Some(XfrmAlgoSpec::new(b"cbc(aes)", &key16, 0));
    sa_out.auth = Some(XfrmAlgoSpec::new(b"hmac(sha256)", &hkey32, 128));
    let mut sa_in = sa_out.clone();

    match xfrm_esp_encrypt(&mut sa_out, IPPROTO_UDP, b"ipsec-esp-kunit") {
        Ok(esp) => {
            let dec1 = xfrm_esp_decrypt(&mut sa_in, esp.as_slice());
            let dec2 = xfrm_esp_decrypt(&mut sa_in, esp.as_slice());
            match (dec1, dec2) {
                (Ok((nh, pt)), Err(_)) if nh == IPPROTO_UDP && bytes_eq(pt.as_slice(), b"ipsec-esp-kunit") => {
                    pass += 1;
                }
                _ => fail += 1,
            }
        }
        Err(_) => fail += 1,
    }

    // 3. Direct ESP RFC4106 AES-GCM roundtrip
    let mut gcm_key = Vec::new();
    let mut ki: usize = 0;
    while ki < 20
        decreases 20 - ki
    {
        gcm_key.push((ki as u8).wrapping_add(1));
        ki += 1;
    }
    let mut sa_gcm_out = XfrmState::new(AF_INET, src16, dst16, 0xdead_beef, IPPROTO_ESP, XFRM_MODE_TRANSPORT, 2);
    sa_gcm_out.aead = Some(XfrmAlgoSpec::new(b"rfc4106(gcm(aes))", gcm_key.as_slice(), 128));
    let mut sa_gcm_in = sa_gcm_out.clone();
    match xfrm_esp_encrypt(&mut sa_gcm_out, IPPROTO_UDP, b"gcm-aead") {
        Ok(pkt) => match xfrm_esp_decrypt(&mut sa_gcm_in, pkt.as_slice()) {
            Ok((nh, pt)) if nh == IPPROTO_UDP && bytes_eq(pt.as_slice(), b"gcm-aead") => pass += 1,
            _ => fail += 1,
        },
        Err(_) => fail += 1,
    }

    // 4. Direct AH + IPComp roundtrips
    let mut ah_out = XfrmState::new(AF_INET, src16, dst16, 0x2222_3333, IPPROTO_AH, XFRM_MODE_TRANSPORT, 3);
    ah_out.auth = Some(XfrmAlgoSpec::new(b"hmac(sha1)", &[0x33u8; 20], 96));
    let mut ah_in = ah_out.clone();
    match xfrm_ah_sign(&mut ah_out, &[], IPPROTO_UDP, b"ah-payload", AF_INET) {
        Ok(signed) => match xfrm_ah_verify(&mut ah_in, &[], signed.as_slice(), AF_INET) {
            Ok((nh, inner)) if nh == IPPROTO_UDP && bytes_eq(inner.as_slice(), b"ah-payload") => pass += 1,
            _ => fail += 1,
        },
        Err(_) => fail += 1,
    }

    let mut comp_out = XfrmState::new(AF_INET, src16, dst16, 0x4455, IPPROTO_COMP, XFRM_MODE_TRANSPORT, 4);
    let mut comp_in = comp_out.clone();
    match xfrm_comp_wrap(&mut comp_out, IPPROTO_UDP, b"comp-payload") {
        Ok(cpkt) => match xfrm_comp_unwrap(&mut comp_in, cpkt.as_slice()) {
            Ok((nh, orig)) if nh == IPPROTO_UDP && bytes_eq(orig.as_slice(), b"comp-payload") => pass += 1,
            _ => fail += 1,
        },
        Err(_) => fail += 1,
    }

    // 5. Global Engine IPv4 tunnel + IPv6 transport + netlink + stats
    let _ = handle_netlink_xfrm_msg(XFRM_MSG_FLUSHSA, 0, 1, 1, &[0]);
    let _ = handle_netlink_xfrm_msg(XFRM_MSG_FLUSHPOLICY, 0, 2, 1, &[]);
    if !XFRM_ACTIVE.load() {
        pass += 1;
    } else {
        fail += 1;
    }

    {
        let mut g = XFRM_ENGINE.lock_irqsave_inv();
        {
            let opt = g.borrow_mut();
            ensure_engine_init(opt);
            if let Some(ref mut eng) = opt {
                // IPv4 tunnel mode ESP
                let mut sa4_o = XfrmState::new(AF_INET, src16, dst16, 0xaaaa_0001, IPPROTO_ESP, XFRM_MODE_TUNNEL, 10);
                sa4_o.crypt = Some(XfrmAlgoSpec::new(b"cbc(aes)", &key16, 0));
                sa4_o.auth = Some(XfrmAlgoSpec::new(b"hmac(sha256)", &hkey32, 128));
                let sa4_i = sa4_o.clone();
                let _ = eng.sad.insert(sa4_o, true);
                let _ = eng.sad.insert(sa4_i, true);

                let mut sel4_out = XfrmSelector::zero();
                sel4_out.family = AF_INET;
                let mut pol4_out = XfrmPolicy::new(sel4_out.clone(), XFRM_POLICY_OUT, XFRM_POLICY_ALLOW, 10, 0);
                pol4_out.tmpls.push(XfrmTmpl {
                    daddr: dst16,
                    saddr: src16,
                    spi: 0xaaaa_0001,
                    proto: IPPROTO_ESP,
                    family: AF_INET,
                    reqid: 10,
                    mode: XFRM_MODE_TUNNEL,
                    share: 0,
                    optional: 0,
                    aalgos: u32::MAX,
                    ealgos: u32::MAX,
                    calgos: u32::MAX,
                });
                let _ = eng.spd.insert(pol4_out, true);

                let mut pol4_in = XfrmPolicy::new(sel4_out, XFRM_POLICY_IN, XFRM_POLICY_ALLOW, 10, 0);
                pol4_in.tmpls.push(XfrmTmpl {
                    daddr: dst16,
                    saddr: src16,
                    spi: 0xaaaa_0001,
                    proto: IPPROTO_ESP,
                    family: AF_INET,
                    reqid: 10,
                    mode: XFRM_MODE_TUNNEL,
                    share: 0,
                    optional: 0,
                    aalgos: u32::MAX,
                    ealgos: u32::MAX,
                    calgos: u32::MAX,
                });
                let _ = eng.spd.insert(pol4_in, true);

                // IPv6 transport mode ESP (AEAD)
                let v6s: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
                let v6d: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
                let mut sa6 = XfrmState::new(AF_INET6, v6s, v6d, 0xbbbb_0002, IPPROTO_ESP, XFRM_MODE_TRANSPORT, 20);
                sa6.aead = Some(XfrmAlgoSpec::new(b"rfc4106(gcm(aes))", gcm_key.as_slice(), 128));
                let _ = eng.sad.insert(sa6, true);

                let mut sel6 = XfrmSelector::zero();
                sel6.family = AF_INET6;
                let mut pol6_out = XfrmPolicy::new(sel6.clone(), XFRM_POLICY_OUT, XFRM_POLICY_ALLOW, 10, 0);
                pol6_out.tmpls.push(XfrmTmpl {
                    daddr: v6d,
                    saddr: v6s,
                    spi: 0xbbbb_0002,
                    proto: IPPROTO_ESP,
                    family: AF_INET6,
                    reqid: 20,
                    mode: XFRM_MODE_TRANSPORT,
                    share: 0,
                    optional: 0,
                    aalgos: u32::MAX,
                    ealgos: u32::MAX,
                    calgos: u32::MAX,
                });
                let _ = eng.spd.insert(pol6_out, true);
                let mut pol6_in = XfrmPolicy::new(sel6, XFRM_POLICY_IN, XFRM_POLICY_ALLOW, 10, 0);
                pol6_in.tmpls.push(XfrmTmpl {
                    daddr: v6d,
                    saddr: v6s,
                    spi: 0xbbbb_0002,
                    proto: IPPROTO_ESP,
                    family: AF_INET6,
                    reqid: 20,
                    mode: XFRM_MODE_TRANSPORT,
                    share: 0,
                    optional: 0,
                    aalgos: u32::MAX,
                    ealgos: u32::MAX,
                    calgos: u32::MAX,
                });
                let _ = eng.spd.insert(pol6_in, true);
                XFRM_ACTIVE.store(!eng.is_empty());
            }
        }
        g.unlock();
    }

    let udp_body: [u8; 12] = [0x04, 0xd2, 0x16, 0x2e, 0, 12, 0, 0, b't', b'e', b's', b't'];
    match xfrm4_output(src4, dst4, IPPROTO_UDP, &udp_body) {
        Ok(Some((op, os, od, enc))) if op == IPPROTO_ESP => {
            match xfrm4_input(os, od, op, enc.as_slice()) {
                Ok(Some((ip, _, _, dec))) if ip == IPPROTO_UDP && bytes_eq(dec.as_slice(), &udp_body) => pass += 1,
                _ => fail += 1,
            }
        }
        _ => fail += 1,
    }

    let v6s: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    let v6d: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    match xfrm6_output(v6s, v6d, IPPROTO_UDP, &udp_body) {
        Ok(Some((op, os, od, enc))) if op == IPPROTO_ESP => {
            match xfrm6_input(os, od, op, enc.as_slice()) {
                Ok(Some((ip, _, _, dec))) if ip == IPPROTO_UDP && bytes_eq(dec.as_slice(), &udp_body) => pass += 1,
                _ => fail += 1,
            }
        }
        _ => fail += 1,
    }

    let (sa_msgs, rc1) = handle_netlink_xfrm_msg(XFRM_MSG_GETSA, NLM_F_DUMP, 10, 1, &[]);
    let (pol_msgs, rc2) = handle_netlink_xfrm_msg(XFRM_MSG_GETPOLICY, NLM_F_DUMP, 11, 1, &[]);
    if rc1 == 0 && rc2 == 0 && sa_msgs.len() >= 2 && pol_msgs.len() >= 2 {
        pass += 1;
    } else {
        fail += 1;
    }

    let stat_txt = format_proc_net_xfrm_stat();
    if stat_txt.as_str().as_bytes().len() > 100 {
        pass += 1;
    } else {
        fail += 1;
    }

    // 6. Direct table/selector smoke checks
    let mut tmp_sad = SadTable::new();
    let _ = tmp_sad.insert(XfrmState::new(AF_INET, src16, dst16, 0x9999, IPPROTO_ESP, XFRM_MODE_TRANSPORT, 1), true);
    let _ = tmp_sad.delete(AF_INET, &dst16, 0x9999, IPPROTO_ESP);
    tmp_sad.flush(0);
    let mut tmp_spd = SpdTable::new();
    let sel_chk = XfrmSelector::zero();
    if sel_chk.matches(AF_INET, &src16, &dst16, IPPROTO_UDP, 0, 0) {
        pass += 1;
    } else {
        fail += 1;
    }
    let _ = tmp_spd.insert(XfrmPolicy::new(sel_chk.clone(), XFRM_POLICY_OUT, XFRM_POLICY_ALLOW, 1, 0), true);
    let _ = tmp_spd.delete(&sel_chk, 0, XFRM_POLICY_OUT);
    tmp_spd.flush();

    // Clean up test state
    let _ = handle_netlink_xfrm_msg(XFRM_MSG_FLUSHSA, 0, 12, 1, &[0]);
    let _ = handle_netlink_xfrm_msg(XFRM_MSG_FLUSHPOLICY, 0, 13, 1, &[]);
    if !XFRM_ACTIVE.load() {
        pass += 1;
    } else {
        fail += 1;
    }

    (pass, fail)
}

} // verus!
