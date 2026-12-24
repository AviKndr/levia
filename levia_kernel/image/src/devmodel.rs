// SPDX-License-Identifier: Apache-2.0
//! Unified device/bus/class/driver model + devicetree sysfs exposure.
//! Compare drivers/base/core.c, bus.c, class.c, drivers/of/kobj.c.
extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use sync::hooks::AtomicU64Cell;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::synthfs::SynthFs;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_io::devmodel::*;

verus! {

pub trait DriverOps: Send + Sync {
    fn probe(&self, dev: &Device) -> Result<(), i32>;
    fn remove(&self, dev: &Device);
}

#[derive(Clone)]
pub struct Driver {
    pub name: &'static str,
    pub bus: &'static str,
    pub match_modaliases: &'static [&'static str],
    pub ops: Option<&'static dyn DriverOps>,
}

struct Registry {
    devices: Vec<Device>,
    buses: Vec<Bus>,
    drivers: Vec<Driver>,
    deferred: Vec<String>,
    overrides: BTreeMap<String, String>,
    dyn_ids: Vec<(String, String, String)>,
}

exec static MODEL_CLASS: LockClass = LockClass::new("devmodel");
exec static MODEL: SpinLock<Registry> = SpinLock::new(&MODEL_CLASS, Registry {
    devices: Vec::new(),
    buses: Vec::new(),
    drivers: Vec::new(),
    deferred: Vec::new(),
    overrides: BTreeMap::new(),
    dyn_ids: Vec::new(),
});
exec static SEQNUM: AtomicU64Cell = AtomicU64Cell::new(1);

exec static MA_BLK: &[&str] = &["virtio:d00000002v*"];
exec static MA_NET: &[&str] = &["virtio:d00000001v*"];
exec static MA_CON: &[&str] = &["virtio:d00000003v*"];
exec static MA_RNG: &[&str] = &["virtio:d00000004v*"];
exec static MA_BAL: &[&str] = &["virtio:d00000005v*"];
exec static MA_INP: &[&str] = &["virtio:d00000012v*"];
exec static MA_VPCI: &[&str] = &["pci:v00001AF4d*"];
exec static MA_GPU: &[&str] = &["pci:v00001AF4d00001050*"];
exec static MA_RTC: &[&str] = &["of:N*T*Carm,pl031*"];

fn bytes_to_string_lossy(b: &[u8]) -> String {
    if vfs::vops::is_valid_utf8(b) {
        if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(b) {
            return s;
        }
    }
    let mut s = String::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < 0x80 {
            s.push(c as char);
        } else {
            s.push('?');
        }
        i += 1;
    }
    s
}

fn str_tail_bytes(s: &str, start: usize) -> &[u8] {
    let b = s.as_bytes();
    if start <= b.len() { &b[start..] } else { &[] }
}

fn str_tail_string(s: &str, start: usize) -> String {
    bytes_to_string_lossy(str_tail_bytes(s, start))
}

fn path_leaf_matches(devpath: &str, bus: &str, subsys: &str, is_bus: bool, want: &str) -> bool {
    if !is_bus || !vfs::vops::str_eq(subsys, bus) {
        return false;
    }
    let b = devpath.as_bytes();
    let skip = trim_leading_slashes_idx(b);
    let dp = if skip <= b.len() { &b[skip..] } else { &[] };
    let leaf_i = leaf_start_idx(dp);
    let leaf = if leaf_i <= dp.len() { &dp[leaf_i..] } else { &[] };
    let wb = want.as_bytes();
    vfs::vops::bytes_eq(leaf, wb) || vfs::vops::bytes_eq(dp, wb)
}

pub fn format_uevent_file(d: &Device) -> String {
    let mut buf: Vec<u8> = Vec::new();
    if let Some((maj, min)) = d.devnum {
        let _ = append_uevent_u64_kv(&mut buf, b"MAJOR", maj as u64, b'\n', UEVENT_BUF_CAP);
        let _ = append_uevent_u64_kv(&mut buf, b"MINOR", min as u64, b'\n', UEVENT_BUF_CAP);
    }
    if let Some(ref dn) = d.devname {
        let _ = append_uevent_kv(&mut buf, b"DEVNAME", dn.as_str().as_bytes(), b'\n', UEVENT_BUF_CAP);
    }
    if let Some(drv) = d.driver {
        let _ = append_uevent_kv(&mut buf, b"DRIVER", drv.as_bytes(), b'\n', UEVENT_BUF_CAP);
    }
    if let Some(ref ma) = d.modalias {
        let _ = append_uevent_kv(&mut buf, b"MODALIAS", ma.as_str().as_bytes(), b'\n', UEVENT_BUF_CAP);
    }
    let mut i: usize = 0;
    while i < d.extra_uevent.len()
        invariant
            0 <= i <= d.extra_uevent@.len(),
            buf@.len() <= UEVENT_BUF_CAP,
        decreases d.extra_uevent@.len() - i,
    {
        let (ref k, ref v) = d.extra_uevent[i];
        let _ = append_uevent_kv(&mut buf, k.as_str().as_bytes(), v.as_str().as_bytes(), b'\n', UEVENT_BUF_CAP);
        i += 1;
    }
    match vfs::vops::bytes_to_utf8_string(buf) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

/// Emit a runtime `NETLINK_KOBJECT_UEVENT` notification for arbitrary subsystem events
/// (e.g., `net/iface.rs`, `drm.rs`, `loopdev.rs`, `zram.rs`).
pub fn emit_uevent_event(
    action: &str,
    devpath: &str,
    subsystem: &'static str,
    devname: Option<&str>,
    devnum: Option<(u32, u32)>,
    extra: &[(&str, &str)],
) {
    let dn = match devname {
        Some(s) => Some(String::from(s)),
        None => None,
    };
    let mut ev_extra: Vec<(String, String)> = Vec::with_capacity(extra.len());
    let mut i: usize = 0;
    while i < extra.len()
        invariant
            0 <= i <= extra@.len(),
        decreases extra@.len() - i,
    {
        ev_extra.push((String::from(extra[i].0), String::from(extra[i].1)));
        i += 1;
    }
    let d = Device {
        devpath: String::from(devpath),
        subsystem,
        is_bus: false,
        devname: dn,
        devnum,
        is_block: vfs::vops::str_eq(subsystem, "block"),
        driver: None,
        modalias: None,
        parent_devpath: None,
        extra_uevent: ev_extra,
    };
    emit_uevent_synth(&d, action, None, &[]);
}

/// Broadcast a uevent, optionally carrying synthetic `SYNTH_UUID` / `SYNTH_ARG_*` fields
/// when triggered via `/sys/.../uevent` (drivers/base/core.c `kobject_synth_uevent`).
#[verifier::exec_allows_no_decreases_clause]
pub fn emit_uevent_synth(d: &Device, action: &str, synth_uuid: Option<&str>, synth_args: &[(&str, &str)]) {
    let seq: u64;
    {
        let mut cur = SEQNUM.load();
        loop {
            let c = if cur < 1 { 1 } else { cur };
            let Some((assigned, next)) = next_uevent_seq(c) else {
                seq = c;
                break;
            };
            match SEQNUM.compare_exchange_weak(cur, next) {
                Ok(_) => {
                    seq = assigned;
                    break;
                }
                Err(observed) => cur = observed,
            }
        }
    }
    let prop_cap = UEVENT_BUF_CAP - UEVENT_SEQ_RESERVE;
    let mut buf: Vec<u8> = Vec::new();
    let dpb = d.devpath.as_str().as_bytes();
    let _ = append_uevent_header(&mut buf, action.as_bytes(), dpb, prop_cap);
    let _ = append_uevent_kv(&mut buf, b"ACTION", action.as_bytes(), 0, prop_cap);
    let skip = trim_leading_slashes_idx(dpb);
    let mut sl_dp: Vec<u8> = Vec::new();
    sl_dp.push(b'/');
    if skip < dpb.len() {
        vfs::vops::vec_extend_from_slice(&mut sl_dp, &dpb[skip..]);
    }
    let _ = append_uevent_kv(&mut buf, b"DEVPATH", sl_dp.as_slice(), 0, prop_cap);
    let _ = append_uevent_kv(&mut buf, b"SUBSYSTEM", d.subsystem.as_bytes(), 0, prop_cap);
    if let Some((maj, min)) = d.devnum {
        let _ = append_uevent_u64_kv(&mut buf, b"MAJOR", maj as u64, 0, prop_cap);
        let _ = append_uevent_u64_kv(&mut buf, b"MINOR", min as u64, 0, prop_cap);
    }
    if let Some(ref dn) = d.devname {
        let _ = append_uevent_kv(&mut buf, b"DEVNAME", dn.as_str().as_bytes(), 0, prop_cap);
    }
    if let Some(drv) = d.driver {
        let _ = append_uevent_kv(&mut buf, b"DRIVER", drv.as_bytes(), 0, prop_cap);
    }
    if let Some(ref ma) = d.modalias {
        let _ = append_uevent_kv(&mut buf, b"MODALIAS", ma.as_str().as_bytes(), 0, prop_cap);
    }
    let mut ei: usize = 0;
    while ei < d.extra_uevent.len()
        invariant
            0 <= ei <= d.extra_uevent@.len(),
            buf@.len() <= prop_cap,
        decreases d.extra_uevent@.len() - ei,
    {
        let (ref k, ref v) = d.extra_uevent[ei];
        let _ = append_uevent_kv(&mut buf, k.as_str().as_bytes(), v.as_str().as_bytes(), 0, prop_cap);
        ei += 1;
    }
    if let Some(uuid) = synth_uuid {
        let _ = append_uevent_kv(&mut buf, b"SYNTH_UUID", uuid.as_bytes(), 0, prop_cap);
    }
    let mut ai: usize = 0;
    while ai < synth_args.len()
        invariant
            0 <= ai <= synth_args@.len(),
            buf@.len() <= prop_cap,
        decreases synth_args@.len() - ai,
    {
        let (k, v) = synth_args[ai];
        let _ = append_uevent_prefixed_kv(&mut buf, b"SYNTH_ARG_", k.as_bytes(), v.as_bytes(), 0, prop_cap);
        ai += 1;
    }
    let _ = append_uevent_u64_kv(&mut buf, b"SEQNUM", seq, 0, UEVENT_BUF_CAP);
    crate::net::netlink::broadcast_uevent(buf.as_slice());
}

pub fn register_bus(name: &'static str, autoprobe: bool) {
    if !is_valid_bus_or_drv_name(name.as_bytes()) {
        return;
    }
    let mut rg = MODEL.lock_irqsave();
    let r = rg.borrow_mut();
    let mut i: usize = 0;
    while i < r.buses.len()
        invariant
            0 <= i <= r.buses@.len(),
        decreases r.buses@.len() - i,
    {
        if vfs::vops::str_eq(r.buses[i].name, name) {
            r.buses[i].autoprobe = autoprobe;
            return;
        }
        i += 1;
    }
    r.buses.push(Bus { name, autoprobe });
}

fn has_bus(buses: &Vec<Bus>, name: &str) -> bool {
    let mut i: usize = 0;
    while i < buses.len()
        invariant
            0 <= i <= buses@.len(),
        decreases buses@.len() - i,
    {
        if vfs::vops::str_eq(buses[i].name, name) {
            return true;
        }
        i += 1;
    }
    false
}

fn bus_autoprobe(buses: &Vec<Bus>, name: &str) -> bool {
    let mut i: usize = 0;
    while i < buses.len()
        invariant
            0 <= i <= buses@.len(),
        decreases buses@.len() - i,
    {
        if vfs::vops::str_eq(buses[i].name, name) {
            return buses[i].autoprobe;
        }
        i += 1;
    }
    true
}

pub fn register_driver(drv: Driver) {
    if !is_valid_bus_or_drv_name(drv.bus.as_bytes()) || !is_valid_bus_or_drv_name(drv.name.as_bytes()) {
        return;
    }
    {
        let mut rg = MODEL.lock_irqsave();
        let r = rg.borrow_mut();
        if !has_bus(&r.buses, drv.bus) {
            r.buses.push(Bus { name: drv.bus, autoprobe: true });
        }
        let mut exists = false;
        let mut i: usize = 0;
        while i < r.drivers.len()
            invariant
                0 <= i <= r.drivers@.len(),
            decreases r.drivers@.len() - i,
        {
            if vfs::vops::str_eq(r.drivers[i].bus, drv.bus) && vfs::vops::str_eq(r.drivers[i].name, drv.name) {
                exists = true;
                break;
            }
            i += 1;
        }
        if !exists {
            r.drivers.push(drv.clone());
        }
    }
    let bus_auto = bus_autoprobe(&MODEL.lock_irqsave().borrow().buses, drv.bus);
    if bus_auto {
        let mut candidates: Vec<String> = Vec::new();
        {
            let rg = MODEL.lock_irqsave();
            let r = rg.borrow();
            let mut i: usize = 0;
            while i < r.devices.len()
                invariant
                    0 <= i <= r.devices@.len(),
                decreases r.devices@.len() - i,
            {
                let dev = &r.devices[i];
                if dev.is_bus && vfs::vops::str_eq(dev.subsystem, drv.bus) && dev.driver.is_none() {
                    candidates.push(dev.devpath.clone());
                }
                i += 1;
            }
        }
        let mut ci: usize = 0;
        while ci < candidates.len()
            invariant
                0 <= ci <= candidates@.len(),
            decreases candidates@.len() - ci,
        {
            let _ = try_probe_dev(&candidates[ci]);
            ci += 1;
        }
        process_deferred_probes();
    }
}

pub fn unregister_driver(bus: &str, name: &str) {
    let mut bound: Vec<String> = Vec::new();
    {
        let rg = MODEL.lock_irqsave();
        let r = rg.borrow();
        let mut i: usize = 0;
        while i < r.devices.len()
            invariant
                0 <= i <= r.devices@.len(),
            decreases r.devices@.len() - i,
        {
            let d = &r.devices[i];
            if d.is_bus && vfs::vops::str_eq(d.subsystem, bus) {
                if let Some(dn) = d.driver {
                    if vfs::vops::str_eq(dn, name) {
                        bound.push(d.devpath.clone());
                    }
                }
            }
            i += 1;
        }
    }
    let mut bi: usize = 0;
    while bi < bound.len()
        invariant
            0 <= bi <= bound@.len(),
        decreases bound@.len() - bi,
    {
        let dp = &bound[bi];
        let leaf_i = leaf_start_idx(dp.as_str().as_bytes());
        let leaf_s = str_tail_string(dp, leaf_i);
        let _ = unbind_driver(bus, name, &leaf_s);
        bi += 1;
    }
    let mut rg = MODEL.lock_irqsave();
    let r = rg.borrow_mut();
    let mut kept: Vec<Driver> = Vec::new();
    let mut di: usize = 0;
    while di < r.drivers.len()
        invariant
            0 <= di <= r.drivers@.len(),
        decreases r.drivers@.len() - di,
    {
        if !(vfs::vops::str_eq(r.drivers[di].bus, bus) && vfs::vops::str_eq(r.drivers[di].name, name)) {
            kept.push(r.drivers[di].clone());
        }
        di += 1;
    }
    r.drivers = kept;
}

pub fn register(dev: Device) {
    let _ = register_device(dev);
}

pub fn register_device(dev: Device) -> Result<(), i32> {
    let dp = dev.devpath.clone();
    {
        let mut rg = MODEL.lock_irqsave();
        let r = rg.borrow_mut();
        let mut i: usize = 0;
        while i < r.devices.len()
            invariant
                0 <= i <= r.devices@.len(),
            decreases r.devices@.len() - i,
        {
            if vfs::vops::str_eq(&r.devices[i].devpath, &dev.devpath) {
                return Err(EEXIST);
            }
            i += 1;
        }
        if dev.is_bus && !has_bus(&r.buses, dev.subsystem) {
            r.buses.push(Bus { name: dev.subsystem, autoprobe: true });
        }
        r.devices.push(dev.clone());
    }
    emit_uevent_synth(&dev, "add", None, &[]);
    if dev.driver.is_none() && dev.is_bus {
        if try_probe_dev(&dp).is_ok() {
            process_deferred_probes();
        }
    } else if dev.driver.is_some() {
        emit_uevent_synth(&dev, "bind", None, &[]);
    }
    Ok(())
}

pub fn unregister_device(devpath: &str) -> bool {
    let skip = trim_leading_slashes_idx(devpath.as_bytes());
    let target = str_tail_bytes(devpath, skip);
    let existing = {
        let rg = MODEL.lock_irqsave();
        let r = rg.borrow();
        let mut found: Option<Device> = None;
        let mut i: usize = 0;
        while i < r.devices.len()
            invariant
                0 <= i <= r.devices@.len(),
            decreases r.devices@.len() - i,
        {
            let d = &r.devices[i];
            let db = d.devpath.as_str().as_bytes();
            let ds = trim_leading_slashes_idx(db);
            let tail = if ds <= db.len() { &db[ds..] } else { &[] };
            if vfs::vops::bytes_eq(tail, target) {
                found = Some(d.clone());
                break;
            }
            i += 1;
        }
        found
    };
    let Some(mut dev) = existing else { return false };
    if let Some(drv_name) = dev.driver {
        let drv = {
            let rg = MODEL.lock_irqsave();
            let r = rg.borrow();
            let mut found: Option<Driver> = None;
            let mut i: usize = 0;
            while i < r.drivers.len()
                invariant
                    0 <= i <= r.drivers@.len(),
                decreases r.drivers@.len() - i,
            {
                let d = &r.drivers[i];
                if vfs::vops::str_eq(d.bus, dev.subsystem) && vfs::vops::str_eq(d.name, drv_name) {
                    found = Some(d.clone());
                    break;
                }
                i += 1;
            }
            found
        };
        if let Some(dr) = drv {
            if let Some(ops) = dr.ops {
                ops.remove(&dev);
            }
        }
        emit_uevent_synth(&dev, "unbind", None, &[]);
        dev.driver = None;
    }
    {
        let mut rg = MODEL.lock_irqsave();
        let r = rg.borrow_mut();
        let mut kept_devs: Vec<Device> = Vec::new();
        let mut i: usize = 0;
        while i < r.devices.len()
            invariant
                0 <= i <= r.devices@.len(),
            decreases r.devices@.len() - i,
        {
            let db = r.devices[i].devpath.as_str().as_bytes();
            let ds = trim_leading_slashes_idx(db);
            let tail = if ds <= db.len() { &db[ds..] } else { &[] };
            if !vfs::vops::bytes_eq(tail, target) {
                kept_devs.push(r.devices[i].clone());
            }
            i += 1;
        }
        r.devices = kept_devs;
        let mut kept_def: Vec<String> = Vec::new();
        let mut di: usize = 0;
        while di < r.deferred.len()
            invariant
                0 <= di <= r.deferred@.len(),
            decreases r.deferred@.len() - di,
        {
            if !vfs::vops::str_eq(&r.deferred[di], &dev.devpath) {
                kept_def.push(r.deferred[di].clone());
            }
            di += 1;
        }
        r.deferred = kept_def;
        r.overrides.remove(&dev.devpath);
    }
    emit_uevent_synth(&dev, "remove", None, &[]);
    true
}

fn driver_matches(r: &Registry, dev: &Device, ov: &Option<String>, dr: &Driver) -> bool {
    if !vfs::vops::str_eq(dr.bus, dev.subsystem) {
        return false;
    }
    if let Some(ref ov_name) = *ov {
        return vfs::vops::str_eq(dr.name, ov_name);
    }
    if dr.match_modaliases.is_empty() {
        if let Some(ref ma) = dev.modalias {
            if modalias_wildcard_match(dr.name.as_bytes(), ma.as_str().as_bytes()) {
                return true;
            }
        }
    }
    if let Some(ref ma) = dev.modalias {
        let mab = ma.as_str().as_bytes();
        let mut mi: usize = 0;
        while mi < dr.match_modaliases.len()
            invariant
                0 <= mi <= dr.match_modaliases@.len(),
            decreases dr.match_modaliases@.len() - mi,
        {
            if modalias_wildcard_match(dr.match_modaliases[mi].as_bytes(), mab) {
                return true;
            }
            mi += 1;
        }
        let mut di: usize = 0;
        while di < r.dyn_ids.len()
            invariant
                0 <= di <= r.dyn_ids@.len(),
            decreases r.dyn_ids@.len() - di,
        {
            let (ref b, ref n, ref pat) = r.dyn_ids[di];
            if vfs::vops::str_eq(b, dr.bus) && vfs::vops::str_eq(n, dr.name)
                && modalias_wildcard_match(pat.as_str().as_bytes(), mab)
            {
                return true;
            }
            di += 1;
        }
    }
    let dpb = dev.devpath.as_str().as_bytes();
    let leaf_i = leaf_start_idx(dpb);
    let leaf = if leaf_i <= dpb.len() { &dpb[leaf_i..] } else { &[] };
    let dnb = dr.name.as_bytes();
    vfs::vops::bytes_eq(leaf, dnb) || vfs::vops::bytes_starts_with(leaf, dnb)
}

fn try_probe_dev(devpath: &str) -> Result<(), i32> {
    let (dev, matching_drv, autoprobe) = {
        let rg = MODEL.lock_irqsave();
        let r = rg.borrow();
        let mut dev_opt: Option<Device> = None;
        let mut i: usize = 0;
        while i < r.devices.len()
            invariant
                0 <= i <= r.devices@.len(),
            decreases r.devices@.len() - i,
        {
            if vfs::vops::str_eq(&r.devices[i].devpath, devpath) {
                dev_opt = Some(r.devices[i].clone());
                break;
            }
            i += 1;
        }
        let Some(dev) = dev_opt else {
            return Err(ENODEV);
        };
        if !dev.is_bus || dev.driver.is_some() {
            return Ok(());
        }
        let autoprobe = bus_autoprobe(&r.buses, dev.subsystem);
        let ov = r.overrides.get(&String::from(devpath)).cloned();
        if let Some(ref ov_name) = ov {
            if ov_name.is_empty() {
                return Ok(());
            }
        }
        let mut drv: Option<Driver> = None;
        let mut di: usize = 0;
        while di < r.drivers.len()
            invariant
                0 <= di <= r.drivers@.len(),
            decreases r.drivers@.len() - di,
        {
            if driver_matches(r, &dev, &ov, &r.drivers[di]) {
                drv = Some(r.drivers[di].clone());
                break;
            }
            di += 1;
        }
        (dev, drv, autoprobe)
    };
    if !autoprobe {
        return Ok(());
    }
    let Some(drv) = matching_drv else { return Err(ENODEV); };
    let res = if let Some(ops) = drv.ops { ops.probe(&dev) } else { Ok(()) };
    match res {
        Ok(()) => {
            let updated = {
                let mut rg = MODEL.lock_irqsave();
                let r = rg.borrow_mut();
                let mut kept_def: Vec<String> = Vec::new();
                let mut k: usize = 0;
                while k < r.deferred.len()
                    invariant
                        0 <= k <= r.deferred@.len(),
                    decreases r.deferred@.len() - k,
                {
                    if !vfs::vops::str_eq(&r.deferred[k], devpath) {
                        kept_def.push(r.deferred[k].clone());
                    }
                    k += 1;
                }
                r.deferred = kept_def;
                let mut upd: Option<Device> = None;
                let mut di: usize = 0;
                while di < r.devices.len()
                    invariant
                        0 <= di <= r.devices@.len(),
                    decreases r.devices@.len() - di,
                {
                    if vfs::vops::str_eq(&r.devices[di].devpath, devpath) {
                        r.devices[di].driver = Some(drv.name);
                        upd = Some(r.devices[di].clone());
                        break;
                    }
                    di += 1;
                }
                upd
            };
            if let Some(d) = updated {
                emit_uevent_synth(&d, "bind", None, &[]);
            }
            Ok(())
        }
        Err(e) if e == EPROBE_DEFER || e == -EPROBE_DEFER => {
            let mut rg = MODEL.lock_irqsave();
            let r = rg.borrow_mut();
            let mut found = false;
            let mut k: usize = 0;
            while k < r.deferred.len()
                invariant
                    0 <= k <= r.deferred@.len(),
                decreases r.deferred@.len() - k,
            {
                if vfs::vops::str_eq(&r.deferred[k], devpath) {
                    found = true;
                    break;
                }
                k += 1;
            }
            if !found {
                r.deferred.push(String::from(devpath));
            }
            Err(EPROBE_DEFER)
        }
        Err(e) => Err(e),
    }
}

pub fn process_deferred_probes() {
    let list = MODEL.lock_irqsave().borrow().deferred.clone();
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len(),
        decreases list@.len() - i,
    {
        let _ = try_probe_dev(&list[i]);
        i += 1;
    }
}

pub fn bind_driver(bus: &str, drv_name: &str, dev_leaf: &str) -> Result<(), i32> {
    let want = vfs::vops::str_trim(dev_leaf);
    let (dev, drv) = {
        let rg = MODEL.lock_irqsave();
        let r = rg.borrow();
        let mut drv_opt: Option<Driver> = None;
        let mut i: usize = 0;
        while i < r.drivers.len()
            invariant
                0 <= i <= r.drivers@.len(),
            decreases r.drivers@.len() - i,
        {
            let d = &r.drivers[i];
            if vfs::vops::str_eq(d.bus, bus) && vfs::vops::str_eq(d.name, drv_name) {
                drv_opt = Some(d.clone());
                break;
            }
            i += 1;
        }
        let Some(drv) = drv_opt else { return Err(ENODEV); };
        let mut dev_opt: Option<Device> = None;
        let mut j: usize = 0;
        while j < r.devices.len()
            invariant
                0 <= j <= r.devices@.len(),
            decreases r.devices@.len() - j,
        {
            let d = &r.devices[j];
            if path_leaf_matches(&d.devpath, bus, d.subsystem, d.is_bus, want) {
                dev_opt = Some(d.clone());
                break;
            }
            j += 1;
        }
        let Some(dev) = dev_opt else { return Err(ENODEV); };
        if dev.driver.is_some() {
            return Err(EBUSY);
        }
        (dev, drv)
    };
    if let Some(ops) = drv.ops {
        ops.probe(&dev)?;
    }
    let updated = {
        let mut rg = MODEL.lock_irqsave();
        let r = rg.borrow_mut();
        let mut upd: Option<Device> = None;
        let mut j: usize = 0;
        while j < r.devices.len()
            invariant
                0 <= j <= r.devices@.len(),
            decreases r.devices@.len() - j,
        {
            if vfs::vops::str_eq(&r.devices[j].devpath, &dev.devpath) {
                r.devices[j].driver = Some(drv.name);
                upd = Some(r.devices[j].clone());
                break;
            }
            j += 1;
        }
        let Some(u) = upd else { return Err(ENODEV); };
        u
    };
    emit_uevent_synth(&updated, "bind", None, &[]);
    process_deferred_probes();
    Ok(())
}

pub fn unbind_driver(bus: &str, drv_name: &str, dev_leaf: &str) -> Result<(), i32> {
    let want = vfs::vops::str_trim(dev_leaf);
    let (dev, drv) = {
        let rg = MODEL.lock_irqsave();
        let r = rg.borrow();
        let mut dev_opt: Option<Device> = None;
        let mut j: usize = 0;
        while j < r.devices.len()
            invariant
                0 <= j <= r.devices@.len(),
            decreases r.devices@.len() - j,
        {
            let d = &r.devices[j];
            if path_leaf_matches(&d.devpath, bus, d.subsystem, d.is_bus, want) {
                dev_opt = Some(d.clone());
                break;
            }
            j += 1;
        }
        let Some(dev) = dev_opt else { return Err(ENODEV); };
        match dev.driver {
            Some(dn) if vfs::vops::str_eq(dn, drv_name) => {}
            _ => return Err(ENODEV),
        }
        let mut drv_opt: Option<Driver> = None;
        let mut i: usize = 0;
        while i < r.drivers.len()
            invariant
                0 <= i <= r.drivers@.len(),
            decreases r.drivers@.len() - i,
        {
            let d = &r.drivers[i];
            if vfs::vops::str_eq(d.bus, bus) && vfs::vops::str_eq(d.name, drv_name) {
                drv_opt = Some(d.clone());
                break;
            }
            i += 1;
        }
        (dev, drv_opt)
    };
    if let Some(dr) = drv {
        if let Some(ops) = dr.ops {
            ops.remove(&dev);
        }
    }
    let updated = {
        let mut rg = MODEL.lock_irqsave();
        let r = rg.borrow_mut();
        let mut upd: Option<Device> = None;
        let mut j: usize = 0;
        while j < r.devices.len()
            invariant
                0 <= j <= r.devices@.len(),
            decreases r.devices@.len() - j,
        {
            if vfs::vops::str_eq(&r.devices[j].devpath, &dev.devpath) {
                r.devices[j].driver = None;
                upd = Some(r.devices[j].clone());
                break;
            }
            j += 1;
        }
        let Some(u) = upd else { return Err(ENODEV); };
        u
    };
    emit_uevent_synth(&updated, "unbind", None, &[]);
    Ok(())
}

/// Unified administrative control for `/sys/bus/*` & `/sys/.../driver_override` (`0=autoprobe`, `1=override`, `2=new_id/rem_id`).
pub fn sysfs_ctl(op: u32, bus: &str, target: &str, val: &str) -> Result<(), i32> {
    match op {
        0 => {
            let tval = vfs::vops::str_trim(val);
            let on = if vfs::vops::str_eq(tval, "1") || vfs::vops::str_eq(tval, "y") || vfs::vops::str_eq(tval, "Y") {
                true
            } else if vfs::vops::str_eq(tval, "0") || vfs::vops::str_eq(tval, "n") || vfs::vops::str_eq(tval, "N") {
                false
            } else {
                return Err(EINVAL);
            };
            {
                let mut rg = MODEL.lock_irqsave();
                let r = rg.borrow_mut();
                let mut found = false;
                let mut i: usize = 0;
                while i < r.buses.len()
                    invariant
                        0 <= i <= r.buses@.len(),
                    decreases r.buses@.len() - i,
                {
                    if vfs::vops::str_eq(r.buses[i].name, bus) {
                        r.buses[i].autoprobe = on;
                        found = true;
                        break;
                    }
                    i += 1;
                }
                if !found {
                    return Err(ENODEV);
                }
            }
            if on {
                let mut unbound: Vec<String> = Vec::new();
                {
                    let rg = MODEL.lock_irqsave();
                    let r = rg.borrow();
                    let mut i: usize = 0;
                    while i < r.devices.len()
                        invariant
                            0 <= i <= r.devices@.len(),
                        decreases r.devices@.len() - i,
                    {
                        let d = &r.devices[i];
                        if d.is_bus && vfs::vops::str_eq(d.subsystem, bus) && d.driver.is_none() {
                            unbound.push(d.devpath.clone());
                        }
                        i += 1;
                    }
                }
                let mut ui: usize = 0;
                while ui < unbound.len()
                    invariant
                        0 <= ui <= unbound@.len(),
                    decreases unbound@.len() - ui,
                {
                    let _ = try_probe_dev(&unbound[ui]);
                    ui += 1;
                }
                process_deferred_probes();
            }
            Ok(())
        }
        1 => {
            let trimmed = vfs::vops::str_trim(val);
            let mut rg = MODEL.lock_irqsave();
            let r = rg.borrow_mut();
            if trimmed.is_empty() || vfs::vops::str_eq(trimmed, "(null)") {
                r.overrides.remove(&String::from(target));
            } else {
                r.overrides.insert(String::from(target), String::from(trimmed));
            }
            Ok(())
        }
        2 | 3 => {
            let pat = vfs::vops::str_trim(val);
            if pat.is_empty() { return Err(EINVAL); }
            let mut rg = MODEL.lock_irqsave();
            let r = rg.borrow_mut();
            if op == 2 {
                r.dyn_ids.push((String::from(bus), String::from(target), String::from(pat)));
            } else {
                let mut kept: Vec<(String, String, String)> = Vec::new();
                let mut i: usize = 0;
                while i < r.dyn_ids.len()
                    invariant
                        0 <= i <= r.dyn_ids@.len(),
                    decreases r.dyn_ids@.len() - i,
                {
                    let (ref b, ref d, ref p) = r.dyn_ids[i];
                    if !(vfs::vops::str_eq(b, bus) && vfs::vops::str_eq(d, target) && vfs::vops::str_eq(p, pat)) {
                        kept.push((b.clone(), d.clone(), p.clone()));
                    }
                    i += 1;
                }
                r.dyn_ids = kept;
            }
            vfs::vops::drop_val(r);
            if op == 2 { process_deferred_probes(); }
            Ok(())
        }
        _ => Err(EINVAL),
    }
}

pub fn snapshot_state() -> (Vec<Device>, Vec<Bus>, Vec<Driver>, BTreeMap<String, String>) {
    let r = MODEL.lock_irqsave();
    (r.devices.clone(), r.buses.clone(), r.drivers.clone(), r.overrides.clone())
}

pub fn clear_and_reinit() {
    let mut r = MODEL.lock_irqsave();
    r.devices.clear();
    r.deferred.clear();
    r.overrides.clear();
    r.dyn_ids.clear();
    r.buses.clear();
    r.drivers.clear();
    let bus_names: [&'static str; 3] = ["pci", "virtio", "platform"];
    let mut bi: usize = 0;
    while bi < 3
        invariant
            0 <= bi <= 3,
        decreases 3 - bi,
    {
        r.buses.push(Bus { name: bus_names[bi], autoprobe: true });
        bi += 1;
    }
    let builtins: [(&'static str, &'static str, &'static [&'static str]); 9] = [
        ("pci", "virtio-pci", MA_VPCI),
        ("virtio", "virtio_blk", MA_BLK),
        ("virtio", "virtio_net", MA_NET),
        ("virtio", "virtio_console", MA_CON),
        ("virtio", "virtio_rng", MA_RNG),
        ("virtio", "virtio_balloon", MA_BAL),
        ("virtio", "virtio_input", MA_INP),
        ("pci", "virtio_gpu", MA_GPU),
        ("platform", "rtc-pl031", MA_RTC),
    ];
    let mut di: usize = 0;
    while di < 9
        invariant
            0 <= di <= 9,
        decreases 9 - di,
    {
        let (bus, drv, pats) = builtins[di];
        r.drivers.push(Driver { name: drv, bus, match_modaliases: pats, ops: None });
        di += 1;
    }
}

fn sjoin2(a: &str, b: &str) -> String {
    let mut s = String::from(a);
    s.push_str(b);
    s
}

fn sjoin3(a: &str, b: &str, c: &str) -> String {
    let mut s = String::from(a);
    s.push_str(b);
    s.push_str(c);
    s
}

fn is_ascii_ws(b: u8) -> (r: bool)
    ensures r <==> (b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8),
{
    b == b' ' || b == b'\t' || b == b'\n' || b == b'\r'
}

fn parse_synth_uevent_cmd(b: &[u8]) -> Result<(String, Option<String>, Vec<(String, String)>), i32> {
    let sb = vfs::vops::bytes_trim(b);
    let mut toks: Vec<&[u8]> = Vec::new();
    let mut i: usize = 0;
    while i < sb.len()
        invariant
            0 <= i <= sb@.len(),
        decreases sb@.len() - i,
    {
        let _iter_start = i;
        while i < sb.len() && is_ascii_ws(sb[i])
            invariant
                _iter_start <= i <= sb@.len(),
            decreases sb@.len() - i,
        {
            i += 1;
        }
        if i >= sb.len() {
            break;
        }
        let start = i;
        i += 1;
        while i < sb.len() && !is_ascii_ws(sb[i])
            invariant
                start < i <= sb@.len(),
            decreases sb@.len() - i,
        {
            i += 1;
        }
        toks.push(&sb[start..i]);
    }
    let act = if toks.is_empty() {
        String::from("add")
    } else {
        let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(toks[0]) else { return Err(EINVAL); };
        s
    };
    if !is_valid_uevent_action(act.as_str().as_bytes()) {
        return Err(EINVAL);
    }
    let synth_uuid = if toks.len() > 1 {
        let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(toks[1]) else { return Err(EINVAL); };
        Some(s)
    } else {
        None
    };
    let mut synth_args: Vec<(String, String)> = Vec::new();
    let mut ti: usize = 2;
    if toks.len() > 2 {
        while ti < toks.len()
            invariant
                2 <= ti <= toks@.len(),
            decreases toks@.len() - ti,
        {
            let tk = toks[ti];
            let mut eq_idx: Option<usize> = None;
            let mut ki: usize = 0;
            while ki < tk.len()
                invariant
                    0 <= ki <= tk@.len(),
                    eq_idx.is_some() ==> (eq_idx.unwrap() < tk@.len() && eq_idx.unwrap() < usize::MAX),
                decreases tk@.len() - ki,
            {
                if tk[ki] == b'=' {
                    eq_idx = Some(ki);
                    break;
                }
                ki += 1;
            }
            if let Some(eq) = eq_idx {
                let Ok(ks) = vfs::vops::bytes_slice_to_utf8_string(&tk[..eq]) else { return Err(EINVAL); };
                let eq1 = eq + 1;
                let Ok(vs) = vfs::vops::bytes_slice_to_utf8_string(&tk[eq1..]) else { return Err(EINVAL); };
                synth_args.push((ks, vs));
            }
            ti += 1;
        }
    }
    Ok((act, synth_uuid, synth_args))
}

pub fn trigger_uevent_write(d: &Device, b: &[u8]) -> Result<usize, i32> {
    let (act, uuid_opt, args_owned) = parse_synth_uevent_cmd(b)?;
    let mut arg_refs: Vec<(&str, &str)> = Vec::with_capacity(args_owned.len());
    let mut ai: usize = 0;
    while ai < args_owned.len()
        invariant
            0 <= ai <= args_owned@.len(),
        decreases args_owned@.len() - ai,
    {
        arg_refs.push((args_owned[ai].0.as_str(), args_owned[ai].1.as_str()));
        ai += 1;
    }
    let uuid_ref = match uuid_opt {
        Some(ref s) => Some(s.as_str()),
        None => None,
    };
    emit_uevent_synth(d, &act, uuid_ref, arg_refs.as_slice());
    Ok(b.len())
}

pub fn trigger_net_uevent_write(dev: &str, ifindex: u32, b: &[u8]) -> Result<usize, i32> {
    let mut ifidx_s = String::new();
    vfs::vops::push_dec_u64(&mut ifidx_s, ifindex as u64);
    let mut extra: Vec<(String, String)> = Vec::with_capacity(2);
    extra.push((String::from("INTERFACE"), String::from(dev)));
    extra.push((String::from("IFINDEX"), ifidx_s));
    let d = Device {
        devpath: sjoin2("devices/virtual/net/", dev),
        subsystem: "net",
        is_bus: false,
        devname: None,
        devnum: None,
        is_block: false,
        driver: None,
        modalias: None,
        parent_devpath: None,
        extra_uevent: extra,
    };
    trigger_uevent_write(&d, b)
}

pub fn populate_sysfs(sys: &SynthFs) {
    let top_dirs: [&'static str; 6] = ["devices", "bus", "class", "block", "dev/block", "dev/char"];
    let mut tdi: usize = 0;
    while tdi < 6
        invariant
            0 <= tdi <= 6,
        decreases 6 - tdi,
    {
        sys.dir(top_dirs[tdi]);
        tdi += 1;
    }
    let (devs, buses, drivers, _) = snapshot_state();
    let mut bi: usize = 0;
    while bi < buses.len()
        invariant
            0 <= bi <= buses@.len(),
        decreases buses@.len() - bi,
    {
        let b = &buses[bi];
        let bdir = sjoin2("bus/", b.name);
        sys.dir(&bdir);
        sys.dir(&sjoin2(&bdir, "/devices"));
        sys.dir(&sjoin2(&bdir, "/drivers"));
        let bname = b.name;
        sys.rw(
            &sjoin2(&bdir, "/drivers_autoprobe"),
            move || {
                let on = bus_autoprobe(&MODEL.lock_irqsave().buses, bname);
                if on { String::from("1\n") } else { String::from("0\n") }
            },
            move |buf: &[u8]| {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(buf) else { return Err(EINVAL); };
                sysfs_ctl(0, bname, "", &s)?;
                Ok(buf.len())
            },
        );
        sys.rw(&sjoin2(&bdir, "/uevent"), || String::new(), |b: &[u8]| Ok(b.len()));
        bi += 1;
    }
    let mut dri: usize = 0;
    while dri < drivers.len()
        invariant
            0 <= dri <= drivers@.len(),
        decreases drivers@.len() - dri,
    {
        let drv = &drivers[dri];
        let mut ddir = sjoin2("bus/", drv.bus);
        ddir.push_str("/drivers/");
        ddir.push_str(drv.name);
        sys.dir(&ddir);
        let bname = drv.bus;
        let dname = drv.name;
        sys.rw_mode(
            &sjoin2(&ddir, "/bind"),
            0o200,
            || String::new(),
            move |buf: &[u8]| {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                let Ok(leaf) = vfs::vops::bytes_slice_to_utf8_string(buf) else { return Err(EINVAL); };
                bind_driver(bname, dname, &leaf)?;
                Ok(buf.len())
            },
        );
        sys.rw_mode(
            &sjoin2(&ddir, "/unbind"),
            0o200,
            || String::new(),
            move |buf: &[u8]| {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                let Ok(leaf) = vfs::vops::bytes_slice_to_utf8_string(buf) else { return Err(EINVAL); };
                unbind_driver(bname, dname, &leaf)?;
                Ok(buf.len())
            },
        );
        sys.rw_mode(&sjoin2(&ddir, "/uevent"), 0o200, || String::new(), |b: &[u8]| Ok(b.len()));
        dri += 1;
    }
    let mut di: usize = 0;
    while di < devs.len()
        invariant
            0 <= di <= devs@.len(),
        decreases devs@.len() - di,
    {
        let d = &devs[di];
        let dpb = d.devpath.as_str().as_bytes();
        let skip = trim_leading_slashes_idx(dpb);
        let dp_bytes = if skip <= dpb.len() { &dpb[skip..] } else { &[] };
        let dp = bytes_to_string_lossy(dp_bytes);
        let leaf_i = leaf_start_idx(dp_bytes);
        let leaf_bytes = if leaf_i <= dp_bytes.len() { &dp_bytes[leaf_i..] } else { &[] };
        let leaf = bytes_to_string_lossy(leaf_bytes);
        sys.dir(&dp);

        let d_rd = d.clone();
        let d_wr = d.clone();
        sys.rw_mode(
            &sjoin2(&dp, "/uevent"),
            0o644,
            move || format_uevent_file(&d_rd),
            move |b: &[u8]| trigger_uevent_write(&d_wr, b),
        );

        let subsys_target = if d.is_bus {
            sjoin2("bus/", d.subsystem)
        } else {
            sjoin2("class/", d.subsystem)
        };
        sys.dir(&subsys_target);
        let rel_sub = bytes_to_string_lossy(rel_path_bytes(dp_bytes, subsys_target.as_str().as_bytes()).as_slice());
        sys.symlink(&sjoin2(&dp, "/subsystem"), &rel_sub);

        if let Some(ref ma) = d.modalias {
            let ma_c = ma.clone();
            sys.text(&sjoin2(&dp, "/modalias"), move || sjoin2(&ma_c, "\n"));
        }

        if let Some((maj, min)) = d.devnum {
            if is_valid_devnum(maj, min) {
                sys.text(&sjoin2(&dp, "/dev"), move || {
                    let mut s = String::new();
                    vfs::vops::push_dec_u64(&mut s, maj as u64);
                    s.push_str(":");
                    vfs::vops::push_dec_u64(&mut s, min as u64);
                    s.push_str("\n");
                    s
                });
                let kind = if d.is_block { "block" } else { "char" };
                let mut dk_dir = sjoin2("dev/", kind);
                let mut link_p = sjoin2(&dk_dir, "/");
                vfs::vops::push_dec_u64(&mut link_p, maj as u64);
                link_p.push_str(":");
                vfs::vops::push_dec_u64(&mut link_p, min as u64);
                let rel_dev = bytes_to_string_lossy(rel_path_bytes(dk_dir.as_str().as_bytes(), dp_bytes).as_slice());
                let _ = &mut dk_dir;
                sys.symlink(&link_p, &rel_dev);
            }
        }

        if let Some(ref parent) = d.parent_devpath {
            let pb = parent.as_str().as_bytes();
            let pskip = trim_leading_slashes_idx(pb);
            let p_bytes = if pskip <= pb.len() { &pb[pskip..] } else { &[] };
            let rel_p = bytes_to_string_lossy(rel_path_bytes(dp_bytes, p_bytes).as_slice());
            sys.symlink(&sjoin2(&dp, "/device"), &rel_p);
        }

        if d.is_bus {
            let bdir = sjoin3("bus/", d.subsystem, "/devices");
            sys.dir(&bdir);
            let rel_b = bytes_to_string_lossy(rel_path_bytes(bdir.as_str().as_bytes(), dp_bytes).as_slice());
            sys.symlink(&sjoin3(&bdir, "/", &leaf), &rel_b);
            let dp_ov = dp.clone();
            let dp_ov_w = dp.clone();
            sys.rw(
                &sjoin2(&dp, "/driver_override"),
                move || {
                    let s = match MODEL.lock_irqsave().overrides.get(&dp_ov) {
                        Some(v) => v.clone(),
                        None => String::from("(null)"),
                    };
                    sjoin2(&s, "\n")
                },
                move |buf: &[u8]| {
                    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                    let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(buf) else { return Err(EINVAL); };
                    sysfs_ctl(1, "", &dp_ov_w, &s)?;
                    Ok(buf.len())
                },
            );
            let drvs = sjoin3("bus/", d.subsystem, "/drivers");
            sys.dir(&drvs);
            if let Some(drv) = d.driver {
                let ddir = sjoin3(&drvs, "/", drv);
                sys.dir(&ddir);
                let rel_d = bytes_to_string_lossy(rel_path_bytes(ddir.as_str().as_bytes(), dp_bytes).as_slice());
                sys.symlink(&sjoin3(&ddir, "/", &leaf), &rel_d);
                let rel_drv = bytes_to_string_lossy(rel_path_bytes(dp_bytes, ddir.as_str().as_bytes()).as_slice());
                sys.symlink(&sjoin2(&dp, "/driver"), &rel_drv);
            }
        } else {
            let cdir = sjoin2("class/", d.subsystem);
            sys.dir(&cdir);
            let rel_c = bytes_to_string_lossy(rel_path_bytes(cdir.as_str().as_bytes(), dp_bytes).as_slice());
            sys.symlink(&sjoin3(&cdir, "/", &leaf), &rel_c);
            if vfs::vops::str_eq(d.subsystem, "block") {
                let rel_blk = bytes_to_string_lossy(rel_path_bytes(b"block", dp_bytes).as_slice());
                sys.symlink(&sjoin2("block/", &leaf), &rel_blk);
            }
        }
        di += 1;
    }
}

/// Expose raw FDT (`/sys/firmware/fdt`) and unpacked node/property tree (`/sys/firmware/devicetree/base`).
pub fn populate_devicetree(sys: &SynthFs, fdt: &dt::Fdt, raw_dtb: &[u8]) {
    sys.bytes("firmware/fdt", 0o400, vfs::vops::vec_from_slice(raw_dtb));
    sys.dir("firmware/devicetree/base");
    let mut stack: Vec<String> = Vec::new();
    let mut ns = fdt.nodes();
    while let Some(n) = ns.next_node()
        invariant
            ns.spec_fdt() == *fdt,
            ns.spec_wf(),
        decreases fdt.spec_structs_len() - ns.spec_pos(),
    {
        let nd = n.depth();
        if nd == 0 { continue; }
        let target_len = nd - 1;
        while stack.len() > target_len
            decreases stack@.len(),
        {
            let _ = stack.pop();
        }
        let n_name = match vfs::vops::bytes_slice_to_utf8_string(n.name()) {
            Ok(s) => s,
            Err(_) => String::new(),
        };
        if nd > 1 && (n_name.as_str().len() != 0) {
            stack.push(n_name.clone());
        }
        let dir = if stack.is_empty() {
            String::from("firmware/devicetree/base")
        } else {
            let mut d = String::from("firmware/devicetree/base");
            let mut si: usize = 0;
            while si < stack.len()
                invariant
                    0 <= si <= stack@.len(),
                decreases stack@.len() - si,
            {
                d.push_str("/");
                d.push_str(&stack[si]);
                si += 1;
            }
            sys.dir(&d);
            d
        };
        let leaf_b = if stack.is_empty() { &[] } else { n_name.as_str().as_bytes() };
        let at_end = name_before_at_idx(leaf_b);
        let name_slice = if at_end <= leaf_b.len() { &leaf_b[..at_end] } else { &[] };
        let mut nbytes = vfs::vops::vec_from_slice(name_slice);
        nbytes.push(0);
        sys.bytes(&sjoin2(&dir, "/name"), 0o444, nbytes);
        let mut ps = fdt.props(n);
        while let Some(p) = ps.next_prop()
            invariant
                ps.spec_fdt() == *fdt,
                ps.spec_wf(),
            decreases fdt.spec_structs_len() - ps.spec_pos(),
        {
            let p_name = match vfs::vops::bytes_slice_to_utf8_string(p.name) {
                Ok(s) => s,
                Err(_) => String::new(),
            };
            if !p_name.is_empty() {
                sys.bytes(&sjoin3(&dir, "/", &p_name), 0o444, vfs::vops::vec_from_slice(p.data));
            }
        }
    }
}

} // verus!
