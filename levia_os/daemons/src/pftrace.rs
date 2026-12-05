// SPDX-License-Identifier: Apache-2.0
//! Zero-dependency Perfetto protobuf (`.pftrace`) encoder for Levia OS.
//!
//! Emits standard `perfetto.protos.Trace` binary packets:
//! - `ClockSnapshot` (BOOTTIME + MONOTONIC)
//! - `ProcessTree` (PIDs, PPIDs, comms, threads)
//! - `FtraceEventBundle` (per-CPU `sched_switch`, `sched_waking`, `cpu_idle`, `cpu_frequency`, `print`)
//! - `TrackDescriptor` + `TrackEvent` (counter tracks for OPP freq, cgroup `cpu.energy_uj`, wakeup & lock stats)
//! - `PerfSample` + `InternedData` (PMU callchains & frames)

use std::collections::{BTreeMap, BTreeSet};

pub const WIRE_VARINT: u8 = 0;
pub const WIRE_FIXED64: u8 = 1;
pub const WIRE_LEN: u8 = 2;

#[inline]
pub fn encode_varint(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

#[inline]
pub fn encode_tag(out: &mut Vec<u8>, field: u32, wire: u8) {
    encode_varint(out, ((field as u64) << 3) | (wire as u64));
}

#[inline]
pub fn encode_u64_field(out: &mut Vec<u8>, field: u32, v: u64) {
    encode_tag(out, field, WIRE_VARINT);
    encode_varint(out, v);
}

#[inline]
pub fn encode_i64_field(out: &mut Vec<u8>, field: u32, v: i64) {
    encode_tag(out, field, WIRE_VARINT);
    encode_varint(out, v as u64);
}

#[inline]
pub fn encode_i32_field(out: &mut Vec<u8>, field: u32, v: i32) {
    encode_tag(out, field, WIRE_VARINT);
    encode_varint(out, v as i64 as u64);
}

#[inline]
pub fn encode_bytes_field(out: &mut Vec<u8>, field: u32, bytes: &[u8]) {
    encode_tag(out, field, WIRE_LEN);
    encode_varint(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

#[inline]
pub fn encode_string_field(out: &mut Vec<u8>, field: u32, s: &str) {
    encode_bytes_field(out, field, s.as_bytes());
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcEntry {
    pub pid: i32,
    pub ppid: i32,
    pub uid: i32,
    pub comm: String,
    pub tids: Vec<(i32, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FtraceKind {
    SchedSwitch {
        prev_comm: String,
        prev_pid: i32,
        prev_prio: i32,
        prev_state: i64,
        next_comm: String,
        next_pid: i32,
        next_prio: i32,
    },
    SchedWaking {
        comm: String,
        pid: i32,
        prio: i32,
        target_cpu: i32,
    },
    CpuIdle {
        state: u32,
        cpu_id: u32,
    },
    CpuFrequency {
        state_khz: u32,
        cpu_id: u32,
    },
    Print {
        line: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FtraceRecord {
    pub cpu: u32,
    pub pid: u32,
    pub ts_ns: u64,
    pub kind: FtraceKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CounterSeries {
    pub uuid: u64,
    pub name: String,
    pub unit_name: String,
    pub points: Vec<(u64, i64)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallchainSample {
    pub ts_ns: u64,
    pub cpu: u32,
    pub pid: u32,
    pub tid: u32,
    pub period: u64,
    pub pcs: Vec<u64>,
}

#[derive(Default, Clone, Debug)]
pub struct TraceModel {
    pub base_ts_ns: u64,
    pub processes: Vec<ProcEntry>,
    pub ftrace: Vec<FtraceRecord>,
    pub counters: Vec<CounterSeries>,
    pub samples: Vec<CallchainSample>,
}

fn wrap_packet(payload: &[u8]) -> Vec<u8> {
    let mut pkt = Vec::with_capacity(payload.len() + 8);
    encode_bytes_field(&mut pkt, 1, payload); // Trace.packet = 1
    pkt
}

pub fn encode_clock_snapshot(boottime_ns: u64, monotonic_ns: u64) -> Vec<u8> {
    let mut cs = Vec::new();
    // Clock BOOTTIME = 6
    let mut c1 = Vec::new();
    encode_u64_field(&mut c1, 1, 6);
    encode_u64_field(&mut c1, 2, boottime_ns);
    encode_bytes_field(&mut cs, 1, &c1);
    // Clock MONOTONIC = 3
    let mut c2 = Vec::new();
    encode_u64_field(&mut c2, 1, 3);
    encode_u64_field(&mut c2, 2, monotonic_ns);
    encode_bytes_field(&mut cs, 1, &c2);
    // primary_trace_clock = BOOTTIME (6)
    encode_u64_field(&mut cs, 2, 6);

    let mut tp = Vec::new();
    encode_u64_field(&mut tp, 8, boottime_ns);
    encode_u64_field(&mut tp, 10, 1);
    encode_u64_field(&mut tp, 13, 1); // SEQ_INCREMENTAL_STATE_CLEARED
    encode_bytes_field(&mut tp, 6, &cs); // TracePacket.clock_snapshot = 6
    tp
}

pub fn encode_process_tree(procs: &[ProcEntry], ts_ns: u64) -> Vec<u8> {
    let mut pt = Vec::new();
    for p in procs {
        let mut proc_msg = Vec::new();
        encode_i32_field(&mut proc_msg, 1, p.pid);
        encode_i32_field(&mut proc_msg, 2, p.ppid);
        encode_string_field(&mut proc_msg, 3, &p.comm);
        encode_i32_field(&mut proc_msg, 5, p.uid);
        encode_bytes_field(&mut pt, 1, &proc_msg);
        for (tid, tname) in &p.tids {
            let mut th = Vec::new();
            encode_i32_field(&mut th, 1, *tid);
            encode_i32_field(&mut th, 3, p.pid);
            encode_string_field(&mut th, 4, tname);
            encode_bytes_field(&mut pt, 2, &th);
        }
    }
    let mut tp = Vec::new();
    encode_u64_field(&mut tp, 8, ts_ns);
    encode_u64_field(&mut tp, 10, 1);
    encode_bytes_field(&mut tp, 2, &pt); // TracePacket.process_tree = 2
    tp
}

fn encode_ftrace_event(rec: &FtraceRecord) -> Vec<u8> {
    let mut ev = Vec::new();
    encode_u64_field(&mut ev, 1, rec.ts_ns);
    encode_u64_field(&mut ev, 2, rec.pid as u64);
    match &rec.kind {
        FtraceKind::SchedSwitch {
            prev_comm,
            prev_pid,
            prev_prio,
            prev_state,
            next_comm,
            next_pid,
            next_prio,
        } => {
            let mut ss = Vec::new();
            encode_string_field(&mut ss, 1, prev_comm);
            encode_i32_field(&mut ss, 2, *prev_pid);
            encode_i32_field(&mut ss, 3, *prev_prio);
            encode_i64_field(&mut ss, 4, *prev_state);
            encode_string_field(&mut ss, 5, next_comm);
            encode_i32_field(&mut ss, 6, *next_pid);
            encode_i32_field(&mut ss, 7, *next_prio);
            encode_bytes_field(&mut ev, 4, &ss); // FtraceEvent.sched_switch = 4
        }
        FtraceKind::SchedWaking { comm, pid, prio, target_cpu } => {
            let mut sw = Vec::new();
            encode_string_field(&mut sw, 1, comm);
            encode_i32_field(&mut sw, 2, *pid);
            encode_i32_field(&mut sw, 3, *prio);
            encode_i32_field(&mut sw, 5, *target_cpu);
            encode_bytes_field(&mut ev, 73, &sw); // FtraceEvent.sched_waking = 73
        }
        FtraceKind::CpuFrequency { state_khz, cpu_id } => {
            let mut cf = Vec::new();
            encode_u64_field(&mut cf, 1, *state_khz as u64);
            encode_u64_field(&mut cf, 2, *cpu_id as u64);
            encode_bytes_field(&mut ev, 11, &cf); // FtraceEvent.cpu_frequency = 11
        }
        FtraceKind::CpuIdle { state, cpu_id } => {
            let mut ci = Vec::new();
            encode_u64_field(&mut ci, 1, *state as u64);
            encode_u64_field(&mut ci, 2, *cpu_id as u64);
            encode_bytes_field(&mut ev, 12, &ci); // FtraceEvent.cpu_idle = 12
        }
        FtraceKind::Print { line } => {
            let mut pr = Vec::new();
            encode_string_field(&mut pr, 2, line); // PrintFtraceEvent.buf = 2
            encode_bytes_field(&mut ev, 3, &pr); // FtraceEvent.print = 3
        }
    }
    ev
}

pub fn encode_ftrace_bundle(cpu: u32, recs: &[&FtraceRecord]) -> Vec<u8> {
    let mut bundle = Vec::new();
    encode_u64_field(&mut bundle, 1, cpu as u64);
    for rec in recs {
        let ev = encode_ftrace_event(rec);
        encode_bytes_field(&mut bundle, 2, &ev);
    }
    let mut tp = Vec::new();
    if let Some(first) = recs.first() {
        encode_u64_field(&mut tp, 8, first.ts_ns);
    }
    encode_u64_field(&mut tp, 10, 2 + cpu as u64);
    encode_bytes_field(&mut tp, 1, &bundle); // TracePacket.ftrace_events = 1
    tp
}

pub fn encode_counter_track(series: &CounterSeries, base_ts: u64) -> Vec<u8> {
    let mut out = Vec::new();
    let mut cd = Vec::new();
    encode_u64_field(&mut cd, 1, 6); // UNIT_COUNT
    if !series.unit_name.is_empty() {
        encode_string_field(&mut cd, 6, &series.unit_name);
    }
    let mut td = Vec::new();
    encode_u64_field(&mut td, 1, series.uuid);
    encode_string_field(&mut td, 2, &series.name);
    encode_bytes_field(&mut td, 8, &cd);

    let mut desc_tp = Vec::new();
    encode_u64_field(&mut desc_tp, 8, base_ts);
    encode_u64_field(&mut desc_tp, 10, 10);
    encode_bytes_field(&mut desc_tp, 60, &td); // TracePacket.track_descriptor = 60
    out.extend_from_slice(&wrap_packet(&desc_tp));

    for &(ts_ns, val) in &series.points {
        let mut te = Vec::new();
        encode_u64_field(&mut te, 9, 3); // TYPE_COUNTER = 3
        encode_u64_field(&mut te, 11, series.uuid);
        encode_i64_field(&mut te, 30, val); // counter_value = 30
        let mut tp = Vec::new();
        encode_u64_field(&mut tp, 8, ts_ns);
        encode_u64_field(&mut tp, 10, 10);
        encode_bytes_field(&mut tp, 11, &te); // TracePacket.track_event = 11
        out.extend_from_slice(&wrap_packet(&tp));
    }
    out
}

pub fn encode_perf_samples(samples: &[CallchainSample]) -> Vec<u8> {
    if samples.is_empty() {
        return Vec::new();
    }
    let mut frame_iids: BTreeMap<u64, u64> = BTreeMap::new();
    let mut next_frame_iid = 1u64;
    let mut callstacks: Vec<(u64, Vec<u64>)> = Vec::new();
    let mut unique_pcs: BTreeSet<u64> = BTreeSet::new();

    for s in samples {
        for &pc in &s.pcs {
            unique_pcs.insert(pc);
        }
    }
    for pc in unique_pcs {
        frame_iids.insert(pc, next_frame_iid);
        next_frame_iid += 1;
    }

    let mut interned = Vec::new();
    for (&pc, &iid) in &frame_iids {
        let mut fr = Vec::new();
        encode_u64_field(&mut fr, 1, iid);
        encode_string_field(&mut fr, 2, &format!("0x{pc:x}"));
        encode_u64_field(&mut fr, 4, pc);
        encode_bytes_field(&mut interned, 6, &fr); // InternedData.frames = 6
    }

    let mut sample_iids = Vec::with_capacity(samples.len());
    for (idx, s) in samples.iter().enumerate() {
        let cs_iid = (idx as u64) + 1;
        let fids: Vec<u64> = s.pcs.iter().filter_map(|pc| frame_iids.get(pc).copied()).collect();
        callstacks.push((cs_iid, fids));
        sample_iids.push(cs_iid);
    }
    for (cs_iid, fids) in callstacks {
        let mut cs = Vec::new();
        encode_u64_field(&mut cs, 1, cs_iid);
        for fid in fids {
            encode_u64_field(&mut cs, 2, fid);
        }
        encode_bytes_field(&mut interned, 7, &cs); // InternedData.callstacks = 7
    }

    let mut out = Vec::new();
    let mut intern_tp = Vec::new();
    encode_u64_field(&mut intern_tp, 8, samples[0].ts_ns);
    encode_u64_field(&mut intern_tp, 10, 11);
    encode_u64_field(&mut intern_tp, 13, 1); // SEQ_INCREMENTAL_STATE_CLEARED
    encode_bytes_field(&mut intern_tp, 12, &interned); // TracePacket.interned_data = 12
    out.extend_from_slice(&wrap_packet(&intern_tp));

    for (s, cs_iid) in samples.iter().zip(sample_iids.into_iter()) {
        let mut ps = Vec::new();
        encode_u64_field(&mut ps, 1, s.cpu as u64);
        encode_u64_field(&mut ps, 2, s.pid as u64);
        encode_u64_field(&mut ps, 3, s.tid as u64);
        encode_u64_field(&mut ps, 4, cs_iid);
        encode_u64_field(&mut ps, 7, s.period);

        let mut tp = Vec::new();
        encode_u64_field(&mut tp, 8, s.ts_ns);
        encode_u64_field(&mut tp, 10, 11);
        encode_u64_field(&mut tp, 13, 2); // SEQ_NEEDS_INCREMENTAL_STATE
        encode_bytes_field(&mut tp, 66, &ps); // TracePacket.perf_sample = 66
        out.extend_from_slice(&wrap_packet(&tp));
    }
    out
}

pub fn encode_trace(model: &TraceModel) -> Vec<u8> {
    let mut out = Vec::new();
    let snap = encode_clock_snapshot(model.base_ts_ns, model.base_ts_ns);
    out.extend_from_slice(&wrap_packet(&snap));

    if !model.processes.is_empty() {
        let pt = encode_process_tree(&model.processes, model.base_ts_ns);
        out.extend_from_slice(&wrap_packet(&pt));
    }

    let mut by_cpu: BTreeMap<u32, Vec<&FtraceRecord>> = BTreeMap::new();
    for r in &model.ftrace {
        by_cpu.entry(r.cpu).or_default().push(r);
    }
    for (cpu, recs) in by_cpu {
        let b = encode_ftrace_bundle(cpu, &recs);
        out.extend_from_slice(&wrap_packet(&b));
    }

    for series in &model.counters {
        out.extend_from_slice(&encode_counter_track(series, model.base_ts_ns));
    }

    out.extend_from_slice(&encode_perf_samples(&model.samples));
    out
}

fn parse_kv_tokens<'a>(s: &'a str) -> BTreeMap<&'a str, &'a str> {
    let mut m = BTreeMap::new();
    for tok in s.split_whitespace() {
        if let Some((k, v)) = tok.split_once('=') {
            m.insert(k, v);
        }
    }
    m
}

fn parse_ts_ns(tok: &str) -> u64 {
    let clean = tok.trim_end_matches(':');
    if let Some((sec_s, frac_s)) = clean.split_once('.') {
        let sec: u64 = sec_s.parse().unwrap_or(0);
        let mut frac: u64 = 0;
        let mut scale = 100_000_000u64;
        for b in frac_s.bytes().take(9) {
            if b.is_ascii_digit() {
                frac += ((b - b'0') as u64) * scale;
                scale /= 10;
            }
        }
        sec.saturating_mul(1_000_000_000).saturating_add(frac)
    } else {
        clean.parse().unwrap_or(0)
    }
}

/// Parse Linux/Levia `/sys/kernel/tracing/trace` text lines into structured `FtraceRecord`s.
pub fn parse_ftrace_text(text: &str) -> Vec<FtraceRecord> {
    let mut out = Vec::new();
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        // Standard ftrace header: `<task>-<pid> [<cpu>] .... <ts>: <event>: <fields>`
        let Some(lbr) = line.find('[') else { continue };
        let Some(rbr) = line[lbr..].find(']').map(|i| lbr + i) else { continue };
        let left = line[..lbr].trim();
        let pid: u32 = left
            .rsplit_once('-')
            .and_then(|(_, p)| p.parse().ok())
            .unwrap_or(0);
        let cpu: u32 = line[lbr + 1..rbr].trim().parse().unwrap_or(0);
        let rest = line[rbr + 1..].trim_start();
        let mut parts = rest.split_whitespace();
        let Some(tok1) = parts.next() else { continue };
        let ts_tok = if tok1.contains(':') && tok1.contains('.') {
            tok1
        } else {
            parts.next().unwrap_or(tok1)
        };
        let ts_ns = parse_ts_ns(ts_tok);
        let Some(colon_pos) = rest.find(": ") else { continue };
        let body = rest[colon_pos + 2..].trim();
        let (ev_name, ev_fields) = match body.split_once(": ") {
            Some((n, f)) => (n.trim(), f.trim()),
            None => (body, ""),
        };
        let kind = match ev_name {
            "sched_switch" => {
                let (lhs, rhs) = ev_fields.split_once("==>").unwrap_or((ev_fields, ""));
                let lk = parse_kv_tokens(lhs);
                let rk = parse_kv_tokens(rhs);
                FtraceKind::SchedSwitch {
                    prev_comm: lk.get("prev_comm").copied().unwrap_or("?").to_string(),
                    prev_pid: lk.get("prev_pid").and_then(|v| v.parse().ok()).unwrap_or(pid as i32),
                    prev_prio: lk.get("prev_prio").and_then(|v| v.parse().ok()).unwrap_or(120),
                    prev_state: 0,
                    next_comm: rk.get("next_comm").copied().unwrap_or("?").to_string(),
                    next_pid: rk.get("next_pid").and_then(|v| v.parse().ok()).unwrap_or(0),
                    next_prio: rk.get("next_prio").and_then(|v| v.parse().ok()).unwrap_or(120),
                }
            }
            "sched_waking" => {
                let kv = parse_kv_tokens(ev_fields);
                FtraceKind::SchedWaking {
                    comm: kv.get("comm").copied().unwrap_or("?").to_string(),
                    pid: kv.get("pid").and_then(|v| v.parse().ok()).unwrap_or(0),
                    prio: kv.get("prio").and_then(|v| v.parse().ok()).unwrap_or(120),
                    target_cpu: kv.get("target_cpu").and_then(|v| v.parse().ok()).unwrap_or(cpu as i32),
                }
            }
            "cpu_idle" => {
                let kv = parse_kv_tokens(ev_fields);
                FtraceKind::CpuIdle {
                    state: kv.get("state").and_then(|v| v.parse().ok()).unwrap_or(u32::MAX),
                    cpu_id: kv.get("cpu_id").and_then(|v| v.parse().ok()).unwrap_or(cpu),
                }
            }
            "cpu_frequency" => {
                let kv = parse_kv_tokens(ev_fields);
                FtraceKind::CpuFrequency {
                    state_khz: kv.get("state").and_then(|v| v.parse().ok()).unwrap_or(0),
                    cpu_id: kv.get("cpu_id").and_then(|v| v.parse().ok()).unwrap_or(cpu),
                }
            }
            _ => FtraceKind::Print {
                line: body.to_string(),
            },
        };
        out.push(FtraceRecord { cpu, pid, ts_ns, kind });
    }
    out
}

/// Parse simple `key=value` metric snapshots (e.g. `cpu.energy_uj=1234`) into counter series.
pub fn parse_metrics_text(text: &str, base_ts: u64) -> Vec<CounterSeries> {
    let mut out = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        if let Some((k, v_raw)) = t.split_once('=') {
            if let Ok(val) = v_raw.trim().parse::<i64>() {
                out.push(CounterSeries {
                    uuid: 1000 + idx as u64,
                    name: k.trim().to_string(),
                    unit_name: String::new(),
                    points: vec![(base_ts, val)],
                });
            }
        }
    }
    out
}

#[cfg(test)]
pub(crate) mod wire_test {
    use super::*;

    pub fn decode_varint(buf: &[u8], pos: &mut usize) -> Option<u64> {
        let mut res = 0u64;
        let mut shift = 0u32;
        while *pos < buf.len() && shift < 64 {
            let b = buf[*pos];
            *pos += 1;
            res |= ((b & 0x7f) as u64) << shift;
            if (b & 0x80) == 0 {
                return Some(res);
            }
            shift += 7;
        }
        None
    }

    pub fn scan_fields(buf: &[u8]) -> Option<Vec<(u32, u8, Vec<u8>, u64)>> {
        let mut pos = 0usize;
        let mut fields = Vec::new();
        while pos < buf.len() {
            let tag = decode_varint(buf, &mut pos)?;
            let fnum = (tag >> 3) as u32;
            let wire = (tag & 7) as u8;
            match wire {
                WIRE_VARINT => {
                    let v = decode_varint(buf, &mut pos)?;
                    fields.push((fnum, wire, Vec::new(), v));
                }
                WIRE_FIXED64 => {
                    if pos + 8 > buf.len() {
                        return None;
                    }
                    let slice = buf[pos..pos + 8].to_vec();
                    pos += 8;
                    fields.push((fnum, wire, slice, 0));
                }
                WIRE_LEN => {
                    let len = decode_varint(buf, &mut pos)? as usize;
                    if pos + len > buf.len() {
                        return None;
                    }
                    let slice = buf[pos..pos + len].to_vec();
                    pos += len;
                    fields.push((fnum, wire, slice, len as u64));
                }
                _ => return None,
            }
        }
        Some(fields)
    }

    #[test]
    fn pftrace_roundtrip_all_packet_types() {
        let sample_ftrace = "\
# tracer: nop
user-12 [000] d..1 1.000500: sched_switch: prev_comm=user prev_pid=12 prev_prio=120 prev_state=S ==> next_comm=worker next_pid=15 next_prio=120
worker-15 [001] .... 1.000600: sched_waking: comm=client pid=19 prio=120 target_cpu=0
swapper-0 [000] .... 1.000700: cpu_idle: state=0 cpu_id=0
shell-1 [000] .... 1.000800: cpu_frequency: state=1800000 cpu_id=0
worker-15 [001] .... 1.000900: ipc_causal_send: kind=futex corr_id=7 peer_pid=12 bytes=0
";
        let recs = parse_ftrace_text(sample_ftrace);
        assert_eq!(recs.len(), 5);
        assert_eq!(recs[0].cpu, 0);
        assert_eq!(recs[0].ts_ns, 1_000_500_000);
        assert!(matches!(recs[0].kind, FtraceKind::SchedSwitch { next_pid: 15, .. }));
        assert!(matches!(recs[1].kind, FtraceKind::SchedWaking { target_cpu: 0, .. }));
        assert!(matches!(recs[2].kind, FtraceKind::CpuIdle { state: 0, cpu_id: 0 }));
        assert!(matches!(recs[3].kind, FtraceKind::CpuFrequency { state_khz: 1_800_000, cpu_id: 0 }));
        assert!(matches!(recs[4].kind, FtraceKind::Print { .. }));

        let model = TraceModel {
            base_ts_ns: 1_000_000_000,
            processes: vec![ProcEntry {
                pid: 12,
                ppid: 1,
                uid: 0,
                comm: "obs_probe".to_string(),
                tids: vec![(12, "obs_probe".to_string()), (15, "worker".to_string())],
            }],
            ftrace: recs,
            counters: vec![CounterSeries {
                uuid: 42,
                name: "cgroup.cpu.energy_uj".to_string(),
                unit_name: "uJ".to_string(),
                points: vec![(1_000_500_000, 12345)],
            }],
            samples: vec![CallchainSample {
                ts_ns: 1_000_550_000,
                cpu: 0,
                pid: 12,
                tid: 12,
                period: 100_000,
                pcs: vec![0x400100, 0xffff_8000_0000_1234],
            }],
        };
        let blob = encode_trace(&model);
        let top = scan_fields(&blob).expect("valid protobuf wire");
        assert!(top.iter().all(|(f, w, _, _)| *f == 1 && *w == WIRE_LEN));
        // Expected packets: ClockSnapshot(1) + ProcessTree(1) + Ftrace(2 CPUs) + TrackDesc(1) + TrackEv(1) + Interned(1) + PerfSample(1) = 8
        assert_eq!(top.len(), 8);

        let mut seen_fields = BTreeSet::new();
        for (_, _, pkt_bytes, _) in &top {
            for (fnum, _, _, _) in scan_fields(pkt_bytes).expect("valid TracePacket") {
                if matches!(fnum, 1 | 2 | 6 | 11 | 12 | 60 | 66) {
                    seen_fields.insert(fnum);
                }
            }
        }
        assert_eq!(seen_fields, BTreeSet::from([1, 2, 6, 11, 12, 60, 66]));
    }
}
