// SPDX-License-Identifier: Apache-2.0
//! `levia-trace`: Perfetto `.pftrace` trace collector and converter.

use avos_daemons::pftrace::{
    encode_trace, parse_ftrace_text, parse_metrics_text, CounterSeries, ProcEntry, TraceModel,
};
use std::fs;
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

fn read_opt(path: &str) -> String {
    fs::read_to_string(path).unwrap_or_default()
}

fn collect_processes() -> Vec<ProcEntry> {
    let mut out = Vec::new();
    let Ok(rd) = fs::read_dir("/proc") else {
        return out;
    };
    for ent in rd.flatten() {
        let Ok(pid) = ent.file_name().to_string_lossy().parse::<i32>() else {
            continue;
        };
        let comm = read_opt(&format!("/proc/{pid}/comm")).trim().to_string();
        let status = read_opt(&format!("/proc/{pid}/status"));
        let mut ppid = 0i32;
        let mut uid = 0i32;
        for line in status.lines() {
            if let Some(v) = line.strip_prefix("PPid:") {
                ppid = v.trim().parse().unwrap_or(0);
            } else if let Some(v) = line.strip_prefix("Uid:") {
                uid = v.split_whitespace().next().and_then(|x| x.parse().ok()).unwrap_or(0);
            }
        }
        let mut tids = Vec::new();
        if let Ok(trd) = fs::read_dir(format!("/proc/{pid}/task")) {
            for tent in trd.flatten() {
                if let Ok(tid) = tent.file_name().to_string_lossy().parse::<i32>() {
                    let tcomm = read_opt(&format!("/proc/{pid}/task/{tid}/comm")).trim().to_string();
                    tids.push((tid, if tcomm.is_empty() { comm.clone() } else { tcomm }));
                }
            }
        }
        if tids.is_empty() {
            tids.push((pid, comm.clone()));
        }
        out.push(ProcEntry { pid, ppid, uid, comm, tids });
    }
    out
}

fn collect_live_counters(ts_ns: u64) -> Vec<CounterSeries> {
    let mut out = Vec::new();
    if let Ok(e) = read_opt("/sys/fs/cgroup/cpu.energy_uj").trim().parse::<i64>() {
        out.push(CounterSeries {
            uuid: 500,
            name: "cgroup.cpu.energy_uj".to_string(),
            unit_name: "uJ".to_string(),
            points: vec![(ts_ns, e)],
        });
    }
    if let Ok(w) = read_opt("/sys/fs/cgroup/wakeup.count").trim().parse::<i64>() {
        out.push(CounterSeries {
            uuid: 501,
            name: "cgroup.wakeup.count".to_string(),
            unit_name: "count".to_string(),
            points: vec![(ts_ns, w)],
        });
    }
    for cpu in 0..8usize {
        let p = format!("/sys/devices/system/cpu/cpu{cpu}/cpufreq/scaling_cur_freq");
        if let Ok(khz) = read_opt(&p).trim().parse::<i64>() {
            out.push(CounterSeries {
                uuid: 600 + cpu as u64,
                name: format!("cpu{cpu}.freq_khz"),
                unit_name: "kHz".to_string(),
                points: vec![(ts_ns, khz)],
            });
        }
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut duration_ms = 0u64;
    let mut out_path = String::from("trace.pftrace");
    let mut from_ftrace: Option<String> = None;
    let mut proc_info_path: Option<String> = None;
    let mut metrics_path: Option<String> = None;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--duration-ms" if i + 1 < args.len() => {
                duration_ms = args[i + 1].parse().unwrap_or(500);
                i += 2;
            }
            "--out" if i + 1 < args.len() => {
                out_path = args[i + 1].clone();
                i += 2;
            }
            "--from-ftrace" if i + 1 < args.len() => {
                from_ftrace = Some(args[i + 1].clone());
                i += 2;
            }
            "--proc-info" if i + 1 < args.len() => {
                proc_info_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--metrics" if i + 1 < args.len() => {
                metrics_path = Some(args[i + 1].clone());
                i += 2;
            }
            _ => i += 1,
        }
    }

    let now_ns = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(1_000_000_000);

    let model = if let Some(ref ft_path) = from_ftrace {
        let ftrace_txt = fs::read_to_string(ft_path).expect("failed to read --from-ftrace input");
        let ftrace = parse_ftrace_text(&ftrace_txt);
        let base_ts_ns = ftrace.first().map(|r| r.ts_ns).unwrap_or(now_ns);
        let mut processes = Vec::new();
        if let Some(ref ppath) = proc_info_path {
            for line in read_opt(ppath).lines() {
                let cols: Vec<&str> = line.split('\t').collect();
                if cols.len() >= 3 {
                    if let (Ok(pid), Ok(ppid)) = (cols[0].parse(), cols[1].parse()) {
                        let comm = cols[2].to_string();
                        processes.push(ProcEntry {
                            pid,
                            ppid,
                            uid: 0,
                            comm: comm.clone(),
                            tids: vec![(pid, comm)],
                        });
                    }
                }
            }
        }
        let counters = metrics_path
            .as_deref()
            .map(|mp| parse_metrics_text(&read_opt(mp), base_ts_ns))
            .unwrap_or_default();
        TraceModel {
            base_ts_ns,
            processes,
            ftrace,
            counters,
            samples: Vec::new(),
        }
    } else {
        let _ = fs::write("/sys/kernel/tracing/tracing_on", b"1\n");
        if duration_ms > 0 {
            thread::sleep(Duration::from_millis(duration_ms));
        }
        let ftrace_txt = read_opt("/sys/kernel/tracing/trace");
        let ftrace = parse_ftrace_text(&ftrace_txt);
        let base_ts_ns = ftrace.first().map(|r| r.ts_ns).unwrap_or(now_ns);
        TraceModel {
            base_ts_ns,
            processes: collect_processes(),
            ftrace,
            counters: collect_live_counters(base_ts_ns),
            samples: Vec::new(),
        }
    };

    let blob = encode_trace(&model);
    fs::write(&out_path, &blob).expect("failed to write .pftrace output");
    println!(
        "Wrote {} ({} bytes, {} ftrace events, {} counters)",
        out_path,
        blob.len(),
        model.ftrace.len(),
        model.counters.len()
    );
}
